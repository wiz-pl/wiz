/* The runtime of the self-hosted backend (stages 21b, 21w): what `Backend.wiz` generates
   `#include`s. A value is a tagged word. A scalar (`BOX(n)`, low bit 1) is a number, a
   tag, or `◾`; anything else points to an object: a constructor (a tag and fields;
   payloads are nested pairs, `⟨0 a b⟩`), a closure, a suspension, a string (`Str`), an
   array or a map.

   The representation is `runtime/wiz.c`'s (stage 21w): scalar boxing, tag numbers, the
   `wiz_hdr` header and the object layouts below are shared, so a runtime leaf written for
   one runtime can serve the other. The self-hosted extensions — flat pair chains with
   field offsets, `T_HYP`, and 63-bit `Nat` — are marked as such.

   Two ways to manage memory. By default objects are collected by the Boehm garbage
   collector. A program generated in the backend's reference counting mode (stage 22)
   defines `WIZ_RC` first: every object then starts with a reference count, the generated
   code `inc`s and `dec`s precisely (Perceus), every function owns its arguments and
   returns an owned result, and the program checks at exit that every object was freed.
   The count rules (`rc > 0` owned, `rc < 0` shared, `rc == 0` immortal) are `wiz.c`'s. */

#include <stddef.h>
#ifndef WIZ_RC
/* (25a) the collector is told that the program starts threads: `GC_pthread_create`
   registers each one, so the collector sees its stack (`runtime/rt_con.inc`'s rule) */
#ifndef GC_THREADS
#define GC_THREADS 1
#endif
#include <gc.h>
#endif
#ifndef WIZ_NO_THREADS
#include <pthread.h>
#endif
#include <sys/resource.h>
#include <sys/stat.h>
#include <dirent.h>
#include <errno.h>
#include <time.h>
#include <unistd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>
#include <alloca.h>

/* ---- the shared value representation ----
   The same as `runtime/wiz.c` (and its header half `runtime/wiz_rt.h`, once the
   runtime split lands): scalar boxing, tag numbers, the object header and the layouts
   of constructors, closures, text, arrays, maps and foreign pointers. A value built by
   a self-hosted program and one built by the Lean toolchain then mean the same thing,
   so a runtime leaf can be moved from one to the other. The self-hosted extensions
   (kept out of the shared part) are listed after the layouts. */
typedef uintptr_t V;
#define BOX(n) ((((V)(n)) << 1) | 1)
#define ISBOX(v) (((v) & 1) != 0)
#define UNBOX(v) ((v) >> 1)

/* runtime/wiz.c's `WIZ_TAG_*`; `T_HYP` is the self-hosted compiler's own (the next
   free number, reserved here so it can be added to `wiz_rt.h` before values cross) */
enum { T_CLO = 0xFFFF0000u, T_BIG = 0xFFFF0001u, T_RAW = 0xFFFF0002u,
       T_EXT = 0xFFFF0003u, T_BYTES = 0xFFFF0004u, T_ARR = 0xFFFF0005u,
       T_STR = 0xFFFF0006u, T_MAP = 0xFFFF0007u, T_THUNK = 0xFFFF0008u,
       T_WARRAY = 0xFFFF0009u, T_WMAP = 0xFFFF000Au, T_ITAB = 0xFFFF000Bu };
enum { T_HYP = 0xFFFF000Cu }; /* self-hosted only: a suspension of `ind` */

/* runtime/wiz.c's `wiz_hdr`: the header of every object. `rc` is always present (the
   collector ignores it), so the layout does not depend on the memory mode. */
typedef struct { int64_t rc; uint32_t tag, size; } VHdr;
#define TAG(o) ((o)->h.tag)
#define SIZE(o) ((o)->h.size)
#define RC(o) ((o)->h.rc)

/* a constructor: `wiz_ctor` (`size` = number of fields) */
typedef struct { VHdr h; V f[]; } Obj;
/* a closure: `wiz_clo` (`size` = captured arguments, `arity` = all of them). `fn` gets
   the captured arguments followed by the applied ones, as one array. */
typedef V (*Fn)(V *a);
typedef struct { VHdr h; Fn fn; uint32_t arity; V env[]; } Clo;
/* a memoised suspension: `wiz_thunk` (`fn` is 0 once forced) */
typedef struct { VHdr h; V fn; V val; } Thunk;
/* a foreign pointer: `wiz_ext` */
typedef struct { VHdr h; void *ptr; void (*fin)(void *); } Ext;
/* UTF-8 text: `wiz_str` (`size` is 0, `len` the byte count) */
typedef struct { VHdr h; size_t len; char data[]; } Str;
/* an array of values: `wiz_array` */
typedef struct Arr { VHdr h; size_t len, cap; V *data; } Arr;
/* a hash map from text to values: `wiz_map` (open addressing, keys are `Str` objects,
   0 marks an empty slot) */
typedef struct Map { VHdr h; size_t count, cap; V *keys; V *vals; } Map;

/* the layouts above are `wiz_hdr`, `wiz_ctor`, `wiz_clo`, `wiz_thunk`, `wiz_ext`,
   `wiz_str`, `wiz_array` and `wiz_map`; these checks fail if one drifts */
_Static_assert(sizeof(VHdr) == 16 && offsetof(VHdr, tag) == 8 && offsetof(VHdr, size) == 12, "VHdr != wiz_hdr");
_Static_assert(sizeof(Obj) == 16 && offsetof(Obj, f) == 16, "Obj != wiz_ctor");
_Static_assert(sizeof(Clo) == 32 && offsetof(Clo, env) == 32, "Clo != wiz_clo");
_Static_assert(sizeof(Thunk) == 32, "Thunk != wiz_thunk");
_Static_assert(sizeof(Ext) == 32, "Ext != wiz_ext");
_Static_assert(sizeof(Str) == 24 && offsetof(Str, len) == 16, "Str != wiz_str");
_Static_assert(sizeof(Arr) == 40 && offsetof(Arr, len) == 16 && offsetof(Arr, data) == 32, "Arr != wiz_array");
_Static_assert(sizeof(Map) == 48 && offsetof(Map, count) == 16 && offsetof(Map, vals) == 40, "Map != wiz_map");

/* ---- self-hosted extensions (not in `runtime/wiz_rt.h`) ----
   * Constructor payloads: a value of `μ D i` is `(tag, fields…)`, a tag-0 object whose
     first field is the constructor tag (flat chains below), and a match reads
     `tagof(fld(x, 0))`. `runtime/wiz.c` uses flat constructors (tag = index).
   * Flat chains of pairs: `(e₀, (e₁, … (eₘ₋₁, t)))` is one object with tag 0 and
     fields `e₀ … eₘ₋₁ t` (a pair is the case m = 1). Its tail `(eᵢ, …)` is the same
     pointer with `i` in bits 1–3 (objects are 16-byte aligned; bit 0 marks a scalar),
     so taking the second component allocates nothing. A list cell is one object
     instead of three. (`runtime/wiz.c` has no offset chains; removing them is the
     next representation step, not this one.)
   * `T_HYP`, the suspension of `ind`.
   * 63-bit `Nat` scalars with wrapping arithmetic (the Lean runtime has 62-bit scalars
     and GMP objects; the self-hosted tests rely on `2^63 - 1`).
   * the Boehm mode (`WIZ_RC` off): its arrays are persistent (Baker), not `wiz_array`. */
#define OBJ(v) ((Obj *)((v) & ~(V)0xE))
#define OFF(v) ((unsigned)(((v) >> 1) & 7))

static V unreach(void) { fprintf(stderr, "wiz: unreachable\n"); exit(3); }
static void die(const char *m) { fprintf(stderr, "wiz: %s\n", m); exit(3); }
/* A failed `IO` file operation: the message the host runtime prints
   (runtime/rt_data.inc, `wiz_io_fail`), and exit 1. An `IO` call has no error
   channel, so a failure must not look like success. */
__attribute__((noreturn)) static void io_fail(const char *path, int e) {
  fprintf(stderr, "wiz: %s: %s\n", path, strerror(e));
  exit(1);
}

/* ---- the locking the runtime needs between threads (25a) ----
   The natives and the shared-thunk lock (below) use these; a `WIZ_NO_THREADS` build
   (the one-thread runtime the Wasm page uses) has no threads, so a wait there is an
   error rather than a block. */
#ifdef WIZ_NO_THREADS
typedef struct { int unused; } rt_mutex;
typedef struct { int unused; } rt_cond;
#define RT_MUTEX_INITIALIZER {0}
#define RT_COND_INITIALIZER {0}
static void rt_mu_init(rt_mutex *m) { (void)m; }
static void rt_mu_destroy(rt_mutex *m) { (void)m; }
static void rt_mu_lock(rt_mutex *m) { (void)m; }
static void rt_mu_unlock(rt_mutex *m) { (void)m; }
static void rt_cv_init(rt_cond *c) { (void)c; }
static void rt_cv_destroy(rt_cond *c) { (void)c; }
static void rt_cv_broadcast(rt_cond *c) { (void)c; }
static void rt_cv_wait(rt_cond *c, rt_mutex *m) { (void)c; (void)m; die("blocking needs threads (this build has WIZ_NO_THREADS)"); }
#else
typedef pthread_mutex_t rt_mutex;
typedef pthread_cond_t rt_cond;
#define RT_MUTEX_INITIALIZER PTHREAD_MUTEX_INITIALIZER
#define RT_COND_INITIALIZER PTHREAD_COND_INITIALIZER
static void rt_mu_init(rt_mutex *m) { pthread_mutex_init(m, NULL); }
static void rt_mu_destroy(rt_mutex *m) { pthread_mutex_destroy(m); }
static void rt_mu_lock(rt_mutex *m) { pthread_mutex_lock(m); }
static void rt_mu_unlock(rt_mutex *m) { pthread_mutex_unlock(m); }
static void rt_cv_init(rt_cond *c) { pthread_cond_init(c, NULL); }
static void rt_cv_destroy(rt_cond *c) { pthread_cond_destroy(c); }
static void rt_cv_broadcast(rt_cond *c) { pthread_cond_broadcast(c); }
static void rt_cv_wait(rt_cond *c, rt_mutex *m) { pthread_cond_wait(c, m); }
#endif

/* (`-DWIZ_STATS`: count allocations, reused cells and the peak of live objects, printed
   at exit under reference counting) */
#ifdef WIZ_STATS
static size_t rt_nalloc, rt_nreuse, rt_peak, rt_nobj, rt_nclo, rt_nfun, rt_nthunk, rt_nhyp, rt_nforced, rt_nfun0;
#define STAT(x) (x)
static size_t hypSlot(V m);
#define HYPT 8192
static uintptr_t hypKey[HYPT]; static size_t hypMade[HYPT], hypForced[HYPT];
#else
#define STAT(x) ((void)0)
#endif

#ifdef WIZ_RC
/* ---- reference counting ---- */

static __thread size_t rt_live; /* objects allocated and not freed yet (per thread) */
/* Small objects come from free lists, one per size class of 16 bytes (up to 256),
   carved from big blocks (malloc's per-object header and bookkeeping were 15% of a
   compiler's time); bigger ones from malloc. Blocks are never given back. The lists and
   the block being carved are per thread (25a): an object a thread frees goes on its own
   list, so two threads never write one free list. */
#define RT_NCLS 16
static __thread void *rt_fl[RT_NCLS + 1];
static __thread char *rt_blk, *rt_blkEnd;
static void *rt_alloc(size_t sz) {
  size_t c = (sz + 15) >> 4;
  Obj *o;
  if (c <= RT_NCLS) {
    o = (Obj *)rt_fl[c];
    if (o) rt_fl[c] = *(void **)o;
    else {
      size_t b = c << 4;
      if (rt_blk + b > rt_blkEnd) {
        rt_blk = (char *)malloc(1 << 20);
        if (!rt_blk) die("out of memory");
        rt_blkEnd = rt_blk + (1 << 20);
      }
      o = (Obj *)rt_blk; rt_blk += b;
    }
  } else {
    o = (Obj *)malloc(sz);
    if (!o) die("out of memory");
  }
  o->h.rc = 1;
  rt_live++;
  STAT((rt_nalloc++, rt_live > rt_peak ? rt_peak = rt_live : 0));
  return o;
}
#define MALLOC_OBJ(sz) rt_alloc(sz)
#define MALLOC_BUF(sz) malloc(sz)
#define FREE_BUF(b) free(b)
static void rt_free(Obj *o);
/* the same count rules as `runtime/wiz.c`: rc > 0 belongs to one thread, rc < 0 is
   shared (atomic), rc == 0 is immortal. The self-hosted backend has no thread library,
   but the rules are kept so the representation is the same. */
static inline void inc(V v) {
  if (ISBOX(v)) return;
  VHdr *h = &OBJ(v)->h;
  int64_t rc = __atomic_load_n(&h->rc, __ATOMIC_RELAXED);
  if (rc > 0) h->rc = rc + 1;
  else if (rc < 0) __atomic_fetch_sub(&h->rc, 1, __ATOMIC_RELAXED);
}
static inline void dec(V v) {
  if (ISBOX(v)) return;
  Obj *o = OBJ(v);
  int64_t rc = __atomic_load_n(&o->h.rc, __ATOMIC_RELAXED);
  if (rc > 1) o->h.rc = rc - 1;
  else if (rc == 1) rt_free(o);
  else if (rc < 0 && __atomic_add_fetch(&o->h.rc, 1, __ATOMIC_ACQ_REL) == 0) rt_free(o);
}
#else
#define MALLOC_OBJ(sz) GC_MALLOC(sz)
#define MALLOC_BUF(sz) GC_MALLOC_ATOMIC(sz)
#define FREE_BUF(b) ((void)0)
#endif

/* (copies of a few words: inlined loops, not `memcpy` calls of a variable length,
   which were half of a compiler's time) */
#define INLINE static inline __attribute__((always_inline))
INLINE void copyV(V *d, const V *s, uint32_t n) { for (uint32_t i = 0; i < n; i++) d[i] = s[i]; }
INLINE V mkobj(uint32_t t, uint32_t n, V *fs) {
  STAT(rt_nobj++);
  Obj *o = (Obj *)MALLOC_OBJ(sizeof(Obj) + n * sizeof(V));
  if (!o) die("out of memory");
  o->h.rc = 1; o->h.tag = t; o->h.size = n;
  copyV(o->f, fs, n);
  return (V)o;
}
/* a closure of `n` captured values that takes one more argument (`ind`'s suspensions) */
INLINE V mkclo(Fn fn, uint32_t n, V *env) {
  STAT(rt_nclo++);
  Clo *c = (Clo *)MALLOC_OBJ(sizeof(Clo) + n * sizeof(V));
  if (!c) die("out of memory");
  c->h.rc = 1; c->h.tag = T_CLO; c->h.size = n; c->fn = fn; c->arity = n + 1;
  copyV(c->env, env, n);
  return (V)c;
}
/* a function closure (`runtime/wiz.c`'s `wiz_clo_new`): `arity` arguments in all, `n`
   captured, `fn` called with the whole array */
INLINE V mkfun(Fn f, uint32_t arity, uint32_t n, V *args) {
  STAT(rt_nfun++); STAT(rt_nfun0 += n == 0);
  Clo *c = (Clo *)MALLOC_OBJ(sizeof(Clo) + n * sizeof(V));
  if (!c) die("out of memory");
  c->h.rc = 1; c->h.tag = T_CLO; c->h.size = n; c->fn = f; c->arity = arity;
  copyV(c->env, args, n);
  return (V)c;
}
/* `f a₁ … aₙ`: the function is called once it has all its arguments (as
   `wiz_apply` in `runtime/wiz.c`). */
/* a thunk shared between threads (`rc < 0`, or immortal `rc == 0` in a constant every
   thread can see) is forced under one recursive lock, and its value is marked shared
   before the others can see it: pure code never blocks, so the lock can't deadlock
   (the same rule as `runtime/wiz.c`, stage 25a) */
static void rt_mark_mt(V v);
static void rt_root(V *p);
#ifdef WIZ_RC
static void rt_immortal(V v);
#endif
#ifndef WIZ_NO_THREADS
static pthread_mutex_t rt_thunk_mu;
static pthread_once_t rt_thunk_once = PTHREAD_ONCE_INIT;
static void rt_thunk_mu_init(void) {
  pthread_mutexattr_t a;
  pthread_mutexattr_init(&a);
  pthread_mutexattr_settype(&a, PTHREAD_MUTEX_RECURSIVE);
  pthread_mutex_init(&rt_thunk_mu, &a);
}
static void rt_thunk_lock(void) { pthread_once(&rt_thunk_once, rt_thunk_mu_init); pthread_mutex_lock(&rt_thunk_mu); }
static void rt_thunk_unlock(void) { pthread_mutex_unlock(&rt_thunk_mu); }
#else
static void rt_thunk_lock(void) {}
static void rt_thunk_unlock(void) {}
#endif

#ifndef WIZ_RC
static V apn(V f, uint32_t n, V *args) {
  uint32_t i = 0;
  while (i < n) {
    if (f == BOX(0)) return f; /* an erased function is `◾` and applies to `◾` */
    if (ISBOX(f)) die("applying a non-function");
    Obj *o = OBJ(f);
    if (TAG(o) == T_THUNK) {
      Thunk *t = (Thunk *)o;
      /* (the collector's counts: `rc == 1` is one thread's, `rc == 0` is immortal) */
      int shared = RC(t) <= 0;
      if (shared) rt_thunk_lock();
      if (t->fn) { V g = t->fn; t->fn = 0; V u = BOX(0); t->val = apn(g, 1, &u); if (shared) rt_mark_mt(t->val); }
      V r = t->val;
      if (shared) rt_thunk_unlock();
      f = r; i++;
      continue;
    }
    if (TAG(o) != T_CLO) die("applying a non-function");
    Clo *c = (Clo *)o;
    uint32_t have = SIZE(c), ar = c->arity, rem = ar - have;
    if (n - i < rem) {
      V *all = (V *)alloca((have + (n - i)) * sizeof(V));
      copyV(all, c->env, have);
      copyV(all + have, args + i, n - i);
      return mkfun(c->fn, ar, have + (n - i), all);
    }
    V *all = (V *)alloca(ar * sizeof(V));
    copyV(all, c->env, have);
    copyV(all + have, args + i, rem);
    f = c->fn(all);
    i += rem;
  }
  return f;
}
#else
/* `ap`/`apn` consume the function and its arguments. A unique closure's captured
   values move into the call; a shared or immortal one's are shared and its reference
   released. */
static void rt_freeShell(Obj *o);
static void takeArgs(Clo *c, V *to) {
  uint32_t have = SIZE(c);
  copyV(to, c->env, have);
  if (RC(c) == 1) rt_freeShell((Obj *)c);
  else { for (uint32_t j = 0; j < have; j++) inc(to[j]); dec((V)c); }
}
static V apn(V f, uint32_t n, V *args) {
  uint32_t i = 0;
  while (i < n) {
    if (f == BOX(0)) { for (; i < n; i++) dec(args[i]); return f; }
    if (ISBOX(f)) die("applying a non-function");
    Obj *o = OBJ(f);
    if (TAG(o) == T_THUNK) {
      Thunk *t = (Thunk *)o;
      int64_t rc = RC(t);
      int shared = rc <= 0;
      if (shared) rt_thunk_lock();
      if (t->fn) {
        V g = t->fn; t->fn = 0;
        V u = BOX(0);
        t->val = apn(g, 1, &u);
        if (rc < 0) rt_mark_mt(t->val); else if (rc == 0) rt_immortal(t->val);
      } else dec(args[i]);
      V r = t->val; inc(r); dec(f);
      if (shared) rt_thunk_unlock();
      f = r; i++;
      continue;
    }
    if (TAG(o) != T_CLO) die("applying a non-function");
    Clo *c = (Clo *)o;
    Fn fn = c->fn;
    uint32_t have = SIZE(c), ar = c->arity, rem = ar - have;
    if (n - i < rem) {
      V *all = (V *)alloca((have + (n - i)) * sizeof(V));
      takeArgs(c, all);
      copyV(all + have, args + i, n - i);
      return mkfun(fn, ar, have + (n - i), all);
    }
    V *all = (V *)alloca(ar * sizeof(V));
    takeArgs(c, all);
    copyV(all + have, args + i, rem);
    f = fn(all);
    i += rem;
  }
  return f;
}
#endif
static V ap(V f, V a) { return apn(f, 1, &a); }
/* a field (of `◾`, an erased payload, `◾` again). A hypothesis of `ind` (`T_HYP`:
   `[suspension, rest, done]`) is computed when its field is first read. (Under
   reference counting the field is borrowed: the caller `inc`s it to keep it.) */
static V fld(V o, int i) {
  if (ISBOX(o)) return BOX(0);
  Obj *p = OBJ(o);
  if (TAG(p) == 0 && SIZE(p) >= 2) {
    unsigned off = OFF(o);
    if (i == 0) return p->f[off];
    if (off + 1 < SIZE(p) - 1) return (V)p | ((V)(off + 1) << 1);
    return p->f[SIZE(p) - 1];
  }
  if (TAG(p) == T_HYP && i == 0) {
    if (p->f[2] == BOX(0)) {
#ifdef WIZ_RC
      STAT(rt_nforced++); STAT(hypForced[hypSlot(p->f[0])]++);
#endif
      /* (a hypothesis being forced is `◾`: forcing it again fails rather than loops) */
      V s = p->f[0]; p->f[0] = BOX(0); p->f[0] = ap(s, BOX(0)); p->f[2] = BOX(1);
    }
    return p->f[0];
  }
  return (uint32_t)i < SIZE(p) ? p->f[i] : BOX(0);
}
static uint32_t tagof(V v) { return ISBOX(v) ? (uint32_t)UNBOX(v) : TAG(OBJ(v)); }
static V pair(V a, V b) { V fs[2] = {a, b}; return mkobj(0, 2, fs); }

/* ---- data the natives build: Bool, Prod, List, Char, String ---- */

#ifdef WIZ_RC
/* Static objects: the value of a constructor without fields, `(k, ◾)`, is the same every
   time; one per `k < 64` (Bools, `nil`, `none`, `0`'s payload…). They are immortal
   (`rc == 0`, as the constants of `runtime/wiz.c`) and are not counted as allocated. */
typedef struct { VHdr h; V f[2]; } __attribute__((aligned(16))) Nul;
#define RT_NNUL 64
static Nul rt_nul[RT_NNUL];
static void rt_nulInit(void) {
  for (uint32_t k = 0; k < RT_NNUL; k++) { rt_nul[k].h.rc = 0; rt_nul[k].h.tag = 0; rt_nul[k].h.size = 2; rt_nul[k].f[0] = BOX(k); rt_nul[k].f[1] = BOX(0); }
}
INLINE V nul(uint32_t k) { return (V)&rt_nul[k]; }
static V boolv(int b) { return nul(b ? 1 : 0); }
#else
static V boolv(int b) { return pair(BOX(b ? 1 : 0), BOX(0)); }
#endif
static V flat3(V a, V b, V t) { V fs[3] = {a, b, t}; return mkobj(0, 3, fs); }
static V flat4(V a, V b, V c, V t) { V fs[4] = {a, b, c, t}; return mkobj(0, 4, fs); }
/* `Prod.mk a b`: the payload `(tag 0, (a, (b, ◾)))` */
/* the `(value, world)` pair an IO native returns: a two-field object, the shape
   the backend gives `(a, b)` (`mkobj(0, 2, …)`, e.g. `IO.pure`) and `IO.bind`
   destructures with `fld(p, 0)` / `fld(p, 1)`. `flat4(BOX(0), a, b, BOX(0))` was
   a four-field spine: `fld(p, 0)` read its sentinel (0) and `fld(p, 1)` a cursor,
   so every value-returning native gave the program 0 and a bogus world (Unit
   actions still looked fine: their value is 0 and the world is only threaded). */
static V prodv(V a, V b) { return mkobj(0, 2, (V[]){a, b}); }
static V nilv(void) {
#ifdef WIZ_RC
  return nul(0);
#else
  return pair(BOX(0), BOX(0));
#endif
}
static V consv(V h, V t) { return flat4(BOX(1), h, t, BOX(0)); }
static V charv(uint32_t c) { return flat3(BOX(0), BOX(c), BOX(0)); }
static V stringv(V list) { return flat3(BOX(0), list, BOX(0)); }

/* ---- UTF-8: the same rule as `runtime/rt_data.inc` and `Bytes.toUtf8`
   (docs/libraries.md, "Byte buffers"). The lead byte's top bits give the length
   (0xxxxxxx 1, 110xxxxx 2, 1110xxxx 3, 11110xxx 4; 10xxxxxx and 11111xxx are not
   leads); a sequence is valid when its continuations are there and its scalar is not
   overlong, not a surrogate and at most 10FFFF. Here an invalid sequence is U+FFFD
   and the scan resumes after the bytes the lead claimed. */
static int rt_utf8_span(unsigned char b, uint32_t *c) {
  if (b < 0x80) { *c = b; return 1; }
  if ((b >> 5) == 6) { *c = b & 0x1F; return 2; }
  if ((b >> 4) == 14) { *c = b & 0x0F; return 3; }
  if ((b >> 3) == 30) { *c = b & 0x07; return 4; }
  *c = 0xFFFD; return 1;
}
static uint32_t rt_utf8_scalar(int len, uint32_t c, const unsigned char *p) {
  for (int j = 1; j < len; j++) {
    if ((p[j] & 0xC0) != 0x80) return 0xFFFD;
    c = (c << 6) | (p[j] & 0x3F);
  }
  if ((len == 2 && c < 0x80) || (len == 3 && c < 0x800) || (len == 4 && c < 0x10000)) return 0xFFFD;
  if ((c >= 0xD800 && c <= 0xDFFF) || c > 0x10FFFF) return 0xFFFD;
  return c;
}
/* a code point as the encoders write it: a non-scalar value is U+FFFD */
static uint32_t rt_utf8_code(uint64_t c) {
  return (c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF)) ? 0xFFFD : (uint32_t)c;
}

/* a Wiz string as UTF-8 (a new buffer; the string is only read) */
static char *cstr(V s) {
  size_t cap = 64, len = 0;
  char *buf = (char *)MALLOC_BUF(cap);
  V l = fld(fld(s, 1), 0);
  while (tagof(fld(l, 0)) == 1) {
    V rest = fld(l, 1);
    uint32_t c = rt_utf8_code(UNBOX(fld(fld(fld(rest, 0), 1), 0)));
#ifndef WIZ_RC
    if (len + 5 > cap) { char *nb = (char *)GC_MALLOC_ATOMIC(cap * 2); memcpy(nb, buf, len); buf = nb; cap *= 2; }
#else
    if (len + 5 > cap) { buf = (char *)realloc(buf, cap * 2); if (!buf) die("out of memory"); cap *= 2; }
#endif
    if (c < 0x80) buf[len++] = (char)c;
    else if (c < 0x800) { buf[len++] = (char)(0xC0 | (c >> 6)); buf[len++] = (char)(0x80 | (c & 0x3F)); }
    else if (c < 0x10000) { buf[len++] = (char)(0xE0 | (c >> 12)); buf[len++] = (char)(0x80 | ((c >> 6) & 0x3F)); buf[len++] = (char)(0x80 | (c & 0x3F)); }
    else { buf[len++] = (char)(0xF0 | (c >> 18)); buf[len++] = (char)(0x80 | ((c >> 12) & 0x3F)); buf[len++] = (char)(0x80 | ((c >> 6) & 0x3F)); buf[len++] = (char)(0x80 | (c & 0x3F)); }
    l = fld(fld(rest, 1), 0);
  }
  buf[len] = 0;
  return buf;
}
/* UTF-8 text as a Wiz string */
static V wstr(const char *s, size_t n) {
  /* decode to code points, then build the list from the end */
  uint32_t *cps = (uint32_t *)MALLOC_BUF((n + 1) * sizeof(uint32_t));
  size_t k = 0;
  for (size_t i = 0; i < n;) {
    uint32_t c;
    int len = rt_utf8_span((unsigned char)s[i], &c);
    cps[k++] = i + (size_t)len > n ? 0xFFFD : rt_utf8_scalar(len, c, (const unsigned char *)s + i);
    i += len;
  }
  V l = nilv();
  while (k > 0) l = consv(charv(cps[--k]), l);
  FREE_BUF(cps);
  return stringv(l);
}

/* a string literal from its code points */
static V wcodes(const uint32_t *cps, size_t k) {
  V l = nilv();
  while (k > 0) l = consv(charv(cps[--k]), l);
  return stringv(l);
}

/* ---- primitives the erased code uses ---- */

static V p_unreachable(void) { return unreach(); }
static V p_natSucc(V n) { return BOX(UNBOX(n) + 1); }
/* a number's payload for a match: `(tag 0, ◾)` or `(tag 1, (n - 1, ◾))` */
static V p_natUnpack(V n) {
  uintptr_t k = UNBOX(n);
#ifdef WIZ_RC
  if (k == 0) return nul(0);
#endif
  return k == 0 ? pair(BOX(0), BOX(0)) : flat3(BOX(1), BOX(k - 1), BOX(0));
}
static V p_natPack(V p) {
  V r = tagof(fld(p, 0)) == 0 ? BOX(0) : BOX(UNBOX(fld(fld(p, 1), 0)) + 1);
#ifdef WIZ_RC
  dec(p);
#endif
  return r;
}

/* `ind D m i x`: `m i payload hyps`, the hypotheses computed by walking the description
   (`⟨0 i⟩` ret, `⟨1 ◾ F⟩` arg, `⟨2 j E⟩` rec, `⟨3 ◾ j E⟩` hrec) along the payload */
static V apn(V f, uint32_t n, V *args);
static V p_ind(V nat, V D, V m, V i, V x);
#ifndef WIZ_RC
static V hrecFn(V *a) { return p_ind(a[0], a[1], a[2], ap(a[3], a[5]), ap(a[4], a[5])); }
/* the hypothesis of a recursive field, suspended: `p_ind … j y` when first read (eager
   hypotheses made every structural function walk its whole argument) */
static V recFn(V *a) { return p_ind(a[0], a[1], a[2], a[3], a[4]); }
static V lazyHyp(V nat, V D, V m, V j, V y, V rest) {
  V env[5] = {nat, D, m, j, y};
  V fs[3] = {mkclo(recFn, 5, env), rest, BOX(0)};
  return mkobj(T_HYP, 3, fs);
}
/* (`--unbox-structs`, 22i) The last field of a structure is not in a pair: the backend
   erases its description as `arg`/`rec`/`hrec` with tags 5/6/7 instead of 1/2/3, so the
   payload itself is the field and there is no rest payload (and no hypothesis after it
   for an `arg`). */
static V hyps(V nat, V D, V m, V d, V pl) {
  switch (tagof(d)) {
  case 1: return hyps(nat, D, m, ap(fld(d, 1), fld(pl, 0)), fld(pl, 1));
  case 2: return lazyHyp(nat, D, m, fld(d, 0), fld(pl, 0), hyps(nat, D, m, fld(d, 1), fld(pl, 1)));
  case 3: { V env[5] = {nat, D, m, fld(d, 1), fld(pl, 0)};
    return pair(mkclo(hrecFn, 5, env), hyps(nat, D, m, fld(d, 2), fld(pl, 1))); }
  case 5: return BOX(0);
  case 6: return lazyHyp(nat, D, m, fld(d, 0), pl, BOX(0));
  case 7: { V env[5] = {nat, D, m, fld(d, 1), pl};
    return pair(mkclo(hrecFn, 5, env), BOX(0)); }
  default: return BOX(0);
  }
}
static V p_ind(V nat, V D, V m, V i, V x) {
  V pl = UNBOX(nat) ? p_natUnpack(x) : x;
  V args[3] = {i, pl, hyps(nat, D, m, D, pl)};
  return apn(m, 3, args);
}
#else
#ifdef WIZ_STATS
/* (per method of `ind`: hypotheses created and forced, keyed by the method's code) */
static size_t hypSlot(V m) {
  uintptr_t k = 0;
  if (!ISBOX(m) && TAG(OBJ(m)) == T_CLO) { Clo *c = (Clo *)OBJ(m); k = (uintptr_t)c->fn; }
  size_t h = (size_t)((k >> 4) * 2654435761u) % HYPT;
  while (hypKey[h] && hypKey[h] != k) h = (h + 1) % HYPT;
  hypKey[h] = k ? k : 1;
  return h;
}
#endif
/* (the captured values are moved into the call, so they are owned here) */
static V hrecFn(V *a) {
  V h = a[5];
  inc(h);
  V j = ap(a[3], h);
  return p_ind(a[0], a[1], a[2], j, ap(a[4], h));
}
static V recFn(V *a) {
  return p_ind(a[0], a[1], a[2], a[3], a[4]);
}
/* (`D`, `m`, and the fields `j`, `y` are borrowed; `rest` is owned) */
static V lazyHyp(V nat, V D, V m, V j, V y, V rest) {
  inc(D); inc(m); inc(j); inc(y);
  V env[5] = {nat, D, m, j, y};
  V fs[3] = {mkclo(recFn, 5, env), rest, BOX(0)};
  STAT(rt_nhyp++); STAT(hypMade[hypSlot(m)]++);
  return mkobj(T_HYP, 3, fs);
}
/* (`D`, `m`, `d`, `pl` borrowed) */
/* (`--unbox-structs`, 22i) the last field of a structure is the payload, not
   `fld(pl, 0)`, and there is no rest payload; its description is tag 5/6/7. */
static V hyps(V nat, V D, V m, V d, V pl) {
  switch (tagof(d)) {
  case 1: {
    V F = fld(d, 1), a = fld(pl, 0);
    inc(F); inc(a);
    V d2 = ap(F, a);
    V r = hyps(nat, D, m, d2, fld(pl, 1));
    dec(d2);
    return r;
  }
  case 2: return lazyHyp(nat, D, m, fld(d, 0), fld(pl, 0), hyps(nat, D, m, fld(d, 1), fld(pl, 1)));
  case 3: { V env[5] = {nat, D, m, fld(d, 1), fld(pl, 0)};
    inc(D); inc(m); inc(env[3]); inc(env[4]);
    V c = mkclo(hrecFn, 5, env);
    return pair(c, hyps(nat, D, m, fld(d, 2), fld(pl, 1))); }
  case 5: return BOX(0);
  case 6: return lazyHyp(nat, D, m, fld(d, 0), pl, BOX(0));
  case 7: { V env[5] = {nat, D, m, fld(d, 1), pl};
    inc(D); inc(m); inc(env[3]); inc(env[4]);
    return pair(mkclo(hrecFn, 5, env), BOX(0)); }
  default: return BOX(0);
  }
}
static V p_ind(V nat, V D, V m, V i, V x) {
  V pl = UNBOX(nat) ? p_natUnpack(x) : x;
  V h = hyps(nat, D, m, D, pl);
  dec(D);
  V args[3] = {i, pl, h};
  return apn(m, 3, args);
}
/* Unmemoised hypotheses (`indv`, see Backend.wiz): the method gets a view
   `[nat, D, m, payload]` instead of the chain, and reads the `j`-th hypothesis with
   `p_hypAt`, computed there (the backend uses this only for methods that read each at
   most once on a path, or whose result is a function) */
static V p_indv(V nat, V D, V m, V i, V x) {
  V pl = UNBOX(nat) ? p_natUnpack(x) : x;
  inc(m); inc(pl);
  V vw = mkobj(0, 4, (V[]){nat, D, m, pl});
  V args[3] = {i, pl, vw};
  return apn(m, 3, args);
}
static V hrecFnV(V *a) {
  V h = a[5];
  inc(h);
  V j = ap(a[3], h);
  return p_indv(a[0], a[1], a[2], j, ap(a[4], h));
}
/* (the view is owned and released; the description is walked along the payload as
   `hyps` does, keeping the descriptions it computes alive until the end) */
static V p_hypAt(V vw, V jj) {
  Obj *o = OBJ(vw);
  V nat = o->f[0], D = o->f[1], m = o->f[2], p = o->f[3], d = D, own = BOX(0), r = BOX(0);
  uintptr_t k = UNBOX(jj);
  for (;;) {
    switch (tagof(d)) {
    case 1: {
      V F = fld(d, 1), a = fld(p, 0);
      inc(F); inc(a);
      V d2 = ap(F, a);
      dec(own); own = d2; d = d2; p = fld(p, 1);
      continue;
    }
    case 2:
      if (k == 0) {
        V j = fld(d, 0), y = fld(p, 0);
        inc(D); inc(m); inc(j); inc(y);
        r = p_indv(nat, D, m, j, y);
        goto done;
      }
      k--; d = fld(d, 1); p = fld(p, 1);
      continue;
    /* (`--unbox-structs`, 22i) the last field of a structure: the payload is the
       field, and nothing follows it */
    case 5:
      r = unreach();
      goto done;
    case 6:
      if (k == 0) {
        V j = fld(d, 0), y = p;
        inc(D); inc(m); inc(j); inc(y);
        r = p_indv(nat, D, m, j, y);
        goto done;
      }
      r = unreach();
      goto done;
    case 7:
      if (k == 0) {
        V env[5] = {nat, D, m, fld(d, 1), p};
        inc(D); inc(m); inc(env[3]); inc(env[4]);
        r = mkclo(hrecFnV, 5, env);
        goto done;
      }
      r = unreach();
      goto done;
    case 3:
      if (k == 0) {
        V env[5] = {nat, D, m, fld(d, 1), fld(p, 0)};
        inc(D); inc(m); inc(env[3]); inc(env[4]);
        r = mkclo(hrecFnV, 5, env);
        goto done;
      }
      k--; d = fld(d, 2); p = fld(p, 1);
      continue;
    default:
      r = unreach();
      goto done;
    }
  }
done:
  dec(own);
  dec(vw);
  return r;
}
#endif

/* ---- natives: curried functions of `n` arguments ---- */

typedef Fn NF;
static V native(NF f, int arity) { return mkfun(f, (uint32_t)arity, 0, NULL); }
#ifndef WIZ_RC
#define NATIVE(name, arity, ...) \
  static V nf_##name(V *a) { __VA_ARGS__ } \
  V get_##name(void) { static V c = 0; if (!c) c = native(nf_##name, arity); return c; }
#else
/* a value every thread can reach (a constant): rc == 0, counted nowhere, never freed
   (`wiz_immortal` in runtime/wiz.c). The walk is `rt_mark_mt`'s; each object it takes
   out of this thread's balance is one this thread built. */
static void rt_immortal(V v) {
  if (!v || ISBOX(v)) return;
  size_t cap = 64, n = 0;
  V *st = (V *)malloc(cap * sizeof(V));
  if (!st) die("out of memory");
  st[n++] = v;
#define RT_PUSH_IM(x) do { V y_ = (x); if (!ISBOX(y_) && y_) { \
    if (RC(OBJ(y_)) > 0) { \
      if (n == cap) { cap *= 2; st = (V *)realloc(st, cap * sizeof(V)); if (!st) die("out of memory"); } \
      st[n++] = y_; } } } while (0)
  while (n) {
    V x = st[--n];
    if (!x || ISBOX(x)) continue;
    Obj *h = OBJ(x);
    if (h->h.rc <= 0) continue; /* reached twice, or already immortal or shared */
    h->h.rc = 0;
    rt_live--;
    uint32_t t = TAG(h);
    if (t < T_CLO || t == T_HYP) { for (uint32_t i = 0; i < SIZE(h); i++) RT_PUSH_IM(h->f[i]); }
    else if (t == T_CLO) { Clo *c = (Clo *)h; for (uint32_t i = 0; i < SIZE(c); i++) RT_PUSH_IM(c->env[i]); }
    else if (t == T_THUNK) { Thunk *th = (Thunk *)h; RT_PUSH_IM(th->fn ? th->fn : th->val); }
    else if (t == T_ARR) { Arr *a = (Arr *)h; for (size_t i = 0; i < a->len; i++) RT_PUSH_IM(a->data[i]); }
    else if (t == T_MAP) { Map *m = (Map *)h;
      for (size_t i = 0; i < m->cap; i++) if (m->keys[i]) { RT_PUSH_IM(m->keys[i]); RT_PUSH_IM(m->vals[i]); } }
  }
#undef RT_PUSH_IM
  free(st);
}
/* a constant of the program (a global, a native's closure, a literal or a capture-free
   closure in a body): built once, however many threads first use it
   (`runtime/wiz.c`'s `wiz_caf_init`). The build is under one recursive lock (a constant
   may force another; pure code never blocks, so it can't deadlock). The value is marked
   shared (`rt_mark_mt`: every thread may use it, so its counts change atomically) and its
   slot is a root (`rt_root`) holding the one reference `build` returned; a use's `inc` is
   a reference the consumer moves, and `rt_finish` releases the slot at exit. The fast
   path is one atomic load. */
#ifndef WIZ_NO_THREADS
static pthread_mutex_t rt_caf_mu;
static pthread_once_t rt_caf_once = PTHREAD_ONCE_INIT;
static void rt_caf_mu_init(void) {
  pthread_mutexattr_t a;
  pthread_mutexattr_init(&a);
  pthread_mutexattr_settype(&a, PTHREAD_MUTEX_RECURSIVE);
  pthread_mutex_init(&rt_caf_mu, &a);
}
static void rt_caf_lock(void) { pthread_once(&rt_caf_once, rt_caf_mu_init); pthread_mutex_lock(&rt_caf_mu); }
static void rt_caf_unlock(void) { pthread_mutex_unlock(&rt_caf_mu); }
#else
static void rt_caf_lock(void) {}
static void rt_caf_unlock(void) {}
#endif
static V rt_caf(V *slot, V (*build)(void)) {
  V v = __atomic_load_n(slot, __ATOMIC_ACQUIRE);
  if (!v) {
    rt_caf_lock();
    v = __atomic_load_n(slot, __ATOMIC_RELAXED);
    if (!v) {
      v = build();
      rt_mark_mt(v);           /* threads may use it: the counts turn atomic (rc < 0) */
      rt_root(slot);           /* the slot's reference, released at exit */
      __atomic_store_n(slot, v, __ATOMIC_RELEASE);
    }
    rt_caf_unlock();
  }
  inc(v);
  return v;
}
/* a constant slot's value (see `rt_caf`), for the constants a body builds itself */
static V rt_peek(V *slot) { return __atomic_load_n(slot, __ATOMIC_ACQUIRE); }
#define NATIVE(name, arity, ...) \
  static V nf_##name(V *a) { __VA_ARGS__ } \
  static V mk_##name(void) { return native(nf_##name, arity); } \
  V get_##name(void) { static V c = 0; return rt_caf(&c, mk_##name); }
#endif

V get_Nat_46_zero(void) { return BOX(0); }
NATIVE(Nat_46_succ, 1, return BOX(UNBOX(a[0]) + 1);)
NATIVE(Nat_46_pred, 1, return UNBOX(a[0]) ? BOX(UNBOX(a[0]) - 1) : BOX(0);)
NATIVE(Nat_46_add, 2, return BOX(UNBOX(a[0]) + UNBOX(a[1]));)
NATIVE(Nat_46_sub, 2, return UNBOX(a[0]) > UNBOX(a[1]) ? BOX(UNBOX(a[0]) - UNBOX(a[1])) : BOX(0);)
NATIVE(Nat_46_mul, 2, return BOX(UNBOX(a[0]) * UNBOX(a[1]));)
NATIVE(Nat_46_beq, 2, return boolv(UNBOX(a[0]) == UNBOX(a[1]));)
NATIVE(Nat_46_blt, 2, return boolv(UNBOX(a[0]) < UNBOX(a[1]));)
NATIVE(Nat_46_lt, 2, return boolv(UNBOX(a[0]) < UNBOX(a[1]));)
NATIVE(Nat_46_le, 2, return boolv(UNBOX(a[0]) <= UNBOX(a[1]));)
/* as the Prelude defines them: n / 0 = 0, n % 0 = n, log2 0 = 0 (words wrap, as in `mul`) */
NATIVE(Nat_46_div, 2, return BOX(UNBOX(a[1]) ? UNBOX(a[0]) / UNBOX(a[1]) : 0);)
NATIVE(Nat_46_mod, 2, return BOX(UNBOX(a[1]) ? UNBOX(a[0]) % UNBOX(a[1]) : UNBOX(a[0]));)
NATIVE(Nat_46_pow, 2, uintptr_t r = 1, b = UNBOX(a[0]); for (uintptr_t e = UNBOX(a[1]); e; e >>= 1, b *= b) if (e & 1) r *= b; return BOX(r);)
NATIVE(Nat_46_land, 2, return BOX(UNBOX(a[0]) & UNBOX(a[1]));)
NATIVE(Nat_46_lor, 2, return BOX(UNBOX(a[0]) | UNBOX(a[1]));)
NATIVE(Nat_46_xor, 2, return BOX(UNBOX(a[0]) ^ UNBOX(a[1]));)
NATIVE(Nat_46_shiftLeft, 2, return BOX(UNBOX(a[1]) >= 64 ? 0 : UNBOX(a[0]) << UNBOX(a[1]));)
NATIVE(Nat_46_shiftRight, 2, return BOX(UNBOX(a[1]) >= 64 ? 0 : UNBOX(a[0]) >> UNBOX(a[1]));)
NATIVE(Nat_46_log2, 1, uintptr_t x = UNBOX(a[0]); return BOX(x ? 63 - __builtin_clzll((unsigned long long)x) : 0);)
NATIVE(Nat_46_toString, 1, char b[32]; int n = snprintf(b, sizeof b, "%lu", (unsigned long)UNBOX(a[0])); return wstr(b, (size_t)n);)
/* `lib/IO.wiz`'s extern `Nat.toStringSmall : Nat -> String` is the host runtime's
   `wiz_nat_show` (runtime/rt_data.inc): the same C name, because the emitted wrapper calls
   it and `ffiDecls` skips a `wiz_` name's prototype on the assumption that the runtime
   declares it. Thread-local: the caller copies it out (`rt_out_str`). (This definition was
   inserted *inside* the `NATIVE(Nat_46_toString, …)` call above — its closing paren ended up
   after the definition, so the function was a GCC nested function and no file-scope symbol
   existed: every self-host-compiled program calling it got `implicit declaration`.) */
static const char *wiz_nat_show(uint64_t a) { static __thread char buf[32]; snprintf(buf, sizeof buf, "%lu", (unsigned long)a); return buf; }
/* the program's arguments, without its name (stage 21k; `rt_start` saves them) */
static int rt_argc; static char **rt_argv;
NATIVE(IO_46_argCount, 1, return prodv(BOX((uintptr_t)(rt_argc > 1 ? rt_argc - 1 : 0)), a[0]);)
NATIVE(IO_46_arg, 2,
  uintptr_t i = UNBOX(a[0]);
  const char *s = i + 1 < (uintptr_t)rt_argc ? rt_argv[i + 1] : "";
  return prodv(wstr(s, strlen(s)), a[1]);)
/* end the program with an exit code (as `Process.exit` of lib/Sys.wiz: no leak check) */
NATIVE(Process_46_exit, 2, fflush(stdout); exit((int)UNBOX(a[0])); return a[1];)
#ifndef WIZ_RC
/* IO: `String → World → Prod Unit World` */
NATIVE(IO_46_println, 2, puts(cstr(a[0])); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_print, 2, fputs(cstr(a[0]), stdout); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_ePrintln, 2, fflush(stdout); fprintf(stderr, "%s\n", cstr(a[0])); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_readFile, 2,
  char *p = cstr(a[0]);
  FILE *f = fopen(p, "rb");
  int e = f ? 0 : errno;
  if (!f) {
    /* a path that does not exist is empty text (`IO.readFile` is how the library
       asks "is there a file here?"); any other failure is reported and stops, as in
       the host runtime */
    if (e == ENOENT) return prodv(wstr("", 0), a[1]);
    io_fail(p, e);
  }
  size_t cap = 4096, len = 0; char *buf = (char *)GC_MALLOC_ATOMIC(cap);
  for (size_t r; (r = fread(buf + len, 1, cap - len, f)) > 0;) {
    len += r;
    if (len == cap) { char *nb = (char *)GC_MALLOC_ATOMIC(cap * 2); memcpy(nb, buf, len); buf = nb; cap *= 2; }
  }
  if (ferror(f)) e = errno ? errno : EIO; /* a read error is not the end of the file */
  fclose(f);
  if (e) io_fail(p, e);
  return prodv(wstr(buf, len), a[1]);)
#else
NATIVE(IO_46_println, 2, char *s = cstr(a[0]); dec(a[0]); puts(s); free(s); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_print, 2, char *s = cstr(a[0]); dec(a[0]); fputs(s, stdout); free(s); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_ePrintln, 2, char *s = cstr(a[0]); dec(a[0]); fflush(stdout); fprintf(stderr, "%s\n", s); free(s); return prodv(BOX(0), a[1]);)
NATIVE(IO_46_readFile, 2,
  char *p = cstr(a[0]); dec(a[0]);
  FILE *f = fopen(p, "rb");
  int e = f ? 0 : errno;
  if (!f) {
    if (e == ENOENT) { free(p); return prodv(wstr("", 0), a[1]); }
    io_fail(p, e);
  }
  size_t cap = 4096, len = 0; char *buf = (char *)malloc(cap);
  for (size_t r; (r = fread(buf + len, 1, cap - len, f)) > 0;) {
    len += r;
    if (len == cap) { buf = (char *)realloc(buf, cap * 2); if (!buf) die("out of memory"); cap *= 2; }
  }
  if (ferror(f)) e = errno ? errno : EIO;
  fclose(f);
  if (e) io_fail(p, e);
  V s = wstr(buf, len);
  free(buf); free(p);
  return prodv(s, a[1]);)
#endif

/* `memo f` and the backend's suspended `let`s: a `T_THUNK` (`wiz_thunk`), forced by
   `apn`. `fn` is the suspension (0 once forced), `val` its value — the same object and
   protocol as `runtime/wiz.c`. */
static V mkthunk_val(V f) {
  STAT(rt_nthunk++);
  Thunk *t = (Thunk *)MALLOC_OBJ(sizeof(Thunk));
  if (!t) die("out of memory");
  t->h.rc = 1; t->h.tag = T_THUNK; t->h.size = 0;
  t->fn = f; t->val = BOX(0);
  return (V)t;
}
static V p_memo(V f) { return mkthunk_val(f); }
/* a suspended `let`: the code (a function of the captured variables and the unit) as a
   closure, then a thunk over it */
INLINE V mkthunk(NF f, uint32_t nc, V *caps) {
  return mkthunk_val(mkfun(f, nc + 1, nc, caps));
}
NATIVE(memo, 2, return mkthunk_val(a[1]);)

/* `Str`: immutable UTF-8 text (`wiz_str`: `size` is 0, `len` the byte count) */
static V mkstr(const char *s) {
  size_t n = strlen(s);
#ifndef WIZ_RC
  Str *t = (Str *)GC_MALLOC_ATOMIC(sizeof(Str) + n + 1);
#else
  Str *t = (Str *)rt_alloc(sizeof(Str) + n + 1);
#endif
  t->h.rc = 1; t->h.tag = T_STR; t->h.size = 0; t->len = n;
  memcpy(t->data, s, n + 1);
  return (V)t;
}
#ifndef WIZ_RC
NATIVE(Str_46_ofString, 1, return mkstr(cstr(a[0]));)
#else
NATIVE(Str_46_ofString, 1, char *s = cstr(a[0]); dec(a[0]); V r = mkstr(s); free(s); return r;)
#endif


/* `lib/Std.wiz`'s `Str.empty` and `Str.append` externs. `Str` is the runtime's UTF-8
   text (`mkstr`); the FFI hands both operands over (the wrapper passes the `V` through:
   `Str` is a `w`-kind, not a C `char *`), so `append` consumes them. */
static V wiz_str_empty(void) { return mkstr(""); }
static V wiz_str_append(V a, V b) {
  Str *x = (Str *)a, *y = (Str *)b;
  size_t nx = x->len, ny = y->len;
#ifndef WIZ_RC
  Str *t = (Str *)GC_MALLOC_ATOMIC(sizeof(Str) + nx + ny + 1);
#else
  Str *t = (Str *)rt_alloc(sizeof(Str) + nx + ny + 1);
#endif
  t->h.rc = 1; t->h.tag = T_STR; t->h.size = 0; t->len = nx + ny;
  memcpy(t->data, x->data, nx);
  memcpy(t->data + nx, y->data, ny + 1);
#ifdef WIZ_RC
  dec(a); dec(b);
#endif
  return (V)t;
}

#ifndef WIZ_RC
/* Arrays: persistent, Baker's trick. The newest version holds the vector; an older one
   is a difference from a newer one, and is made the holder again when it is used. */
typedef struct BArr {
  VHdr h;
  uint32_t kind; /* 0: holds the vector; 1: `next` with element `idx` set to `val`;
                    2: `next` cut to length `idx`; 3: `next` extended by `saved` */
  V *data; size_t len, cap;
  size_t idx; V val; struct BArr *next;
  V *saved; size_t nsaved;
} BArr;
static BArr *arrNode(void) { BArr *a = (BArr *)GC_MALLOC(sizeof(BArr)); a->h.rc = 1; a->h.tag = T_ARR; a->h.size = 0; return a; }
/* make `a` hold the vector, turning the holder into the inverse difference */
static void reroot(BArr *a) {
  if (a->kind == 0) return;
  reroot(a->next);
  BArr *n = a->next;
  if (a->kind == 1) {
    V old = n->data[a->idx];
    n->data[a->idx] = a->val;
    n->kind = 1; n->idx = a->idx; n->val = old;
    a->len = n->len;
  } else if (a->kind == 2) {
    size_t k = n->len - a->idx;
    V *sv = (V *)GC_MALLOC(k * sizeof(V) + sizeof(V));
    memcpy(sv, n->data + a->idx, k * sizeof(V));
    n->kind = 3; n->saved = sv; n->nsaved = k;
    a->len = a->idx;
  } else {
    size_t need = n->len + a->nsaved;
    if (need > n->cap) {
      size_t cap = n->cap ? n->cap : 8;
      while (cap < need) cap *= 2;
      V *nd = (V *)GC_MALLOC(cap * sizeof(V));
      memcpy(nd, n->data, n->len * sizeof(V));
      n->data = nd; n->cap = cap;
    }
    memcpy(n->data + n->len, a->saved, a->nsaved * sizeof(V));
    n->kind = 2; n->idx = n->len;
    a->len = need;
  }
  a->data = n->data; a->cap = n->cap; a->kind = 0;
  n->next = a;
}
static BArr *arrAt(V v) { BArr *a = (BArr *)v; reroot(a); return a; }
NATIVE(Array_46_empty, 1, BArr *r = arrNode(); r->kind = 0; return (V)r;)
NATIVE(Array_46_size, 2, return BOX(arrAt(a[1])->len);)
NATIVE(Array_46_getD, 4, BArr *r = arrAt(a[1]); uintptr_t i = UNBOX(a[2]); return i < r->len ? r->data[i] : a[3];)
NATIVE(Array_46_push, 3,
  BArr *r = arrAt(a[1]);
  if (r->len == r->cap) {
    size_t cap = r->cap ? 2 * r->cap : 8;
    V *nd = (V *)GC_MALLOC(cap * sizeof(V));
    memcpy(nd, r->data, r->len * sizeof(V));
    r->data = nd; r->cap = cap;
  }
  r->data[r->len] = a[2];
  BArr *n = arrNode(); n->kind = 0; n->data = r->data; n->len = r->len + 1; n->cap = r->cap;
  r->kind = 2; r->idx = r->len; r->next = n;
  return (V)n;)
NATIVE(Array_46_set, 4,
  BArr *r = arrAt(a[1]); uintptr_t i = UNBOX(a[2]);
  if (i >= r->len) return a[1];
  V old = r->data[i];
  r->data[i] = a[3];
  BArr *n = arrNode(); n->kind = 0; n->data = r->data; n->len = r->len; n->cap = r->cap;
  r->kind = 1; r->idx = i; r->val = old; r->next = n;
  return (V)n;)
#else
/* Arrays under reference counting: updated in place when unique, else copied (as in
   Lean). Baker's versions point from old to new, so an array stored in its own
   successor would be a cycle; and the count already tells when an update can be in
   place. */
typedef struct Arr Arr;
static Arr *arrNew(size_t cap) {
  Arr *r = (Arr *)rt_alloc(sizeof(Arr));
  r->h.rc = 1; r->h.tag = T_ARR; r->h.size = 0;
  r->len = 0; r->cap = cap;
  r->data = cap ? (V *)malloc(cap * sizeof(V)) : NULL;
  if (cap && !r->data) die("out of memory");
  return r;
}
/* an array to update: `v` itself if unique, else a copy (and `v` released) */
static Arr *arrMut(V v, size_t extra) {
  Arr *a = (Arr *)v;
  if (RC(a) == 1) return a;
  Arr *r = arrNew(a->len + extra);
  memcpy(r->data, a->data, a->len * sizeof(V));
  r->len = a->len;
  for (size_t i = 0; i < r->len; i++) inc(r->data[i]);
  dec(v);
  return r;
}
NATIVE(Array_46_empty, 1, return (V)arrNew(0);)
NATIVE(Array_46_size, 2, V n = BOX(((Arr *)a[1])->len); dec(a[1]); return n;)
NATIVE(Array_46_getD, 4,
  Arr *r = (Arr *)a[1]; uintptr_t i = UNBOX(a[2]);
  if (i < r->len) { V x = r->data[i]; inc(x); dec(a[1]); dec(a[3]); return x; }
  dec(a[1]); return a[3];)
NATIVE(Array_46_push, 3,
  Arr *r = arrMut(a[1], 1);
  if (r->len == r->cap) {
    size_t cap = r->cap ? 2 * r->cap : 8;
    r->data = (V *)realloc(r->data, cap * sizeof(V));
    if (!r->data) die("out of memory");
    r->cap = cap;
  }
  r->data[r->len++] = a[2];
  return (V)r;)
NATIVE(Array_46_set, 4,
  uintptr_t i = UNBOX(a[2]);
  if (i >= ((Arr *)a[1])->len) { dec(a[3]); return a[1]; }
  Arr *r = arrMut(a[1], 0);
  dec(r->data[i]);
  r->data[i] = a[3];
  return (V)r;)
#endif

#ifndef WIZ_RC
/* StrMap: a persistent treap on the keys' text (priorities from a hash) */
typedef struct Node { VHdr h; uint32_t pri; const char *key; V val; struct Node *l, *r; } Node;
static uint32_t hashs(const char *s) { uint32_t h = 2166136261u; for (; *s; s++) h = (h ^ (unsigned char)*s) * 16777619u; return h; }
static Node *mk(const char *k, uint32_t p, V v, Node *l, Node *r) {
  Node *n = (Node *)GC_MALLOC(sizeof(Node));
  n->h.rc = 1; n->h.tag = T_MAP; n->h.size = 0; n->pri = p; n->key = k; n->val = v; n->l = l; n->r = r;
  return n;
}
static Node *rotR(Node *n) { Node *l = n->l; return mk(l->key, l->pri, l->val, l->l, mk(n->key, n->pri, n->val, l->r, n->r)); }
static Node *rotL(Node *n) { Node *r = n->r; return mk(r->key, r->pri, r->val, mk(n->key, n->pri, n->val, n->l, r->l), r->r); }
static Node *ins(Node *n, const char *k, uint32_t p, V v) {
  if (!n) return mk(k, p, v, NULL, NULL);
  int c = strcmp(k, n->key);
  if (c == 0) return mk(n->key, n->pri, v, n->l, n->r);
  if (c < 0) { Node *m = mk(n->key, n->pri, n->val, ins(n->l, k, p, v), n->r); return m->l->pri > m->pri ? rotR(m) : m; }
  Node *m = mk(n->key, n->pri, n->val, n->l, ins(n->r, k, p, v));
  return m->r->pri > m->pri ? rotL(m) : m;
}
static size_t count(Node *n) { return n ? 1 + count(n->l) + count(n->r) : 0; }
/* a map is `◾` (empty) or a node */
static Node *mapOf(V v) { return ISBOX(v) ? NULL : (Node *)v; }
NATIVE(StrMap_46_empty, 1, return BOX(0);)
NATIVE(StrMap_46_insert, 4, const char *k = ((Str *)a[2])->data; return (V)ins(mapOf(a[1]), k, hashs(k), a[3]);)
NATIVE(StrMap_46_findD, 4,
  const char *k = ((Str *)a[2])->data;
  for (Node *n = mapOf(a[1]); n;) { int c = strcmp(k, n->key); if (c == 0) return n->val; n = c < 0 ? n->l : n->r; }
  return a[3];)
NATIVE(StrMap_46_size, 2, return BOX(count(mapOf(a[1])));)
#else
/* StrMap under reference counting: `wiz_map` as in `runtime/wiz.c` (open addressing,
   updated in place when unique, else copied) */
static uint64_t strhash(Str *t) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < t->len; i++) { h ^= (unsigned char)t->data[i]; h *= 1099511628211ULL; }
  return h;
}
static int strsame(Str *x, Str *y) { return x->len == y->len && memcmp(x->data, y->data, x->len) == 0; }
static Map *mapNew(size_t cap) {
  Map *m = (Map *)rt_alloc(sizeof(Map));
  m->h.rc = 1; m->h.tag = T_MAP; m->h.size = 0;
  m->count = 0; m->cap = cap;
  m->keys = (V *)calloc(cap, sizeof(V));
  m->vals = (V *)calloc(cap, sizeof(V));
  if (!m->keys || !m->vals) die("out of memory");
  return m;
}
static void mapPut(Map *m, V k, V x) {
  size_t i = strhash((Str *)k) & (m->cap - 1);
  while (m->keys[i] && !strsame((Str *)m->keys[i], (Str *)k)) i = (i + 1) & (m->cap - 1);
  if (m->keys[i]) { dec(m->keys[i]); dec(m->vals[i]); } else m->count++;
  m->keys[i] = k; m->vals[i] = x;
}
static Map *mapUnique(V v) {
  Map *m = (Map *)v;
  if (RC(m) == 1) return m;
  Map *c = mapNew(m->cap);
  c->count = m->count;
  for (size_t i = 0; i < m->cap; i++)
    if (m->keys[i]) { c->keys[i] = m->keys[i]; c->vals[i] = m->vals[i]; inc(m->keys[i]); inc(m->vals[i]); }
  dec(v);
  return c;
}
NATIVE(StrMap_46_empty, 1, return (V)mapNew(8);)
NATIVE(StrMap_46_insert, 4,
  Map *m = mapUnique(a[1]);
  if (2 * (m->count + 1) > m->cap) {
    size_t oc = m->cap;
    V *ok = m->keys, *ov = m->vals;
    m->cap *= 2; m->count = 0;
    m->keys = (V *)calloc(m->cap, sizeof(V));
    m->vals = (V *)calloc(m->cap, sizeof(V));
    if (!m->keys || !m->vals) die("out of memory");
    for (size_t i = 0; i < oc; i++) if (ok[i]) mapPut(m, ok[i], ov[i]);
    free(ok); free(ov);
  }
  mapPut(m, a[2], a[3]);
  return (V)m;)
NATIVE(StrMap_46_findD, 4,
  Map *m = (Map *)a[1];
  size_t i = strhash((Str *)a[2]) & (m->cap - 1);
  V r = a[3];
  while (m->keys[i]) {
    if (strsame((Str *)m->keys[i], (Str *)a[2])) { r = m->vals[i]; inc(r); dec(a[3]); break; }
    i = (i + 1) & (m->cap - 1);
  }
  dec(a[1]); dec(a[2]);
  return r;)
NATIVE(StrMap_46_size, 2, V n = BOX(((Map *)a[1])->count); dec(a[1]); return n;)
#endif

/* ---- byte buffers (`Bytes`, C11) ----
   `wiz_bytes` as `runtime/wiz_rt.h`: functional, but under reference counting `push`
   updates in place when the buffer is unique (Perceus). Under the collector a unique
   buffer cannot be told from a shared one, so `bytesMut` copies (each `push` is O(n)
   there; see `bytesMut`). The Wiz side (`selfhost/Frontend.wiz`'s prelude)
   declares the host's `lib/IO.wiz` operations as axioms and the backend calls them here
   through the runtime ABI (`get_Bytes_46_…`), so a buffer a self-hosted program builds
   and one the Lean toolchain builds have the same layout. */
typedef struct { VHdr h; size_t len, cap; unsigned char *data; } wiz_bytes;
_Static_assert(sizeof(wiz_bytes) == 40 && offsetof(wiz_bytes, len) == 16 && offsetof(wiz_bytes, data) == 32,
               "wiz_bytes != runtime/wiz_rt.h");
static wiz_bytes *bytesNew(size_t cap) {
  wiz_bytes *b = (wiz_bytes *)MALLOC_OBJ(sizeof(wiz_bytes));
  b->h.rc = 1; b->h.tag = T_BYTES; b->h.size = 0;
  b->len = 0; b->cap = cap;
  b->data = cap ? (unsigned char *)MALLOC_BUF(cap) : NULL;
  if (cap && !b->data) die("out of memory");
  return b;
}
static void bytesGrow(wiz_bytes *b, size_t need) {
  size_t cap = b->cap ? b->cap : 8;
  while (cap < need) cap *= 2;
#ifdef WIZ_RC
  b->data = (unsigned char *)realloc(b->data, cap);
  if (!b->data) die("out of memory");
#else
  unsigned char *nd = (unsigned char *)MALLOC_BUF(cap);
  if (!nd) die("out of memory");
  if (b->len) memcpy(nd, b->data, b->len);
  b->data = nd;
#endif
  b->cap = cap;
}
/* a copy of `b` with room for `need` bytes (its length is kept) */
static wiz_bytes *bytesCopyOf(wiz_bytes *b, size_t need) {
  wiz_bytes *c = bytesNew(need);
  c->len = b->len;
  if (b->len) memcpy(c->data, b->data, b->len);
  return c;
}
/* the buffer `v` (owned) to write in, with room for `need` bytes: itself if unique,
   else a copy (`v` released). Under the collector there is no reference count, so a
   shared buffer cannot be told from a unique one and it is always copied: `Bytes` is
   functional, and in-place update of a shared buffer would be observably different
   (the reference-counted compiler updates in place only when unique, as the host). */
static wiz_bytes *bytesMut(V v, size_t need) {
#ifdef WIZ_RC
  wiz_bytes *b = (wiz_bytes *)v;
  if (RC(b) == 1) return b;
  wiz_bytes *c = bytesCopyOf(b, need);
  dec(v);
  return c;
#else
  return bytesCopyOf((wiz_bytes *)v, need);
#endif
}
/* a buffer argument the native is done with (nothing to do under the collector) */
static inline void bdrop(V v) {
#ifdef WIZ_RC
  dec(v);
#else
  (void)v;
#endif
}
/* `n` bytes at `p` as a new buffer (a `c_struct` field by value) */
static V rt_bytes_new(const void *p, size_t n) {
  wiz_bytes *b = bytesNew(n);
  b->len = n;
  if (n) { if (p) memcpy(b->data, p, n); else memset(b->data, 0, n); }
  return (V)b;
}
V get_Bytes_46_empty(void) { return (V)bytesNew(0); }
NATIVE(Bytes_46_push, 2,
  wiz_bytes *b = bytesMut(a[0], ((wiz_bytes *)a[0])->len + 1);
  if (b->len == b->cap) bytesGrow(b, b->len + 1);
  b->data[b->len++] = (unsigned char)UNBOX(a[1]);
  return (V)b;)
NATIVE(Bytes_46_size, 1, V r = BOX(((wiz_bytes *)a[0])->len); bdrop(a[0]); return r;)
NATIVE(Bytes_46_get, 2,
  wiz_bytes *b = (wiz_bytes *)a[0];
  uintptr_t i = UNBOX(a[1]);
  V r = BOX(i < b->len ? b->data[i] : 0);
  bdrop(a[0]);
  return r;)
/* the bytes of a string, through a C string: it stops at a NUL byte (as
   `wiz_bytes_of_string`) */
NATIVE(Bytes_46_ofString, 1,
  char *s = cstr(a[0]);
  wiz_bytes *b = bytesNew(0);
  for (char *p = s; *p; p++) {
    if (b->len == b->cap) bytesGrow(b, b->len + 1);
    b->data[b->len++] = (unsigned char)*p;
  }
  FREE_BUF(s);
  bdrop(a[0]);
  return (V)b;)
/* the bytes as a string, through a C string: it stops at a NUL byte, and UTF-8 is
   decoded as `rt_out_str` does (as `wiz_bytes_to_string`) */
NATIVE(Bytes_46_toString, 1,
  wiz_bytes *b = (wiz_bytes *)a[0];
  size_t n = 0;
  while (n < b->len && b->data[n]) n++;
  V r = wstr(b->data ? (const char *)b->data : "", n);
  bdrop(a[0]);
  return r;)
NATIVE(Bytes_46_slice, 3,
  wiz_bytes *b = (wiz_bytes *)a[0];
  size_t s = UNBOX(a[1]) < b->len ? UNBOX(a[1]) : b->len;
  size_t n = UNBOX(a[2]) < b->len - s ? UNBOX(a[2]) : b->len - s;
  wiz_bytes *r = bytesNew(n);
  r->len = n;
  if (n) memcpy(r->data, b->data + s, n);
  bdrop(a[0]);
  return (V)r;)
NATIVE(Bytes_46_append, 2,
  wiz_bytes *y = (wiz_bytes *)a[1];
  if (y->len == 0) { bdrop(a[1]); return a[0]; }
  wiz_bytes *b = bytesMut(a[0], ((wiz_bytes *)a[0])->len + y->len);
  if (b->len + y->len > b->cap) bytesGrow(b, b->len + y->len);
  memcpy(b->data + b->len, y->data, y->len);
  b->len += y->len;
  bdrop(a[1]);
  return (V)b;)
NATIVE(Bytes_46_eq, 2,
  wiz_bytes *x = (wiz_bytes *)a[0], *y = (wiz_bytes *)a[1];
  int e = x->len == y->len && (x->len == 0 || memcmp(x->data, y->data, x->len) == 0);
  V r = boolv(e);
  bdrop(a[0]); bdrop(a[1]);
  return r;)

#ifdef WIZ_RC
/* ---- freeing: a worklist, not recursion (a list a million long is no deeper) ---- */

static __thread Obj **rt_work; static __thread size_t rt_nwork, rt_capwork;
static void rt_push(Obj *o) {
  if (rt_nwork == rt_capwork) {
    rt_capwork = rt_capwork ? 2 * rt_capwork : 1024;
    rt_work = (Obj **)realloc(rt_work, rt_capwork * sizeof(Obj *));
    if (!rt_work) die("out of memory");
  }
  rt_work[rt_nwork++] = o;
}
static inline void rt_decChild(V v) {
  if (!v || ISBOX(v)) return;
  Obj *o = OBJ(v);
  int64_t rc = __atomic_load_n(&o->h.rc, __ATOMIC_RELAXED);
  if (rc > 1) o->h.rc = rc - 1;
  else if (rc == 1) rt_push(o);
  else if (rc < 0 && __atomic_add_fetch(&o->h.rc, 1, __ATOMIC_ACQ_REL) == 0) rt_push(o);
}
/* an object's size, as allocated */
static size_t rt_size(Obj *o) {
  switch (TAG(o)) {
  case T_CLO: return sizeof(Clo) + SIZE(o) * sizeof(V);
  case T_THUNK: return sizeof(Thunk);
  case T_EXT: return sizeof(Ext);
  case T_STR: return sizeof(Str) + ((Str *)o)->len + 1;
  case T_ARR: return sizeof(Arr);
  case T_BYTES: return sizeof(wiz_bytes);
  case T_MAP: return sizeof(Map);
  default: return sizeof(Obj) + SIZE(o) * sizeof(V);
  }
}
static void rt_freeShell(Obj *o) {
  size_t c = (rt_size(o) + 15) >> 4;
  if (c <= RT_NCLS) { *(void **)o = rt_fl[c]; rt_fl[c] = o; } else free(o);
  rt_live--;
}
static __thread int rt_freeing;
static void rt_drain(void);
static void rt_free(Obj *o) {
  rt_push(o);
  rt_drain();
}
static void rt_drain(void) {
  if (rt_freeing) return;
  rt_freeing = 1;
  while (rt_nwork) {
    Obj *x = rt_work[--rt_nwork];
    uint32_t t = TAG(x);
    if (t < T_CLO || t == T_HYP) { for (uint32_t i = 0; i < SIZE(x); i++) rt_decChild(x->f[i]); }
    else if (t == T_CLO) {
      Clo *c = (Clo *)x;
      for (uint32_t i = 0; i < SIZE(c); i++) rt_decChild(c->env[i]);
    } else if (t == T_THUNK) {
      Thunk *th = (Thunk *)x;
      rt_decChild(th->fn ? th->fn : th->val);
    } else if (t == T_ARR) {
      Arr *a = (Arr *)x;
      for (size_t i = 0; i < a->len; i++) rt_decChild(a->data[i]);
      free(a->data);
    } else if (t == T_BYTES) {
      /* a byte buffer: its bytes are not Wiz values, and its storage is malloc'd */
      free(((wiz_bytes *)x)->data);
    } else if (t == T_MAP) {
      Map *m = (Map *)x;
      for (size_t i = 0; i < m->cap; i++) if (m->keys[i]) { rt_decChild(m->keys[i]); rt_decChild(m->vals[i]); }
      free(m->keys); free(m->vals);
    } else if (t == T_EXT) {
      /* a foreign pointer: its finalizer runs with the last reference */
      Ext *e = (Ext *)x;
      if (e->ptr && e->fin) e->fin(e->ptr);
    }
    rt_freeShell(x);
  }
  rt_freeing = 0;
}
/* ---- reuse (Perceus' reuse tokens) and drop specialisation ---- */

/* the size class of a constructor of `n` fields (0: too big for reuse) */
static inline size_t rt_cls(uint32_t n) { size_t c = (sizeof(Obj) + n * sizeof(V) + 15) >> 4; return c <= RT_NCLS ? c : 0; }
/* `x` dies, and an allocation of `n` fields follows: if `x` is a unique constructor
   (offset 0) of the same size class, its fields are released and its cell is the token,
   else `x` is released and the token is 0 */
static V reset(V x, uint32_t n) {
  if (ISBOX(x)) return 0;
  Obj *o = OBJ(x);
  if (RC(o) == 1 && OFF(x) == 0 && TAG(o) < T_CLO && rt_cls(SIZE(o)) == rt_cls(n) && rt_cls(n)) {
    for (uint32_t i = 0; i < SIZE(o); i++) rt_decChild(o->f[i]);
    rt_drain();
    return x;
  }
  dec(x);
  return 0;
}
/* a constructor in the token's cell, or a new one */
INLINE V reuseobj(V w, uint32_t t, uint32_t n, V *fs) {
  if (!w) return mkobj(t, n, fs);
  Obj *o = (Obj *)w;
  o->h.tag = t; o->h.size = n;
  copyV(o->f, fs, n);
  STAT(rt_nreuse++);
  return w;
}
/* `x` dies at its projection `r` (borrowed): a unique `x` gives its reference to `r`
   (if `r` is one of its fields) and releases the others; its cell is kept as the token
   when `n` (> 0) fits; otherwise `r` is `inc`ed and `x` released. (`r` is a field of `x`,
   or a part of one, or a tail of `x`'s own chain.) */
static V resetTakeU(V x, uint32_t n, V r) {
  Obj *o = OBJ(x);
  uint32_t k = SIZE(o);
  if (!ISBOX(r)) { for (k = 0; k < SIZE(o) && o->f[k] != r; k++) {} if (k == SIZE(o)) inc(r); }
  for (uint32_t i = 0; i < SIZE(o); i++) if (i != k) rt_decChild(o->f[i]);
  if (n && OFF(x) == 0 && rt_cls(SIZE(o)) == rt_cls(n) && rt_cls(n)) { rt_drain(); return x; }
  rt_freeShell(o);
  rt_drain();
  return 0;
}
INLINE V resetTake(V x, uint32_t n, V r) {
  if (ISBOX(x)) return 0;
  Obj *o = OBJ(x);
  if (OBJ(r) == o && !ISBOX(r)) return 0; /* (a tail of `x`'s chain: `x`'s reference is `r`'s) */
  if (RC(o) != 1 || TAG(o) >= T_CLO) { inc(r); dec(x); return 0; }
  return resetTakeU(x, n, r);
}
INLINE void dropTake(V x, V r) { (void)resetTake(x, 0, r); }

/* the balances of the threads that have ended (25a): `rt_live` is per thread, and the
   program waits for every thread before its leak check (as `runtime/wiz.c`) */
static int64_t rt_live_exited;
/* the constant slots: a value built once (a global, a literal, a capture-free closure,
   a native's closure) holds one reference from its slot, released at exit. 25a made
   them immortal (`rc = 0`, counted nowhere) while every emitter still promises one
   owned reference per use; `takeArgs`/`resetTake` then consumed a reference that never
   existed (the 15g leak case). Rooted and counted again, as `cb7e778b` had them. */
static V **rt_roots; static size_t rt_nroots, rt_caproots;
static void rt_root(V *p) {
  if (rt_nroots == rt_caproots) {
    rt_caproots = rt_caproots ? 2 * rt_caproots : 256;
    rt_roots = (V **)realloc(rt_roots, rt_caproots * sizeof(V *));
    if (!rt_roots) die("out of memory");
  }
  rt_roots[rt_nroots++] = p;
}
static void rt_wait_threads(void);

/* at exit: wait for the threads, release the constant slots' references (a constant is a
   rooted value, freed here), then every object left must have been freed */
static void rt_finish(void) {
  rt_wait_threads();
#ifdef WIZ_STATS
  fprintf(stderr, "wiz stats: %zu allocations, %zu reused, peak %zu live (mkobj %zu, mkclo %zu, mkfun %zu, mkthunk %zu; hypotheses %zu, forced %zu; capture-free mkfun %zu)\n",
          rt_nalloc, rt_nreuse, rt_peak, rt_nobj, rt_nclo, rt_nfun, rt_nthunk, rt_nhyp, rt_nforced, rt_nfun0);
  fprintf(stderr, "wiz hyp base rt_finish %p\n", (void *)rt_finish);
  for (size_t i = 0; i < HYPT; i++) if (hypMade[i] > 1000000) fprintf(stderr, "wiz hyp %p: %zu made, %zu forced\n", (void *)hypKey[i], hypMade[i], hypForced[i]);
#endif
  for (size_t i = rt_nroots; i > 0; i--) dec(*rt_roots[i - 1]);
  int64_t leaked = (int64_t)rt_live + rt_live_exited;
  if (leaked != 0) { fflush(stdout); fprintf(stderr, "wiz: %ld objects leaked\n", (long)leaked); exit(4); }
}
#endif

/* ---- the C FFI (stage 21l): what the wrappers of `extern` functions call ----
   The wrappers own their arguments (`rt_drop` releases one under reference counting).
   `Nat` is a scalar of 63 bits (a bigger C result is cut to them); `UInt64` and
   `Float64` (its bits) are scalars when the top bit is clear, else a `T_RAW` object; a
   foreign pointer is a `T_EXT` object whose finalizer runs when it is freed (under the
   collector: when it is collected; `rt_finishGC` collects once more at exit). */
INLINE void rt_drop(V v) {
#ifdef WIZ_RC
  dec(v);
#else
  (void)v;
#endif
}
/* (21r) another reference (a field read from a borrowed structure, then converted) */
INLINE void rt_dup(V v) {
#ifdef WIZ_RC
  inc(v);
#else
  (void)v;
#endif
}
static uint64_t rt_in_nat(V v) { return ISBOX(v) ? (uint64_t)UNBOX(v) : 0; }
/* (21p) a `Nat` here is 63 bits: a C number that doesn't fit is an error, not cut */
static V rt_out_nat(uint64_t n) {
  if (n >> 63) die("a foreign function's Nat does not fit in 63 bits (the self-hosted runtime's Nat)");
  return BOX(n);
}
static uint64_t rt_in_u64(V v) {
  if (ISBOX(v)) return (uint64_t)UNBOX(v);
  uint64_t b = (uint64_t)OBJ(v)->f[0];
  rt_drop(v);
  return b;
}
static V rt_out_u64(uint64_t b) {
  if (!(b >> 63)) return BOX(b);
  V fs[1] = {(V)b};
  return mkobj(T_RAW, 1, fs);
}
static double rt_in_f64(V v) { uint64_t b = rt_in_u64(v); double d; memcpy(&d, &b, 8); return d; }
static V rt_out_f64(double d) { uint64_t b; memcpy(&b, &d, 8); return rt_out_u64(b); }
static int rt_in_bool(V v) {
  int b = ISBOX(v) ? UNBOX(v) != 0 : tagof(fld(v, 0)) != 0;
  rt_drop(v);
  return b;
}
static char *rt_in_str(V v) {
  char *s = cstr(v);
  rt_drop(v);
  return s;
}
static void rt_free_cstr(char *s) {
#ifdef WIZ_RC
  free(s);
#else
  (void)s;
#endif
}
static V rt_out_str(const char *s) { return s ? wstr(s, strlen(s)) : wstr("", 0); }
/* (21o) an exported function's `String` result: a `malloc`ed copy the caller frees */
static char *rt_export_str(V v) {
  char *s = rt_in_str(v);
#ifdef WIZ_RC
  return s;
#else
  return strdup(s);
#endif
}
static void *rt_in_ptr(V v) { return ISBOX(v) ? NULL : ((Ext *)OBJ(v))->ptr; }
#ifndef WIZ_RC
static size_t rt_nfin;
static void rt_extFin(void *o, void *cd) {
  (void)cd;
  Ext *x = (Ext *)o;
  if (x->ptr && x->fin) x->fin(x->ptr);
}
#endif
static V rt_out_ptr(void *p, void (*fin)(void *)) {
  Ext *e = (Ext *)MALLOC_OBJ(sizeof(Ext));
  if (!e) die("out of memory");
  e->h.rc = 1; e->h.tag = T_EXT; e->h.size = 0;
  e->ptr = p; e->fin = fin;
  V o = (V)e;
#ifndef WIZ_RC
  if (fin) { GC_register_finalizer((void *)o, rt_extFin, NULL, NULL, NULL); rt_nfin++; }
#endif
  return o;
}
/* ---- threads (25a): spawning, channels, MVars and locks ----

   The same native ABI as `runtime/rt_con.inc`: `wiz_chan_fork`/`wiz_chan_send`/
   `wiz_chan_recv`/`wiz_chan_close` (lib/Session.wiz), `wiz_mvar_*` (lib/MVar.wiz),
   `wiz_lock_*` and `wiz_ref_*`, on this runtime's values. The ownership rule is the
   runtime's: a new thread, a message and an MVar's contents are marked shared before
   they cross (`rt_mark_mt`), so counts change atomically from then on; the self-hosted
   extension tags are walked here too (`T_HYP`, offset chains).

   A build with `WIZ_NO_THREADS` (the one-thread runtime the Wasm page uses) has the
   same natives, without locks: the simple cases work and anything that would block
   stops with an error instead. */

/* mark everything reachable from `v` shared. Under reference counting the counts become
   -rc and change atomically from then on (rc == 0 is immortal and keeps its count);
   under the collector the count is not used, so objects are marked -1 to say they are
   shared, which is what a shared thunk is forced under (the lock below). The walk is the
   collector's graph (`rt_drain`), with the self-hosted extensions: `T_HYP` has fields,
   and a flat chain is marked from its root (its tails share the object). */
static void rt_mark_mt(V v) {
  size_t cap = 64, n = 0;
  V *st = (V *)malloc(cap * sizeof(V));
  if (!st) die("out of memory");
  st[n++] = v;
#define RT_PUSH_MT(x) do { V y_ = (x); if (!ISBOX(y_) && y_) { \
    if (RC(OBJ(y_)) > 0) { \
      if (n == cap) { cap *= 2; st = (V *)realloc(st, cap * sizeof(V)); if (!st) die("out of memory"); } \
      st[n++] = y_; } } } while (0)
  while (n) {
    V x = st[--n];
    if (!x || ISBOX(x)) continue;
    Obj *h = OBJ(x);
#ifdef WIZ_RC
    if (h->h.rc <= 0) continue; /* already shared, or immortal */
    h->h.rc = -h->h.rc;
#else
    if (h->h.rc < 0) continue; /* already marked shared (the collector ignores the count) */
    h->h.rc = -1;
#endif
    uint32_t t = TAG(h);
    if (t < T_CLO || t == T_HYP) { for (uint32_t i = 0; i < SIZE(h); i++) RT_PUSH_MT(h->f[i]); }
    else if (t == T_CLO) { Clo *c = (Clo *)h; for (uint32_t i = 0; i < SIZE(c); i++) RT_PUSH_MT(c->env[i]); }
    else if (t == T_THUNK) { Thunk *th = (Thunk *)h; RT_PUSH_MT(th->fn ? th->fn : th->val); }
    else if (t == T_ARR) { Arr *a = (Arr *)h; for (size_t i = 0; i < a->len; i++) RT_PUSH_MT(a->data[i]); }
    else if (t == T_MAP) { Map *m = (Map *)h;
      for (size_t i = 0; i < m->cap; i++) if (m->keys[i]) { RT_PUSH_MT(m->keys[i]); RT_PUSH_MT(m->vals[i]); } }
  }
#undef RT_PUSH_MT
  free(st);
}

/* the threads a program started but that have not ended (the program waits for them
   before its leak check; a finished thread adds its allocation balance) */
static rt_mutex rt_threads_mu = RT_MUTEX_INITIALIZER;
static rt_cond rt_threads_cv = RT_COND_INITIALIZER;
static int64_t rt_threads_running = 0;

typedef struct { V fn, arg; } RtSpawn;

static void *rt_thread_main(void *p) {
  RtSpawn a = *(RtSpawn *)p;
  free(p);
  /* `fn : (c : Chan …) → IO Unit`: apply it to its argument and a world */
  V args[2] = {a.arg, BOX(0)};
  V r = apn(a.fn, 2, args);
  rt_drop(r);
  rt_mu_lock(&rt_threads_mu);
#ifdef WIZ_RC
  rt_live_exited += (int64_t)rt_live;
#endif
  rt_threads_running--;
  rt_cv_broadcast(&rt_threads_cv);
  rt_mu_unlock(&rt_threads_mu);
  return NULL;
}

/* run `fn arg world` on a new thread; `fn` must be shared already, `arg` is moved */
static void rt_spawn(V fn, V arg) {
#ifdef WIZ_NO_THREADS
  (void)fn; (void)arg;
  die("fork needs threads (this build has WIZ_NO_THREADS)");
#else
  RtSpawn *a = (RtSpawn *)malloc(sizeof *a);
  if (!a) die("out of memory");
  a->fn = fn; a->arg = arg;
  const char *mb = getenv("WIZ_THREAD_STACK_MB");
  size_t size = (size_t)(mb ? atol(mb) : 256) << 20;
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, size);
  pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
  rt_mu_lock(&rt_threads_mu);
  rt_threads_running++;
  rt_mu_unlock(&rt_threads_mu);
  pthread_t t;
#ifndef WIZ_RC
  /* (the collector's create: it registers the thread's stack) */
  if (GC_pthread_create(&t, &attr, rt_thread_main, a) != 0) die("can't start a thread");
#else
  if (pthread_create(&t, &attr, rt_thread_main, a) != 0) die("can't start a thread");
#endif
  pthread_attr_destroy(&attr);
#endif
}

static void rt_wait_threads(void) {
#ifdef WIZ_NO_THREADS
  return;
#else
  rt_mu_lock(&rt_threads_mu);
  while (rt_threads_running > 0) rt_cv_wait(&rt_threads_cv, &rt_threads_mu);
  rt_mu_unlock(&rt_threads_mu);
#endif
}

/* -- channels (lib/Session.wiz): two endpoints, one queue of messages towards each.
   Sending never blocks; receiving waits for a message. Each endpoint is a foreign
   object; the channel goes when both are closed. -- */
typedef struct RtMsg { V v; struct RtMsg *next; } RtMsg;
typedef struct RtChan RtChan;
typedef struct { RtChan *ch; int side; } RtEnd;
struct RtChan {
  rt_mutex mu;
  rt_cond cv;
  RtMsg *head[2], *tail[2]; /* messages to side 0, to side 1 */
  int ends;
  RtEnd end[2];
};

static void rt_chan_end_fin(void *p) {
  RtEnd *e = (RtEnd *)p;
  RtChan *ch = e->ch;
  rt_mu_lock(&ch->mu);
  int last = --ch->ends == 0;
  rt_mu_unlock(&ch->mu);
  if (!last) return;
  for (int s = 0; s < 2; s++)
    for (RtMsg *m = ch->head[s]; m;) { RtMsg *nx = m->next; rt_drop(m->v); free(m); m = nx; }
  rt_mu_destroy(&ch->mu);
  rt_cv_destroy(&ch->cv);
  free(ch);
}

static RtChan *rt_chan_of(V c, int *side) {
  RtEnd *e = (RtEnd *)((Ext *)OBJ(c))->ptr;
  *side = e->side;
  return e->ch;
}

/* `Chan.forkRaw child`: a new channel; `child` runs on end 1 in a new thread, the
   caller gets end 0 */
static V wiz_chan_fork(V child) {
  RtChan *ch = (RtChan *)calloc(1, sizeof(RtChan));
  if (!ch) die("out of memory");
  rt_mu_init(&ch->mu);
  rt_cv_init(&ch->cv);
  ch->ends = 2;
  for (int s = 0; s < 2; s++) { ch->end[s].ch = ch; ch->end[s].side = s; }
  V e0 = rt_out_ptr(&ch->end[0], rt_chan_end_fin);
  V e1 = rt_out_ptr(&ch->end[1], rt_chan_end_fin);
  rt_mark_mt(child);
  rt_spawn(child, e1);
  return e0;
}

/* `Chan.sendRaw c a`: queue `a` for the other end; the endpoint comes back */
static V wiz_chan_send(V c, V a) {
  int side;
  RtChan *ch = rt_chan_of(c, &side);
  rt_mark_mt(a);
  RtMsg *m = (RtMsg *)malloc(sizeof *m);
  if (!m) die("out of memory");
  m->v = a; m->next = NULL;
  int to = 1 - side;
  rt_mu_lock(&ch->mu);
  if (ch->tail[to]) ch->tail[to]->next = m; else ch->head[to] = m;
  ch->tail[to] = m;
  rt_cv_broadcast(&ch->cv);
  rt_mu_unlock(&ch->mu);
  return c;
}

/* `Chan.recvRaw c`: wait for a message; ⟨message, endpoint⟩ */
static V wiz_chan_recv(V c) {
  int side;
  RtChan *ch = rt_chan_of(c, &side);
  rt_mu_lock(&ch->mu);
  while (!ch->head[side]) rt_cv_wait(&ch->cv, &ch->mu);
  RtMsg *m = ch->head[side];
  ch->head[side] = m->next;
  if (!m->next) ch->tail[side] = NULL;
  rt_mu_unlock(&ch->mu);
  V v = m->v;
  free(m);
  return pair(v, c);
}

static void wiz_chan_close(V c) { rt_drop(c); }

/* -- MVars and locks (lib/MVar.wiz) -- */
typedef struct {
  rt_mutex mu;
  rt_cond cv;
  int full;
  V v;
} RtMVar;

static void rt_mvar_fin(void *p) {
  RtMVar *m = (RtMVar *)p;
  if (m->full) rt_drop(m->v);
  rt_mu_destroy(&m->mu);
  rt_cv_destroy(&m->cv);
  free(m);
}

static V wiz_mvar_new(void) {
  RtMVar *m = (RtMVar *)calloc(1, sizeof(RtMVar));
  if (!m) die("out of memory");
  rt_mu_init(&m->mu);
  rt_cv_init(&m->cv);
  m->v = BOX(0);
  return rt_out_ptr(m, rt_mvar_fin);
}

static V rt_mvar_take_(V mv, int keep) {
  RtMVar *m = (RtMVar *)((Ext *)OBJ(mv))->ptr;
  rt_mu_lock(&m->mu);
  while (!m->full) rt_cv_wait(&m->cv, &m->mu);
  V v = m->v;
  if (keep) rt_dup(v);
  else { m->full = 0; m->v = BOX(0); rt_cv_broadcast(&m->cv); }
  rt_mu_unlock(&m->mu);
  rt_drop(mv);
  return v;
}

static void wiz_mvar_put(V mv, V a) {
  RtMVar *m = (RtMVar *)((Ext *)OBJ(mv))->ptr;
  rt_mark_mt(a);
  rt_mu_lock(&m->mu);
  while (m->full) rt_cv_wait(&m->cv, &m->mu);
  m->v = a; m->full = 1;
  rt_cv_broadcast(&m->cv);
  rt_mu_unlock(&m->mu);
  rt_drop(mv);
}

static V wiz_mvar_new_full(V a) {
  V mv = wiz_mvar_new();
  rt_dup(mv);
  wiz_mvar_put(mv, a);
  return mv;
}
static V wiz_mvar_take(V mv) { return rt_mvar_take_(mv, 0); }
static V wiz_mvar_read(V mv) { return rt_mvar_take_(mv, 1); }
/* the hole is a token with nothing in it */
static V wiz_mvar_take_hole(V mv) { return pair(rt_mvar_take_(mv, 0), BOX(0)); }
static void wiz_mvar_fill(V mv, V hole, V a) { rt_drop(hole); wiz_mvar_put(mv, a); }

/* lib/Handle.wiz and lib/Ref.wiz: an obligation and an ownership token are empty boxes
   (as an MVar hole); a ref is an MVar that stays full */
static V wiz_handle_own(void) { return BOX(0); }
static void wiz_handle_disown(V tok) { rt_drop(tok); }
static V wiz_ref_new(V a) { return pair(wiz_mvar_new_full(a), BOX(0)); }
static V wiz_ref_read(V mv, V tok) { return pair(rt_mvar_take_(mv, 1), pair(BOX(0), tok)); }
static V wiz_ref_write(V mv, V a, V tok) {
  rt_dup(mv); /* take_ and put each consume one reference */
  rt_drop(rt_mvar_take_(mv, 0));
  wiz_mvar_put(mv, a);
  return tok;
}
static void wiz_ref_free(V mv, V tok) { rt_drop(tok); rt_drop(rt_mvar_take_(mv, 0)); }

/* a lock is a binary semaphore, so a guard may be released by another thread */
typedef struct {
  rt_mutex mu;
  rt_cond cv;
  int held;
} RtLock;

static void rt_lock_fin(void *p) {
  RtLock *l = (RtLock *)p;
  rt_mu_destroy(&l->mu);
  rt_cv_destroy(&l->cv);
  free(l);
}
static V wiz_lock_new(void) {
  RtLock *l = (RtLock *)calloc(1, sizeof(RtLock));
  if (!l) die("out of memory");
  rt_mu_init(&l->mu);
  rt_cv_init(&l->cv);
  return rt_out_ptr(l, rt_lock_fin);
}
static V wiz_lock_acquire(V lv) {
  RtLock *l = (RtLock *)((Ext *)OBJ(lv))->ptr;
  rt_mu_lock(&l->mu);
  while (l->held) rt_cv_wait(&l->cv, &l->mu);
  l->held = 1;
  rt_mu_unlock(&l->mu);
  rt_drop(lv);
  return BOX(0);
}
static void wiz_lock_release(V lv, V g) {
  RtLock *l = (RtLock *)((Ext *)OBJ(lv))->ptr;
  rt_drop(g);
  rt_mu_lock(&l->mu);
  l->held = 0;
  rt_cv_broadcast(&l->cv);
  rt_mu_unlock(&l->mu);
  rt_drop(lv);
}

#ifndef WIZ_RC
/* at exit (the collector): finalize the foreign pointers nothing reaches any more */
static void rt_finishGC(void) {
  rt_wait_threads();
  if (rt_nfin) { GC_gcollect(); GC_invoke_finalizers(); }
  fflush(stdout);
}
#endif
/* the runtime functions `lib/IO.wiz` binds (as in `runtime/wiz.c`) */
static uint64_t wiz_u64_id(uint64_t a) { return a; }
static uint64_t wiz_u64_add(uint64_t a, uint64_t b) { return a + b; }
static uint64_t wiz_u64_sub(uint64_t a, uint64_t b) { return a - b; }
static uint64_t wiz_u64_mul(uint64_t a, uint64_t b) { return a * b; }
static uint64_t wiz_u64_div(uint64_t a, uint64_t b) { return b ? a / b : 0; }
static uint64_t wiz_u64_mod(uint64_t a, uint64_t b) { return b ? a % b : a; }
static int wiz_u64_lt(uint64_t a, uint64_t b) { return a < b; }
static int wiz_u64_eq(uint64_t a, uint64_t b) { return a == b; }
static double wiz_f64_of_nat(uint64_t a) { return (double)a; }
static double wiz_f64_add(double a, double b) { return a + b; }
static double wiz_f64_sub(double a, double b) { return a - b; }
static double wiz_f64_mul(double a, double b) { return a * b; }
static double wiz_f64_div(double a, double b) { return a / b; }
static int wiz_f64_lt(double a, double b) { return a < b; }
/* ---- shortest round-trip `Float64` printing (R6) ---------------------------

   Ryu (Ulf Adams, PLDI 2018), the 64-bit `d2s` algorithm with the small lookup
   tables (`RYU_OPTIMIZE_SIZE`), ported to C99 and prefixed `wiz_ryu_`. It emits the
   shortest decimal that parses back to the same double, so `Float64.toString` is
   deterministic and round-trips: the result no longer depends on the libc's
   `%.17g` (whose last digit is unspecified and which is not shortest). The form is
   scientific (`1E0`, `-0E0`, `5E-324`, `1.7976931348623157E308`); the non-finite
   values print as `NaN`, `Infinity` and `-Infinity` (a NaN's sign bit is not part
   of its value). `-0.0` keeps its sign.

   Ported from https://github.com/ulfjack/ryu: Copyright 2018 Ulf Adams,
   licensed under the Apache License 2.0 or the Boost Software License 1.0 (the
   upstream repository carries both notices). */

#define WIZ_RYU_MANTISSA_BITS 52
#define WIZ_RYU_EXPONENT_BITS 11
#define WIZ_RYU_BIAS 1023
#define WIZ_RYU_POW5_INV_BITCOUNT 125
#define WIZ_RYU_POW5_BITCOUNT 125
#define WIZ_RYU_POW5_TABLE_SIZE 26

typedef struct { uint64_t mantissa; int32_t exponent; } wiz_ryu_fd;

static uint32_t wiz_ryu_decimal_length17(uint64_t v) {
  if (v >= 10000000000000000ull) return 17;
  if (v >= 1000000000000000ull) return 16;
  if (v >= 100000000000000ull) return 15;
  if (v >= 10000000000000ull) return 14;
  if (v >= 1000000000000ull) return 13;
  if (v >= 100000000000ull) return 12;
  if (v >= 10000000000ull) return 11;
  if (v >= 1000000000ull) return 10;
  if (v >= 100000000ull) return 9;
  if (v >= 10000000ull) return 8;
  if (v >= 1000000ull) return 7;
  if (v >= 100000ull) return 6;
  if (v >= 10000ull) return 5;
  if (v >= 1000ull) return 4;
  if (v >= 100ull) return 3;
  if (v >= 10ull) return 2;
  return 1;
}

/* ceil(log_2(5^e)), 0 <= e <= 3528 */
static int32_t wiz_ryu_pow5bits(int32_t e) {
  return (int32_t)((((uint32_t)e * 1217359u) >> 19) + 1);
}
/* floor(log_10(2^e)), 0 <= e <= 1650 */
static uint32_t wiz_ryu_log10pow2(int32_t e) {
  return ((uint32_t)e * 78913u) >> 18;
}
/* floor(log_10(5^e)), 0 <= e <= 2620 */
static uint32_t wiz_ryu_log10pow5(int32_t e) {
  return ((uint32_t)e * 732923u) >> 20;
}
static uint64_t wiz_ryu_div5(uint64_t x) { return x / 5; }
static uint64_t wiz_ryu_div10(uint64_t x) { return x / 10; }
static uint64_t wiz_ryu_div100(uint64_t x) { return x / 100; }

static uint32_t wiz_ryu_pow5factor(uint64_t value) {
  const uint64_t m_inv_5 = 14757395258967641293ull; /* 5 * m_inv_5 = 1 (mod 2^64) */
  const uint64_t n_div_5 = 3689348814741910323ull;  /* 2^64 / 5 */
  uint32_t count = 0;
  for (;;) {
    value *= m_inv_5;
    if (value > n_div_5) break;
    ++count;
  }
  return count;
}
static int wiz_ryu_multiple_of_power_of_5(uint64_t value, uint32_t p) {
  return wiz_ryu_pow5factor(value) >= p;
}
static int wiz_ryu_multiple_of_power_of_2(uint64_t value, uint32_t p) {
  return (value & ((1ull << p) - 1)) == 0;
}

/* (wasm32 uses the 64-bit-only path: no `__int128` codegen assumption for the
   playground/Wasm build) */
#if defined(__SIZEOF_INT128__) && !defined(WIZ_RYU_ONLY_64_BIT_OPS) && \
    !defined(__EMSCRIPTEN__) && !defined(__wasm__)
#define WIZ_RYU_HAS_U128 1
typedef __uint128_t wiz_ryu_u128;
static uint64_t wiz_ryu_mulshift64(uint64_t m, const uint64_t *mul, int32_t j) {
  const wiz_ryu_u128 b0 = (wiz_ryu_u128)m * mul[0];
  const wiz_ryu_u128 b2 = (wiz_ryu_u128)m * mul[1];
  return (uint64_t)(((b0 >> 64) + b2) >> (j - 64));
}
static uint64_t wiz_ryu_mulshiftall64(uint64_t m, const uint64_t *mul, int32_t j,
    uint64_t *vp, uint64_t *vm, uint32_t mmshift) {
  *vp = wiz_ryu_mulshift64(4 * m + 2, mul, j);
  *vm = wiz_ryu_mulshift64(4 * m - 1 - mmshift, mul, j);
  return wiz_ryu_mulshift64(4 * m, mul, j);
}
#else
/* the reference's 64-bit-only path: no `__int128`, no intrinsics */
static uint64_t wiz_ryu_umul128(uint64_t a, uint64_t b, uint64_t *hi) {
  const uint32_t alo = (uint32_t)a, ahi = (uint32_t)(a >> 32);
  const uint32_t blo = (uint32_t)b, bhi = (uint32_t)(b >> 32);
  const uint64_t b00 = (uint64_t)alo * blo;
  const uint64_t b01 = (uint64_t)alo * bhi;
  const uint64_t b10 = (uint64_t)ahi * blo;
  const uint64_t b11 = (uint64_t)ahi * bhi;
  const uint32_t b00lo = (uint32_t)b00, b00hi = (uint32_t)(b00 >> 32);
  const uint64_t mid1 = b10 + b00hi;
  const uint32_t mid1lo = (uint32_t)mid1, mid1hi = (uint32_t)(mid1 >> 32);
  const uint64_t mid2 = b01 + mid1lo;
  const uint32_t mid2lo = (uint32_t)mid2, mid2hi = (uint32_t)(mid2 >> 32);
  *hi = b11 + mid1hi + mid2hi;
  return ((uint64_t)mid2lo << 32) | b00lo;
}
static uint64_t wiz_ryu_shiftright128(uint64_t lo, uint64_t hi, uint32_t dist) {
  return (hi << (64 - dist)) | (lo >> dist);
}
static uint64_t wiz_ryu_mulshift64(uint64_t m, const uint64_t *mul, int32_t j) {
  uint64_t high1;
  const uint64_t low1 = wiz_ryu_umul128(m, mul[1], &high1);
  uint64_t high0;
  (void)wiz_ryu_umul128(m, mul[0], &high0);
  const uint64_t sum = high0 + low1;
  if (sum < high0) ++high1;
  return wiz_ryu_shiftright128(sum, high1, (uint32_t)(j - 64));
}
static uint64_t wiz_ryu_mulshiftall64(uint64_t m, const uint64_t *mul, int32_t j,
    uint64_t *vp, uint64_t *vm, uint32_t mmshift) {
  *vp = wiz_ryu_mulshift64(4 * m + 2, mul, j);
  *vm = wiz_ryu_mulshift64(4 * m - 1 - mmshift, mul, j);
  return wiz_ryu_mulshift64(4 * m, mul, j);
}
#endif

/* 1/5^i, scaled to 125 bits (every 26th entry), and the corrections that make the
   intermediate entries exact. Generated by Ryu's `PrintDoubleLookupTable`. */
static const uint64_t wiz_ryu_pow5_inv_split2[15][2] = {
  {                    1u, 2305843009213693952u },
  {  5955668970331000884u, 1784059615882449851u },
  {  8982663654677661702u, 1380349269358112757u },
  {  7286864317269821294u, 2135987035920910082u },
  {  7005857020398200553u, 1652639921975621497u },
  { 17965325103354776697u, 1278668206209430417u },
  {  8928596168509315048u, 1978643211784836272u },
  { 10075671573058298858u, 1530901034580419511u },
  {   597001226353042382u, 1184477304306571148u },
  {  1527430471115325346u, 1832889850782397517u },
  { 12533209867169019542u, 1418129833677084982u },
  {  5577825024675947042u, 2194449627517475473u },
  { 11006974540203867551u, 1697873161311732311u },
  { 10313493231639821582u, 1313665730009899186u },
  { 12701016819766672773u, 2032799256770390445u }
};
static const uint32_t wiz_ryu_pow5_inv_offsets[22] = {
  0x54544554, 0x04055545, 0x10041000, 0x00400414, 0x40010000, 0x41155555,
  0x00000454, 0x00010044, 0x40000000, 0x44000041, 0x50454450, 0x55550054,
  0x51655554, 0x40004000, 0x01000001, 0x00010500, 0x51515411, 0x05555554,
  0x50411500, 0x40040000, 0x05040110, 0x00000000
};
/* 5^i, scaled to 125 bits (every 26th entry), and the corrections. */
static const uint64_t wiz_ryu_pow5_split2[13][2] = {
  {                    0u, 1152921504606846976u },
  {                    0u, 1490116119384765625u },
  {  1032610780636961552u, 1925929944387235853u },
  {  7910200175544436838u, 1244603055572228341u },
  { 16941905809032713930u, 1608611746708759036u },
  { 13024893955298202172u, 2079081953128979843u },
  {  6607496772837067824u, 1343575221513417750u },
  { 17332926989895652603u, 1736530273035216783u },
  { 13037379183483547984u, 2244412773384604712u },
  {  1605989338741628675u, 1450417759929778918u },
  {  9630225068416591280u, 1874621017369538693u },
  {   665883850346957067u, 1211445438634777304u },
  { 14931890668723713708u, 1565756531257009982u }
};
static const uint32_t wiz_ryu_pow5_offsets[21] = {
  0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x40000000, 0x59695995,
  0x55545555, 0x56555515, 0x41150504, 0x40555410, 0x44555145, 0x44504540,
  0x45555550, 0x40004000, 0x96440440, 0x55565565, 0x54454045, 0x40154151,
  0x55559155, 0x51405555, 0x00000105
};
static const uint64_t wiz_ryu_pow5_table[WIZ_RYU_POW5_TABLE_SIZE] = {
  1ull, 5ull, 25ull, 125ull, 625ull, 3125ull, 15625ull, 78125ull, 390625ull,
  1953125ull, 9765625ull, 48828125ull, 244140625ull, 1220703125ull, 6103515625ull,
  30517578125ull, 152587890625ull, 762939453125ull, 3814697265625ull,
  19073486328125ull, 95367431640625ull, 476837158203125ull,
  2384185791015625ull, 11920928955078125ull, 59604644775390625ull,
  298023223876953125ull
};

#if defined(WIZ_RYU_HAS_U128)
static void wiz_ryu_compute_pow5(uint32_t i, uint64_t *result) {
  const uint32_t base = i / WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t base2 = base * WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t offset = i - base2;
  const uint64_t *mul = wiz_ryu_pow5_split2[base];
  if (offset == 0) { result[0] = mul[0]; result[1] = mul[1]; return; }
  const uint64_t m = wiz_ryu_pow5_table[offset];
  const wiz_ryu_u128 b0 = (wiz_ryu_u128)m * mul[0];
  const wiz_ryu_u128 b2 = (wiz_ryu_u128)m * mul[1];
  const uint32_t delta = (uint32_t)(wiz_ryu_pow5bits((int32_t)i) - wiz_ryu_pow5bits((int32_t)base2));
  const wiz_ryu_u128 shifted = (b0 >> delta) + (b2 << (64 - delta)) +
    ((wiz_ryu_pow5_offsets[i / 16] >> ((i % 16) << 1)) & 3);
  result[0] = (uint64_t)shifted;
  result[1] = (uint64_t)(shifted >> 64);
}
static void wiz_ryu_compute_inv_pow5(uint32_t i, uint64_t *result) {
  const uint32_t base = (i + WIZ_RYU_POW5_TABLE_SIZE - 1) / WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t base2 = base * WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t offset = base2 - i;
  const uint64_t *mul = wiz_ryu_pow5_inv_split2[base];
  if (offset == 0) { result[0] = mul[0]; result[1] = mul[1]; return; }
  const uint64_t m = wiz_ryu_pow5_table[offset];
  const wiz_ryu_u128 b0 = (wiz_ryu_u128)m * (mul[0] - 1);
  const wiz_ryu_u128 b2 = (wiz_ryu_u128)m * mul[1];
  const uint32_t delta = (uint32_t)(wiz_ryu_pow5bits((int32_t)base2) - wiz_ryu_pow5bits((int32_t)i));
  const wiz_ryu_u128 shifted = ((b0 >> delta) + (b2 << (64 - delta))) + 1 +
    ((wiz_ryu_pow5_inv_offsets[i / 16] >> ((i % 16) << 1)) & 3);
  result[0] = (uint64_t)shifted;
  result[1] = (uint64_t)(shifted >> 64);
}
#else
static void wiz_ryu_compute_pow5(uint32_t i, uint64_t *result) {
  const uint32_t base = i / WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t base2 = base * WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t offset = i - base2;
  const uint64_t *mul = wiz_ryu_pow5_split2[base];
  if (offset == 0) { result[0] = mul[0]; result[1] = mul[1]; return; }
  const uint64_t m = wiz_ryu_pow5_table[offset];
  uint64_t high1;
  const uint64_t low1 = wiz_ryu_umul128(m, mul[1], &high1);
  uint64_t high0;
  const uint64_t low0 = wiz_ryu_umul128(m, mul[0], &high0);
  const uint64_t sum = high0 + low1;
  if (sum < high0) ++high1;
  const uint32_t delta = (uint32_t)(wiz_ryu_pow5bits((int32_t)i) - wiz_ryu_pow5bits((int32_t)base2));
  result[0] = wiz_ryu_shiftright128(low0, sum, delta) +
    ((wiz_ryu_pow5_offsets[i / 16] >> ((i % 16) << 1)) & 3);
  result[1] = wiz_ryu_shiftright128(sum, high1, delta);
}
static void wiz_ryu_compute_inv_pow5(uint32_t i, uint64_t *result) {
  const uint32_t base = (i + WIZ_RYU_POW5_TABLE_SIZE - 1) / WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t base2 = base * WIZ_RYU_POW5_TABLE_SIZE;
  const uint32_t offset = base2 - i;
  const uint64_t *mul = wiz_ryu_pow5_inv_split2[base];
  if (offset == 0) { result[0] = mul[0]; result[1] = mul[1]; return; }
  const uint64_t m = wiz_ryu_pow5_table[offset];
  uint64_t high1;
  const uint64_t low1 = wiz_ryu_umul128(m, mul[1], &high1);
  uint64_t high0;
  const uint64_t low0 = wiz_ryu_umul128(m, mul[0] - 1, &high0);
  const uint64_t sum = high0 + low1;
  if (sum < high0) ++high1;
  const uint32_t delta = (uint32_t)(wiz_ryu_pow5bits((int32_t)base2) - wiz_ryu_pow5bits((int32_t)i));
  result[0] = wiz_ryu_shiftright128(low0, sum, delta) + 1 +
    ((wiz_ryu_pow5_inv_offsets[i / 16] >> ((i % 16) << 1)) & 3);
  result[1] = wiz_ryu_shiftright128(sum, high1, delta);
}
#endif

/* the shortest decimal `mantissa * 10^exponent` in the rounding interval of the
   double `ieeeMantissa * 2^...`; the port of Ryu's `d2d`. */
static wiz_ryu_fd wiz_ryu_d2d(uint64_t ieeeMantissa, uint32_t ieeeExponent) {
  int32_t e2;
  uint64_t m2;
  if (ieeeExponent == 0) {
    e2 = 1 - WIZ_RYU_BIAS - WIZ_RYU_MANTISSA_BITS - 2;
    m2 = ieeeMantissa;
  } else {
    e2 = (int32_t)ieeeExponent - WIZ_RYU_BIAS - WIZ_RYU_MANTISSA_BITS - 2;
    m2 = (1ull << WIZ_RYU_MANTISSA_BITS) | ieeeMantissa;
  }
  const int even = (m2 & 1) == 0;
  const int acceptBounds = even;
  const uint64_t mv = 4 * m2;
  const uint32_t mmShift = (ieeeMantissa != 0 || ieeeExponent <= 1) ? 1 : 0;
  uint64_t vr, vp, vm;
  int32_t e10;
  int vmIsTrailingZeros = 0, vrIsTrailingZeros = 0;
  uint64_t pow5[2];
  if (e2 >= 0) {
    const uint32_t q = wiz_ryu_log10pow2(e2) - (e2 > 3);
    e10 = (int32_t)q;
    const int32_t k = WIZ_RYU_POW5_INV_BITCOUNT + wiz_ryu_pow5bits((int32_t)q) - 1;
    const int32_t i = -e2 + (int32_t)q + k;
    wiz_ryu_compute_inv_pow5(q, pow5);
    vr = wiz_ryu_mulshiftall64(m2, pow5, i, &vp, &vm, mmShift);
    if (q <= 21) {
      const uint32_t mvMod5 = (uint32_t)mv - 5 * (uint32_t)wiz_ryu_div5(mv);
      if (mvMod5 == 0) {
        vrIsTrailingZeros = wiz_ryu_multiple_of_power_of_5(mv, q);
      } else if (acceptBounds) {
        vmIsTrailingZeros = wiz_ryu_multiple_of_power_of_5(mv - 1 - mmShift, q);
      } else {
        if (wiz_ryu_multiple_of_power_of_5(mv + 2, q)) --vp;
      }
    }
  } else {
    const uint32_t q = wiz_ryu_log10pow5(-e2) - (-e2 > 1);
    e10 = (int32_t)q + e2;
    const int32_t i = -e2 - (int32_t)q;
    const int32_t k = wiz_ryu_pow5bits(i) - WIZ_RYU_POW5_BITCOUNT;
    const int32_t j = (int32_t)q - k;
    wiz_ryu_compute_pow5((uint32_t)i, pow5);
    vr = wiz_ryu_mulshiftall64(m2, pow5, j, &vp, &vm, mmShift);
    if (q <= 1) {
      vrIsTrailingZeros = 1;
      if (acceptBounds) vmIsTrailingZeros = mmShift == 1;
      else --vp;
    } else if (q < 63) {
      vrIsTrailingZeros = wiz_ryu_multiple_of_power_of_2(mv, q);
    }
  }
  int32_t removed = 0;
  uint8_t lastRemovedDigit = 0;
  uint64_t output;
  if (vmIsTrailingZeros || vrIsTrailingZeros) {
    for (;;) {
      const uint64_t vpDiv10 = wiz_ryu_div10(vp);
      const uint64_t vmDiv10 = wiz_ryu_div10(vm);
      if (vpDiv10 <= vmDiv10) break;
      const uint32_t vmMod10 = (uint32_t)vm - 10 * (uint32_t)vmDiv10;
      const uint64_t vrDiv10 = wiz_ryu_div10(vr);
      const uint32_t vrMod10 = (uint32_t)vr - 10 * (uint32_t)vrDiv10;
      vmIsTrailingZeros &= vmMod10 == 0;
      vrIsTrailingZeros &= lastRemovedDigit == 0;
      lastRemovedDigit = (uint8_t)vrMod10;
      vr = vrDiv10;
      vp = vpDiv10;
      vm = vmDiv10;
      ++removed;
    }
    if (vmIsTrailingZeros) {
      for (;;) {
        const uint64_t vmDiv10 = wiz_ryu_div10(vm);
        const uint32_t vmMod10 = (uint32_t)vm - 10 * (uint32_t)vmDiv10;
        if (vmMod10 != 0) break;
        const uint64_t vpDiv10 = wiz_ryu_div10(vp);
        const uint64_t vrDiv10 = wiz_ryu_div10(vr);
        const uint32_t vrMod10 = (uint32_t)vr - 10 * (uint32_t)vrDiv10;
        vrIsTrailingZeros &= lastRemovedDigit == 0;
        lastRemovedDigit = (uint8_t)vrMod10;
        vr = vrDiv10;
        vp = vpDiv10;
        vm = vmDiv10;
        ++removed;
      }
    }
    if (vrIsTrailingZeros && lastRemovedDigit == 5 && vr % 2 == 0) {
      lastRemovedDigit = 4;
    }
    output = vr + ((vr == vm && (!acceptBounds || !vmIsTrailingZeros)) || lastRemovedDigit >= 5);
  } else {
    int roundUp = 0;
    const uint64_t vpDiv100 = wiz_ryu_div100(vp);
    const uint64_t vmDiv100 = wiz_ryu_div100(vm);
    if (vpDiv100 > vmDiv100) {
      const uint64_t vrDiv100 = wiz_ryu_div100(vr);
      const uint32_t vrMod100 = (uint32_t)vr - 100 * (uint32_t)vrDiv100;
      roundUp = vrMod100 >= 50;
      vr = vrDiv100;
      vp = vpDiv100;
      vm = vmDiv100;
      removed += 2;
    }
    for (;;) {
      const uint64_t vpDiv10 = wiz_ryu_div10(vp);
      const uint64_t vmDiv10 = wiz_ryu_div10(vm);
      if (vpDiv10 <= vmDiv10) break;
      const uint64_t vrDiv10 = wiz_ryu_div10(vr);
      const uint32_t vrMod10 = (uint32_t)vr - 10 * (uint32_t)vrDiv10;
      roundUp = vrMod10 >= 5;
      vr = vrDiv10;
      vp = vpDiv10;
      vm = vmDiv10;
      ++removed;
    }
    output = vr + (vr == vm || roundUp);
  }
  wiz_ryu_fd fd;
  fd.mantissa = output;
  fd.exponent = e10 + removed;
  return fd;
}

/* the small-integer fast path: an integral double below 2^53 has an exact decimal
   value; trailing zeros move into the exponent for the scientific form. */
static int wiz_ryu_d2d_small_int(uint64_t ieeeMantissa, uint32_t ieeeExponent, wiz_ryu_fd *v) {
  const uint64_t m2 = (1ull << WIZ_RYU_MANTISSA_BITS) | ieeeMantissa;
  const int32_t e2 = (int32_t)ieeeExponent - WIZ_RYU_BIAS - WIZ_RYU_MANTISSA_BITS;
  if (e2 > 0 || e2 < -52) return 0;
  const uint64_t mask = (1ull << -e2) - 1;
  if ((m2 & mask) != 0) return 0;
  v->mantissa = m2 >> -e2;
  v->exponent = 0;
  return 1;
}

/* `d.dddE±x` (or `dE±x`) from the decimal `mantissa * 10^exponent`. */
static int wiz_ryu_to_chars(wiz_ryu_fd v, int sign, char *result) {
  int index = 0;
  if (sign) result[index++] = '-';
  uint64_t output = v.mantissa;
  const uint32_t olength = wiz_ryu_decimal_length17(output);
  char digits[20];
  uint32_t i = 0;
  do {
    digits[i++] = (char)('0' + (output % 10));
    output /= 10;
  } while (output != 0);
  /* `digits` is least-significant first; the first printed digit is the leading one */
  for (uint32_t d = 0; d < olength; ++d) {
    result[index++] = digits[olength - 1 - d];
    if (d == 0 && olength > 1) result[index++] = '.';
  }
  result[index++] = 'E';
  int32_t exp = v.exponent + (int32_t)olength - 1;
  if (exp < 0) { result[index++] = '-'; exp = -exp; }
  if (exp >= 100) {
    result[index++] = (char)('0' + exp / 100);
    result[index++] = (char)('0' + (exp / 10) % 10);
    result[index++] = (char)('0' + exp % 10);
  } else if (exp >= 10) {
    result[index++] = (char)('0' + exp / 10);
    result[index++] = (char)('0' + exp % 10);
  } else {
    result[index++] = (char)('0' + exp);
  }
  return index;
}

/* NaN (sign ignored: not part of the value), ±Infinity, ±0. `mantissa` is the full
   52-bit field: truncating it to `int` would turn the default NaN 0x7ff8_0000_0000_0000
   (low 32 bits zero) into an infinity. */
static int wiz_ryu_special(char *result, int sign, int exponent, uint64_t mantissa) {
  if (mantissa) { memcpy(result, "NaN", 3); return 3; }
  int i = 0;
  if (sign) result[i++] = '-';
  if (exponent) { memcpy(result + i, "Infinity", 8); return i + 8; }
  memcpy(result + i, "0E0", 3);
  return i + 3;
}

/* The shortest round-tripping text for `f` (no terminator); returns its length. */
static int wiz_ryu_d2s(double f, char *result) {
  uint64_t bits;
  memcpy(&bits, &f, sizeof bits);
  const int sign = (int)((bits >> (WIZ_RYU_MANTISSA_BITS + WIZ_RYU_EXPONENT_BITS)) & 1);
  const uint64_t ieeeMantissa = bits & ((1ull << WIZ_RYU_MANTISSA_BITS) - 1);
  const uint32_t ieeeExponent =
    (uint32_t)((bits >> WIZ_RYU_MANTISSA_BITS) & ((1u << WIZ_RYU_EXPONENT_BITS) - 1));
  if (ieeeExponent == ((1u << WIZ_RYU_EXPONENT_BITS) - 1u) ||
      (ieeeExponent == 0 && ieeeMantissa == 0)) {
    return wiz_ryu_special(result, sign, (int)ieeeExponent, ieeeMantissa);
  }
  wiz_ryu_fd v;
  if (wiz_ryu_d2d_small_int(ieeeMantissa, ieeeExponent, &v)) {
    for (;;) {
      const uint64_t q = v.mantissa / 10;
      if (v.mantissa != 10 * q) break;
      v.mantissa = q;
      ++v.exponent;
    }
  } else {
    v = wiz_ryu_d2d(ieeeMantissa, ieeeExponent);
  }
  return wiz_ryu_to_chars(v, sign, result);
}

static const char *wiz_f64_show(double a) {
  static __thread char buf[40];
  int n = wiz_ryu_d2s(a, buf);
  buf[n] = 0;
  return buf;
}

/* (P2) The step budget of a proof's read-back in the self-hosted toolchain (selfhost/Kernel.wiz,
   `forceProof`; `Budget` in Wiz/Core/Term.lean is the Lean frontend's; as in runtime/wiz.c): a counter behind a
   pure interface, as in Lean. `start` begins a budget of `steps` closure instantiations
   (1: it did; 0: one is already running, the caller counts on it), `tick` takes one step
   (1, or 0 once it ran out; always 1 when no budget runs), `end` stops it (1: it did not
   run out). Only the read-back of a suspended proof starts one, so the kernel's own
   evaluation never finds one running. */
static int wiz_proof_on = 0;
static uint64_t wiz_proof_left = 0;
static int wiz_proof_start(uint64_t steps) { if (wiz_proof_on) return 0; wiz_proof_on = 1; wiz_proof_left = steps + 1; return 1; }
static int wiz_proof_tick(uint64_t x) { (void)x; if (!wiz_proof_on) return 1; if (wiz_proof_left <= 1) { wiz_proof_left = 0; return 0; } wiz_proof_left--; return 1; }
static int wiz_proof_end(uint64_t x) { (void)x; wiz_proof_on = 0; return wiz_proof_left > 0; }
/* the kernel evaluator's per-command budget (see `kernelSteps` in Frontend.wiz): one
   tick per structural elimination, a counter of its own (as in runtime/rt_data.inc) */
static int wiz_kernel_on = 0;
static uint64_t wiz_kernel_left = 0;
static int wiz_kernel_start(uint64_t steps) { if (wiz_kernel_on) return 0; wiz_kernel_on = 1; wiz_kernel_left = steps + 1; return 1; }
static int wiz_kernel_tick(uint64_t x) { (void)x; if (!wiz_kernel_on) return 1; if (wiz_kernel_left <= 1) { wiz_kernel_left = 0; return 0; } wiz_kernel_left--; return 1; }
static int wiz_kernel_end(uint64_t x) { (void)x; wiz_kernel_on = 0; return wiz_kernel_left > 0; }
/* (21s) the runtime's set-up, once: by `rt_start`, or by the first exported function a C
   program calls (a library has no `main`) */
static int rt_ready;
static void rt_ensure(void) {
  if (rt_ready) return;
  rt_ready = 1;
#ifdef WIZ_RC
  rt_nulInit();
#else
  GC_INIT();
  /* collect less often: the heap of a compiler is mostly live (20% faster) */
  GC_set_free_space_divisor(1);
#endif
}

/* (21s) Handles, as in `runtime/wiz.c` (stage 9g): C owns the reference to a Wiz value it
   gets (from an export, or a `Callback`'s context), `wiz_retain` makes one more and
   `wiz_release` gives one back. `wiz_live_objects` counts the objects alive, for leak
   checks in C tests: under reference counting, those allocated and not freed, less what
   the constants' roots reach; under the collector nothing is counted (0). */
#ifdef WIZ_RC
static int rt_isNul(Obj *o) { return (void *)o >= (void *)rt_nul && (void *)o < (void *)(rt_nul + RT_NNUL); }
/* a set of objects (open addressing), and a stack of objects to visit */
static Obj **rt_seenT; static size_t rt_seenCap, rt_seenN;
static Obj **rt_todo; static size_t rt_todoN, rt_todoCap;
static int rt_seenAdd(Obj *o) {
  if (2 * (rt_seenN + 1) > rt_seenCap) {
    size_t oc = rt_seenCap; Obj **old = rt_seenT;
    rt_seenCap = oc ? 2 * oc : 1024;
    rt_seenT = (Obj **)calloc(rt_seenCap, sizeof(Obj *));
    if (!rt_seenT) die("out of memory");
    rt_seenN = 0;
    for (size_t i = 0; i < oc; i++) if (old[i]) (void)rt_seenAdd(old[i]);
    free(old);
  }
  size_t h = ((uintptr_t)o >> 4) * 11400714819323198485ull & (rt_seenCap - 1);
  while (rt_seenT[h]) { if (rt_seenT[h] == o) return 0; h = (h + 1) & (rt_seenCap - 1); }
  rt_seenT[h] = o; rt_seenN++;
  return 1;
}
static void rt_visit(V v) {
  if (!v || ISBOX(v)) return;
  if (rt_todoN == rt_todoCap) {
    rt_todoCap = rt_todoCap ? 2 * rt_todoCap : 256;
    rt_todo = (Obj **)realloc(rt_todo, rt_todoCap * sizeof(Obj *));
    if (!rt_todo) die("out of memory");
  }
  rt_todo[rt_todoN++] = OBJ(v);
}
/* the objects the roots reach: the program's constants, counted in `rt_live` but not
   leaks (the C tests' `wiz_live_objects` asks for what is alive otherwise) */
static size_t rt_rooted(void) {
  size_t n = 0;
  rt_seenN = 0; rt_todoN = 0;
  if (rt_seenT) memset(rt_seenT, 0, rt_seenCap * sizeof(Obj *));
  for (size_t i = 0; i < rt_nroots; i++) rt_visit(*rt_roots[i]);
  while (rt_todoN) {
    Obj *x = rt_todo[--rt_todoN];
    if (rt_isNul(x) || !rt_seenAdd(x)) continue;
    n++;
    uint32_t t = TAG(x);
    /* (the children, as `rt_drain` releases them) */
    if (t < T_CLO || t == T_HYP) { for (uint32_t i = 0; i < SIZE(x); i++) rt_visit(x->f[i]); }
    else if (t == T_CLO) {
      Clo *c = (Clo *)x;
      for (uint32_t i = 0; i < SIZE(c); i++) rt_visit(c->env[i]);
    } else if (t == T_THUNK) {
      Thunk *th = (Thunk *)x;
      rt_visit(th->fn ? th->fn : th->val);
    } else if (t == T_ARR) {
      Arr *a = (Arr *)x;
      for (size_t i = 0; i < a->len; i++) rt_visit(a->data[i]);
    } else if (t == T_MAP) {
      Map *m = (Map *)x;
      for (size_t i = 0; i < m->cap; i++) if (m->keys[i]) { rt_visit(m->keys[i]); rt_visit(m->vals[i]); }
    }
  }
  return n;
}
void wiz_release(void *v) { dec((V)v); }
void wiz_retain(void *v) { inc((V)v); }
long wiz_live_objects(void) { return (long)((int64_t)rt_live + rt_live_exited - (int64_t)rt_rooted()); }
#else
void wiz_release(void *v) { (void)v; }
void wiz_retain(void *v) { (void)v; }
long wiz_live_objects(void) { return 0; }
#endif

/* The driver's whole-file write (`selfhost/Cli.wiz`: the cache entries and `-o`): 0 or
   1. The same interface as the Lean runtime's `wiz_sys_write_file` (`runtime/wiz.c`), so
   the generated driver builds with either runtime. */
uint64_t wiz_sys_write_file(const char *p, const char *s, int append) {
  FILE *f = fopen(p, append ? "ab" : "wb");
  if (!f) return 1;
  size_t n = strlen(s);
  int ok = fwrite(s, 1, n, f) == n;
  if (fclose(f) != 0) ok = 0;
  return ok ? 0 : 1;
}

/* The driver's `$HOME` (`selfhost/Cli.wiz`: the default cache directory): the same
   interface as the Lean runtime's `wiz_sys_getenv` (`runtime/rt_sys.inc`), which is ""
   for a variable that is not set. The result is static (or the environment's), so the
   caller copies it (`rt_out_str`). */
const char *wiz_sys_getenv(const char *k) {
  const char *v = getenv(k);
  return v ? v : "";
}

/* The driver's `--cache-prune` (`selfhost/Cli.wiz`): the host runtime's directory,
   stat, unlink and wall-clock leaves (`runtime/rt_sys.inc`), in this runtime's value
   representation. A stat result is `[kind, size, mtime seconds, mtime nanoseconds,
   mode]` (`kind`: 0 file, 1 directory, 2 link, 3 other), or `nil` with the error. */
uint64_t wiz_sys_clock_ns(uint64_t which) {
  struct timespec t;
  clock_gettime(which == 0 ? CLOCK_MONOTONIC : CLOCK_REALTIME, &t);
  return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

V wiz_sys_stat(const char *p, int follow) {
  struct stat st;
  if ((follow ? stat(p, &st) : lstat(p, &st)) < 0) return nilv();
  uint64_t kind = S_ISREG(st.st_mode) ? 0 : S_ISDIR(st.st_mode) ? 1 : S_ISLNK(st.st_mode) ? 2 : 3;
  V l = nilv();
  l = consv(rt_out_nat((uint64_t)(st.st_mode & 07777)), l);
  l = consv(rt_out_nat((uint64_t)st.st_mtim.tv_nsec), l);
  l = consv(rt_out_nat((uint64_t)st.st_mtim.tv_sec), l);
  l = consv(rt_out_nat((uint64_t)st.st_size), l);
  l = consv(rt_out_nat(kind), l);
  return l;
}

/* the names in a directory (without . and ..), sorted, as `wiz_sys_list_dir` */
V wiz_sys_list_dir(const char *p) {
  DIR *d = opendir(p);
  if (!d) return nilv();
  size_t n = 0, cap = 16;
  char **v = (char **)malloc(cap * sizeof(char *));
  if (!v) { closedir(d); return nilv(); }
  struct dirent *e;
  while ((e = readdir(d))) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    if (n == cap) {
      cap *= 2;
      char **nv = (char **)realloc(v, cap * sizeof(char *));
      if (!nv) break;
      v = nv;
    }
    char *name = strdup(e->d_name);
    if (!name) break;
    v[n++] = name;
  }
  closedir(d);
  /* (insertion sort: the host sorts too, so two runs see one order) */
  for (size_t i = 1; i < n; i++) {
    char *x = v[i];
    size_t j = i;
    while (j > 0 && strcmp(v[j - 1], x) > 0) { v[j] = v[j - 1]; j--; }
    v[j] = x;
  }
  V l = nilv();
  for (size_t i = n; i > 0; i--) { l = consv(rt_out_str(v[i - 1]), l); free(v[i - 1]); }
  free(v);
  return l;
}

uint64_t wiz_sys_unlink(const char *p) {
  return unlink(p) < 0 ? (uint64_t)errno : 0;
}

/* the program needs a big stack (deep recursion): raise the limit and start again (a
   thread with a big stack would do, but the collector's stopping of the world lost
   its signals) */
static void rt_start(char **argv) {
  rt_argv = argv;
  for (rt_argc = 0; argv[rt_argc]; rt_argc++) ;
  struct rlimit r;
  rlim_t want = (rlim_t)8 << 30;
  if (getrlimit(RLIMIT_STACK, &r) == 0 && r.rlim_cur != RLIM_INFINITY && r.rlim_cur < want && !getenv("WIZ_STACK_SET")) {
    r.rlim_cur = (r.rlim_max == RLIM_INFINITY || r.rlim_max >= want) ? want : r.rlim_max;
    if (setrlimit(RLIMIT_STACK, &r) == 0) { setenv("WIZ_STACK_SET", "1", 1); execv("/proc/self/exe", argv); }
  }
  rt_ensure();
}
