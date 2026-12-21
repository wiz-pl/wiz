/* The shared interface of the self-hosted C runtime (`selfhost/rt.c`).

   Generated programs are split into one C translation unit per Wiz module plus a
   support unit (the runtime, foreign glue and `main`). Module units include this
   header for the value representation and the runtime entry points they call; the
   runtime's own functions are defined once, in the support unit (`rt.c`). */
#ifndef WIZ_RT_H
#define WIZ_RT_H

#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif
#include <stddef.h>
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
#include <alloca.h>
#include <gmp.h>

typedef uintptr_t V;
#define BOX(n) ((((V)(n)) << 1) | 1)
#define ISBOX(v) (((v) & 1) != 0)
#define UNBOX(v) ((v) >> 1)

/* runtime/wiz.c's `WIZ_TAG_*`; `T_HYP` is the self-hosted compiler's own */
enum { T_CLO = 0xFFFF0000u, T_BIG = 0xFFFF0001u, T_RAW = 0xFFFF0002u,
       T_EXT = 0xFFFF0003u, T_BYTES = 0xFFFF0004u, T_ARR = 0xFFFF0005u,
       T_STR = 0xFFFF0006u, T_MAP = 0xFFFF0007u, T_THUNK = 0xFFFF0008u,
       T_WARRAY = 0xFFFF0009u, T_WMAP = 0xFFFF000Au, T_ITAB = 0xFFFF000Bu };
enum { T_HYP = 0xFFFF000Cu }; /* self-hosted only: a suspension of `ind` */

typedef struct { int64_t rc; uint32_t tag, size; } VHdr;
#define TAG(o) ((o)->h.tag)
#define SIZE(o) ((o)->h.size)
#define RC(o) ((o)->h.rc)

typedef struct { VHdr h; V f[]; } Obj;
typedef V (*Fn)(V *a);
typedef struct { VHdr h; Fn fn; uint32_t arity; V args[]; } Clo;
typedef struct { VHdr h; V fn; V val; } Thunk;
typedef struct { VHdr h; void *ptr; void (*fin)(void *); } Ext;
typedef struct { VHdr h; size_t len; char data[]; } Str;
typedef struct Arr { VHdr h; size_t len, cap; V *data; } Arr;
typedef struct Map { VHdr h; size_t count, cap; V *keys; V *vals; } Map;
typedef struct { VHdr h; mpz_t z; } wiz_big;

/* the layouts above are `wiz_hdr`, `wiz_ctor`, `wiz_clo`, `wiz_thunk`, `wiz_ext`,
   `wiz_str`, `wiz_array` and `wiz_map` in `runtime/wiz_rt.h`; these checks fail if one
   drifts */
_Static_assert(sizeof(VHdr) == 16 && offsetof(VHdr, tag) == 8 && offsetof(VHdr, size) == 12, "VHdr != wiz_hdr");
_Static_assert(sizeof(Obj) == 16 && offsetof(Obj, f) == 16, "Obj != wiz_ctor");
_Static_assert(sizeof(Clo) == 32 && offsetof(Clo, args) == 32, "Clo != wiz_clo");
_Static_assert(sizeof(Thunk) == 32, "Thunk != wiz_thunk");
_Static_assert(sizeof(Ext) == 32, "Ext != wiz_ext");
_Static_assert(sizeof(Str) == 24 && offsetof(Str, len) == 16, "Str != wiz_str");
_Static_assert(sizeof(Arr) == 40 && offsetof(Arr, len) == 16 && offsetof(Arr, data) == 32, "Arr != wiz_array");
_Static_assert(sizeof(Map) == 48 && offsetof(Map, count) == 16 && offsetof(Map, vals) == 40, "Map != wiz_map");

#define OBJ(v) ((Obj *)((v) & ~(V)0xE))
#define OFF(v) ((unsigned)(((v) >> 1) & 7))
#define WIZ_RC(h) ((h)->rc)

void rt_free(Obj *o);

/* the reference-count operations: small enough to inline into every unit */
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
static inline void wiz_inc(V v) { inc(v); }
static inline void wiz_dec(V v) { dec(v); }
static inline uint32_t tagof(V v) { return ISBOX(v) ? (uint32_t)UNBOX(v) : TAG(OBJ(v)); }
static inline void copyV(V *d, const V *s, uint32_t n) { for (uint32_t i = 0; i < n; i++) d[i] = s[i]; }

/* runtime entry points the generated module units call */
V unreach(void);
V mkobj(uint32_t t, uint32_t n, V *fs);
V mkclo(Fn fn, uint32_t n, V *env);
V mkfun(Fn f, uint32_t arity, uint32_t n, V *args);
V ap(V f, V a);
V apn(V f, uint32_t n, V *args);
V fld(V o, int i);
V pair(V a, V b);
V boolv(int b);
V nul(uint32_t k);
V wstr(const char *s, size_t n);
V wcodes(const uint32_t *cps, size_t k);
V prodv(V a, V b);
V native(Fn f, int arity);
V mkthunk(Fn f, uint32_t nc, V *caps);
V rt_caf(V *slot, V (*build)(void));
V rt_peek(V *slot);
void rt_caf_lock(void);
void rt_caf_unlock(void);
void rt_mark_mt(V v);
void rt_root(V *p);
void rt_finish(void);
void rt_start(char **argv);
void rt_ensure(void);
V reset(V x, uint32_t n);
V resetTakeU(V x, uint32_t n, V r);
V resetTake(V x, uint32_t n, V r);
void dropTake(V x, V r);
V reuseobj(V w, uint32_t t, uint32_t n, V *fs);
void rt_drop(V v);
void rt_dup(V v);

V p_unreachable(void);
V p_natSucc(V n);
V p_natUnpack(V n);
V p_natPack(V p);
V p_ind(V nat, V D, V m, V i, V x);
V p_indv(V nat, V D, V m, V i, V x);
V p_hypAt(V vw, V jj);
V p_memo(V f);

uint64_t rt_in_nat(V v);
V rt_out_nat(uint64_t n);
uint64_t rt_in_u64(V v);
V rt_out_u64(uint64_t b);
double rt_in_f64(V v);
V rt_out_f64(double d);
int rt_in_bool(V v);
char *rt_in_str(V v);
void rt_free_cstr(char *s);
V rt_out_str(const char *s);
char *rt_export_str(V v);
void *rt_in_ptr(V v);
V rt_out_ptr(void *p, void (*fin)(void *));
V rt_bytes_new(const void *p, size_t n);

V wiz_nat_lit(const char *digits);

/* handles, as `runtime/wiz_rt.h` for C embedders */
void wiz_release(void *v);
void wiz_retain(void *v);
long wiz_live_objects(void);

/* the runtime's native closures (the names `selfhost/Natives.wiz` lists) */
V get_Nat_46_zero(void);
V get_Bytes_46_empty(void);
V get_Nat_46_succ(void);
V get_Nat_46_pred(void);
V get_Nat_46_add(void);
V get_Nat_46_sub(void);
V get_Nat_46_mul(void);
V get_Nat_46_beq(void);
V get_Nat_46_blt(void);
V get_Nat_46_lt(void);
V get_Nat_46_le(void);
V get_Nat_46_div(void);
V get_Nat_46_mod(void);
V get_Nat_46_pow(void);
V get_Nat_46_land(void);
V get_Nat_46_lor(void);
V get_Nat_46_xor(void);
V get_Nat_46_shiftLeft(void);
V get_Nat_46_shiftRight(void);
V get_Nat_46_log2(void);
V get_IO_46_Nat_46_toString(void);
V get_IO_46_argCount(void);
V get_IO_46_arg(void);
V get_Process_46_exit(void);
V get_IO_46_println(void);
V get_IO_46_print(void);
V get_IO_46_ePrintln(void);
V get_IO_46_readFile(void);
V get_memo(void);
V get_Std_46_Str_46_ofString(void);
V get_Std_46_Array_46_empty(void);
V get_Std_46_Array_46_size(void);
V get_Std_46_Array_46_getD(void);
V get_Std_46_Array_46_push(void);
V get_Std_46_Array_46_set(void);
V get_Std_46_StrMap_46_empty(void);
V get_Std_46_StrMap_46_insert(void);
V get_Std_46_StrMap_46_findD(void);
V get_Std_46_StrMap_46_size(void);
V get_IO_46_Bytes_46_push(void);
V get_IO_46_Bytes_46_size(void);
V get_IO_46_Bytes_46_get(void);
V get_IO_46_Bytes_46_ofString(void);
V get_IO_46_Bytes_46_toString(void);
V get_IO_46_Bytes_46_slice(void);
V get_IO_46_Bytes_46_append(void);
V get_IO_46_Bytes_46_eq(void);

#endif
