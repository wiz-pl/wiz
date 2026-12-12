/* The Wiz runtime (stage 8b), included at the top of every generated C file.

   A value is a machine word. If its lowest bit is 1 it is a **scalar** (a small
   number, a tag, or ◾) holding `v >> 1`; otherwise it points to an **object**: a
   header (reference count, tag, number of fields) and the fields. Closures and big
   numbers (GMP) are objects with reserved tags. Reference counts follow the IR's
   `dup`/`drop` (Perceus): every function owns its arguments.

   Threads (stage 25a): a count rc > 0 belongs to one thread, rc < 0 is an object shared
   between threads (its count is -rc, changed atomically), rc == 0 is immortal. See
   `wiz_mark_mt` for the transfer rule. */

/* Emscripten without -pthread has no threads: build the one-thread runtime (see
   WIZ_NO_THREADS in rt_core.inc) even when the define is not passed. */
#if defined(__EMSCRIPTEN__) && !defined(__EMSCRIPTEN_PTHREADS__) && !defined(WIZ_NO_THREADS)
#define WIZ_NO_THREADS 1
#endif

/* POSIX.1-2008 and the usual extensions, for the system interfaces (9h) */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <alloca.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

typedef uintptr_t wiz_val;

/* Generated C includes this file, so everything is `static`. For the LLVM backend it
   is compiled on its own with -DWIZ_API= so the functions are exported. */
#ifndef WIZ_API
#define WIZ_API static
#endif

#define WIZ_BOX(n) ((((wiz_val)(n)) << 1) | 1)
#define WIZ_UNBOX(v) ((v) >> 1)
#define WIZ_IS_SCALAR(v) ((v) & 1)
#define WIZ_MAX_SMALL (((uintptr_t)1 << 62) - 1)

enum { WIZ_TAG_FIRST_SPECIAL = 0xFFFF0000u, WIZ_TAG_CLO = 0xFFFF0000u, WIZ_TAG_BIG = 0xFFFF0001u, WIZ_TAG_RAW = 0xFFFF0002u,
       WIZ_TAG_EXT = 0xFFFF0003u, WIZ_TAG_BYTES = 0xFFFF0004u, WIZ_TAG_ARRAY = 0xFFFF0005u,
       WIZ_TAG_STR = 0xFFFF0006u, WIZ_TAG_MAP = 0xFFFF0007u, WIZ_TAG_THUNK = 0xFFFF0008u,
       WIZ_TAG_WARRAY = 0xFFFF0009u, WIZ_TAG_WMAP = 0xFFFF000Au, WIZ_TAG_ITAB = 0xFFFF000Bu };


typedef struct {
  int64_t rc;
  uint32_t tag;
  uint32_t size;
} wiz_hdr;

typedef wiz_val (*wiz_boxed_fn)(wiz_val *);

typedef struct {
  wiz_hdr h;
  wiz_val fields[];
} wiz_ctor;

typedef struct {
  wiz_hdr h; /* size = number of captured arguments */
  wiz_boxed_fn fn;
  uint32_t arity;
  wiz_val args[];
} wiz_clo;

typedef struct {
  wiz_hdr h;
  mpz_t z;
} wiz_big;

/* a memoised suspension (`memo f`): applied like a closure, it runs `f` once and keeps
   the result; `fn` is 0 once it has */
typedef struct {
  wiz_hdr h;
  wiz_val fn;
  wiz_val val;
} wiz_thunk;

/* a foreign pointer, with the function that releases it (or NULL) */
typedef struct {
  wiz_hdr h;
  void *ptr;
  void (*fin)(void *);
} wiz_ext;

/* a byte buffer */
typedef struct {
  wiz_hdr h;
  size_t len, cap;
  unsigned char *data;
} wiz_bytes;

/* an array of Wiz values */
typedef struct {
  wiz_hdr h;
  size_t len, cap;
  wiz_val *data;
} wiz_array;

/* UTF-8 text (immutable) */
typedef struct {
  wiz_hdr h;
  size_t len; /* bytes */
  char data[];
} wiz_str;

/* a hash map from text to Wiz values (open addressing) */
typedef struct {
  wiz_hdr h;
  size_t count, cap;
  wiz_val *keys; /* Str objects, or 0 for empty */
  wiz_val *vals;
} wiz_map;

/* an unboxed array of machine words (lib/WordArray.wiz): `len` elements of `width`
   bytes (1, 4 or 8) at `data`, contiguous, as C would have them */
typedef struct {
  wiz_hdr h;
  size_t len, cap;
  uint32_t width;
  void *data;
} wiz_warray;

/* a hash map from 64-bit words to Wiz values (lib/WordMap.wiz): open addressing,
   linear probing, deletion by backward shift; an empty slot has vals[i] == 0 (no Wiz
   value is 0: a scalar has bit 0 set, an object is a pointer) */
typedef struct {
  wiz_hdr h;
  size_t count, cap; /* cap: a power of two */
  uint64_t *keys;
  wiz_val *vals;
} wiz_wmap;

/* an intern table (lib/Intern.wiz): the strings by id (`String` values, owned), and a
   hash index from a string to its id + 1 (0: an empty slot) */
typedef struct {
  wiz_hdr h;
  size_t count, scap; /* ids in use; room in strs/hashes */
  size_t cap;         /* slots in the index: a power of two */
  wiz_val *strs;
  uint64_t *hashes;
  uint32_t *slots;
} wiz_itab;
/* ---- declarations for embedders ----
   Everything from this line on is left out of every generated C file: the runtime is
   embedded inline as before, and `runtime/WizRuntime.lean` keeps only the text above
   this line (so the generated C is byte-identical to the old `runtime/wiz.c`). The
   prototypes below are for a translation unit that includes this header instead of
   pasting the runtime: `scripts/test-runtime.sh` compiles them against the parts, and
   they are the start of the ABI of a planned object mode (generated C that includes
   this header and links a prebuilt runtime object; not implemented). There is no
   include guard yet, on purpose: one before this marker would change the generated
   bytes. The object mode will add it together with the `#include` that needs it. */
WIZ_API wiz_val wiz_ctor_new(uint32_t tag, uint32_t n);
WIZ_API void wiz_inc(wiz_val v);
WIZ_API void wiz_dec(wiz_val v);
WIZ_API wiz_val wiz_caf_init(wiz_val *slot, wiz_val(*build)(void));
WIZ_API uint32_t wiz_tag(wiz_val v);
WIZ_API wiz_val wiz_nat_lit(const char *digits);
WIZ_API wiz_val wiz_nat_add(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_sub(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_mul(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_succ(wiz_val a);
WIZ_API wiz_val wiz_nat_pred(wiz_val a);
WIZ_API wiz_val wiz_nat_beq(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_blt(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_div(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_mod(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_land(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_lor(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_xor(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_nat_shiftLeft(wiz_val a, wiz_val n);
WIZ_API wiz_val wiz_nat_shiftRight(wiz_val a, wiz_val n);
WIZ_API wiz_val wiz_nat_pow(wiz_val b, wiz_val e);
WIZ_API wiz_val wiz_nat_log2(wiz_val a);
WIZ_API wiz_val wiz_tag_of(wiz_val v);
WIZ_API wiz_val wiz_nat_tag(wiz_val v);
WIZ_API wiz_val wiz_field_at(wiz_val v, wiz_val n);
WIZ_API wiz_val wiz_mk_obj(wiz_val t, wiz_val l);
WIZ_API wiz_val wiz_proj(wiz_val v, uint32_t i);
WIZ_API wiz_val wiz_lazy_tag(wiz_val v);
WIZ_API wiz_val wiz_lazy_set(wiz_val x, wiz_val p);
WIZ_API wiz_val wiz_clo_new(wiz_boxed_fn fn, uint32_t arity, uint32_t n, wiz_val *args);
WIZ_API wiz_val wiz_memo(wiz_val ty, wiz_val f);
WIZ_API wiz_val wiz_apply(wiz_val f, uint32_t n, wiz_val *args);
WIZ_API wiz_val wiz_reset(wiz_val x);
WIZ_API wiz_val wiz_drop_moved(wiz_val x, wiz_val mask);
WIZ_API wiz_val wiz_reuse(wiz_val tok, uint32_t tag, uint32_t n);
WIZ_API void wiz_unreachable(void);
WIZ_API wiz_val wiz_raw_box(uint64_t bits);
WIZ_API uint64_t wiz_in_u64(wiz_val v);
WIZ_API wiz_val wiz_out_u64(uint64_t b);
WIZ_API double wiz_in_f64(wiz_val v);
WIZ_API wiz_val wiz_out_f64(double d);
WIZ_API uint64_t wiz_in_nat(wiz_val v);
WIZ_API wiz_val wiz_out_nat(uint64_t n);
WIZ_API wiz_val wiz_word_of_bits(wiz_val n);
WIZ_API wiz_val wiz_word_to_bits(wiz_val v);
WIZ_API wiz_val wiz_word_add(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_sub(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_mul(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_udiv(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_umod(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_sdiv(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_srem(uint64_t w, wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_and(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_or(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_xor(wiz_val a, wiz_val b);
WIZ_API int wiz_word_slt(uint64_t width, wiz_val a, wiz_val b);
WIZ_API int wiz_word_sle(uint64_t width, wiz_val a, wiz_val b);
WIZ_API int wiz_word_eq(wiz_val a, wiz_val b);
WIZ_API int wiz_word_ult(wiz_val a, wiz_val b);
WIZ_API int wiz_word_ule(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_word_not(uint64_t w, wiz_val a);
WIZ_API wiz_val wiz_word_shl(uint64_t w, wiz_val a, wiz_val k);
WIZ_API wiz_val wiz_word_ashr(uint64_t w, wiz_val a, wiz_val k);
WIZ_API wiz_val wiz_word_lshr(wiz_val a, wiz_val k);
WIZ_API int wiz_word_bit(wiz_val a, wiz_val i);
WIZ_API int wiz_word_msb(uint64_t w, wiz_val a);
WIZ_API wiz_val wiz_word_of_nat(uint64_t w, wiz_val n);
WIZ_API wiz_val wiz_word_of_neg(uint64_t w, wiz_val n);
WIZ_API wiz_val wiz_word_cast(wiz_val a);
WIZ_API wiz_val wiz_word_zext(uint64_t v, wiz_val a);
WIZ_API wiz_val wiz_word_sext(uint64_t w, uint64_t v, wiz_val a);
WIZ_API int wiz_in_bool(wiz_val v);
WIZ_API wiz_val wiz_out_bool(int b);
WIZ_API char *wiz_in_string(wiz_val s);
WIZ_API wiz_val wiz_out_string(const char *s);
WIZ_API wiz_val wiz_io_result(wiz_val v, wiz_val world);
extern void wiz_release(void *v);
extern void wiz_retain(void *v);
extern long int wiz_live_objects(void);
WIZ_API void *wiz_in_ptr(wiz_val v);
WIZ_API wiz_val wiz_out_ptr(void *p, void(*fin)(void *));
WIZ_API wiz_val wiz_bytes_empty(void);
WIZ_API wiz_val wiz_bytes_push(wiz_val v, uint64_t x);
WIZ_API uint64_t wiz_bytes_size(wiz_val v);
WIZ_API uint64_t wiz_bytes_get(wiz_val v, uint64_t i);
WIZ_API wiz_val wiz_bytes_of_string(const char *s);
WIZ_API const char *wiz_bytes_to_string(wiz_val v);
WIZ_API wiz_val wiz_array_empty(void);
WIZ_API wiz_val wiz_array_push(wiz_val v, wiz_val x);
WIZ_API uint64_t wiz_array_size(wiz_val v);
WIZ_API wiz_val wiz_array_get(wiz_val v, uint64_t i, wiz_val dflt);
WIZ_API wiz_val wiz_array_set(wiz_val v, uint64_t i, wiz_val x);
WIZ_API wiz_val wiz_str_empty(void);
WIZ_API wiz_val wiz_str_of_cstr(const char *s);
WIZ_API const char *wiz_str_to_cstr(wiz_val v);
WIZ_API wiz_val wiz_str_append(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_str_push(wiz_val v, uint64_t byte);
WIZ_API uint64_t wiz_str_size(wiz_val v);
WIZ_API uint64_t wiz_str_byte(wiz_val v, uint64_t i);
WIZ_API wiz_val wiz_str_slice(wiz_val v, uint64_t from, uint64_t to);
WIZ_API int wiz_str_eq(wiz_val a, wiz_val b);
WIZ_API int wiz_str_lt(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_map_empty(void);
WIZ_API wiz_val wiz_map_insert(wiz_val v, wiz_val k, wiz_val x);
WIZ_API wiz_val wiz_map_find(wiz_val v, wiz_val k, wiz_val dflt);
WIZ_API uint64_t wiz_map_size(wiz_val v);
WIZ_API wiz_val wiz_u8array_empty(void);
WIZ_API wiz_val wiz_u32array_empty(void);
WIZ_API wiz_val wiz_u64array_empty(void);
WIZ_API wiz_val wiz_u8array_of_list(wiz_val l);
WIZ_API wiz_val wiz_u32array_of_list(wiz_val l);
WIZ_API wiz_val wiz_u64array_of_list(wiz_val l);
WIZ_API wiz_val wiz_warray_to_list(wiz_val v);
WIZ_API wiz_val wiz_warray_size(wiz_val v);
WIZ_API wiz_val wiz_warray_get(wiz_val v, wiz_val i, wiz_val d);
WIZ_API wiz_val wiz_warray_set(wiz_val v, wiz_val i, wiz_val x);
WIZ_API wiz_val wiz_warray_push(wiz_val v, wiz_val x);
WIZ_API wiz_val wiz_warray_pop(wiz_val v);
WIZ_API wiz_val wiz_warray_slice(wiz_val v, wiz_val start, wiz_val n);
WIZ_API wiz_val wiz_warray_append(wiz_val a, wiz_val b);
extern void *wiz_warray_data(wiz_val v);
extern size_t wiz_warray_len(wiz_val v);
extern wiz_val wiz_warray_of_c(uint32_t width, const void *p, size_t n);
WIZ_API wiz_val wiz_wmap_empty(void);
WIZ_API wiz_val wiz_wmap_insert(wiz_val v, wiz_val k, wiz_val x);
WIZ_API wiz_val wiz_wmap_find(wiz_val v, wiz_val k);
WIZ_API wiz_val wiz_wmap_find_d(wiz_val v, wiz_val k, wiz_val d);
WIZ_API int wiz_wmap_contains(wiz_val v, wiz_val k);
WIZ_API wiz_val wiz_wmap_erase(wiz_val v, wiz_val k);
WIZ_API wiz_val wiz_wmap_size(wiz_val v);
WIZ_API wiz_val wiz_wmap_to_list(wiz_val v);
WIZ_API wiz_val wiz_wmap_of_list(wiz_val l);
WIZ_API wiz_val wiz_itab_empty(void);
WIZ_API wiz_val wiz_itab_intern(wiz_val v, wiz_val s);
WIZ_API wiz_val wiz_itab_find(wiz_val v, wiz_val s);
WIZ_API wiz_val wiz_itab_lookup(wiz_val v, wiz_val id);
WIZ_API wiz_val wiz_itab_size(wiz_val v);
WIZ_API wiz_val wiz_itab_to_list(wiz_val v);
WIZ_API wiz_val wiz_itab_of_list(wiz_val l);
WIZ_API void wiz_io_write_file(const char *path, const char *text);
WIZ_API const char *wiz_io_read_file(const char *path);
WIZ_API void wiz_set_args(int argc, char **argv);
WIZ_API uint64_t wiz_io_arg_count(void);
WIZ_API const char *wiz_io_arg(uint64_t i);
/* The running program's own path (`argv[0]` as launched). The self-hosted frontend needs
   it to find its library beside the binary, as the host's `IO.appPath` does. */
WIZ_API const char *wiz_io_exe(void);
WIZ_API void wiz_io_println(const char *s);
WIZ_API void wiz_io_print(const char *s);
WIZ_API uint64_t wiz_u64_id(uint64_t a);
WIZ_API uint64_t wiz_u64_add(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_sub(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_mul(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_div(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_mod(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_and(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_or(uint64_t a, uint64_t b);
WIZ_API uint64_t wiz_u64_xor(uint64_t a, uint64_t b);
WIZ_API int wiz_u64_lt(uint64_t a, uint64_t b);
WIZ_API int wiz_u64_eq(uint64_t a, uint64_t b);
WIZ_API double wiz_f64_of_nat(uint64_t a);
WIZ_API double wiz_f64_add(double a, double b);
WIZ_API double wiz_f64_sub(double a, double b);
WIZ_API double wiz_f64_mul(double a, double b);
WIZ_API double wiz_f64_div(double a, double b);
WIZ_API int wiz_f64_lt(double a, double b);
WIZ_API const char *wiz_f64_show(double a);
WIZ_API const char *wiz_nat_show(uint64_t a);
WIZ_API int wiz_proof_start(uint64_t steps);
WIZ_API int wiz_proof_tick(uint64_t x);
WIZ_API int wiz_proof_end(uint64_t x);
/* the kernel evaluator's per-command budget (see `kernelSteps` in selfhost/Frontend.wiz):
   one tick per structural elimination, independent of the proof read-back's budget */
WIZ_API int wiz_kernel_start(uint64_t steps);
WIZ_API int wiz_kernel_tick(uint64_t x);
WIZ_API int wiz_kernel_end(uint64_t x);
WIZ_API uint64_t wiz_sys_errno(void);
WIZ_API const char *wiz_sys_strerror(uint64_t e);
WIZ_API const char *wiz_sys_getenv(const char *k);
WIZ_API uint64_t wiz_sys_setenv(const char *k, const char *v);
WIZ_API uint64_t wiz_sys_unsetenv(const char *k);
WIZ_API wiz_val wiz_sys_environ(void);
WIZ_API const char *wiz_sys_getcwd(void);
WIZ_API uint64_t wiz_sys_chdir(const char *p);
WIZ_API uint64_t wiz_sys_mkdir(const char *p, uint64_t mode);
WIZ_API uint64_t wiz_sys_rmdir(const char *p);
WIZ_API uint64_t wiz_sys_unlink(const char *p);
WIZ_API uint64_t wiz_sys_rename(const char *a, const char *b);
WIZ_API uint64_t wiz_sys_symlink(const char *target, const char *link);
WIZ_API uint64_t wiz_sys_chmod(const char *p, uint64_t mode);
WIZ_API const char *wiz_sys_readlink(const char *p);
WIZ_API const char *wiz_sys_mkdtemp(const char *prefix);
WIZ_API wiz_val wiz_sys_stat(const char *p, int follow);
WIZ_API wiz_val wiz_sys_list_dir(const char *p);
WIZ_API uint64_t wiz_sys_remove_all(const char *p);
WIZ_API const char *wiz_sys_read_file(const char *p);
WIZ_API uint64_t wiz_sys_write_file(const char *p, const char *s, int append);
WIZ_API wiz_val wiz_sys_read_bytes(const char *p);
WIZ_API uint64_t wiz_sys_write_bytes(const char *p, wiz_val v, int append);
WIZ_API void wiz_sys_file_free(void *p);
WIZ_API void *wiz_sys_file_open(const char *p, const char *mode);
WIZ_API void *wiz_sys_file_std(uint64_t i);
WIZ_API const char *wiz_sys_file_read_line(void *p);
WIZ_API const char *wiz_sys_file_read_all(void *p);
WIZ_API uint64_t wiz_sys_file_write(void *p, const char *s);
WIZ_API uint64_t wiz_sys_file_flush(void *p);
WIZ_API uint64_t wiz_sys_file_close(void *p);
WIZ_API void wiz_sys_child_free(void *p);
WIZ_API void *wiz_sys_spawn(const char *cmd, wiz_val args, uint64_t in, uint64_t out, uint64_t err);
WIZ_API void *wiz_sys_spawn_with(const char *cmd, wiz_val args, uint64_t in, uint64_t out, uint64_t err, const char *cwd, wiz_val env, int clear, uint64_t group);
WIZ_API uint64_t wiz_sys_child_pid(void *p);
WIZ_API uint64_t wiz_sys_child_write(void *p, const char *s);
WIZ_API uint64_t wiz_sys_child_close_stdin(void *p);
WIZ_API const char *wiz_sys_child_read(void *p, uint64_t i);
WIZ_API uint64_t wiz_sys_child_communicate(void *p, const char *input);
WIZ_API uint64_t wiz_sys_child_wait(void *p);
WIZ_API uint64_t wiz_sys_child_kill(void *p, uint64_t sig);
WIZ_API uint64_t wiz_sys_child_try_wait(void *p);
WIZ_API uint64_t wiz_sys_child_kill_group(void *p, uint64_t sig);
WIZ_API uint64_t wiz_sys_child_take(void *p, uint64_t i);
WIZ_API uint64_t wiz_sys_exec(const char *cmd, wiz_val args);
WIZ_API void wiz_sys_exit(uint64_t code);
WIZ_API uint64_t wiz_sys_getpid(void);
WIZ_API const char *wiz_sys_realpath(const char *p);
WIZ_API const char *wiz_sys_app_path(void);
WIZ_API uint64_t wiz_sys_clock_ns(uint64_t which);
WIZ_API void wiz_sys_sleep_ns(uint64_t ns);
WIZ_API wiz_val wiz_bytes_slice(wiz_val v, uint64_t start, uint64_t len);
WIZ_API wiz_val wiz_bytes_append(wiz_val a, wiz_val b);
WIZ_API int wiz_bytes_eq(wiz_val a, wiz_val b);
WIZ_API wiz_val wiz_sys_file_read_bytes(void *p, uint64_t n);
WIZ_API uint64_t wiz_sys_file_write_bytes(void *p, wiz_val v);
WIZ_API uint64_t wiz_sys_file_seek(void *p, uint64_t whence, uint64_t off, int back);
WIZ_API void wiz_sys_fd_free(void *p);
WIZ_API void *wiz_sys_fd_open(const char *path, uint64_t access, uint64_t flags, uint64_t mode);
WIZ_API void *wiz_sys_fd_std(uint64_t i);
WIZ_API void *wiz_sys_fd_adopt(uint64_t fd);
WIZ_API uint64_t wiz_sys_fd_raw(void *p);
WIZ_API void wiz_sys_fd_set_pty(void *p);
WIZ_API void wiz_sys_fd_keep(void *p);
WIZ_API uint64_t wiz_sys_fd_close(void *p);
WIZ_API uint64_t wiz_sys_pipe(void);
WIZ_API wiz_val wiz_sys_fd_read(void *p, uint64_t n, int timed, uint64_t ns);
WIZ_API wiz_val wiz_sys_fd_read_exact(void *p, uint64_t n, int timed, uint64_t ns);
WIZ_API uint64_t wiz_sys_fd_write(void *p, wiz_val v);
WIZ_API uint64_t wiz_sys_fd_wait(void *p, uint64_t events, int timed, uint64_t ns);
WIZ_API uint64_t wiz_sys_fd_seek(void *p, uint64_t whence, uint64_t off, int back);
WIZ_API uint64_t wiz_sys_fd_fsync(void *p);
WIZ_API uint64_t wiz_sys_fd_fdatasync(void *p);
WIZ_API uint64_t wiz_sys_fd_flock(void *p, uint64_t mode, int nonblock);
WIZ_API uint64_t wiz_sys_fd_ftruncate(void *p, uint64_t n);
WIZ_API wiz_val wiz_sys_fd_poll(wiz_val fds, wiz_val events, int timed, uint64_t ns);
WIZ_API void wiz_set(wiz_val o, uint32_t i, wiz_val v);
WIZ_API wiz_val wiz_chan_fork(wiz_val child);
WIZ_API wiz_val wiz_chan_send(wiz_val c, wiz_val a);
WIZ_API wiz_val wiz_chan_recv(wiz_val c);
WIZ_API void wiz_chan_close(wiz_val c);
WIZ_API uint64_t wiz_chan_forks(void);
WIZ_API wiz_val wiz_mvar_new(void);
WIZ_API void wiz_mvar_put(wiz_val mv, wiz_val a);
WIZ_API wiz_val wiz_mvar_new_full(wiz_val a);
WIZ_API wiz_val wiz_mvar_take(wiz_val mv);
WIZ_API wiz_val wiz_mvar_read(wiz_val mv);
WIZ_API wiz_val wiz_mvar_take_hole(wiz_val mv);
WIZ_API void wiz_mvar_fill(wiz_val mv, wiz_val hole, wiz_val a);
WIZ_API wiz_val wiz_handle_own(void);
WIZ_API void wiz_handle_disown(wiz_val tok);
WIZ_API wiz_val wiz_ref_new(wiz_val a);
WIZ_API wiz_val wiz_ref_read(wiz_val mv, wiz_val tok);
WIZ_API wiz_val wiz_ref_write(wiz_val mv, wiz_val a, wiz_val tok);
WIZ_API void wiz_ref_free(wiz_val mv, wiz_val tok);
WIZ_API wiz_val wiz_lock_new(void);
WIZ_API wiz_val wiz_lock_acquire(wiz_val lv);
WIZ_API void wiz_lock_release(wiz_val lv, wiz_val g);
WIZ_API wiz_val wiz_task_spawn(wiz_val fn);
WIZ_API wiz_val wiz_task_get(wiz_val tv);
WIZ_API wiz_val wiz_task_both(wiz_val f, wiz_val g);
WIZ_API wiz_val wiz_task_race(wiz_val f, wiz_val g);
WIZ_API int wiz_finish_io(wiz_val main);
WIZ_API int wiz_finish(wiz_val r);
WIZ_API int wiz_run_main(wiz_val(*entry)(void), int io);
WIZ_API char *wiz_stop_run(wiz_val f);
WIZ_API uint64_t wiz_stop_code_value(uint64_t unused);
