/* The `Bytes` operations, shared by the runtimes (`runtime/` embeds this before
   `rt_data.inc`; `selfhost/rt.c` includes it with the shim mapping `wiz_bytes` onto
   its own type, which is the same struct). Functional, updated in place when unique;
   `wiz_bytes_to_string` stays in `rt_data.inc` (it uses `wiz_scratch`), and the
   selfhost's `toString` builds a Wiz `String` directly.
*/
/* byte buffers: functional, but updated in place when unique (Perceus) */
WIZ_API wiz_val wiz_bytes_empty(void) {
  wiz_bytes *b = (wiz_bytes *)wiz_alloc(sizeof(wiz_bytes), WIZ_TAG_BYTES, 0);
  b->len = 0; b->cap = 0; b->data = NULL;
  return (wiz_val)b;
}
static wiz_val wiz_bytes_unique(wiz_val v) {
  wiz_bytes *b = (wiz_bytes *)v;
  if (WIZ_RC(&b->h) == 1) return v;
  wiz_bytes *c = (wiz_bytes *)wiz_bytes_empty();
  c->len = c->cap = b->len;
  c->data = (unsigned char *)malloc(b->len ? b->len : 1);
  memcpy(c->data, b->data, b->len);
  wiz_dec(v);
  return (wiz_val)c;
}
WIZ_API wiz_val wiz_bytes_push(wiz_val v, uint64_t x) {
  v = wiz_bytes_unique(v);
  wiz_bytes *b = (wiz_bytes *)v;
  if (b->len == b->cap) { b->cap = b->cap ? 2 * b->cap : 8; b->data = (unsigned char *)realloc(b->data, b->cap); }
  b->data[b->len++] = (unsigned char)x;
  return v;
}
WIZ_API uint64_t wiz_bytes_size(wiz_val v) { uint64_t n = ((wiz_bytes *)v)->len; wiz_dec(v); return n; }
WIZ_API uint64_t wiz_bytes_get(wiz_val v, uint64_t i) {
  wiz_bytes *b = (wiz_bytes *)v;
  uint64_t r = i < b->len ? b->data[i] : 0;
  wiz_dec(v);
  return r;
}
WIZ_API wiz_val wiz_bytes_of_string(const char *s) {
  wiz_val v = wiz_bytes_empty();
  for (const char *p = s; *p; p++) v = wiz_bytes_push(v, (unsigned char)*p);
  return v;
}
/* ---- (sys-bytes) byte buffers: slices, joins, comparison ---- */

/* a buffer that owns `data` (malloc'd, `cap` bytes, `len` used) */
static wiz_val wiz_bytes_adopt(unsigned char *data, size_t len, size_t cap) {
  wiz_bytes *b = (wiz_bytes *)wiz_bytes_empty();
  if (data && len == 0) { free(data); data = NULL; cap = 0; }
  b->data = data; b->len = len; b->cap = cap;
  return (wiz_val)b;
}
/* bytes [start, start + len), cut at the end */
WIZ_API wiz_val wiz_bytes_slice(wiz_val v, uint64_t start, uint64_t len) {
  wiz_bytes *b = (wiz_bytes *)v;
  size_t s = start < b->len ? start : b->len;
  size_t n = len < b->len - s ? len : b->len - s;
  unsigned char *d = n ? (unsigned char *)wiz_xmalloc(n) : NULL;
  if (n) memcpy(d, b->data + s, n);
  wiz_dec(v);
  return wiz_bytes_adopt(d, n, n);
}
/* `a` then `b`: in place when `a` is unique */
WIZ_API wiz_val wiz_bytes_append(wiz_val a, wiz_val b) {
  wiz_bytes *y = (wiz_bytes *)b;
  if (y->len == 0) { wiz_dec(b); return a; }
  a = wiz_bytes_unique(a);
  wiz_bytes *x = (wiz_bytes *)a;
  if (x->len + y->len > x->cap) {
    size_t cap = x->cap ? x->cap : 8;
    while (cap < x->len + y->len) cap *= 2;
    x->data = (unsigned char *)wiz_xrealloc(x->data, cap); x->cap = cap;
  }
  memcpy(x->data + x->len, y->data, y->len);
  x->len += y->len;
  wiz_dec(b);
  return a;
}
WIZ_API int wiz_bytes_eq(wiz_val a, wiz_val b) {
  wiz_bytes *x = (wiz_bytes *)a, *y = (wiz_bytes *)b;
  int r = x->len == y->len && (x->len == 0 || memcmp(x->data, y->data, x->len) == 0);
  wiz_dec(a); wiz_dec(b);
  return r;
}

