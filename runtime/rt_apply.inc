/* Closures and application, shared by the runtimes (`runtime/` embeds this before
   `rt_words.inc`; `selfhost/rt.c` includes it with the shim mapping `wiz_val`/`wiz_clo`/
   `wiz_thunk` onto its types). The body is the host's: it already takes the captured
   arguments out of a unique closure (the selfhost's `takeArgs` was the same move). The
   includer provides `WIZ_APPLY_UNIQUE_CLO(c)` (the release of a unique closure's cell)
   and the usual `wiz_alloc`/`wiz_dec`/`wiz_inc`/`wiz_thunk_lock`/`wiz_mark_mt`/
   `wiz_immortal`/`wiz_panic`.
*/

WIZ_API wiz_val wiz_clo_new(wiz_boxed_fn fn, uint32_t arity, uint32_t n, wiz_val *args) {
  wiz_clo *c = (wiz_clo *)wiz_alloc(sizeof(wiz_clo) + n * sizeof(wiz_val), WIZ_TAG_CLO, n);
  c->fn = fn;
  c->arity = arity;
  for (uint32_t i = 0; i < n; i++) c->args[i] = args[i];
  return (wiz_val)c;
}

WIZ_API wiz_val wiz_apply(wiz_val f, uint32_t n, wiz_val *args) {
  if (!WIZ_IS_SCALAR(f) && ((wiz_hdr *)f)->tag == WIZ_TAG_THUNK) {
    /* force: the first argument is the unit */
    wiz_thunk *t = (wiz_thunk *)f;
    /* a thunk shared between threads is forced under one (recursive) lock, and its
       value is shared too; pure code never blocks, so the lock can't deadlock */
    /* An immortal thunk (part of a constant, which every thread can see) is forced
       under the lock too, and its value made immortal: the constant keeps it. */
    int64_t rc = WIZ_RC(&t->h);
    int shared = rc <= 0;
    if (shared) wiz_thunk_lock();
    if (t->fn) {
      wiz_val g = t->fn;
      t->fn = 0;
      t->val = wiz_apply(g, 1, args);
      if (rc < 0) wiz_mark_mt(t->val); else if (rc == 0) wiz_immortal(t->val);
    } else wiz_dec(args[0]);
    wiz_val r = t->val;
    wiz_inc(r);
    if (shared) wiz_thunk_unlock();
    wiz_dec(f);
    return n > 1 ? wiz_apply(r, n - 1, args + 1) : r;
  }
  /* `◾` applied is `◾`: a function with no runtime content (a proof, or an erased function
     into `Unit`, `erasedFunTy` in Erase.lean) reaches generic code as `◾`, and generic
     code applies it like any function */
  if (f == WIZ_BOX(0)) { for (uint32_t i = 0; i < n; i++) wiz_dec(args[i]); return f; }
  if (WIZ_IS_SCALAR(f) || ((wiz_hdr *)f)->tag != WIZ_TAG_CLO) wiz_panic("applying a non-function");
  wiz_clo *c = (wiz_clo *)f;
  uint32_t m = c->h.size, total = m + n;
  wiz_val *all = (wiz_val *)alloca(total * sizeof(wiz_val));
  for (uint32_t i = 0; i < m; i++) all[i] = c->args[i];
  for (uint32_t i = 0; i < n; i++) all[m + i] = args[i];
  wiz_boxed_fn fn = c->fn;
  uint32_t arity = c->arity;
  /* take the captured arguments: move them out of a unique closure, else share them.
     `WIZ_APPLY_UNIQUE_CLO` is the runtime's release of a unique closure's cell (the
     host frees its malloc'd object; the selfhost returns it to its size-class pool). */
  if (WIZ_RC(&c->h) == 1) { WIZ_APPLY_UNIQUE_CLO(c); }
  else { for (uint32_t i = 0; i < m; i++) wiz_inc(all[i]); wiz_dec(f); }
  if (total == arity) return fn(all);
  if (total < arity) return wiz_clo_new(fn, arity, total, all);
  wiz_val r = fn(all);
  return wiz_apply(r, total - arity, all + arity);
}
