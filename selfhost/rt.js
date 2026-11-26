// The JavaScript runtime: what the C backend gets from `selfhost/rt.c`, for `BackendJs.wiz`'s
// output. The primitive names are the ones the emitter produces (`Backend.wiz`: `ind`, `indv`,
// `lazy`, `lazyInl`, `memo`, `natPack`, `natSucc`, `natUnpack`, `hypAt`, `unreachable`), so a
// missing one is a `TypeError` at the first call rather than a wrong answer.
//
// Value representation, as in the emitter: a Nat is a JS number, a String is a string, and an
// object is an array whose element 0 is the tag — `proj i` is `x[i + 1]`, `case` dispatches on
// `x[0]`.
"use strict";
const RT = (() => {
  // A partial application: the arguments given and the function; further arguments are appended
  // (`Lean`'s pap node — one closure, not a nest of them).
  const pap = (f, args) => (...more) => f(...args, ...more);

  // `case`: the emitter passes one thunk per constructor, in tag order, and the scrutinee's tag
  // selects it. The thunk takes the scrutinee so a branch that binds it can read its fields.
  const caseBranch = (scrut, branches) => branches[scrut[0]](scrut);

  // Nats: the emitter's `natSucc`/`natPack`/`natUnpack` are arithmetic on the native number; the
  // kernel's unary form is what `ind` walks.
  const natSucc = (n) => n + 1;
  const natPack = (n) => n;
  const natUnpack = (n) => n;
  // `ind`: the recursor, unary (the C runtime's form): `ind(k, zero, succ)` is `succ` applied `k`
  // times to `zero`.
  const ind = (k, zero, succ) => { let acc = zero; for (let i = 0; i < k; i++) acc = succ(acc); return acc; };
  const indv = ind;

  // `lazy`/`memo`: a suspended computation and its memoised result (the analyser places these; a
  // JS arrow is already a suspension, so `lazy(th)` is the thunk's result and `memo(f)` caches).
  const lazy = (th) => th();
  const lazyInl = (th) => th();
  const memo = (f) => { const cache = new Map(); return (k) => { if (!cache.has(k)) cache.set(k, f(k)); return cache.get(k); }; };

  // `hypAt`: the hypothesis of a proof is erased, so reaching one is a bug in erasure.
  const hypAt = () => { throw new Error("hypAt: a hypothesis was read at runtime (erasure should have removed it)"); };
  const unreachable = () => { throw new Error("unreachable"); };

  // The entry point: `jsProgram` ends with `RT.run($main(), globalThis)`; a top-level `main` is a
  // function of no arguments, so its result is the program's.
  const run = (v, _g) => { if (typeof v === "function") v(); };
  return { pap, caseBranch, natSucc, natPack, natUnpack, ind, indv, lazy, lazyInl, memo, hypAt, unreachable, run };
})();
if (typeof module !== "undefined") module.exports = RT;
