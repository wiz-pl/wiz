// The patch applier's contract (web/framework/runtime.js) under Node, against minidom.
//
// Three things this pins:
//
// 1. **One op list, two paths, one result.** `applyPatches` has a fast path and a morph
//    path (a batch whose `replace` removes the focused subtree). They differ in `replace`
//    and `text` only, so every op list applied on both — with no focus and with a focused
//    control that the batch's `replace` would have re-created — gives the same serialised
//    DOM as the server's next render.
// 2. **A batch is all or nothing.** An op that cannot be applied — an unknown op, a path
//    with no node, a `remove`/`move` of a child that is not there — discards the batch:
//    `PatchError` with the offending index, and the tree byte-identical to what it was.
//    (Before the pre-pass, an unknown op mid-batch threw *after* the earlier ops had
//    mutated the page, and a missing `remove`/`move` child was skipped silently.)
// 3. **The op list and the wire agree.** `PATCH_OPS` is the applier's table, in
//    `Loom.Patch`'s constructor order; `patch_ops_test.mjs` checks it against
//    `lib/Web/Loom.wiz` `Patch.opOf`, and `Tests/Groups/Wire.lean` pins the Wiz side.
//
//   node web/framework/applier_test.mjs
"use strict";
import { applyPatches, PatchError, PATCH_OPS } from "./runtime.js";
import { parse, serialize, document as minidom } from "./minidom.mjs";
import { PATCH_OPS as WIRE_PATCH_OPS, CAPS } from "./wire.js";

let failed = 0;
const ok = (cond, what, detail = "") => {
  if (cond) console.log("ok: " + what);
  else { failed++; console.log("FAIL: " + what + (detail ? "\n  " + detail : "")); }
};
const eq = (what, want, got) => ok(Object.is(want, got), what,
  `want ${JSON.stringify(want)}\n  got  ${JSON.stringify(got)}`);

const byId = (root, id) => {
  const walk = (n) => {
    if (n.getAttribute && n.getAttribute("id") === id) return n;
    for (const c of n.childNodes || []) { const hit = walk(c); if (hit) return hit; }
    return null;
  };
  return walk(root);
};

// ## 3. The op list

eq("PATCH_OPS is Loom.Patch's constructor order",
  "replace,text,setAttr,removeAttr,insert,remove,move", PATCH_OPS.join(","));
eq("the wire's PATCH_OPS is the applier's table, not a copy",
  PATCH_OPS.join(","), [...WIRE_PATCH_OPS].join(","));
ok(Object.isFrozen(PATCH_OPS), "the op list is frozen");
for (const op of ["unknown", "", "Replace", "toString", "__proto__"]) {
  const root = parse("<p>x</p>");
  const before = serialize(root);
  let err = null;
  try { applyPatches(root, [{ op, path: "" }], parse); } catch (e) { err = e; }
  ok(err instanceof PatchError && err.op === op && serialize(root) === before,
    `an unknown op ${JSON.stringify(op)} is refused and lands nothing`, String(err));
}

// ## 1. One op list, two paths, one result

const HTML = {
  // The SSR of one state, and of the next, for each scenario. The ops below take `old`
  // to `next`; `next` is also what the server renders for the new state.
  text: ['<div class="c"><p>count 2</p><button data-wiz-on-click="0">+</button></div>',
    '<div class="c"><p>count 3</p><button data-wiz-on-click="0">+</button></div>'],
  attrs: ['<div><span id="s" class="a" title="t">x</span></div>',
    '<div><span id="s" class="b">x</span></div>'],
  reorder: ['<ul id="l"><li id="a">A</li><li id="b">B</li><li id="c">C</li></ul>',
    '<ul id="l"><li id="c">C</li><li id="a">A</li><li id="b">B</li></ul>'],
  edit: ['<ol id="l"><li id="a">A</li><li id="b">B</li></ol>',
    '<ol id="l"><li id="b">B</li><li id="n">N</li></ol>'],
  form: ['<form id="f"><p>hi</p><input id="ed" value="d"><textarea id="ta">x</textarea></form>',
    '<form id="f"><input id="ed" value="d"><textarea id="ta">y</textarea><p>changed</p><b id="new">n</b></form>'],
  // A `replace` inside the focused subtree, after a plain op and with the focus below it.
  inner: ['<div><section id="s"><p id="p">old</p></section><input id="ed" value="d"></div>',
    '<div class="x"><section id="s"><p id="p">new</p><b>more</b></section></div>'],
  container: ['<header>h</header><main><p id="m">old</p></main>',
    '<header>h2</header><main><p id="m">new</p><b>plus</b></main>'],
  // A plain op before a `replace` of the whole container.
  mixed: ['<div class="c"><p>count 2</p><button data-wiz-on-click="0">+</button></div>',
    '<div class="v2"><p>count 3</p><button data-wiz-on-click="0">+</button></div>'],
  // A `replace` whose path an earlier `remove` shifted.
  shifted: ['<div><p id="gone">x</p><section id="s"><input id="ed" value="d"></section></div>',
    '<div><section id="s"><input id="ed" value="d"></section></div>'],
};

const OPS_FOR = {
  text: [{ op: "text", path: "0.0.0", text: "count 3" }],
  attrs: [{ op: "setAttr", path: "0.0", name: "class", value: "b" },
    { op: "removeAttr", path: "0.0", name: "title" }],
  reorder: [{ op: "move", path: "0", src: 2, dst: 0 }],

  edit: [{ op: "remove", path: "0", index: 0 },
    { op: "insert", path: "0", index: 1, html: '<li id="n">N</li>' }],
  form: [{ op: "replace", path: "0",
    html: '<form id="f"><input id="ed" value="d"><textarea id="ta">y</textarea><p>changed</p><b id="new">n</b></form>' }],
  container: [{ op: "replace", path: "",
    html: '<header>h2</header><main><p id="m">new</p><b>plus</b></main>' }],
  mixed: [{ op: "setAttr", path: "0", name: "class", value: "v2" },
    { op: "replace", path: "0",
      html: '<div class="v2"><p>count 3</p><button data-wiz-on-click="0">+</button></div>' }],
  inner: [{ op: "setAttr", path: "0", name: "class", value: "x" },
    { op: "replace", path: "0.0.0", html: '<p id="p">new</p><b>more</b>' },
    { op: "remove", path: "0", index: 1 }],
  shifted: [{ op: "remove", path: "0", index: 0 },
    { op: "replace", path: "0.0", html: '<section id="s"><input id="ed" value="d"></section>' }],
};

// The SSR each scenario's `next` render is; `bothWays` takes the *server's* HTML so a
// batch that lands the wrong tree cannot be excused by comparing two wrong paths.
const SERVER = {
  text: HTML.text[1],
  attrs: HTML.attrs[1],
  reorder: HTML.reorder[1],
  edit: HTML.edit[1],
  form: HTML.form[1],
  inner: HTML.inner[1],
  container: HTML.container[1],
  mixed: HTML.mixed[1],
  shifted: HTML.shifted[1],
};

// Apply `ops` twice: once with no focus (the fast path), once with `focusId` focused and
// a batch that carries a `replace` (the morph path). Both roots are independent.
const bothWays = (what, key, ops, focusId = null) => {
  const html = [HTML[key][0], SERVER[key]];
  const doc = minidom();
  const fast = parse(html[0]);
  applyPatches(fast, ops, parse, { document: doc });
  const morph = parse(html[0]);
  const tdoc = minidom();
  let focused = null;
  if (focusId) {
    focused = byId(morph, focusId);
    if (!focused) return ok(false, what + ": the fixture has the focus control");
    if (typeof focused.focus === "function") focused.focus();
  }
  applyPatches(morph, ops, parse, { document: tdoc, activeElement: focused });
  const a = serialize(fast), b = serialize(morph);
  ok(a === html[1], what + ": the fast path lands the server's next render", "got  " + a + "\nwant " + html[1]);
  ok(b === a, what + ": the morph path lands the same serialised DOM", "fast " + a + "\nmorph " + b);
};

bothWays("text", "text", OPS_FOR.text);
bothWays("attrs", "attrs", OPS_FOR.attrs);
bothWays("keyed move", "reorder", OPS_FOR.reorder);
bothWays("keyed move by key", "reorder", [{ op: "move", path: "0", key: "c", dst: 0 }]);
bothWays("remove+insert", "edit", OPS_FOR.edit);
bothWays("a touching replace without focus", "form", OPS_FOR.form);
bothWays("a touching replace with the focused input", "form", OPS_FOR.form, "ed");
bothWays("a touching replace with the focused textarea", "form", OPS_FOR.form, "ta");
bothWays("a container replace with focus", "container", OPS_FOR.container, "m");
bothWays("a non-replace op before a touching replace", "mixed", OPS_FOR.mixed);
bothWays("a replace shifted by an earlier remove", "shifted", OPS_FOR.shifted, "ed");
bothWays("a replace inside the focused subtree", "inner", OPS_FOR.inner, "p");
bothWays("a keyed reorder with a focused control elsewhere", "reorder", OPS_FOR.reorder, "b");

// Every op in the table is exercised on both paths above (a new op without a case here is
// a table entry nobody tested).
{
  const seen = new Set();
  for (const ops of Object.values(OPS_FOR)) for (const p of ops) seen.add(p.op);
  const missing = PATCH_OPS.filter((op) => !seen.has(op));
  eq("every op has a both-paths case", "[]", JSON.stringify(missing));
}

// ## 2. A batch is all or nothing

// `bad(what, html, ops, index, wantOp)`: the batch throws PatchError at `index`, and the
// tree is byte-identical to the HTML it started from — no earlier op landed.
const discard = (what, html, ops, index, wantOp, opts = {}) => {
  const root = parse(html);
  const before = serialize(root);
  let err = null;
  try { applyPatches(root, ops, parse, opts); } catch (e) { err = e; }
  ok(err instanceof PatchError, what + ": the batch is refused", String(err));
  if (err instanceof PatchError) {
    eq(what + ": the offending op is #" + index + " (" + wantOp + ")",
      index + ":" + wantOp, err.index + ":" + err.op);
  }
  eq(what + ": the tree is untouched (no half-applied batch)", before, serialize(root));
};

// An unknown op in the middle: the first op would have changed the text, the third would
// have set an attribute. Nothing may land.
discard("unknown op mid-batch", "<div><p>old</p></div>", [
  { op: "text", path: "0.0", text: "new" },
  { op: "wat", path: "0" },
  { op: "setAttr", path: "0", name: "class", value: "x" },
], 1, "wat");

// `remove` of a child that is not there: before the pre-pass this was skipped silently,
// so a batch applied "successfully" with one op lost.
discard("remove of a missing child", "<ul><li id=" + '"a"' + ">A</li></ul>", [
  { op: "setAttr", path: "0", name: "class", value: "x" },
  { op: "remove", path: "0", index: 7 },
], 1, "remove");

// `remove` of the child a previous `remove` in the same batch already took: the pre-pass
// counts, so the second one is the missing child.
discard("remove twice of one child", "<ul><li id=" + '"a"' + ">A</li></ul>", [
  { op: "remove", path: "0", index: 0 },
  { op: "remove", path: "0", index: 0 },
], 1, "remove");

// `move` of a child that is not there, by index and by key.
discard("move of a missing src", "<ul><li id=" + '"a"' + ">A</li></ul>", [
  { op: "text", path: "0.0", text: "landed" },
  { op: "move", path: "0", src: 3, dst: 0 },
], 1, "move");
discard("move of a missing key", "<ul><li id=" + '"a"' + ">A</li></ul>", [
  { op: "text", path: "0.0", text: "landed" },
  { op: "move", path: "0", key: "zz", dst: 0 },
], 1, "move");

// A path with no node, late in the batch.
discard("a path with no node", "<div><p>old</p></div>", [
  { op: "text", path: "0.0", text: "landed" },
  { op: "setAttr", path: "0.5", name: "class", value: "x" },
], 1, "setAttr");

// A path into a removed child: after `remove` 0 the parent has one child, so "0.0.0" is
// the second `<p>`, not the first — and "0.1" no longer exists.
discard("a path shifted out of range by a remove", "<div><p>a</p><p>b</p></div>", [
  { op: "remove", path: "0", index: 0 },
  { op: "text", path: "0.1.0", text: "landed" },
], 1, "text");

// A path into markup the same batch inserted is not a node yet.
discard("a path into a same-batch insert", "<div><p>a</p></div>", [
  { op: "insert", path: "0", index: 1, html: '<p id="n">n</p>' },
  { op: "text", path: "0.1.0", text: "landed" },
], 1, "text");

// A malformed op object, not an object at all, and a batch that is not an array.
discard("a non-object op", "<p>x</p>", ["text"], 0, "text");
discard("null op", "<p>x</p>", [null], 0, "null");
{
  const root = parse("<p>x</p>");
  let err = null;
  try { applyPatches(root, { ops: [] }, parse); } catch (e) { err = e; }
  ok(err instanceof PatchError, "a batch that is not an array is refused", String(err));
  eq("and lands nothing", "<p>x</p>", serialize(root));
}

// The morph path discards too: a batch whose `replace` touches the focus and then asks for
// a missing child leaves the focused subtree and the rest of the tree exactly as they
// were (a half-applied touching batch used to be the worst case: the focus is gone and
// the page is a mix of two views).
{
  const doc = minidom();
  const root = parse(HTML.form[0]);
  const input = byId(root, "ed");
  input.value = "typed";
  if (typeof input.focus === "function") input.focus();
  const before = serialize(root);
  let err = null;
  try {
    applyPatches(root, [
      { op: "replace", path: "0", html: '<form id="f"><input id="ed" value="d"></form>' },
      { op: "remove", path: "0", index: 9 },
    ], parse, { document: doc, activeElement: input });
  } catch (e) { err = e; }
  ok(err instanceof PatchError && err.index === 1, "a touching batch that cannot finish is refused", String(err));
  eq("its DOM is untouched", before, serialize(root));
  ok(doc.activeElement === input && input.value === "typed",
    "the focused control and its live value are where they were");
}

// The caps bound the pre-pass: a cyclic batch (moves that never end) is a refused batch at
// the cap, not a pre-pass loop.
{
  const ops = [];
  for (let i = 0; i < CAPS.patchOps + 1; i++) ops.push({ op: "move", path: "0", src: 0, dst: 1 });
  const root = parse("<ul><li>a</li><li>b</li></ul>");
  let err = null;
  try { applyPatches(root, ops, parse, { caps: CAPS }); } catch (e) { err = e; }
  ok(err instanceof PatchError && /cap/.test(err.message), "a batch over patchOps is refused at the cap", String(err));
  eq("and lands nothing", "<ul><li>a</li><li>b</li></ul>", serialize(root));
  const within = [{ op: "move", path: "0", src: 0, dst: 1 }];
  applyPatches(root, within, parse, { caps: CAPS });
  eq("a move within the cap applies", "<ul><li>b</li><li>a</li></ul>", serialize(root));
}

console.log(failed === 0 ? "loom applier: all checks passed" : `loom applier: ${failed} failure(s)`);
process.exit(failed === 0 ? 0 : 1);
