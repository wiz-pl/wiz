// The patch-op contract, across the Wiz/JS boundary: every `Loom.Patch` constructor's op
// (`lib/Web/Loom.wiz`) is an op the host applier knows (`runtime.js` `OPS`, whose keys are
// `PATCH_OPS` in `wire.js`).
//
// The two sides are read as they are, not through a copied list:
//   * the Wiz side is `Loom.Patch.opOf`'s arms (a `match`, so it is exhaustive: a new
//     constructor without an arm does not compile) and `Patch.toJson` must spell the `op`
//     field as `p.op`, so the JSON name and the dispatch name are one spelling;
//   * the host side is the table itself, imported from `runtime.js`.
//
// Both directions are checked: a Wiz op the host would refuse ("unknown patch op") and a
// host op nothing emits are each a failure. `Tests/Groups/Wire.lean` pins the same Wiz
// list by elaboration (a fixture, so a hand edit there is visible in the test).
//
//   node web/framework/patch_ops_test.mjs
"use strict";
import { readFileSync } from "node:fs";
import { PATCH_OPS } from "./runtime.js";
import { PATCH_OPS as WIRE_OPS } from "./wire.js";

let failed = 0;
const ok = (cond, what, detail = "") => {
  if (cond) console.log("ok: " + what);
  else { failed++; console.log("FAIL: " + what + (detail ? "\n  " + detail : "")); }
};

const loom = readFileSync(new URL("../../lib/Web/Loom.wiz", import.meta.url), "utf-8");

// `Loom.Patch.opOf`'s arms: `| .<ctor> … => "<op>"`, up to the next top-level definition.
const opOf = loom.slice(loom.indexOf("def Web.Loom.Patch.opOf"));
const body = opOf.slice(0, opOf.indexOf("\n\ndef "));
const arms = [...body.matchAll(/^\s*\|\s*\.([a-zA-Z]+)[^=]*=>\s*"([^"]+)"/gm)].map((m) => [m[1], m[2]]);

ok(arms.length === 7, "opOf has one arm per Loom.Patch constructor", JSON.stringify(arms));
ok(new Set(arms.map(([c]) => c)).size === arms.length, "no constructor is given two arms");
ok(new Set(arms.map(([, o]) => o)).size === arms.length, "no op name is given to two constructors",
  JSON.stringify(arms));

const wizOps = arms.map(([, o]) => o);
ok(JSON.stringify(wizOps) === JSON.stringify(PATCH_OPS),
  "every Loom.Patch op is a host op, in the table's order",
  "wiz  " + JSON.stringify(wizOps) + "\nhost " + JSON.stringify(PATCH_OPS));
const extra = PATCH_OPS.filter((op) => !wizOps.includes(op));
ok(extra.length === 0, "every host op is one Loom.Patch can emit (no host-only op)",
  JSON.stringify(extra));
ok(JSON.stringify([...WIRE_OPS]) === JSON.stringify(PATCH_OPS),
  "wire.js's PATCH_OPS is the applier's table, not a second list");

// `toJson` writes the op through `Patch.op`, so the JSON name and the dispatch name cannot
// disagree: a literal `"op", "replace"` in `toJson` would be a second spelling.
{
  const toJson = loom.slice(loom.indexOf("def Web.Loom.Patch.toJson"));
  const finish = toJson.indexOf("\n\ndef Loom.patchesJson");
  const json = toJson.slice(0, finish);
  const literals = [...json.matchAll(/"op"\s*\(\s*Json\.mkStr\s+"([^"]+)"\s*\)/g)].map((m) => m[1]);
  ok(literals.length === 0, "toJson writes the op as p.op, not as a literal", JSON.stringify(literals));
  const uses = [...json.matchAll(/Json\.field "op" \(Json\.mkStr (p\.op)\)/g)].length;
  ok(uses === arms.length, "every toJson arm writes p.op", String(uses) + " of " + arms.length);
}

console.log(failed === 0 ? "loom patch ops: all checks passed" : `loom patch ops: ${failed} failure(s)`);
process.exit(failed === 0 ? 0 : 1);
