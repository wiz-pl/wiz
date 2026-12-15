import Tests.Groups.Loom

open Wiz

set_option compiler.extract_closed false

namespace Tests.Elab

/-! ## Web.Wire: the P0 wire constants, the adopt hash, the patch-op contract

The JavaScript half of the wire and the adopt contract is `web/framework/wire.js` and
`web/framework/adopt.js`; its browser-free test is `web/framework/wire_test.mjs`. These
cases pin the values that must agree across the boundary: the exact envelope version, the
`data-wiz-ssr` hash (FNV-1a 32 over the UTF-8 bytes; the expected digits below are the
vectors `wire_test.mjs` uses, so a change to one side fails both), and the patch op list.

**The patch-op contract.** `Web.Loom.Patch` (`lib/Web/Loom.wiz`) is the Wiz side: `toJson`
writes `p.op`, whose names come from `Patch.opOf`, an exhaustive `match` — a new
constructor without an `op` does not compile. The host side is `web/framework/runtime.js`
`OPS`, whose keys `PATCH_OPS` (`wire.js`) and the applier both read. Cases 4 and 5 below
pin the Wiz side, including the exact JSON the host is sent; the cross-boundary half —
every op the Wiz side emits is in the host's table — is
`web/framework/patch_ops_test.mjs`, because the full patch-op set is one JavaScript table
and asserting it on the Lean side would need a second copy (the duplication this removes).

The full Wiz monitor, protocol values and call/reply handlers are P1. The model and the
single validation table are `docs/notes/loom-wire-protocol.md`. -/

def wirePrelude : String := "import Deriving\nimport Web.Wire\n"

def wireGroup : Group where
  name := "wire"
  exercise := "lib/Web/Wire.wiz (wire version + adopt hash + patch ops)"
  cases := [
    { name := "version: the exact envelope version both sides use", run := fun _ =>
        okLoom (wirePrelude ++ "#eval Web.Wire.version")
          [r#""wiz.loom.wire/1""#] },
    { name := "adopt hash: FNV-1a 32 over UTF-8 (the JS wire_test vectors)", run := fun _ =>
        okLoom (wirePrelude ++
          "#eval Web.Wire.ssrHash \"\"\n" ++
          "#eval Web.Wire.ssrHash \"<div class=\\\"x\\\">a</div>\"\n" ++
          "#eval Web.Wire.ssrHash \"héllo ☃ 𝄞\"\n" ++
          "#eval Web.Wire.ssrHash \"<div><textarea id=\\\"editor\\\">x</textarea></div>\"")
          [r#""811c9dc5""#, r#""c7574f58""#, r#""04ec678c""#, r#""0dc601d0""#] },
    { name := "adopt hash: class attributes are part of the hash", run := fun _ =>
        okLoom (wirePrelude ++
          "#eval Text.String.eq (Web.Wire.ssrHash \"<div class=\\\"a\\\">x</div>\") (Web.Wire.ssrHash \"<div class=\\\"b\\\">x</div>\")\n" ++
          "#eval Text.String.eq (Web.Wire.ssrHash \"<div class=\\\"a\\\">x</div>\") (Web.Wire.ssrHash \"<div class=\\\"a\\\">x</div>\")")
          [".false", ".true"] },
    { name := "patch ops: every Web.Loom.Patch constructor has an op, and the JSON says it", run := fun _ =>
        okLoom ("import Deriving\nimport Json\nimport Web.Loom\n" ++
          "def ps : List Web.Loom.Patch :=\n" ++
          "  [.replace \"\" \"\", .text \"\" \"\", .setAttr \"\" \"\" \"\", .removeAttr \"\" \"\",\n" ++
          "   .insert \"\" 0 \"\", .remove \"\" 0, .move \"\" 0 0]\n" ++
          "#eval Json.render (Json.mkArr (Text.List.map Json.mkStr (Text.List.map (fun p => p.op) ps)))\n" ++
          "#eval Web.Loom.patchesJson ps")
          [r#""[\"replace\",\"text\",\"setAttr\",\"removeAttr\",\"insert\",\"remove\",\"move\"]""#,
           r#""[{\"op\":\"replace\",\"path\":\"\",\"html\":\"\"},{\"op\":\"text\",\"path\":\"\",\"text\":\"\"},{\"op\":\"setAttr\",\"path\":\"\",\"name\":\"\",\"value\":\"\"},{\"op\":\"removeAttr\",\"path\":\"\",\"name\":\"\"},{\"op\":\"insert\",\"path\":\"\",\"index\":0,\"html\":\"\"},{\"op\":\"remove\",\"path\":\"\",\"index\":0},{\"op\":\"move\",\"path\":\"\",\"src\":0,\"dst\":0}]""#] },
  ]

builtin_initialize registerGroup wireGroup

end Tests.Elab
