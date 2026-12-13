import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-! ## Web.Loom: the Loom UI framework for Wiz (lib/Web/Web.Loom.wiz)

The framework's own half is pure, so these cases are elaboration and evaluation:
deterministic SSR, lens-addressed local state and its patches, keyed reorder, event
dispatch, escaping, and the quantity-1 `Owned` state cell. `web/framework/test.mjs`
runs the browser half (patch application and event delegation) under Node against the
same tree, `web/framework/gen.wiz`. -/

/-- A counter Web.Playground.app (props-free), a keyed list, and `Msg`, shared by the cases. -/
def loomPrelude : String :=
  "import Deriving\nimport IO\nimport Optic\nimport Web.Loom\n" ++
  "inductive Msg where\n  | inc\n" ++
  "structure Web.Playground.Model where\n  count : Nat\n" ++
  "def countL : Optic.Lens Web.Playground.Model Nat := fun s => (s.count, fun n => Web.Playground.Model.mk n)\n" ++
  "def counterView (s : Web.Playground.Model) : Web.Loom.VNode Msg :=\n" ++
  "  Web.Loom.el \"div\" [Web.Loom.class \"counter\"]\n" ++
  "    [Web.Loom.el \"p\" List.nil [Web.Loom.text \"count \", Web.Loom.text (IO.Nat.toString s.count)],\n" ++
  "     Web.Loom.on \"click\" Msg.inc (Web.Loom.el \"button\" List.nil [Web.Loom.text \"+\"])]\n" ++
  "def Web.Playground.app : Web.Loom.App Web.Playground.Model Msg := Web.Loom.App.mk (Web.Playground.Model.mk 0)\n" ++
  "  (fun m s => match m with | .inc => Web.Loom.setState countL Nat.succ s) counterView\n" ++
  "def item (n : Nat) : Web.Loom.VNode Msg :=\n" ++
  "  Web.Loom.keyed (IO.Nat.toString n) (Web.Loom.el \"li\" List.nil [Web.Loom.text (IO.Nat.toString n)])\n" ++
  "def list (ns : List Nat) : Web.Loom.VNode Msg :=\n" ++
  "  Web.Loom.el \"ul\" List.nil (Web.Loom.map item ns)\n"

/-- Elaborate with every library importable; no errors, and these infos. -/
def okLoom (input : String) (infos : List String := []) : IO Unit := do
  let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := ← libLoader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render input
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  checkEq (repr infos).pretty (repr (s.messages.toList.map (·.text))).pretty

/-- Exactly one error, mentioning `fragment`, with every library importable. -/
def failsLoom (input : String) (fragment : String) : IO Unit := do
  let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := ← libLoader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render input
  unless errs.size == 1 do throw (IO.userError s!"expected one error, got {errs.size}: {errs}")
  unless (errs[0]!.splitOn fragment).length > 1 do
    throw (IO.userError s!"error does not mention '{fragment}':\n{errs[0]!}")

/-- The state format's little prelude (`Web.Draft`, `Web.Playground`). -/
def draftPrelude : String :=
  "import Web.Draft\nimport Web.Editor\nimport Web.Examples\nimport Web.Loom\nimport Web.Playground\n" ++
  "def custom : Web.Draft.State := Web.Draft.State.mk \"def one : Nat := 1\\n\" \"\"\n" ++
  "def listsState : Web.Draft.State := Web.Draft.State.mk (Web.Examples.codeOf \"lists\") \"lists\"\n" ++
  "def ready : Web.Playground.Page := Web.Playground.Page.effect Web.Playground.Page.initial \"enable\" \"1\" \"\"\n"

/-- A goals pane with one widget item, for the host/runtime boundary case. -/
def goalsPrelude : String :=
  "import Json\nimport Web.Goals\nimport Web.Loom\n" ++
  "inductive M where\n  | tag (n : Nat)\n  | span (s : String)\n  | key\n  | reconnect\n" ++
  "def item (body : String) : Json :=\n" ++
  "  let bundle := Json.mkObj\n" ++
  "    [Json.field \"schema\" (Json.mkStr \"wiz.widget/1\"),\n" ++
  "     Json.field \"kind\" (Json.mkStr \"plot\"),\n" ++
  "     Json.field \"html\" (Json.mkStr body)];\n" ++
  "  Json.mkObj [Json.field \"kind\" (Json.mkStr \"widget\"),\n" ++
  "    Json.field \"title\" (Json.mkStr \"p\"),\n" ++
  "    Json.field \"text\" (Json.mkStr (String.append \"WIZ_WIDGET:\" (Json.render bundle)))]\n" ++
  "def paneView (body : String) : String :=\n" ++
  "  Json.render (Json.mkObj\n" ++
  "    [Json.field \"state\" (Json.mkStr \"open\"),\n" ++
  "     Json.field \"goalsKind\" (Json.mkStr \"interactive\"),\n" ++
  "     Json.field \"termKind\" (Json.mkStr \"interactive\"),\n" ++
  "     Json.field \"items\" (Json.mkArr [item body])])\n" ++
  "def paneHtml (body : String) : String :=\n" ++
  "  Web.Loom.toHtml (Web.Goals.panel M.tag M.span M.reconnect M.key\n" ++
  "    (Web.Goals.effect Web.Goals.initial \"Optic.view\" (paneView body) \"\"))\n"

def loomGroup : Group where
  name := "loom"
  exercise := "lib/Web/Web.Loom.wiz (web UI framework)"
  cases := [
    { name := "SSR: a component tree renders deterministic HTML", run := fun _ =>
        okLoom (loomPrelude ++
          "#term Web.Loom.App.html Web.Playground.app (Web.Playground.Model.mk 2)\n" ++
          "#term Text.String.eq (Web.Loom.App.html Web.Playground.app (Web.Playground.Model.mk 2)) (Web.Loom.App.html Web.Playground.app (Web.Playground.Model.mk 2))")
          [r#""<div class=\"counter\"><p>count 2</p><button data-wiz-on-click=\"0\">+</button></div>""#,
           ".true"] },
    { name := "SSR hash: the normalised tree, not the HTML spelling, is the identity", run := fun _ =>
        okLoom (loomPrelude ++
          "def hashA : Web.Loom.VNode Msg := Web.Loom.el \"div\" [Web.Loom.attr \"class\" \"x\", Web.Loom.attr \"id\" \"y\"] [Web.Loom.text \"a   b\"]\n" ++
          "def hashB : Web.Loom.VNode Msg := Web.Loom.el \"div\" [Web.Loom.attr \"id\" \"y\", Web.Loom.attr \"class\" \"x\"] [Web.Loom.text \"a b\"]\n" ++
          "def hashC : Web.Loom.VNode Msg := Web.Loom.el \"div\" [Web.Loom.attr \"class\" \"x\", Web.Loom.attr \"id\" \"z\"] [Web.Loom.text \"a   b\"]\n" ++
          "def keyA : Web.Loom.VNode Msg := Web.Loom.keyed \"a\" (Web.Loom.el \"li\" List.nil [Web.Loom.text \"x\"])\n" ++
          "def keyB : Web.Loom.VNode Msg := Web.Loom.keyed \"b\" (Web.Loom.el \"li\" List.nil [Web.Loom.text \"x\"])\n" ++
          "#term Text.String.eq (Web.Loom.Rendered.ssrHash (Web.Loom.render hashA)) (Web.Loom.Rendered.ssrHash (Web.Loom.render hashB))\n" ++
          "#term Text.String.eq (Web.Loom.Rendered.ssrHash (Web.Loom.render hashA)) (Web.Loom.Rendered.ssrHash (Web.Loom.render hashC))\n" ++
          "#term Text.String.eq (Web.Loom.Rendered.ssrHash (Web.Loom.render keyA)) (Web.Loom.Rendered.ssrHash (Web.Loom.render keyB))\n" ++
          "#term Text.String.startsWith (Web.Loom.Rendered.ssrHash (Web.Loom.render hashA)) \"t1-\"")
          [".true", ".false", ".false", ".true"] },
    { name := "state: a dispatch is a lens update, and its patch is one text node", run := fun _ =>
        okLoom (loomPrelude ++
          "#term Web.Loom.App.html Web.Playground.app (Web.Loom.App.dispatch Web.Playground.app (Web.Playground.Model.mk 2) 0)\n" ++
          "#term Web.Loom.App.patches Web.Playground.app (Web.Playground.Model.mk 2) (Web.Playground.Model.mk 3)")
          [r#""<div class=\"counter\"><p>count 3</p><button data-wiz-on-click=\"0\">+</button></div>""#,
           r#""[{\"op\":\"text\",\"path\":\"0.0.0\",\"text\":\"count 3\"}]""#] },
    { name := "keyed lists: a rotation is two moves, not a re-render", run := fun _ =>
        okLoom (loomPrelude ++
          "#term Web.Loom.patchesJson (Web.Loom.Rendered.diff (Web.Loom.render (list [1, 2, 3])) (Web.Loom.render (list [2, 3, 1])))\n" ++
          "#term Web.Loom.patchesJson (Web.Loom.Rendered.diff (Web.Loom.render (list [1, 2])) (Web.Loom.render (list [1, 2])))")
          [r#""[{\"op\":\"move\",\"path\":\"0\",\"src\":1,\"dst\":0},{\"op\":\"move\",\"path\":\"0\",\"src\":2,\"dst\":1}]""#,
           r#""[]""#] },
    { name := "events: the handler's event name is checked", run := fun _ =>
        okLoom (loomPrelude ++
          "#term Web.Loom.App.html Web.Playground.app (Web.Loom.App.event Web.Playground.app (Web.Playground.Model.mk 2) \"click\" 0)\n" ++
          "#term Web.Loom.App.html Web.Playground.app (Web.Loom.App.event Web.Playground.app (Web.Playground.Model.mk 2) \"keydown\" 0)\n" ++
          "#term Web.Loom.App.html Web.Playground.app (Web.Loom.App.dispatch Web.Playground.app (Web.Playground.Model.mk 2) 9)")
          [r#""<div class=\"counter\"><p>count 3</p><button data-wiz-on-click=\"0\">+</button></div>""#,
           r#""<div class=\"counter\"><p>count 2</p><button data-wiz-on-click=\"0\">+</button></div>""#,
           r#""<div class=\"counter\"><p>count 2</p><button data-wiz-on-click=\"0\">+</button></div>""#] },
    { name := "escaping: text and attributes are escaped; raw is the trust boundary", run := fun _ =>
        okLoom ("import Web.Loom\ninductive Msg where\n  | x\n" ++
          "#term Web.Loom.toHtml (Web.Loom.text \"<b> & 'x'\" : Web.Loom.VNode Msg)\n" ++
          "#term Web.Loom.toHtml (Web.Loom.raw \"<b>ok</b>\" : Web.Loom.VNode Msg)\n" ++
          "#term Web.Loom.toHtml (Web.Loom.el \"p\" [Web.Loom.attr \"title\" \"a\\\"b\"] [Web.Loom.text \"x\"] : Web.Loom.VNode Msg)")
          [r#""&lt;b&gt; &amp; &#39;x&#39;""#,
           r#""<b>ok</b>""#,
           r#""<p title=\"a&quot;b\">x</p>""#] },
    { name := "Goals: widget payloads are the host's, never raw markup", run := fun _ =>
        okLoom (goalsPrelude ++
          "#term Text.String.contains (paneHtml \"<svg onload='alert(1)'></svg>\") \"onload\"\n" ++
          "#term Text.String.contains (paneHtml \"<iframe SRC='https://evil.invalid/'></iframe>\") \"iframe\"\n" ++
          "#term Text.String.contains (paneHtml \"<svg><foreignObject><div>x</div></foreignObject></svg>\") \"foreignObject\"\n" ++
          "#term Text.String.contains (paneHtml \"<a HREF='javascript:alert(1)'>x</a>\") \"javascript:\"\n" ++
          "#term Text.String.contains (paneHtml \"<svg xmlns='http://example.invalid/'></svg>\") \"example.invalid\"")
          [".false", ".false", ".false", ".false", ".false"] },
    { name := "events: two events on one element are two attributes", run := fun _ =>
        okLoom ("import Web.Loom\ninductive Msg where\n  | a\n  | b\n" ++
          "#term Web.Loom.toHtml (Web.Loom.on \"click\" Msg.a (Web.Loom.on \"keydown\" Msg.b (Web.Loom.el \"button\" List.nil [Web.Loom.text \"x\"])) : Web.Loom.VNode Msg)")
          [r#""<button data-wiz-on-click=\"0\" data-wiz-on-keydown=\"1\">x</button>""#] },
    { name := "events: onPrevent marks the handler and the runtime decides", run := fun _ =>
        okLoom ("import Web.Loom\ninductive Msg where\n  | a\n  | b\n" ++
          "#term Web.Loom.toHtml (Web.Loom.onPrevent \"keydown\" Msg.a (Web.Loom.el \"textarea\" List.nil List.nil) : Web.Loom.VNode Msg)\n" ++
          "#term Web.Loom.toHtml (Web.Loom.onPrevent \"keydown\" Msg.b (Web.Loom.on \"input\" Msg.a (Web.Loom.el \"textarea\" List.nil List.nil)) : Web.Loom.VNode Msg)")
          [r#""<textarea data-wiz-on-keydown=\"0\" data-wiz-prevent-keydown=\"1\"></textarea>""#,
           r#""<textarea data-wiz-on-keydown=\"0\" data-wiz-prevent-keydown=\"1\" data-wiz-on-input=\"1\"></textarea>""#] },
    { name := "owned state: a quantity-1 cell is updated and ends once", run := fun _ =>
        okLoom ("import Web.Loom\n" ++
          "#term Web.Loom.Owned.end (Web.Loom.Owned.update (Web.Loom.Owned.new 1) Nat.succ)\n" ++
          "#term Web.Loom.Owned.end (Web.Loom.Owned.set (Web.Loom.Owned.new 1) 7)")
          ["2", "7"] },
    { name := "owned state: using the cell twice is a type error", run := fun _ =>
        failsLoom ("import Web.Loom\n" ++
          "def bad (1 o : Web.Loom.Owned Nat) : Nat :=\n" ++
          "  let a := Web.Loom.Owned.read o (fun _ => 1);\n" ++
          "  let b := Web.Loom.Owned.read o (fun _ => 2);\n" ++
          "  a + b\n") "declared with quantity 1 but used ω" },
    { name := "owned state: dropping the cell is a type error", run := fun _ =>
        failsLoom ("import Web.Loom\n" ++
          "def worse (1 o : Web.Loom.Owned Nat) : Nat := 0\n") "declared with quantity 1 but used 0" },
    { name := "composition: mapMsg lifts a child's messages and keeps the handler index", run := fun _ =>
        -- A child component with its own `Msg` composes into a page: the wrapper maps
        -- every handler (and only the handlers), so the page's dispatch sees `Web.Playground.Page.child`.
        okLoom ("import IO\nimport Web.Loom\n" ++
          "inductive Child where\n  | tap\n" ++
          "inductive Web.Playground.Page where\n  | child (m : Child)\n" ++
          "structure Web.Playground.Model where\n  tag : Nat\n" ++
          "def child : Web.Loom.VNode Child :=\n" ++
          "  Web.Loom.on \"click\" Child.tap (Web.Loom.el \"button\" List.nil [Web.Loom.text \"x\"])\n" ++
          "def Web.Playground.app : Web.Loom.App Web.Playground.Model Web.Playground.Page := Web.Loom.App.mk (Web.Playground.Model.mk 0)\n" ++
          "  (fun m s => match m with | .child _ => Web.Playground.Model.mk 1)\n" ++
          "  (fun _ => Web.Loom.el \"div\" List.nil [Web.Loom.mapMsg Web.Playground.Page.child child])\n" ++
          "#term Web.Loom.toHtml (Web.Loom.mapMsg Web.Playground.Page.child child)\n" ++
          "#term (Web.Loom.App.dispatch Web.Playground.app (Web.Playground.Model.mk 0) 0).tag\n" ++
          "#term (Web.Loom.App.dispatch Web.Playground.app (Web.Playground.Model.mk 0) 1).tag")
          [r#""<button data-wiz-on-click=\"0\">x</button>""#, "1", "0"] },
    { name := "state: base64url round-trips text, and refuses non-canonical input", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Web.Draft.base64UrlEncode \"hello world\\n\"\n" ++
          "#term Text.String.eq (match Web.Draft.base64UrlDecode (Web.Draft.base64UrlEncode \"λ → ∀ 😀\") with | .some s => s | .none => \"\") \"λ → ∀ 😀\"\n" ++
          "#term Web.Draft.base64UrlDecode \"ab\"\n" ++
          "#term Web.Draft.base64UrlDecode \"a\"\n" ++
          "#term Web.Draft.base64UrlDecode \"%\"")
          [r#""aGVsbG8gd29ybGQK""#, ".true", ".none", ".none", ".none"] },
    { name := "state: the fragment is a preset id or the base64url code", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Web.Draft.encodeFragment listsState\n" ++
          "#term match Web.Draft.decodeFragment \"#preset=lists\" with | .some s => s.preset | .none => \"none\"\n" ++
          "#term Text.String.eq (match Web.Draft.decodeFragment (Web.Draft.encodeFragment custom) with | .some s => s.code | .none => \"\" ) custom.code\n" ++
          "#term Web.Draft.decodeFragment \"#preset=nope\"\n" ++
          "#term Web.Draft.decodeFragment \"#code=ab\"\n" ++
          "#term Web.Draft.decodeFragment \"\"")
          ["\"#preset=lists\"", r#""lists""#, ".true", ".none", ".none", ".none"] },
    { name := "state: the draft is versioned JSON, and a stale preset is dropped", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Text.String.eq (match Web.Draft.parseDraft (Web.Draft.serializeDraft custom) with | .some s => s.code | .none => \"\" ) custom.code\n" ++
          "#term match Web.Draft.parseDraft \"{\\\"version\\\":1,\\\"code\\\":\\\"custom\\\",\\\"preset\\\":\\\"lists\\\"}\" with | .some s => s.preset | .none => \"none\"\n" ++
          "#term Web.Draft.parseDraft \"{\\\"version\\\":2,\\\"code\\\":\\\"x\\\"}\"\n" ++
          "#term Web.Draft.parseDraft \"not json\"")
          [".true", r#""""#, ".none", ".none"] },
    { name := "state: the embedded Prelude is added only when there is no import", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Text.String.eq (Web.Draft.withPrelude \"def one : Nat := 1\") \"import Prelude\\n\\ndef one : Nat := 1\"\n" ++
          "#term Text.String.eq (Web.Draft.withPrelude \"import Prelude\\ndef one : Nat := 1\") \"import Prelude\\ndef one : Nat := 1\"\n" ++
          "#term Text.String.eq (Web.Draft.withPrelude \"  import Std\\ndef one : Nat := 1\") \"  import Std\\ndef one : Nat := 1\"\n" ++
          "#term Text.String.eq (Web.Draft.withPrelude \"imported : Nat := 1\") \"import Prelude\\n\\nimported : Nat := 1\"")
          [".true", ".true", ".true", ".true"] },
    { name := "page: a step asks for effects and an ack clears them", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Web.Playground.Page.requests Web.Playground.Page.initial\n" ++
          "#term Text.String.contains (Web.Playground.Page.requests (Web.Playground.Page.update Web.Playground.PageMsg.share \"\" Web.Playground.Page.initial)) \"\\\"kind\\\":\\\"share\\\"\"\n" ++
          "#term Text.String.contains (Web.Playground.Page.requests (Web.Playground.Page.update Web.Playground.PageMsg.share \"\" Web.Playground.Page.initial)) \"#preset=basics\"\n" ++
          "#term Web.Playground.Page.requests (Web.Playground.Page.ack (Web.Playground.Page.ack (Web.Playground.Page.update Web.Playground.PageMsg.share \"\" Web.Playground.Page.initial) \"share\") \"sync\")\n" ++
          "#term Text.String.contains (Web.Playground.Page.requests (Web.Playground.Page.update Web.Playground.PageMsg.save \"\" Web.Playground.Page.initial)) \"\\\"kind\\\":\\\"save\\\"\"")
          [r#""[]""#, ".true", ".true", r#""[]""#, ".true"] },
    { name := "page: an effect updates the page without a request", run := fun _ =>
        okLoom (draftPrelude ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"finished\" \"ok\\n3 : Nat\" \"done in 4 ms\").output.count\n" ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"finished\" \"ok\\n3 : Nat\" \"done in 4 ms\").output.statusKind\n" ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"failed\" \"error: x\" \"exit code 3\").output.count\n" ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"failed\" \"error: x\" \"exit code 3\").output.statusKind\n" ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"enable\" \"1\" \"\").editor.disabled\n" ++
          "#term Web.Playground.Page.requests (Web.Playground.Page.effect Web.Playground.Page.initial \"finished\" \"ok\" \"done\")\n" ++
          "#term (Web.Playground.Page.update (Web.Playground.PageMsg.editor Web.Editor.WebEditor.Msg.input) \"custom\" ready).preset\n" ++
          "#term (Web.Playground.Page.update (Web.Playground.PageMsg.editor Web.Editor.WebEditor.Msg.input) (Web.Examples.codeOf \"lists\") ready).preset")
          [r#""2 lines""#, r#""ready""#, r#""exit code 3""#, r#""error""#, ".false", r#""[]""#,
           r#""""#, r#""lists""#] },
    { name := "page: the load precedence is fragment, draft, default", run := fun _ =>
        okLoom (draftPrelude ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"load\" (Web.Draft.encodeFragment listsState) \"\").preset\n" ++
          "#term Text.String.eq (Web.Playground.Page.effect Web.Playground.Page.initial \"load\" (Web.Draft.encodeFragment listsState) \"\").editor.text (Web.Examples.codeOf \"lists\")\n" ++
          "#term Text.String.eq (Web.Playground.Page.effect Web.Playground.Page.initial \"load\" \"\" (Web.Draft.serializeDraft custom)).editor.text custom.code\n" ++
          "#term Text.String.eq (Web.Playground.Page.effect Web.Playground.Page.initial \"load\" \"#nope\" \"\").editor.text (Web.Examples.codeOf Web.Examples.defaultExampleId)\n" ++
          "#term (Web.Playground.Page.effect Web.Playground.Page.initial \"load\" \"#nope\" \"\").note")
          [r#""lists""#, ".true", ".true", ".true", r#""ignored an invalid playground link""#] },
    { name := "page: the keyboard policy consumes only its shortcuts", run := fun _ =>
        okLoom (draftPrelude ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"keydown\\n5\\nEnter\\nc\") ready\n" ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"keydown\\n5\\nEnter\") ready\n" ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"keydown\\n5\\ns\\ncm\") ready\n" ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"click\\n5\\n\") ready\n" ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"keydown\\n5\\nTab\") ready\n" ++
          "#term Web.Playground.Page.consume (Web.Loom.splitEvent \"keydown\\n5\\nTab\\n@3@7\") ready\n" ++
          "#term (Web.Playground.Page.update Web.Playground.PageMsg.key \"Enter\\nc\" ready).loads\n" ++
          "#term (Web.Playground.Page.update Web.Playground.PageMsg.key \"Enter\" ready).loads\n" ++
          "#term (Web.Playground.Page.update Web.Playground.PageMsg.key \"s\\nm\" ready).save\n" ++
          "#term (Web.Playground.Page.update Web.Playground.PageMsg.key \"Tab\\n@1@2\" ready).edits\n" ++
          "#term Text.String.contains (Web.Playground.Page.requests (Web.Playground.Page.update Web.Playground.PageMsg.key \"Tab\\n@1@2\" ready)) \"\\\"kind\\\":\\\"edit\\\"\"")
          [".true", ".false", ".true", ".false", ".true", ".true", "1", "0", "1", "1", ".true"] },
    { name := "editor rules: positions are UTF-16, as the LSP wire format is", run := fun _ =>
        okLoom ("import Web.EditorModel\n" ++
          "#term (Web.EditorModel.positionFromOffset (Web.EditorModel.index \"a😀b\\nc\") 3).line\n" ++
          "#term (Web.EditorModel.positionFromOffset (Web.EditorModel.index \"a😀b\\nc\") 3).character\n" ++
          "#term Web.EditorModel.offsetFromPosition (Web.EditorModel.index \"a😀b\\nc\") (Web.EditorModel.Position.mk 1 1)\n" ++
          "#term Web.EditorModel.offsetFromPosition (Web.EditorModel.index \"ab\\ncd\") (Web.EditorModel.Position.mk 0 5)\n" ++
          "#term (Web.EditorModel.codePointPositionFromOffset (Web.EditorModel.index \"a😀b\\nc\") 3).character\n" ++
          "#term Web.EditorModel.utf16OffsetFromCodePoints (Web.EditorModel.index \"a😀b\\nc\") 2\n" ++
          "#term Web.EditorModel.codePointOffsetFromUtf16 (Web.EditorModel.index \"a😀b\\nc\") 3")
          ["0", "3", "6", "2", "2", "3", "2"] },
    { name := "editor rules: a diagnostic becomes merged, line-clipped spans", run := fun _ =>
        okLoom ("import Json\nimport Web.EditorModel\n" ++
          "def one := \"[{\\\"range\\\":{\\\"start\\\":{\\\"line\\\":0,\\\"character\\\":13},\\\"end\\\":{\\\"line\\\":0,\\\"character\\\":17}},\\\"severity\\\":1,\\\"message\\\":\\\"unknown identifier\\\"}]\"\n" ++
          "def multi := \"[{\\\"range\\\":{\\\"start\\\":{\\\"line\\\":0,\\\"character\\\":4},\\\"end\\\":{\\\"line\\\":2,\\\"character\\\":2}},\\\"severity\\\":2,\\\"message\\\":\\\"w\\\"}]\"\n" ++
          "def overlap := \"[{\\\"range\\\":{\\\"start\\\":{\\\"line\\\":0,\\\"character\\\":1},\\\"end\\\":{\\\"line\\\":0,\\\"character\\\":4}},\\\"severity\\\":2,\\\"message\\\":\\\"warning\\\"},{\\\"range\\\":{\\\"start\\\":{\\\"line\\\":0,\\\"character\\\":2},\\\"end\\\":{\\\"line\\\":0,\\\"character\\\":5}},\\\"severity\\\":1,\\\"message\\\":\\\"error\\\"}]\"\n" ++
          "#term List.length (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"def f : Nat := nope\\n\") one 0)\n" ++
          "#term Text.String.contains (Web.EditorModel.segmentsJson (Web.EditorModel.index \"def f : Nat := nope\\n\") one 0) \"\\\"start\\\":13\"\n" ++
          "#term List.length (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"one two\\nthree four\\nfive\") multi 0)\n" ++
          "#term Text.String.contains (Web.EditorModel.segmentsJson (Web.EditorModel.index \"one two\\nthree four\\nfive\") multi 0) \"\\\"start\\\":19\"\n" ++
          "#term List.length (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"abcdef\") overlap 0)\n" ++
          "#term match Text.List.head (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"abcdef\") overlap 0) with | .some s => s.severity | .none => 0\n" ++
          "#term match Text.List.head (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"abcdef\") overlap 0) with | .some s => s.stop | .none => 0\n" ++
          "#term List.length (Web.EditorModel.squiggleSegments (Web.EditorModel.index \"ab\") \"[{\\\"range\\\":{\\\"start\\\":{\\\"line\\\":4,\\\"character\\\":0}}}]\" 0)")
          ["1", ".true", "3", ".true", "1", "1", "5", "0"] },
    { name := "editor rules: completions filter, order, move and insert", run := fun _ =>
        okLoom ("import Json\nimport Web.EditorModel\n" ++
          "def items := \"[{\\\"label\\\":\\\"Nat.add\\\"},{\\\"label\\\":\\\"Nat.sub\\\"},{\\\"label\\\":\\\"natPred\\\"},{\\\"label\\\":\\\"Bool.and\\\"},{\\\"label\\\":\\\"Nat.succ\\\",\\\"sortText\\\":\\\"0\\\"},{\\\"label\\\":\\\"add\\\"}]\"\n" ++
          "def names (xs : List Json) : List String := Text.List.map Web.EditorModel.itemLabel xs\n" ++
          "#term List.length (Web.EditorModel.completionItems items)\n" ++
          "#term Text.String.intercalate \",\" (names (Web.EditorModel.filterCompletions (Web.EditorModel.completionItems items) \"Nat.ad\" 0))\n" ++
          "#term Text.String.intercalate \",\" (names (Web.EditorModel.filterCompletions (Web.EditorModel.completionItems items) \"NAT.S\" 0))\n" ++
          "#term Text.String.intercalate \",\" (names (Web.EditorModel.filterCompletions (Web.EditorModel.completionItems items) \"add\" 0))\n" ++
          "#term (Web.EditorModel.identifierPrefix (Web.EditorModel.index \"def foo := Nat.ad\") 17).1\n" ++
          "#term (Web.EditorModel.identifierPrefix (Web.EditorModel.index \"def foo := Nat.ad\") 17).2\n" ++
          "#term Web.EditorModel.completionScore (Json.mkObj [(\"label\", Json.mkStr \"Nat.add\")]) \"dd\"\n" ++
          "#term Web.EditorModel.intString (Web.EditorModel.moveSelection (Web.EditorModel.intOf \"0\") (Web.EditorModel.intOf \"-1\") (Web.EditorModel.intOf \"3\"))\n" ++
          "#term Web.EditorModel.intString (Web.EditorModel.moveSelection (Web.EditorModel.intOf \"2\") (Web.EditorModel.intOf \"1\") (Web.EditorModel.intOf \"3\"))\n" ++
          "#term Web.EditorModel.stripSnippet \"foo ${1:bar} $2 ${0}\"\n" ++
          "#term (Web.EditorModel.acceptCompletion \"def x := tw\" \"{\\\"label\\\":\\\"twice\\\"}\" 11).text\n" ++
          "#term (Web.EditorModel.acceptCompletion \"def x := tw\" \"{\\\"label\\\":\\\"twice\\\"}\" 11).caret\n" ++
          "#term (Web.EditorModel.acceptCompletion \"😀 tw\" \"{\\\"label\\\":\\\"twice\\\"}\" 5).caret\n" ++
          "#term Web.EditorModel.completionTrigger (Web.EditorModel.index \"-- no\") \"t\" 5\n" ++
          "#term Web.EditorModel.completionTrigger (Web.EditorModel.index \"-- x\\n\") \"t\" 5")
          ["6", r#""Nat.add,add""#, r#""Nat.succ,Nat.sub""#, r#""add,Nat.add""#, "11",
           r#""Nat.ad""#, "2", r#""2""#, r#""0""#, r#""foo bar  ""#, r#""def x := twice""#, "14", "8",
           ".false", ".true"] },
    { name := "editor rules: Tab indents a line or a selection as a host edit", run := fun _ =>
        okLoom ("import Web.EditorModel\n" ++
          "def atCaret := Web.EditorModel.indentJson \"a\\nb\\nc\" \"1\" \"1\"\n" ++
          "def selected := Web.EditorModel.indentJson \"a\\nb\\nc\" \"0\" \"3\"\n" ++
          "#term Text.String.contains atCaret \"\\\"insert\\\":\\\"  \\\"\"\n" ++
          "#term Text.String.contains atCaret \"\\\"from\\\":1\"\n" ++
          "#term Text.String.contains selected \"  a\"\n" ++
          "#term Text.String.contains selected \"  b\"\n" ++
          "#term Text.String.contains selected \"\\\"from\\\":0\"\n" ++
          "#term Text.String.contains selected \"\\\"to\\\":3\"")
          [".true", ".true", ".true", ".true", ".true", ".true"] },
    { name := "editor rules: the position index is a versioned line table that round-trips", run := fun _ =>
        okLoom ("import Web.EditorModel\n" ++
          "def text := \"ab\\ncd\\nef\"\n" ++
          "def i := Web.EditorModel.indexVersion 7 text\n" ++
          "def j := Web.EditorModel.indexFromJson text (Web.EditorModel.indexJson 7 text)\n" ++
          "#term i.length\n" ++
          "#term (Web.EditorModel.positionFromOffset i 4).line\n" ++
          "#term (Web.EditorModel.positionFromOffset i 4).character\n" ++
          "#term (Web.EditorModel.positionFromOffset j 4).line\n" ++
          "#term Web.EditorModel.offsetFromPosition j (Web.EditorModel.Position.mk 1 2)\n" ++
          "#term (Web.EditorModel.indexAt i 7 text).version\n" ++
          "#term (Web.EditorModel.indexAt i 8 text).version")
          ["8", "1", "1", "1", "5", "7", "8"] },
    { name := "editor rules: the selfhost index answers term, goals and declarations", run := fun _ =>
        okLoom ("import Web.EditorModel\n" ++
          "def text := \"def f (n : Nat) : Nat := n\\n\"\n" ++
          "def p := 16\n" ++
          "def entries := \"[{\\\"s\\\":41,\\\"e\\\":42,\\\"kind\\\":\\\"term\\\",\\\"expected\\\":\\\"Nat\\\"}," ++
          "{\\\"s\\\":41,\\\"e\\\":42,\\\"kind\\\":\\\"goal\\\",\\\"goals\\\":[\\\"n : Nat\\\\n⊢ Nat\\\"]}," ++
          "{\\\"s\\\":20,\\\"e\\\":21,\\\"kind\\\":\\\"decl\\\",\\\"name\\\":\\\"f\\\",\\\"detail\\\":\\\"Nat → Nat\\\",\\\"ckind\\\":3}]\"\n" ++
          "def ix := Web.EditorModel.lspIndexJson text \"import Prelude\\n\\n\" entries\n" ++
          "#term Web.EditorModel.lspIndexSize ix\n" ++
          "#term Text.String.contains (Web.EditorModel.lspTermGoalJson text ix 25) \"\\\"goal\\\":\\\"Nat\\\"\"\n" ++
          "#term Text.String.contains (Web.EditorModel.lspGoalJson text ix 25) \"⊢ Nat\"\n" ++
          "#term Text.String.contains (Web.EditorModel.lspDeclarationsJson text ix) \"\\\"label\\\":\\\"f\\\"\"\n" ++
          "#term Text.String.contains (Web.EditorModel.lspDeclarationJson text ix \"f\") \"\\\"kind\\\":3\"\n" ++
          "#term Web.EditorModel.lspTermGoalJson text ix 0")
          ["3", ".true", ".true", ".true", ".true", r#""null""#] },
    { name := "selfhost: commands split at column 0 and the engine's lines become diagnostics", run := fun _ =>
        -- The in-page server's pure half (`Web.Selfhost`): the command splitter (doc
        -- comments and attributes belong to the command; a block comment, an indented
        -- line and a `mutual` body do not start one) and the engine's output lines as
        -- diagnostics (a result is information, a parse error is placed at its token).
        okLoom ("import Web.Selfhost\n" ++
          "def src := \"import Prelude\\n-- a comment\\n/-- doc -/\\ndef twice (n : Nat) : Nat := n + n\\n\\n@[simp]\\ntheorem t : Nat := 0\\n/- a block\\ndef notACommand : Nat := 0\\n-/\\n#check twice\\n#eval twice 21\\n\"\n" ++
          "def cmds := Web.Selfhost.commandsJson src\n" ++
          "#term Text.String.contains cmds \"\\\"keyword\\\":\\\"theorem\\\"\"\n" ++
          "#term Text.String.contains cmds \"\\\"silent\\\":true\"\n" ++
          "#term Text.String.contains cmds \"\\\"result\\\":true\"\n" ++
          "def ds := Web.Selfhost.diagnosticsOutputJson \"import Prelude\\ndef twice (n : Nat) : Nat := n + n\\n#eval twice 21\\n\" \"twice : Nat → Nat\\n42\\n\"\n" ++
          "#term Text.String.contains ds \"\\\"message\\\":\\\"42\\\"\"\n" ++
          "#term Text.String.contains ds \"\\\"severity\\\":3\"\n" ++
          "def bad := Web.Selfhost.diagnosticsOutputJson \"def a : Nat := 1\\n\" \"error: one\\nerror: two\\n\"\n" ++
          "#term Text.String.contains bad \"position unknown\"\n" ++
          "def parsed := Web.Selfhost.diagnosticsOutputJson \"def a : Nat := 1\\n-- 😀\\ndef b : Nat := @@ 2\\n\" \"a : Nat\\nparse error 53: unexpected token '@@'\\n\"\n" ++
          "#term Text.String.contains parsed \"parse-error\"\n" ++
          "#term Text.String.contains parsed \"\\\"character\\\":15\"")
          [".true", ".true", ".true", ".true", ".true", ".true", ".true", ".true"] },
    { name := "selfhost: the Prelude rule and the declaration answers are the runtime's", run := fun _ =>
        -- `withPrelude` adds `import Prelude\n\n` only when the source has no `import`;
        -- completion/hover/definition are decoded from the check's declaration index,
        -- not from the caret or the source text in the shim.
        okLoom ("import Json\nimport Web.EditorModel\nimport Web.Selfhost\n" ++
          "def text := \"def twice (n : Nat) : Nat := n + n\\ndef pred (n : Nat) : Nat := n\\n#term twice\\n\"\n" ++
          "def ix := Web.EditorModel.lspIndexJson text \"import Prelude\\n\\n\" \"[{\\\"s\\\":20,\\\"e\\\":25,\\\"kind\\\":\\\"decl\\\",\\\"name\\\":\\\"twice\\\",\\\"detail\\\":\\\"(n : Nat) → Nat\\\",\\\"ckind\\\":3},{\\\"s\\\":54,\\\"e\\\":58,\\\"kind\\\":\\\"decl\\\",\\\"name\\\":\\\"pred\\\",\\\"detail\\\":\\\"Nat → Nat\\\",\\\"ckind\\\":3}]\"\n" ++
          "#term Text.String.contains (Web.Selfhost.preludeJson \"def a : Nat := 1\") \"import Prelude\"\n" ++
          "#term Text.String.contains (Web.Selfhost.preludeJson \"import Prelude\\ndef a : Nat := 1\") \"\\\"prefix\\\":\\\"\\\"\"\n" ++
          "#term Text.String.contains (Web.Selfhost.completionPrefixJson \"x := tw\" 7) \"\\\"prefix\\\":\\\"tw\\\"\"\n" ++
          "#term Text.String.contains (Web.Selfhost.wordAtJson \"def twice (n : Nat)\" 6) \"\\\"word\\\":\\\"twice\\\"\"\n" ++
          "def completion := Web.Selfhost.completionJson text ix \"{\\\"line\\\":2,\\\"character\\\":8}\"\n" ++
          "#term Text.String.contains completion \"\\\"newText\\\":\\\"twice\\\"\"\n" ++
          "#term Text.String.contains completion \"\\\"character\\\":6\"\n" ++
          "#term Text.String.contains (Web.Selfhost.hoverJson text ix \"{\\\"line\\\":2,\\\"character\\\":10}\") \"twice : (n : Nat) → Nat\"\n" ++
          "#term Text.String.contains (Web.Selfhost.definitionJson text ix \"{\\\"line\\\":2,\\\"character\\\":10}\" \"file:///x.wiz\") \"file:///x.wiz\"\n" ++
          "#term Text.String.contains (Web.Selfhost.filterCompletionsJson \"[{\\\"label\\\":\\\"twice\\\",\\\"kind\\\":3},{\\\"label\\\":\\\"pred\\\",\\\"kind\\\":3}]\" \"tw\" \"200\") \"twice\"\n" ++
          "#term Web.Selfhost.hoverJson text ix \"{\\\"line\\\":1,\\\"character\\\":2}\"")
          [".true", ".true", ".true", ".true",
           ".true", ".true", ".true", ".true", ".true", r#""null""#] },
    { name := "session: a step diffs against the retained tree (one render per effect)", run := fun _ =>
        okLoom (loomPrelude ++
          "def live : Web.Loom.LiveApp Web.Playground.Model Msg := Web.Loom.LiveApp.mk (Web.Playground.Model.mk 0)\n" ++
          "  (fun m _ s => match m with | .inc => Web.Loom.setState countL Nat.succ s) counterView\n" ++
          "def s0 : Web.Loom.Session Web.Playground.Model Msg := Web.Loom.LiveApp.session live\n" ++
          "def stepped := Web.Loom.LiveApp.stepSession live s0 \"click\\n0\\n\"\n" ++
          "#term stepped.1.state.count\n" ++
          "#term Web.Loom.patchesJson stepped.2\n" ++
          "#term Text.String.eq (Web.Loom.LiveApp.effectSessionJson live stepped.1 (Web.Playground.Model.mk 5)).1.rendered.html (Web.Loom.App.html Web.Playground.app (Web.Playground.Model.mk 5))")
          ["1", r#""[{\"op\":\"text\",\"path\":\"0.0.0\",\"text\":\"count 1\"}]""#, ".true"] },
    { name := "shells: a page is one runtime, and it renders once per event (audit cluster 5)", run := fun _ =>
        -- `Web.Loom.Shell` is what every page shell (`web/playground-ui.wiz` and friends) is
        -- built from: the session, the SSR and the hash, the step, the one effect, and
        -- `"batch"`. The page supplies its Web.Playground.app, its effect interpreter, its requests and
        -- its key policy and nothing else. The one render per event is the session's
        -- shape (`advance` renders the next state and diffs the retained tree, checked by
        -- the `session:` case above); what this case pins is that the shell's patches are
        -- `Rendered.diff (render s) (render s')` for steps, effects and batches, that a
        -- batch equals its effects one at a time, and that the no-ops are `[]`.
        okLoom (loomPrelude ++
          -- One page, five fields of state, two effects (`"n"`, `"note"`), a request the
          -- shell reads, and a key policy the shell reads.
          "structure P where\n" ++
          "  n : Nat\n" ++
          "  note : String\n" ++
          "def pView (s : P) : Web.Loom.VNode Msg :=\n" ++
          "  Web.Loom.el \"div\" [] [Web.Loom.text (IO.Nat.toString s.n), Web.Loom.text \" \", Web.Loom.text s.note,\n" ++
          "    Web.Loom.on \"click\" Msg.inc (Web.Loom.el \"button\" [] [Web.Loom.text \"+\"])]\n" ++
          "def pApp : Web.Loom.LiveApp P Msg := Web.Loom.LiveApp.mk\n" ++
          "  (P.mk 0 \"\") (fun m _ s => match m with | .inc => { s with n := s.n + 1 }) pView\n" ++
          "def pShell : Web.Loom.Shell P Msg := Web.Loom.Shell.mk pApp\n" ++
          "  (fun s kind a b => match kind with\n" ++
          "    | \"note\" => { s with note := a }\n" ++
          "    | \"n\" => { s with n := Web.Loom.natOr0 a }\n" ++
          "    | _ => s)\n" ++
          "  (fun s => if Nat.beq s.n 0 then \"[]\" else \"[{\\\"kind\\\":\\\"note\\\",\\\"payload\\\":\\\"\\\"}]\")\n" ++
          "  (fun e _ => Text.String.eq e.name \"keydown\")\n" ++
          "def s0 : Web.Loom.Session P Msg := Web.Loom.Shell.session pShell\n" ++
          -- one step: the state advances, the patch is the diff, the tree is the render
          "def r1 := Web.Loom.Shell.step pShell s0 \"click\\n0\\n\"\n" ++
          "#eval r1.1.state.n\n" ++
          "#eval Web.Loom.patchesJson (Web.Loom.Rendered.diff s0.rendered (Web.Loom.LiveApp.render pApp r1.1.state))\n" ++
          "#eval r1.2\n" ++
          "#eval Text.String.eq r1.2 (Web.Loom.patchesJson (Web.Loom.Rendered.diff s0.rendered (Web.Loom.LiveApp.render pApp r1.1.state)))\n" ++
          "#eval Text.String.eq r1.1.rendered.html (Web.Loom.LiveApp.html pApp r1.1.state)\n" ++
          "#eval Text.String.eq r1.1.rendered.ssrHash (Web.Loom.LiveApp.ssrHash pApp r1.1.state)\n" ++
          -- one effect is one render, too; and the shell's html/hash read the tree it has
          "def r2 := Web.Loom.Shell.apply pShell s0 \"n\" \"3\" \"\"\n" ++
          "#eval r2.1.state.n\n" ++
          "#eval r2.2\n" ++
          "#eval Text.String.eq (Web.Loom.Shell.html pShell r2.1) r2.1.rendered.html\n" ++
          "#eval Text.String.eq (Web.Loom.Shell.ssrHash pShell r2.1) r2.1.rendered.ssrHash\n" ++
          -- a batch of three is one render, and its state is the three one at a time
          "def batched := Web.Loom.Shell.apply pShell s0 \"batch\"\n" ++
          "  \"\" \"[{\\\"kind\\\":\\\"n\\\",\\\"a\\\":\\\"2\\\",\\\"b\\\":\\\"\\\"},{\\\"kind\\\":\\\"note\\\",\\\"a\\\":\\\"a\\\",\\\"b\\\":\\\"\\\"},{\\\"kind\\\":\\\"n\\\",\\\"a\\\":\\\"5\\\",\\\"b\\\":\\\"\\\"}]\"\n" ++
          "def onByOne := Web.Loom.Shell.apply pShell\n" ++
          "  (Web.Loom.Shell.apply pShell (Web.Loom.Shell.apply pShell s0 \"n\" \"2\" \"\").1 \"note\" \"a\" \"\").1\n" ++
          "  \"n\" \"5\" \"\"\n" ++
          "#eval batched.1.state.n\n" ++
          "#eval batched.1.state.note\n" ++
          "#eval Text.String.eq batched.1.rendered.html onByOne.1.rendered.html\n" ++
          "#eval Text.String.eq batched.2 (Web.Loom.patchesJson (Web.Loom.Rendered.diff s0.rendered (Web.Loom.LiveApp.render pApp batched.1.state)))\n" ++
          -- a stale index, a wrong event name and an unknown effect are no-ops with no patches
          "#eval Web.Loom.Shell.step pShell r1.1 \"click\\n9\\n\" |> fun r => r.2\n" ++
          "#eval Web.Loom.Shell.step pShell r1.1 \"keydown\\n0\\n\" |> fun r => r.2\n" ++
          "#eval Web.Loom.Shell.apply pShell r1.1 \"nonesuch\" \"\" \"\" |> fun r => r.2\n" ++
          -- requests and consume are the page's, through the session
          "#eval Web.Loom.Shell.pending pShell s0\n" ++
          "#eval Web.Loom.Shell.pending pShell r1.1\n" ++
          "#eval Web.Loom.Shell.prevents pShell r1.1 \"keydown\\n0\\n\"\n" ++
          "#eval Web.Loom.Shell.prevents pShell r1.1 \"click\\n0\\n\"\n" ++
          -- a malformed batch leaves the page alone (no partial application)
          "#eval Web.Loom.Shell.apply pShell r2.1 \"batch\" \"\" \"not json\" |> fun r => r.2")
          ["1",
           r#""[{\"op\":\"text\",\"path\":\"0.0\",\"text\":\"1 \"}]""#,
           r#""[{\"op\":\"text\",\"path\":\"0.0\",\"text\":\"1 \"}]""#,
           ".true", ".true", ".true",
           "3",
           r#""[{\"op\":\"text\",\"path\":\"0.0\",\"text\":\"3 \"}]""#,
           ".true", ".true",
           "5", r#""a""#, ".true", ".true",
           r#""[]""#, r#""[]""#, r#""[]""#,
           r#""[]""#, r#""[{\"kind\":\"note\",\"payload\":\"\"}]""#,
           "1", "0",
           r#""[]""#] },

    { name := "Widget: a slider and a plot render to the prefixed bundle, and an event patches it", run := fun _ =>
        -- Web.Widget's display format is the kernel's contract (`WIZ_WIDGET:` plus the
        -- bundle JSON); the plot's placeholder is `div.wiz-plot-canvas`. `handle` re-enters
        -- the session with the callback and diffs old against new.
        okLoom ("import Web.Widget\n" ++
          "def ws : List Web.Widget.Widget :=\n" ++
          "  .cons (Web.Widget.slider \"gain\" \"input\" \"0.50\" \"onGain\")\n" ++
          "    (.cons (Web.Widget.plot \"trace\" \"click\" \"{}\" \"onGain\") .nil)\n" ++
          "def cb (e : Web.Widget.Event) (wss : List Web.Widget.Widget) : List Web.Widget.Widget :=\n" ++
          "  Text.List.map (fun w => match Text.String.eq w.id e.widget with\n" ++
          "    | .true => Web.Widget.setValue w e.value\n" ++
          "    | .false => w) wss\n" ++
          "#term Text.String.startsWith (Web.Widget.display ws) Web.Widget.prefix\n" ++
          "#term Text.String.contains (Web.Widget.display ws) \"wiz-plot-canvas\"\n" ++
          "#term Text.String.contains (Web.Widget.display ws) \"data-wiz-widget-kind\"\n" ++
          "#term List.length (Web.Widget.widgetsOf (Web.Widget.display ws))\n" ++
          "#term Text.String.contains (Web.Widget.handle cb (Web.Widget.display ws) \"gain\" \"input\" \"0.75\") \"patches\"\n" ++
          "#term Text.String.contains (Web.Widget.handle cb (Web.Widget.display ws) \"gain\" \"input\" \"0.75\") \"\\\"op\\\"\"")
          [".true", ".true", ".true", "2", ".true", ".true"] },
    { name := "Widget: a Plot.Chart becomes a display-only widget whose fragment is the SVG", run := fun _ =>
        -- `Web.Widget.plotOf` is the `lib/Plot.wiz` adapter: the SVG replaces the plot
        -- placeholder, so the notebook needs no front-end renderer for it.
        okLoom ("import Plot\nimport Web.Widget\n" ++
          "def chart : Plot.Chart :=\n" ++
          "  Plot.labels \"x\" \"y\" (Plot.chart \"W\" (Plot.frame [\n" ++
          "    Plot.line \"a\" [Plot.ptNat 0 1, Plot.ptNat 1 3, Plot.ptNat 2 2]]))\n" ++
          "def w : Web.Widget.Widget := Web.Widget.plotOf \"sales\" chart\n" ++
          "def ws : List Web.Widget.Widget := List.cons w List.nil\n" ++
          "#term Text.String.eq w.kind \"plot\"\n" ++
          "#term Text.String.isEmpty w.callback\n" ++
          "#term Text.String.contains (Web.Widget.html ws) \"<svg\"\n" ++
          "#term Text.String.contains (Web.Widget.html ws) \"wiz-plot\"\n" ++
          "#term Bool.not (Text.String.contains (Web.Widget.html ws) \"wiz-plot-canvas\")\n" ++
          "#term Text.String.startsWith (Web.Widget.display ws) Web.Widget.prefix")
          [".true", ".true", ".true", ".true", ".true", ".true"] }
  ]

builtin_initialize registerGroup loomGroup

end Tests.Elab
