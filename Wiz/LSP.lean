import Lean.Data.Json
import Wiz.Query
import Wiz.Rig.Instances
import Wiz.Infoview
import Wiz.Actions
import Wiz.Inlay
import Wiz.Semantic
import Wiz.Completion
import Wiz.Signature
import Wiz.Refs
import Wiz.Symbols
import Wiz.Socket
import Wiz.WebSocket
import Wiz.Format
import Std.Sync.Channel

/-!
# The language server

`wiz lsp` speaks the Language Server Protocol over stdin/stdout: JSON-RPC messages with
`Content-Length` headers. It keeps every open document's text and a query engine
(`Query.lean`), so after an edit only the commands from the edit on are elaborated
again. Supported: diagnostics (`publishDiagnostics`, with the document's version, and the
pull model's `textDocument/diagnostic`/`resultId`), hover (the type of the identifier
under the cursor), go to definition (also into libraries), completion of global names,
and the infoview's requests (`wiz/plainGoal`, `wiz/interactiveGoals`, …; the protocol is
in `wiz-notes/infoview-protocol.md`): goals and expected types read from the info tree,
printed as tagged text whose tags are refs into the document's **session table**.
A document's `include_str` files are read from its own directory, as on the command
line (`includeTable`; docs/stages/13-language/include-str.md).
With `--infoview SOCK` it also serves infoviews on a Unix socket, and with `--ws PORT` on
a WebSocket (`serveWith`).

Positions: LSP lines and UTF-16 code units (`toPos`/`ofPos`); offsets inside are
Unicode characters.
-/

namespace Wiz.LSP

open Lean (Json)

abbrev St := CommandState ZeroOneMany

/-- The JSON value at `path`, if it is there (`get? msg ["params", "textDocument", "uri"]`). -/
def get? (j : Json) (path : List String) : Option Json :=
  path.foldlM (fun j k => (j.getObjVal? k).toOption) j

def getStr (j : Json) (path : List String) : String :=
  match get? j path with
  | some (.str s) => s
  | _ => ""

def getNat (j : Json) (path : List String) : Nat :=
  match get? j path with
  | some j => (j.getNat?.toOption).getD 0
  | none => 0

/-! ## Paths: the file a document URI names

`include_str` resolves against the including file's directory, so elaboration needs the
document's path: the URI an editor sends (`file:///home/me/p.wiz`, escaped: `%20` for a
space) is decoded here. -/

/-- `%XX` escapes decoded (`a%20b` ↦ `a b`); a malformed escape is kept as it is. -/
def percentDecode (s : String) : String :=
  let hex (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
    else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
    else none
  let rec go (cs : List Char) (acc : ByteArray) : ByteArray :=
    match cs with
    | '%' :: a :: b :: rest =>
      match hex a, hex b with
      | some x, some y => go rest (acc.push (UInt8.ofNat (16 * x + y)))
      | _, _ => go (a :: b :: rest) (acc.push '%'.toNat.toUInt8)
    | c :: rest => go rest (acc ++ (String.singleton c).toUTF8)
    | [] => acc
  match String.fromUTF8? (go s.toList .empty) with
  | some t => t
  | none => s

/-- The file a document URI names (`file:///a/b.wiz` ↦ `/a/b.wiz`), if it is a local
`file:` URI; an in-memory document (`untitled:…`) has none. -/
def uriPath (uri : String) : Option System.FilePath := do
  let rest ← (uri.dropPrefix? "file://").map (·.toString)
  let rest := percentDecode rest
  let rest := ((rest.dropPrefix? "localhost").map (·.toString)).getD rest
  -- `file:///C:/x` (a Windows drive) is `C:/x`, not `/C:/x`
  let rest := match rest.toList with
    | '/' :: d :: ':' :: _ => if d.isAlpha then (rest.drop 1).toString else rest
    | _ => rest
  if rest.isEmpty then none else some (System.FilePath.mk rest)

/-- The directory of a document (`include_str` paths resolve against it). -/
def docDir (p : System.FilePath) : System.FilePath := p.parent.getD "."

structure Doc where
  text : String
  version : Option Int := none
  /-- the document's file, from its URI (`none`: an unsaved buffer with no file) -/
  path : Option System.FilePath := none
  /-- (include-str) the `include_str` table of `text`, read by `elaborate`: the resolver
  for patched texts too (completions), and the key of the include contents in `key₀` -/
  includes : Option (String → String → Except String String) := none
  engine : Query.Engine ZeroOneMany := {}
  state : St := {}
  /-- the session: refs in `table` are valid while it stays the same -/
  session : Nat := 0
  table : Array (Subterm ZeroOneMany) := #[]
  /-- interactive results already given in this session (so polling reuses their refs) -/
  memo : Std.HashMap String Json := {}
  /-- code actions offered in this session, for `codeAction/resolve` -/
  actions : Array Actions.Action := #[]

structure Server where
  docs : Std.HashMap String Doc := {}
  /-- library modules: name ↦ (path, source) -/
  libs : Std.HashMap String (String × String) := {}
  /-- the workspace folders `initialize` named (its `workspaceFolders`, else `rootUri`,
  else `rootPath`); empty when the client named none -/
  folders : List System.FilePath := []
  /-- the modules from the toolchain's `lib/`, whose `builtin` registrations are trusted -/
  trusted : List String := []
  /-- (27a) `--trust-native` and `--native-fuel` -/
  trustNative : Bool := false
  nativeFuel : Nat := NativeRun.defaultFuel
  /-- (28) solvers: `--sat-solver`, `--solver-timeout` -/
  smt : Smt.Config := {}
  /-- the last session number handed out (sessions are unique over the server's life) -/
  sessions : Nat := 0
  /-- the client asked for `wiz/elaborated` notifications -/
  elaboratedNotes : Bool := false
  /-- the client resolves code actions' edits lazily (`codeAction/resolve`) -/
  resolveEdits : Bool := false
  /-- (`--infoview`) the editor's cursor, as far as its requests tell: (uri, position) -/
  cursor : Option (String × Json) := none
  /-- (`--infoview`) the last `wiz/infoview/cursor` sent, so the same one is not sent twice -/
  lastCursor : Option Json := none
  /-- (references, rename) the library modules that aren't the toolchain's, elaborated
  with their info trees: by module, with the hash of the source they were made from -/
  modules : Std.HashMap String (UInt64 × St) := {}

/-- Line and UTF-16 column (0-based) of a character offset. -/
def toPos (text : String) (off : Nat) : Json :=
  let pre := (text.toList.take off)
  let line := pre.count '\n'
  let col := (pre.reverse.takeWhile (· != '\n')).foldl (fun n c => n + Semantic.utf16Width c) 0
  Json.mkObj [("line", line), ("character", col)]

/-- The character offset of an LSP position (`character` in UTF-16 code units). A
`character` past the line's end is clamped to the end (LSP 3.17 `Position`); one that
lands inside a surrogate pair rounds down to the character's start. A `line` past the
end gives the end of the text. -/
def ofPos (text : String) (line col : Nat) : Nat := Id.run do
  let cs := text.toList.toArray
  let mut l := 0
  let mut i := 0
  while l < line && i < cs.size do
    if cs[i]! == '\n' then l := l + 1
    i := i + 1
  let mut u := 0
  while i < cs.size && cs[i]! != '\n' && u + Semantic.utf16Width cs[i]! ≤ col do
    u := u + Semantic.utf16Width cs[i]!
    i := i + 1
  pure i

def range (text : String) (info : SourceInfo) : Json :=
  Json.mkObj [("start", toPos text info.start), ("end", toPos text (max info.stop (info.start + 1)))]

/-! ## `include_str` (include-str): the document's path and its includes

The frontend is pure: the drivers read the files an `include_str` names and hand the
elaborator a table (`CommandState.includes`). The command line builds it from each
`.wiz` file's own directory (`Main.elaborate`). The language server builds it here, from
the document's URI: the text an editor opened is elaborated against the same rules as
`wiz check`, so `include_str "x"` in an open document reads the sibling `x`.

Choices (the differences from the command line):

* The **text on disk** is what is read, not another open buffer's unsaved text: an
  included file that is itself open with edits is read as last saved. (Editors don't
  promise a sibling's buffer is saved, and the frontend's purity is the point.)
* There is no file watcher: editing an included file shows up on the next change of the
  including document (each `didChange` re-reads the table; the content is in `key₀`, so
  the commands after the include are elaborated again).
* A document outside the workspace folders the client named is refused (`include_str`
  would read a file outside what the user opened), and so is one with no file at all
  (`untitled:` buffers). A server started without folders (`initialize` names none)
  places no restriction: each document's directory is its own root, as on the command
  line.
-/

/-- The modules reachable from `text` through the server's libraries, with their paths
(so that an `include_str` inside an imported module resolves against that module's
file). -/
def libClosure (libs : Std.HashMap String (String × String)) (text : String) :
    Std.HashMap Name (System.FilePath × String) := Id.run do
  let mut m : Std.HashMap Name (System.FilePath × String) := {}
  let mut todo := Module.importsOf text
  while let some n := todo.head? do
    todo := todo.tail
    if m.contains n then continue
    match libs.get? n with
    | none => continue
    | some (p, src) =>
      m := m.insert n (System.FilePath.mk p, src)
      todo := Module.importsOf src ++ todo
  pure m

/-- Is `dir` `folder` or below it? (`realPath` when the directories exist, so that
`a/../b` and a symlinked root compare equal.) -/
def underDir (folder dir : System.FilePath) : IO Bool := do
  let real (p : System.FilePath) : IO System.FilePath :=
    try IO.FS.realPath p catch _ => pure p
  let (f, d) := ((← real folder).toString, (← real dir).toString)
  pure (d == f || d.startsWith (f ++ "/") || f == "/")

/-- The `include_str` table of a document (its text and the modules it imports, each path
relative to its own file), as `CommandState.includes`. Always a resolver: a document
without a file, or outside the workspace, gets an error at each include that says which,
never "the file was not read". `workspace` is off for the server's own library modules
(the packages it loads, whose files may live anywhere). -/
def includeTable (srv : Server) (path : Option System.FilePath) (text : String) (workspace : Bool := true) :
    IO (Option (String → String → Except String String)) := do
  match path with
  | none =>
    pure (some fun _ rel => .error s!"include_str: no file {rel} (this document has no file path; save it as a .wiz file to include files next to it)")
  | some p =>
    let dir := docDir p
    let allowed ← if srv.folders.isEmpty || !workspace then pure true
      else pure ((← srv.folders.mapM (underDir · dir)).any id)
    unless allowed do
      return some fun _ rel =>
        .error s!"include_str: no file {rel} (this document is outside the workspace folders; open the directory that contains it)"
    let closure := libClosure srv.libs text
    pure (some (Module.includeResolver (← Module.includeTable dir text closure)))

-- (the whole elaborator is specialised to `ZeroOneMany` here; the default limit of
-- 200000 heartbeats no longer covers compiling that)
set_option maxHeartbeats 800000 in
/-- Elaborate a text (incrementally, reusing `eng`) with the libraries available to
`import`. `includes` is the `include_str` table for `text` (see `includeTable`). -/
def elabText (srv : Server) (eng : Query.Engine ZeroOneMany)
    (includes : Option (String → String → Except String String)) (text : String) (module : Name := "") : St × Query.Engine ZeroOneMany :=
  let libs := srv.libs
  let trusted := srv.trusted
  let init : St := { loader := fun m => (libs.get? m).map (·.2), termInfo := true, includes := includes,
                     trustedModule := trusted.contains, trustNative := srv.trustNative, nativeFuel := srv.nativeFuel, smt := srv.smt,
                     module := module }
  let init := { init with globals := { init.globals with namespacePrefix := module } }
  let key₀ := mixHash (hash (libs.toList.map (·.2.2) |>.toString)) (hash module)
  Query.elaborate eng text init key₀

set_option maxHeartbeats 800000 in
/-- Elaborate a document (incrementally) with the libraries available to `import`. -/
def elaborate (srv : Server) (doc : Doc) : IO Doc := do
  let includes ← includeTable srv doc.path doc.text
  let (s, eng) := elabText srv doc.engine includes doc.text
  pure { doc with state := s, engine := eng, includes }

/-- The modules `import` can reach, with their sources (for code actions). -/
def Server.importable (srv : Server) : List (String × String) :=
  srv.libs.toList.map fun (n, (_, src)) => (n, src)

/-- `textDocument/completion` (`Completion.lean`): a `CompletionList`. Patched copies of
the document are elaborated with its engine (the commands before the cursor are reused)
and then forgotten. -/
def completion (srv : Server) (doc : Doc) (off : Nat) : Json :=
  let r := Completion.complete
    { text := doc.text, off, state := doc.state, elabText := fun t => (elabText srv doc.engine doc.includes t).1,
      modules := (srv.libs.toList.map (·.1)).toArray.qsort (· < ·) }
  let items := r.items.map fun (i : Completion.Item) =>
    Json.mkObj ([("label", Json.str i.label), ("kind", i.kind), ("sortText", Json.str (i.sortText ++ i.label)),
                 ("filterText", Json.str i.label),
                 ("textEdit", Json.mkObj [("range", Json.mkObj [("start", toPos doc.text i.start), ("end", toPos doc.text off)]),
                                          ("newText", Json.str i.insert)])] ++
                (if i.detail.isEmpty then [] else [("detail", Json.str i.detail)]) ++
                -- (11s) the global's doc comment
                (match i.global.bind doc.state.docOf? with
                 | some d => [("documentation", Json.mkObj [("kind", "markdown"), ("value", Json.str d)])]
                 | none => []))
  Json.mkObj [("isIncomplete", r.incomplete), ("items", Json.arr items)]

def diagnostic (srv : Server) (doc : Doc) (m : Msg) : Json :=
  let code := if m.code.isEmpty then [] else
    [("code", Json.str m.code),
     ("data", Json.mkObj ((Actions.messageData doc.state m doc.text srv.importable).map fun (k, vs) =>
        (k, if k == "name" then Json.str (vs.headD "") else Json.arr (vs.map Json.str).toArray)))]
  Json.mkObj ([("range", range doc.text m.info),
               ("severity", (match m.severity with | .error => 1 | .warning => 2 | .info => 3 : Nat)),
               ("source", "wiz"), ("message", m.text)] ++ code)

/-- The document's diagnostics, in order (the state's messages): a `WIZ_WIDGET:` display
value (`#plot`) is an infoview widget, not a diagnostic. -/
def diagnosticItems (srv : Server) (doc : Doc) : Array Json :=
  (doc.state.messages.filter (fun m => !m.text.startsWith "WIZ_WIDGET:")).map (diagnostic srv doc)

/-- (pull diagnostics) The identity of a document's diagnostic report: the text and the
diagnostics it was made from. `textDocument/diagnostic` returns it as `resultId` and, when
the client sends the same one back as `previousResultId`, answers `unchanged`. -/
def diagnosticResultId (doc : Doc) (items : Array Json) : String :=
  let ds := String.join (items.map (·.compress)).toList
  s!"{mixHash (hash doc.text) (hash ds)}"

def diagnostics (srv : Server) (uri : String) (doc : Doc) : Json :=
  let ds := diagnosticItems srv doc
  -- the document's version, so a client can drop an out-of-order publish (LSP 3.17)
  let version := match doc.version with
    | some v => [("version", Json.num v)]
    | none => []
  Json.mkObj [("jsonrpc", "2.0"), ("method", "textDocument/publishDiagnostics"),
              ("params", Json.mkObj ([("uri", Json.str uri)] ++ version ++ [("diagnostics", Json.arr ds)]))]

/-! ## Formatting (`wiz fmt`, stage 11aa) -/

/-- The formatter's initial state for `doc`: the server's libraries (the modules the
document's `import`s resolve to, exactly as for elaboration), the document's
`include_str` table, and the trust/kernel settings. This is the state `wiz fmt` would
start from with the same roots. -/
def formattingState (srv : Server) (doc : Doc) : St :=
  { loader := fun m => (srv.libs.get? m).map (·.2)
    includes := doc.includes
    trustedModule := srv.trusted.contains
    trustNative := srv.trustNative
    nativeFuel := srv.nativeFuel
    smt := srv.smt }

/-- The one text edit turning `text` into `formatted`: the span between their first and
last differing characters, as character offsets (`toPos` counts characters). `none`
when the texts are equal. -/
def diffEdit (text formatted : String) : Option (Nat × Nat × String) := Id.run do
  let a := text.toList.toArray
  let b := formatted.toList.toArray
  let mut pre := 0
  while pre < a.size && pre < b.size && a[pre]! == b[pre]! do pre := pre + 1
  if pre == a.size && pre == b.size then return none
  let mut suf := 0
  while suf < a.size - pre && suf < b.size - pre && a[a.size - 1 - suf]! == b[b.size - 1 - suf]! do
    suf := suf + 1
  let ae := a.size - suf
  let be := b.size - suf
  pure (some (pre, ae, String.ofList (b.extract pre be).toList))

def infoviewMethods : List String :=
  ["wiz/plainGoal", "wiz/plainTermGoal", "wiz/interactiveGoals", "wiz/interactiveTermGoal", "wiz/subtermInfo",
   "wiz/interactiveInfo", "wiz/typeAt", "wiz/coreTerm"]

def capabilities : Json :=
  Json.mkObj [("capabilities", Json.mkObj [
    -- Positions are UTF-16 code units (`toPos`/`ofPos`), the encoding every client
    -- supports: the LSP default, said explicitly so a client never falls back to
    -- guessing the encoding from the text
    ("positionEncoding", "utf-16"),
    ("textDocumentSync", (1 : Nat)), ("hoverProvider", true), ("definitionProvider", true),
    ("declarationProvider", true),
    -- (also so that editors report cursor moves, for `--infoview`)
    ("documentHighlightProvider", true),
    ("referencesProvider", true), ("renameProvider", Json.mkObj [("prepareProvider", true)]),
    ("completionProvider", Json.mkObj [("triggerCharacters", Json.arr #["."])]),
    ("signatureHelpProvider", Json.mkObj [("triggerCharacters", Json.arr #[" ", "("]), ("retriggerCharacters", Json.arr #[" "])]),
    ("inlayHintProvider", true),
    ("semanticTokensProvider", Json.mkObj [("legend", Json.mkObj [("tokenTypes", Json.arr #["keyword"]), ("tokenModifiers", Json.arr #[])]),
                                           ("full", true)]),
    ("documentSymbolProvider", true), ("workspaceSymbolProvider", true), ("foldingRangeProvider", true),
    ("documentFormattingProvider", true), ("documentRangeFormattingProvider", true),
    -- (pull diagnostics: `textDocument/diagnostic`) the diagnostics of a document are
    -- the state's messages, so they also depend on its `include_str` files and imports
    ("diagnosticProvider", Json.mkObj [("identifier", "wiz"), ("interFileDependencies", true),
                                       ("workspaceDiagnostics", false)]),
    ("codeActionProvider", Json.mkObj [("codeActionKinds", Json.arr #["quickfix", "refactor.rewrite"]),
                                       ("resolveProvider", true)]),
    ("experimental", Json.mkObj [("wizInfoview", Json.mkObj [("version", (1 : Nat)),
      ("methods", Json.arr (infoviewMethods.map Json.str).toArray),
      ("notifications", Json.arr #["wiz/elaborated"])])])]),
    ("serverInfo", Json.mkObj [("name", "wiz")])]

/-! ## The infoview -/

/-- Tagged text as JSON; the tags' ids are shifted by `base` (the table's size before). -/
partial def ttJson (subs : Array (Subterm ZeroOneMany)) (base : Nat) : TT → Json
  | .text s => Json.mkObj [("text", s)]
  | .append xs => Json.mkObj [("append", Json.arr (xs.map (ttJson subs base)))]
  | .tag id t =>
    let sub := subs[id]!
    let tag := Json.mkObj ([("ref", Json.num (base + id)), ("kind", Json.str sub.kind)] ++
      (sub.name.toList.map fun n => ("name", Json.str n)))
    Json.mkObj [("tag", Json.arr #[tag, ttJson subs base t])]

/-- Run a tagged printer, adding its subterms to the document's table. -/
def withTable (doc : Doc) (x : StateM (Array (Subterm ZeroOneMany)) α) (k : α → (TT → Json) → Json) : Doc × Json :=
  let (a, subs) := x.run #[]
  let base := doc.table.size
  ({ doc with table := doc.table ++ subs }, k a (ttJson subs base))

def goalJson (g : TaggedGoal) (tj : TT → Json) : Json :=
  Json.mkObj [
    ("hyps", Json.arr (g.hyps.map fun (x, t, v) => Json.mkObj [("names", Json.arr #[Json.str x]),
      ("type", tj t), ("val", match v with | some v => tj v | none => Json.null)])),
    ("type", tj (if goalTarget g.target.flatten != g.target.flatten then .append #[.text "(", g.target, .text ")"] else g.target)),
    ("goalPrefix", "⊢ "),
    ("userName", match g.userName with | some n => Json.str n | none => Json.null)]

def plainGoals (gs : Array (GoalView ZeroOneMany)) (traces : Array String := #[]) (g : Option (Globals ZeroOneMany) := none) : Json :=
  let shown := gs.map (·.show g)
  let rendered := if shown.isEmpty then "no goals" else s!"```wiz\n{"\n\n".intercalate shown.toList}\n```"
  let rendered := if traces.isEmpty then rendered else s!"{rendered}\n\n{"\n\n".intercalate traces.toList}"
  Json.mkObj [("rendered", rendered), ("goals", Json.arr (shown.map Json.str)), ("messages", Json.arr (traces.map Json.str))]

/-- The info messages (`trace`, `trace_state`) of the tactic at `info`, in order: the
infoview shows them under its goals. -/
def tracesAt (st : St) (info : SourceInfo) : Array String :=
  (st.messages.filter fun m => m.severity == .info && info.start ≤ m.info.start && m.info.start < info.stop).map (·.text)

/-- Where a library module's source is, as a URI. -/
def location (srv : Server) (uri : String) (doc : Doc) (n : Name) : Json :=
  match doc.state.declSites.get? n with
  | some (info, "") => Json.mkObj [("uri", uri), ("range", range doc.text info)]
  | some (info, m) => match srv.libs.get? m with
    | some (path, src) => Json.mkObj [("uri", "file://" ++ path), ("range", range src info)]
    | none => Json.null
  | none => Json.null

/-! ## Syntax, imports and instances (11q) -/

/-- The source of a module (`""`: the document) and its URI. -/
def moduleSource (srv : Server) (uri : String) (doc : Doc) (m : String) : Option (String × String) :=
  if m.isEmpty then some (uri, doc.text) else (srv.libs.get? m).map fun (path, src) => ("file://" ++ path, src)

/-- A target (`Query.Target`) as an LSP `Location`. -/
def targetJson (srv : Server) (uri : String) (doc : Doc) : Query.Target → Json
  | .site info m => match moduleSource srv uri doc m with
    | some (u, src) => Json.mkObj [("uri", u), ("range", range src info)]
    | none => Json.null
  | .module m => match srv.libs.get? m with
    | some (path, _) => Json.mkObj [("uri", "file://" ++ path), ("range", range "" {})]
    | none => Json.null

/-- Where a target is, for people: `this file, line 3` or `Prelude, line 212`. -/
def targetText (srv : Server) (uri : String) (doc : Doc) : Query.Target → String
  | .site info m => match moduleSource srv uri doc m with
    | some (_, src) => s!"{if m.isEmpty then "this file" else m}, line {(lineCol src info.start).1 + 1}"
    | none => if m.isEmpty then "this file" else m
  | .module m => match srv.libs.get? m with
    | some (path, _) => path
    | none => m

/-- The first line of the command at a target (`syntax:75 (name := neg) "-" term:75 : term`). -/
def targetLine (srv : Server) (uri : String) (doc : Doc) : Query.Target → Option String
  | .site info m => do
    let (_, src) ← moduleSource srv uri doc m
    let text := String.ofList ((src.toList.drop info.start).take (info.stop - info.start))
    let line := (text.splitOn "\n").headD ""
    pure (if line.length > 120 then (line.take 117).toString ++ "…" else line)
  | .module _ => none

/-- What a handler is, in words. -/
def handlerText : SyntaxHandler → String
  | .rule .. => "macro rule"
  | .fn what f => s!"{what} {f}"

/-- The text of a range of the document, on one line (cut at 80 characters). -/
def rangeText (doc : Doc) (info : SourceInfo) : String :=
  let t := String.ofList ((doc.text.toList.drop info.start).take (info.stop - info.start))
  let t := " ".intercalate ((t.splitOn "\n").map (·.trimAscii.toString))
  if t.length > 80 then (t.take 77).toString ++ "…" else t

/-- The expansion a hover shows (cut at 600 characters). -/
def expansionText (e : Syntax) : String :=
  let t := e.reprint
  if t.length > 600 then (t.take 597).toString ++ "…" else t

/-- How a hover names the identifier at `off`: its name, except for a local a macro
introduced at the range of other source (Feral's `v_26` for a call `double (v.len)`, at
the call: Elab/ProcMacro.lean, `locateMarked`), which is named by that source when it
is short and on one line. -/
def identLabel (doc : Doc) (off : Nat) (n : Name) : String :=
  match Query.identAt doc.state off with
  | some (.ident i _ true _ _) =>
    let src := String.ofList ((doc.text.toList.drop i.start).take (i.stop - i.start))
    if src != n && !src.contains '\n' && src.length ≤ 60 && !src.isEmpty then src else n
  | _ => n

/-- The hover of a declaration's own name: unlike a use, it is not an identifier in the
info tree, so the hover falls back to the declaration's type and doc comment (11s: the
documentation server asks exactly there). -/
def declHover (doc : Doc) (n : Name) : Option String := do
  let d ← doc.state.globals.find? n
  let docs := match doc.state.docOf? n with
    | some ds => s!"\n\n---\n\n{ds}"
    | none => ""
  pure s!"```wiz\n{n} : {d.type.pretty [] (some doc.state.globals)}\n```{docs}"

/-- The hover of a use of syntax or an `import` (`Query.syntaxAt`), as Markdown. -/
def syntaxHover (srv : Server) (uri : String) (doc : Doc) (es : Array (Info ZeroOneMany)) : Option String := do
  let e ← es[0]?
  let st := doc.state
  let mut parts : Array String := #[]
  -- the syntax and its type (the expected type where it was checked), as Lean shows it
  let ty := st.infos.findSome? fun
    | .term r g _ => if r.start == e.info.start && r.stop == e.info.stop then some (g.target.pretty g.names (some st.globals)) else none
    | _ => none
  -- else an identifier there (not checked against a type: a function applied, say)
  let ty := ty.orElse fun _ => st.infos.findSome? fun
    | .ident r _ _ names t => if r.start == e.info.start && r.stop == e.info.stop then some (t.pretty names (some st.globals)) else none
    | _ => none
  for x in es do
    match x with
    | .importMod _ m =>
      parts := parts.push s!"```wiz\nimport {m}\n```\nmodule `{m}`: {targetText srv uri doc (.module m)}"
    | .syntaxRef _ r =>
      let (what, name) := match r with
        | .kind k => ("syntax", k)
        | .cat c => ("syntax category", c)
      let head := match r, ty with
        | .kind _, some t => s!"```wiz\n{rangeText doc e.info} : {t}\n```\n"
        | _, _ => ""
      let site := Query.refSite st r
      let decl := match site.bind (targetLine srv uri doc) with
        | some l => s!"\n```wiz\n{l}\n```"
        | none => ""
      let at_ := match site with
        | some t => s!" ({targetText srv uri doc t})"
        | none => ""
      parts := parts.push s!"{head}{what} `{name}`{at_}{decl}"
    | .expansion _ _ h out =>
      let at_ := match Query.handlerSite st h with
        | some t => s!" ({targetText srv uri doc t})"
        | none => ""
      let body := match out with
        | some o => s!", expands to\n```wiz\n{expansionText o}\n```"
        | none => ""
      parts := parts.push s!"by {handlerText h}{at_}{body}"
    | _ => pure ()
  -- the instances found there (`a + b`: `Add Nat`)
  for i in st.infos do
    if let .inst r ns cls t := i then
      if r.start == e.info.start && r.stop == e.info.stop then
        parts := parts.push s!"instance `{t.pretty ns (some st.globals)} : {cls.pretty ns (some st.globals)}`"
  if parts.isEmpty then none else some ("\n\n".intercalate parts.toList)

/-- Names a command declares that the infoview doesn't list: what the elaborator makes
for its own use. -/
def auxiliaryDecl (n : Name) : Bool :=
  (n.splitOn "✝").length > 1 ||
  [".desc", ".casesOn", ".rec", ".ind", ".below", ".brecOn", ".noConfusion", ".sizeOf", ".elim", ".Tag"].any (n.endsWith ·)

/-- `wiz/interactiveInfo`: what the infoview shows at the cursor besides the goals and the
expected type. -/
def infoItems (srv : Server) (uri : String) (doc : Doc) (off : Nat) :
    StateM (Array (Subterm ZeroOneMany)) (Array (String × SourceInfo × String × Option String × Option TT × Json)) := do
  let st := doc.state
  let mut items := #[]
  -- the use of syntax (or the import) at the cursor
  for e in Query.syntaxAt st off do
    match e with
    | .importMod r m =>
      items := items.push ("import", r, s!"import {m}", some (targetText srv uri doc (.module m)), none,
        targetJson srv uri doc (.module m))
    | .syntaxRef r ref =>
      let (title, site) := match ref with
        | .kind k => (s!"syntax {k}", Query.refSite st ref)
        | .cat c => (s!"syntax category {c}", Query.refSite st ref)
      let at_ := match site with
        | some t => s!" ({targetText srv uri doc t})"
        | none => ""
      items := items.push ("syntax", r, title ++ at_, site.bind (targetLine srv uri doc), none,
        (site.map (targetJson srv uri doc)).getD Json.null)
    | .expansion r _ h out =>
      let site := Query.handlerSite st h
      let at_ := match site with
        | some t => s!" ({targetText srv uri doc t})"
        | none => ""
      items := items.push ("expansion", r, s!"{if out.isSome then "expanded" else "elaborated"} by {handlerText h}{at_}",
        out.map expansionText, none, (site.map (targetJson srv uri doc)).getD Json.null)
    | _ => pure ()
  -- the instances found at the innermost application
  for i in Query.instancesAt st off do
    if let .inst r ns cls t := i then
      let (nsr, tys) := (ns, ns.map fun _ => (none : Option (Term ZeroOneMany)))
      items := items.push ("instance", r, s!"instance {t.pretty ns (some st.globals)}", some (t.pretty ns (some st.globals)),
        some (← cls.prettyTagged nsr tys (some st.globals)), Json.null)
  -- the declarations of the command at the cursor
  for n in Query.declsAt st off do
    if auxiliaryDecl n then continue
    let some d := st.globals.find? n | continue
    let some (r, _) := st.declSites.get? n | continue
    items := items.push ("declaration", r, n, none, some (← d.type.prettyTagged [] [] (some st.globals)),
      targetJson srv uri doc (.site r ""))
  -- the messages at the cursor (`#check`, `#eval`, traces, errors)
  for m in st.messages do
    if m.info.start ≤ off && (off < m.info.stop || off == m.info.start) then
      let sev := match m.severity with | .error => "error" | .warning => "warning" | .info => "info"
      -- `#plot` emits the Loom widget display value (`WIZ_WIDGET:` + bundle JSON): an
      -- infoview item of its own, so a browser can draw it rather than a text dump
      if m.text.startsWith "WIZ_WIDGET:" then
        let title := match Json.parse (m.text.drop "WIZ_WIDGET:".length).toString with
          | .ok j => match j.getObjVal? "summary" with
            | .ok (.str s) => s
            | _ => "plot"
          | .error _ => "plot"
        items := items.push ("widget", m.info, title, some m.text, none, Json.null)
      else
        items := items.push ("message", m.info, sev, some m.text, none, Json.null)
  pure items

/-- The type of a subterm, from the elaborator's typed traversal, if every variable in
scope has a known type. -/
def subtermType (g : Globals ZeroOneMany) (sub : Subterm ZeroOneMany) : Option (Term ZeroOneMany) := do
  let tys ← sub.types.reverse.mapM id
  let ctx := (sub.names.reverse.zip tys).foldl (fun (ctx : Ctx ZeroOneMany) (x, ty) =>
    ctx.bind x (QPoly.const QuantitySyntax.explicitDefault) (Wiz.eval g ctx.env ty)) { globals := { g with sortHolesOk := true }, erased := true, proof := true }
  match inferTermType ctx sub.term with
  | .ok ty => some (quote g ctx.lvl ty)
  | .error _ => none

/-! ## One-shot requests (#435): the type at a position, a declaration's core term

Neither needs a session or a ref, so a client without an interactive table (an agent, a
script) can ask them directly. -/

/-- `wiz/typeAt`: the innermost term at `off` that the elaborator checked (an application,
a `match`, a literal, a hole) or the identifier it resolved there, as the source wrote
it (`term`, on one line), its type (`type`: the type it was checked against, which its
own type is equal to, or an identifier's type), its range, and what it is (`kind`:
`const`, `local`, `term` or `hole`; `name` for an identifier). The same place as
`wiz/plainTermGoal`, without the hypotheses. `null` where nothing was elaborated. -/
def typeAtJson (doc : Doc) (off : Nat) : Json :=
  let st := doc.state
  match Query.termGoalAt st off with
  | none => Json.null
  | some (r, g) =>
    let same (r' : SourceInfo) := r'.start == r.start && r'.stop == r.stop
    let ident := match Query.identAt st off with
      | some (.ident r' n isLocal _ _) => if same r' then some (n, isLocal) else none
      | _ => none
    let hole := st.infos.any fun | .term r' _ true => same r' | _ => false
    let kind := match ident with
      | some (_, true) => "local"
      | some (_, false) => "const"
      | none => if hole then "hole" else "term"
    let name : List (String × Json) := match ident with
      | some (n, _) => [("name", Json.str n)]
      | none => []
    Json.mkObj ([("term", Json.str (rangeText doc r)), ("type", Json.str (g.target.pretty g.names (some st.globals))),
                 ("range", range doc.text r), ("kind", Json.str kind)] ++ name)

/-- The declaration `wiz/coreTerm` asks about at `off` when it names none: the global
the identifier there resolves to, else the (first) declaration of the command there. -/
def coreTermTarget (st : St) (off : Nat) : Option Name :=
  match Query.identAt st off with
  | some (.ident _ n false _ _) => some n
  | _ => (Query.declsAt st off).find? (!auxiliaryDecl ·)

/-- Is `d`'s value one of the kernel's encodings rather than a definition written in Wiz?
A constructor's is its payload (`.con`/`.cocon` under its lambdas, `inline`), and an
inductive or coinductive type's is its μ/ν (`.mu`/`.nu`): neither is a value the user can
unfold, so `wiz/coreTerm` says `opaque` and reports no value for them (#435). -/
def encodedDecl (d : Decl ZeroOneMany) : Bool :=
  let rec head : Term ZeroOneMany → Term ZeroOneMany
    | .lam _ b => head b
    | t => t
  match d.value with
  | none => false
  | some v => match head v with
    | .con _ | .cocon _ => d.inline
    | .mu .. | .nu .. => true
    | _ => false

/-- `wiz/coreTerm`: the declaration `n` as the kernel has it, after elaboration (macros
expanded): its type and value printed as core terms (`notation`: with the notation in
scope, as hovers print), what it is (`kind`: `definition`; `opaque` for one with no value
the kernel may unfold (an axiom, a constructor, an inductive type, an `extern`), which
is said rather than unfolded; `partial` for a partial definition, opaque with a
witness), `native` (the implementation compiled code runs instead, if any), its universe
parameters, where it is declared, the axioms it depends on (unless `axioms` is false),
and (`raw`) the core syntax trees. `null` for an unknown name. -/
def coreTermJson (srv : Server) (uri : String) (doc : Doc) (n : Name) (useNotation withRaw withAxioms : Bool) : Json :=
  let st := doc.state
  match st.globals.find? n with
  | none => Json.null
  | some d =>
    let pp (t : Term ZeroOneMany) : String := t.pretty [] (if useNotation then some st.globals else none)
    let encoded := encodedDecl d
    let kind := if encoded then "opaque" else if d.value.isSome then "definition" else if d.witness.isSome then "partial" else "opaque"
    let native : List (String × Json) := match d.nativeImpl? with
      | some g => [("native", Json.str g)]
      | none => []
    let ax : List (String × Json) :=
      if withAxioms then [("axioms", Json.arr ((st.globals.axiomsOf n).map Json.str).toArray)] else []
    let rawF : List (String × Json) :=
      if withRaw then [("raw", Json.mkObj [("type", Json.str (reprStr d.type)),
        ("value", match d.value with | some v => Json.str (reprStr v) | none => Json.null)])] else []
    Json.mkObj ([("name", Json.str n), ("type", Json.str (pp d.type)),
      ("value", match d.value with | some v => if encoded then Json.null else Json.str (pp v) | none => Json.null),
      ("kind", Json.str kind), ("levelParams", Json.arr (d.levelParams.map Json.str).toArray),
      ("location", location srv uri doc n)] ++ native ++ ax ++ rawF)

/-- Answer an infoview request on an open document. -/
def infoview (srv : Server) (uri : String) (doc : Doc) (method : String) (msg : Json) :
    Except (Int × String) (Doc × Json) := do
  let st := doc.state
  let off := ofPos doc.text (getNat msg ["params", "position", "line"]) (getNat msg ["params", "position", "character"])
  let memo (key : String) (x : Doc × Json) : Doc × Json :=
    match doc.memo.get? key with
    | some j => (doc, j)
    | none => let (d, j) := x; ({ d with memo := d.memo.insert key j }, j)
  match method with
  | "wiz/plainGoal" =>
    pure (doc, match Query.goalsAt st off with
      | some (_, info, gs) => plainGoals gs (tracesAt st info) (some st.globals)
      | none => Json.null)
  | "wiz/plainTermGoal" =>
    pure (doc, match Query.termGoalAt st off with
      | some (info, g) => Json.mkObj [("goal", g.show (some st.globals)), ("range", range doc.text info)]
      | none => Json.null)
  | "wiz/interactiveGoals" =>
    match Query.goalsAt st off with
    | none => pure (doc, Json.null)
    | some (key, info, gs) =>
      let k (tgs : Array TaggedGoal) (tj : TT → Json) : Json :=
        Json.mkObj [("goals", Json.arr (tgs.map (goalJson · tj))), ("range", range doc.text info),
                    ("session", doc.session), ("messages", Json.arr ((tracesAt st info).map Json.str))]
      pure (memo s!"goals {key}" (withTable doc (gs.mapM (·.tagged (some st.globals))) k))
  | "wiz/interactiveTermGoal" =>
    match Query.termGoalAt st off with
    | none => pure (doc, Json.null)
    | some (info, g) =>
      let k (tg : TaggedGoal) (tj : TT → Json) : Json :=
        Json.mkObj [("goal", goalJson tg tj), ("range", range doc.text info), ("session", doc.session)]
      pure (memo s!"term {info.start} {info.stop}" (withTable doc (g.tagged (some st.globals)) k))
  | "wiz/interactiveInfo" =>
    let k (items : Array (String × SourceInfo × String × Option String × Option TT × Json)) (tj : TT → Json) : Json :=
      if items.isEmpty then Json.null else
      Json.mkObj [("items", Json.arr (items.map fun (kind, r, title, text, ty, loc) => Json.mkObj [
          ("kind", kind), ("range", range doc.text r), ("title", title),
          ("text", match text with | some t => Json.str t | none => Json.null),
          ("type", match ty with | some t => tj t | none => Json.null),
          ("location", loc)])),
        ("session", doc.session)]
    pure (memo s!"info {off}" (withTable doc (infoItems srv uri doc off) k))
  | "wiz/typeAt" => pure (memo s!"typeAt {off}" (doc, typeAtJson doc off))
  | "wiz/coreTerm" =>
    let flag (k : String) : Option Bool := match get? msg ["params", k] with
      | some (.bool b) => some b
      | _ => none
    let (useNotation, withRaw, withAxioms) := ((flag "notation").getD false, (flag "raw").getD false, (flag "axioms").getD true)
    let name := match get? msg ["params", "name"] with
      | some (.str n) => some n
      | _ => if (get? msg ["params", "position"]).isSome then coreTermTarget st off else none
    match name with
    | none => pure (doc, Json.null)
    | some n => pure (memo s!"core {n} {useNotation} {withRaw} {withAxioms}" (doc, coreTermJson srv uri doc n useNotation withRaw withAxioms))
  | _ => -- wiz/subtermInfo
    let some session := (get? msg ["params", "session"]).bind (·.getNat?.toOption) | throw (-32602, "missing session")
    let some r := (get? msg ["params", "ref"]).bind (·.getNat?.toOption) | throw (-32602, "missing ref")
    if session != doc.session then throw (-32801, "stale session")
    let some sub := doc.table[r]? | throw (-32801, "unknown ref")
    let defn := match sub.kind, sub.name with
      | "const", some n => location srv uri doc n
      | _, _ => Json.null
    let k (ty : Option TT) (tj : TT → Json) : Json :=
      Json.mkObj [("text", sub.term.pretty sub.names (some st.globals)), ("kind", sub.kind),
        ("name", match sub.name with | some n => Json.str n | none => Json.null),
        ("type", match ty with | some t => tj t | none => Json.null),
        ("definition", defn), ("session", doc.session)]
    pure (memo s!"sub {r}" (withTable doc ((subtermType st.globals sub).mapM (·.prettyTagged sub.names sub.types (some st.globals))) k))

/-- A code action as JSON: with its edit, or (`resolveId`) with what `codeAction/resolve` needs. -/
def codeAction (srv : Server) (uri : String) (doc : Doc) (a : Actions.Action) (resolveId : Option Nat) : Json :=
  let diags := match a.fixes.bind (doc.state.messages[·]?) with
    | some m => [("diagnostics", Json.arr #[diagnostic srv doc m])]
    | none => []
  let rest := match resolveId with
    | some k => [("data", Json.mkObj [("uri", uri), ("session", doc.session), ("id", k)])]
    | none =>
      let edits := a.edits.map fun e =>
        Json.mkObj [("range", Json.mkObj [("start", toPos doc.text e.start), ("end", toPos doc.text e.stop)]),
                    ("newText", e.text)]
      [("edit", Json.mkObj [("changes", Json.mkObj [(uri, Json.arr edits)])])]
  Json.mkObj ([("title", Json.str a.title), ("kind", Json.str a.kind)] ++ diags ++ rest)

/-! ## References and rename (11x) -/

/-- The modules besides the open documents where a global's uses can be: the library
modules that aren't the toolchain's (a grail package's own and its dependencies'),
each elaborated once per source (kept in `srv.modules`). Its `include_str` files resolve
against the module's own file (`includeTable`). -/
def packageModules (srv : Server) : IO (Server × Array (String × String × St)) := do
  let mut srv := srv
  let mut out : Array (String × String × St) := #[]
  for (m, (path, src)) in srv.libs.toList do
    if srv.trusted.contains m then continue
    let uri := "file://" ++ path
    if srv.docs.contains uri then continue
    let includes ← includeTable srv (some (System.FilePath.mk path)) src (workspace := false)
    let h := mixHash (hash src) (Module.includesKey (includes.getD fun _ rel => .error s!"include_str: no file {rel}") m src)
    let st := match srv.modules.get? m with
      | some (h', st) => if h' == h then st else (elabText srv {} includes src m).1
      | none => (elabText srv {} includes src m).1
    srv := { srv with modules := srv.modules.insert m (h, st) }
    out := out.push (uri, src, st)
  pure (srv, out)

/-- The places of what is at `off` of `doc`: (uri, text, ranges) per document. A
global's in every open document and the package's modules, a local's in `doc`. -/
def referencesOf (srv : Server) (uri : String) (doc : Doc) (off : Nat) :
    IO (Server × Option (Refs.Target × SourceInfo × Array (String × String × Array SourceInfo))) := do
  let some (t, r) := Refs.targetAt doc.state doc.text off | return (srv, none)
  match t with
  | .local .. => pure (srv, some (t, r, #[(uri, doc.text, Refs.rangesIn doc.state doc.text t)]))
  | .global _ =>
    let (srv, mods) ← packageModules srv
    let docs := srv.docs.toList.toArray.map fun (u, d) => (u, d.text, d.state)
    let all := (docs ++ mods).map fun (u, text, st) => (u, text, Refs.rangesIn st text t)
    pure (srv, some (t, r, all.filter (!·.2.2.isEmpty)))

/-- Is a global declared in the toolchain's library (so that rename must refuse it)? -/
def inToolchain (srv : Server) (doc : Doc) (n : Name) : Bool :=
  match doc.state.declSites.get? n with
  | some (_, m) => !m.isEmpty && srv.trusted.contains m
  | none => true
/-! ## Symbols and folding (11v) -/

partial def symbolJson (doc : Doc) (sym : Symbols.Symbol) : Json :=
  Json.mkObj ([("name", Json.str sym.name), ("kind", sym.kind), ("range", range doc.text sym.range),
               ("selectionRange", range doc.text sym.range)] ++
              (if sym.detail.isEmpty then [] else [("detail", Json.str sym.detail)]) ++
              (if sym.children.isEmpty then [] else [("children", Json.arr (sym.children.map (symbolJson doc)))]))

/-- `workspace/symbol`: the declarations of the open documents and their imports whose
name contains `query` (ignoring case), at most 300. -/
def workspaceSymbols (srv : Server) (query : String) : Json := Id.run do
  let q := query.toLower
  let mut seen : Std.HashSet String := {}
  let mut out : Array Json := #[]
  -- the documents' own declarations, then the libraries'
  for own in [true, false] do
    for (uri, doc) in srv.docs.toList do
      for n in doc.state.globals.order do
        if out.size ≥ 300 then break
        let m := match doc.state.declSites.get? n with
          | some (_, m) => m
          | none => ""
        if m.isEmpty != own || Symbols.hidden n || seen.contains n then continue
        if !q.isEmpty && (n.toLower.splitOn q).length < 2 then continue
        let loc := location srv uri doc n
        if loc == Json.null then continue
        seen := seen.insert n
        out := out.push (Json.mkObj ([("name", Json.str n), ("kind", Symbols.kindOf doc.state.globals n false), ("location", loc)] ++
          (if m.isEmpty then [] else [("containerName", Json.str m)])))
  Json.arr out

/-- The workspace folders an `initialize` message names: its `workspaceFolders` (URIs),
else `rootUri`, else `rootPath`. Empty when it names none (as most tests' `{}`). -/
def foldersOf (msg : Json) : List System.FilePath :=
  let fs := match get? msg ["params", "workspaceFolders"] with
    | some (.arr fs) => fs.toList.filterMap fun f => uriPath (getStr f ["uri"])
    | _ => []
  if !fs.isEmpty then fs else
    match uriPath (getStr msg ["params", "rootUri"]) with
    | some p => [p]
    | none => match get? msg ["params", "rootPath"] with
      | some (.str p) => if p.isEmpty then [] else [System.FilePath.mk p]
      | _ => []

/-- Handle one message; returns the replies (and notifications) to send. It is `IO` now
that opening or editing a document reads its `include_str` files (`includeTable`). -/
def handle (srv : Server) (msg : Json) : IO (Server × Array Json) := do
  let method := getStr msg ["method"]
  let id := (msg.getObjVal? "id").toOption
  let reply (result : Json) : Json :=
    Json.mkObj [("jsonrpc", "2.0"), ("id", id.getD Json.null), ("result", result)]
  let replyError (code : Int) (message : String) : Json :=
    Json.mkObj [("jsonrpc", "2.0"), ("id", id.getD Json.null),
                ("error", Json.mkObj [("code", code), ("message", message)])]
  let uri := getStr msg ["params", "textDocument", "uri"]
  match method with
  | "initialize" =>
    let wants := get? msg ["params", "capabilities", "experimental", "wizElaborated"] == some (Json.bool true)
    let resolve := match get? msg ["params", "capabilities", "textDocument", "codeAction", "resolveSupport", "properties"] with
      | some (.arr ps) => ps.contains (Json.str "edit")
      | _ => false
    let named := foldersOf msg
    let folders := if named.isEmpty then srv.folders else named
    pure ({ srv with elaboratedNotes := wants, resolveEdits := resolve, folders }, #[reply capabilities])
  | "shutdown" => pure (srv, #[reply Json.null])
  | "textDocument/didOpen" | "textDocument/didChange" =>
    let text := if method == "textDocument/didOpen" then getStr msg ["params", "textDocument", "text"]
      else match get? msg ["params", "contentChanges"] with
        | some (.arr cs) => match cs.back? with
          | some c => getStr c ["text"]
          | none => ""
        | _ => ""
    let version := (get? msg ["params", "textDocument", "version"]).bind (·.getInt?.toOption)
    let old := (srv.docs.get? uri).getD { text }
    let session := srv.sessions + 1
    let doc ← elaborate srv { old with text, version, session, path := uriPath uri,
                                       table := #[], memo := {}, actions := #[] }
    let note := Json.mkObj [("jsonrpc", "2.0"), ("method", "wiz/elaborated"),
      ("params", Json.mkObj [("uri", uri), ("version", match version with | some v => Json.num v | none => Json.null),
                             ("session", session)])]
    pure ({ srv with docs := srv.docs.insert uri doc, sessions := session },
     #[diagnostics srv uri doc] ++ (if srv.elaboratedNotes then #[note] else #[]))
  | "textDocument/didClose" => pure ({ srv with docs := srv.docs.erase uri }, #[])
  | "textDocument/diagnostic" =>
    -- (pull diagnostics) the same list the last `publishDiagnostics` carried; the
    -- `resultId` covers the text and the diagnostics, so a client that sends back the
    -- one it has is told `unchanged` instead of being sent the list again
    let some doc := srv.docs.get? uri | return (srv, #[replyError (-32602) s!"unknown document {uri}"])
    let items := diagnosticItems srv doc
    let resultId := diagnosticResultId doc items
    let previous := getStr msg ["params", "previousResultId"]
    if !previous.isEmpty && previous == resultId then
      pure (srv, #[reply (Json.mkObj [("kind", "unchanged"), ("resultId", Json.str resultId)])])
    else
      pure (srv, #[reply (Json.mkObj [("kind", "full"), ("resultId", Json.str resultId),
                                       ("items", Json.arr items)])])
  | "textDocument/formatting" | "textDocument/rangeFormatting" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply (Json.arr #[])])
    -- `wiz fmt` indents with spaces: a tab counts as one column to the parser, so
    -- `insertSpaces: false` cannot be honoured and is refused rather than ignored
    let insertSpaces := match get? msg ["params", "options", "insertSpaces"] with
      | some (.bool b) => b
      | _ => true
    if !insertSpaces then
      return (srv, #[replyError (-32602) "wiz's formatter indents with spaces: insertSpaces=false is not supported"])
    -- (`tabSize` does not apply: indentation is the formatter's fixed two spaces)
    let range? : Option (Nat × Nat) :=
      if method == "textDocument/rangeFormatting" then
        let atPos (k : String) : Nat :=
          ofPos doc.text (getNat msg ["params", "range", k, "line"]) (getNat msg ["params", "range", k, "character"])
        let a := atPos "start"
        let b := atPos "end"
        some (min a b, max a b)
      else none
    let init := formattingState srv doc
    let r := Fmt.run init doc.text { range := range? }
    -- a parse error: no edits (the diagnostics already say where and why)
    if !r.errors.isEmpty then return (srv, #[reply Json.null])
    match diffEdit doc.text r.text with
    | none => pure (srv, #[reply (Json.arr #[])])
    | some (lo, hi, newText) =>
      -- a range request changes nothing outside its range: a change that would straddle
      -- the boundary is not applied
      let inside := match range? with
        | none => true
        | some (rlo, rhi) => rlo ≤ lo && hi ≤ rhi
      if !inside then pure (srv, #[reply (Json.arr #[])]) else
        pure (srv, #[reply (Json.arr #[Json.mkObj [
          ("range", Json.mkObj [("start", toPos doc.text lo), ("end", toPos doc.text hi)]),
          ("newText", Json.str newText)]])])
  | "textDocument/inlayHint" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply (Json.arr #[])])
    let pos (k : String) := ofPos doc.text (getNat msg ["params", "range", k, "line"]) (getNat msg ["params", "range", k, "character"])
    let hs := (Inlay.hintsIn doc.state doc.text (pos "start") (pos "end")).map fun h =>
      Json.mkObj [("position", toPos doc.text h.at_), ("label", Json.str h.label), ("kind", (1 : Nat))]
    pure (srv, #[reply (Json.arr hs)])
  | "textDocument/semanticTokens/full" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply Json.null])
    let data := Semantic.encode doc.text (Semantic.keywords doc.state doc.text)
    pure (srv, #[reply (Json.mkObj [("data", Json.arr (data.map fun (n : Nat) => (n : Json)))])])
  | "textDocument/references" | "textDocument/documentHighlight" | "textDocument/prepareRename" | "textDocument/rename" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply Json.null])
    let off := ofPos doc.text (getNat msg ["params", "position", "line"]) (getNat msg ["params", "position", "character"])
    let rangeIn (text : String) (r : SourceInfo) : Json :=
      Json.mkObj [("start", toPos text r.start), ("end", toPos text r.stop)]
    match method with
    | "textDocument/documentHighlight" =>
      match Refs.targetAt doc.state doc.text off with
      | some (t, _) => pure (srv, #[reply (Json.arr ((Refs.rangesIn doc.state doc.text t).map fun r =>
          Json.mkObj [("range", rangeIn doc.text r), ("kind", (1 : Nat))]))])
      | none => pure (srv, #[reply Json.null])
    | "textDocument/prepareRename" =>
      match Refs.targetAt doc.state doc.text off with
      | some (.global n, _) =>
        if inToolchain srv doc n then pure (srv, #[replyError (-32803) s!"{n} is declared in the toolchain's library"]) else
        match Refs.targetAt doc.state doc.text off with
        | some (_, r) => pure (srv, #[reply (Json.mkObj [("range", rangeIn doc.text r), ("placeholder", Json.str (Refs.textAt doc.text r))])])
        | none => pure (srv, #[reply Json.null])
      | some (_, r) => pure (srv, #[reply (Json.mkObj [("range", rangeIn doc.text r), ("placeholder", Json.str (Refs.textAt doc.text r))])])
      | none => pure (srv, #[reply Json.null])
    | "textDocument/references" =>
      let (srv, res) ← referencesOf srv uri doc off
      match res with
      | some (_, _, docs) =>
        pure (srv, #[reply (Json.arr (docs.flatMap fun (u, text, rs) => rs.map fun r =>
          Json.mkObj [("uri", Json.str u), ("range", rangeIn text r)]))])
      | none => pure (srv, #[reply Json.null])
    | _ =>
      let new := getStr msg ["params", "newName"]
      if !Refs.validName new then return (srv, #[replyError (-32602) s!"'{new}' is not a name"])
      let (srv, res) ← referencesOf srv uri doc off
      match res with
      | some (t, _, docs) =>
        if let .global n := t then
          if inToolchain srv doc n then return (srv, #[replyError (-32803) s!"{n} is declared in the toolchain's library"])
        let name := match t with
          | .global n => n
          | .local x .. => x
        -- edit the places that spell the whole name (not `p.norm` for `Point.norm`), and
        -- (#434) a constructor's or field's last component where it is declared
        let changes := docs.filterMap fun (u, text, rs) =>
          let es := rs.filterMap fun r => (Refs.renameText name new (Refs.textAt text r)).map fun t =>
            Json.mkObj [("range", rangeIn text r), ("newText", Json.str t)]
          if es.isEmpty then none else some (u, Json.arr es)
        pure (srv, #[reply (Json.mkObj [("changes", Json.mkObj changes.toList)])])
      | none => pure (srv, #[replyError (-32602) "nothing to rename here"])
  | "textDocument/documentSymbol" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply (Json.arr #[])])
    pure (srv, #[reply (Json.arr ((Symbols.documentSymbols doc.state).map (symbolJson doc)))])
  | "textDocument/foldingRange" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply (Json.arr #[])])
    let rs := (Symbols.foldingRanges doc.state doc.text).map fun (a, b, k) =>
      Json.mkObj ([("startLine", (a : Json)), ("endLine", (b : Json))] ++ (if k.isEmpty then [] else [("kind", Json.str k)]))
    pure (srv, #[reply (Json.arr rs)])
  | "workspace/symbol" => pure (srv, #[reply (workspaceSymbols srv (getStr msg ["params", "query"]))])
  | "textDocument/codeAction" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply (Json.arr #[])])
    let pos (k : String) := ofPos doc.text (getNat msg ["params", "range", k, "line"]) (getNat msg ["params", "range", k, "character"])
    let acts := Actions.actionsAt doc.state doc.text (pos "start") (pos "end") srv.importable
    let base := doc.actions.size
    let json := acts.mapIdx fun i a => codeAction srv uri doc a (if srv.resolveEdits then some (base + i) else none)
    pure ({ srv with docs := srv.docs.insert uri { doc with actions := doc.actions ++ acts } }, #[reply (Json.arr json)])
  | "codeAction/resolve" =>
    let auri := getStr msg ["params", "data", "uri"]
    let some doc := srv.docs.get? auri | return (srv, #[replyError (-32801) "unknown document"])
    let some session := (get? msg ["params", "data", "session"]).bind (·.getNat?.toOption) | return (srv, #[replyError (-32602) "missing session"])
    let some k := (get? msg ["params", "data", "id"]).bind (·.getNat?.toOption) | return (srv, #[replyError (-32602) "missing id"])
    if session != doc.session then return (srv, #[replyError (-32801) "the document changed"])
    let some a := doc.actions[k]? | return (srv, #[replyError (-32801) "unknown action"])
    pure (srv, #[reply (codeAction srv auri doc a none)])
  | "wiz/plainGoal" | "wiz/plainTermGoal" | "wiz/interactiveGoals" | "wiz/interactiveTermGoal" | "wiz/subtermInfo"
  | "wiz/interactiveInfo" | "wiz/typeAt" | "wiz/coreTerm" =>
    let some doc := srv.docs.get? uri | return (srv, #[replyError (-32602) s!"unknown document {uri}"])
    match infoview srv uri doc method msg with
    | .ok (doc, j) => pure ({ srv with docs := srv.docs.insert uri doc }, #[reply j])
    | .error (c, m) => pure (srv, #[replyError c m])
  | "textDocument/signatureHelp" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply Json.null])
    let off := ofPos doc.text (getNat msg ["params", "position", "line"]) (getNat msg ["params", "position", "character"])
    match Signature.helpAt doc.state doc.text off (fun t => (elabText srv doc.engine doc.includes t).1) with
    | some h =>
      let ps := h.params.map fun (a, b) => Json.mkObj [("label", Json.arr #[(a : Nat), (b : Nat)])]
      let docs := match h.doc with
        | some d => [("documentation", Json.mkObj [("kind", "markdown"), ("value", Json.str d)])]
        | none => []
      pure (srv, #[reply (Json.mkObj [("signatures", Json.arr #[Json.mkObj ([("label", Json.str h.label), ("parameters", Json.arr ps)] ++ docs)]),
                                 ("activeSignature", (0 : Nat)), ("activeParameter", h.active)])])
    | none => pure (srv, #[reply Json.null])
  | "textDocument/hover" | "textDocument/definition" | "textDocument/declaration" | "textDocument/completion" =>
    let some doc := srv.docs.get? uri | return (srv, #[reply Json.null])
    let off := ofPos doc.text (getNat msg ["params", "position", "line"]) (getNat msg ["params", "position", "character"])
    match method with
    | "textDocument/hover" =>
      let md? := match syntaxHover srv uri doc (Query.syntaxAt doc.state off) with
        | some md => some md
        | none => match Query.hoverAt doc.state off with
          | some (n, ty) =>
            -- (11s) a global's doc comment, as Markdown under its type (a local has none)
            let isLocal := match Query.identAt doc.state off with
              | some (.ident _ _ true _ _) => true
              | _ => false
            let docs := if isLocal then "" else match doc.state.docOf? n with
              | some d => s!"\n\n---\n\n{d}"
              | none => ""
            some s!"```wiz\n{identLabel doc off n} : {ty}\n```{docs}"
          -- a declaration's own name (a `def`'s, a structure's): its type and doc
          | none => (Query.declsAt doc.state off).findSome? (declHover doc)
      match md? with
      | some md => pure (srv, #[reply (Json.mkObj [("contents", Json.mkObj [("kind", "markdown"), ("value", md)])])])
      | none => pure (srv, #[reply Json.null])
    | "textDocument/definition" | "textDocument/declaration" =>
      -- one location, or (several macro rules, say) a list
      let ts := (Query.targetsAt doc.state off (decl := method == "textDocument/declaration")).filterMap fun t =>
        match targetJson srv uri doc t with
        | .null => none
        | j => some j
      pure (srv, #[reply (if ts.size == 1 then ts[0]! else if ts.isEmpty then Json.null else Json.arr ts)])
    | _ => pure (srv, #[reply (completion srv doc off)])
  -- An unknown request is an error (JSON-RPC -32601 MethodNotFound); an unknown
  -- notification is ignored, and so is any `$/…` notification (LSP §"$ Notifications
  -- and Requests"). A `$/…` *request* is still answered with -32601.
  | _ => pure (srv, if id.isSome then #[replyError (-32601) s!"{method} is not supported"] else #[])

/-! ## The infoview socket (`wiz lsp --infoview SOCK`, protocol §8)

Besides stdio, the server listens on a Unix socket; infoviews (agent/infoview-clients'
terminal and web clients) connect to it. The editor never tells the server where its
cursor is, so the server infers it from the editor's requests: any request with a
`position` (hover, `documentHighlight`, definition, completion, the `wiz/*` methods…)
and a `codeAction` (at its range's start; editors ask for code actions on every cursor
move). On a move, and after each elaboration of the cursor's document, every connected
infoview gets the notification `wiz/infoview/cursor` `{textDocument: {uri}, position,
session}`, then pulls with ordinary `wiz/*` requests on the socket. -/

/-- The cursor an editor message reveals, if any: (uri, position). -/
def cursorOf (msg : Json) : Option (String × Json) := do
  let uri := getStr msg ["params", "textDocument", "uri"]
  if uri.isEmpty || (msg.getObjVal? "id").toOption.isNone then none
  match get? msg ["params", "position"], get? msg ["params", "range", "start"] with
  | some p, _ => pure (uri, p)
  | none, some p => if getStr msg ["method"] == "textDocument/codeAction" then pure (uri, p) else none
  | none, none => none

/-- The `wiz/infoview/cursor` notification for a cursor (with its document's session). -/
def cursorNote (srv : Server) (uri : String) (pos : Json) : Json :=
  let session : Json := match srv.docs.get? uri with
    | some d => d.session
    | none => Json.null
  Json.mkObj [("jsonrpc", "2.0"), ("method", "wiz/infoview/cursor"),
    ("params", Json.mkObj [("textDocument", Json.mkObj [("uri", uri)]), ("position", pos), ("session", session)])]

/-- After the editor's message `msg` was handled: the cursor note to send infoviews, if
the cursor moved or its document was elaborated again. The first document opened
before any cursor move puts the cursor at its start. -/
def infoviewCursor (srv : Server) (msg : Json) : Server × Option Json :=
  let method := getStr msg ["method"]
  let uri := getStr msg ["params", "textDocument", "uri"]
  let cur : Option (String × Json) :=
    if method == "textDocument/didOpen" || method == "textDocument/didChange" then
      match srv.cursor with
      | some (u, p) => if u == uri then some (u, p) else none
      | none => some (uri, Json.mkObj [("line", (0 : Nat)), ("character", (0 : Nat))])
    else match cursorOf msg with
      | some (u, p) => if srv.docs.contains u then some (u, p) else none
      | none => none
  match cur with
  | none => (srv, none)
  | some (u, p) =>
    let note := cursorNote srv u p
    let srv := { srv with cursor := some (u, p) }
    if srv.lastCursor == some note then (srv, none) else ({ srv with lastCursor := some note }, some note)

/-- Handle a message from an infoview: the `wiz/*` requests (sessions and refs are the
editor's), `initialize` (answered, changing nothing), and nothing else. -/
def handleInfoview (srv : Server) (msg : Json) : IO (Server × Array Json) := do
  let method := getStr msg ["method"]
  match (msg.getObjVal? "id").toOption with
  | none => pure (srv, #[])
  | some id =>
    if infoviewMethods.contains method then handle srv msg
    else if method == "initialize" || method == "shutdown" then
      pure (srv, #[Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("result", if method == "initialize" then capabilities else Json.null)]])
    else pure (srv, #[Json.mkObj [("jsonrpc", "2.0"), ("id", id),
      ("error", Json.mkObj [("code", (-32601 : Int)), ("message", s!"{method} is not available on the infoview socket")])]])

/-- The largest `Content-Length` a message may declare (64 MiB). Language-server messages
are far smaller; the cap stops a truncated or hostile header from making the server read
(and buffer) an arbitrary amount. -/
def maxContentLength : Nat := 1 <<< 26

/-- Exactly `n` bytes, or `none` if the stream ends first. A single `read` may return
fewer bytes than asked (a pipe, a socket, a slow writer), so the body is read in chunks
until it is complete and joined once at the end (not with a quadratic `acc ++ bs`). -/
partial def readExact (r : IO.FS.Stream) (n : Nat) (chunks : Array ByteArray := #[])
    (got : Nat := 0) : IO (Option ByteArray) := do
  if got ≥ n then return some (chunks.foldl (· ++ ·) .empty)
  let bs ← r.read (n - got).toUSize
  if bs.isEmpty then return none
  readExact r n (chunks.push bs) (got + bs.size)

/-- Read one message: headers, a blank line, then `Content-Length` bytes of UTF-8 JSON.
`ok none` at a clean end of stream (before a message started), `ok (some j)` for a
message, and `error why` when the framing cannot be trusted: a missing or non-numeric
`Content-Length`, one over `maxContentLength`, a body that ends short, bytes that are not
UTF-8, or JSON that does not parse. The caller ends that connection and reports `why`;
nothing here panics or silently substitutes a value. -/
partial def readMessage (stdin : IO.FS.Stream) : IO (Except String (Option Json)) := do
  let mut len : Option Nat := none
  let mut started := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then
      return if started then .error "the stream ended in the middle of a message head" else .ok none
    started := true
    let line := line.trimAscii.toString
    if line.isEmpty then break
    -- the header name is ASCII and case-insensitive (LSP's base protocol)
    if line.toLower.startsWith "content-length:" then
      let v := (line.drop 15).trimAscii.toString
      match v.toNat? with
      | some n => len := some n
      | none => return .error s!"bad Content-Length: {v}"
  let some n := len | return .error "a message has no Content-Length header"
  if n > maxContentLength then
    return .error s!"Content-Length {n} is larger than the {maxContentLength}-byte limit"
  let some body ← readExact stdin n | return .error s!"the body ended short of its {n}-byte Content-Length"
  let some text := String.fromUTF8? body | return .error s!"the {n}-byte body is not valid UTF-8"
  match Json.parse text with
  | .ok j => pure (.ok (some j))
  | .error e => pure (.error s!"the body is not JSON: {e}")

def writeMessage (stdout : IO.FS.Stream) (j : Json) : IO Unit := do
  let body := j.compress
  stdout.putStr s!"Content-Length: {body.utf8ByteSize}\r\n\r\n{body}"
  stdout.flush

/-- An infoview's connection, as the server's loop sees it. -/
structure Conn where
  /-- its socket (to shut it down) -/
  fd : UInt32
  /-- the read handle `fd` belongs to. It stays here until the connection is erased, so
  `fd` is still this connection's when `Socket.shutdown` runs (a closed descriptor's
  number can be reused by a new connection, which the shutdown would then kill) -/
  handle : IO.FS.Handle
  send : Json → IO Unit
  /-- a WebSocket client, which may also open and edit documents and ask anything an
  editor may (the web infoview is its own editor); the Unix socket's infoviews only pull -/
  editing : Bool := false
  /-- (a WebSocket client) it asked for `wiz/elaborated` notifications -/
  elaborated : Bool := false

/-- What the server waits for in `--infoview`/`--ws` mode: messages from every side. -/
inductive Event where
  | editor (msg : Json)
  /-- the editor's stream ended (or it sent `exit`) -/
  | editorDone
  | connected (k : Nat) (conn : Conn)
  | infoview (k : Nat) (msg : Json)
  | disconnected (k : Nat)

instance : Inhabited Event := ⟨.editorDone⟩

/-- Where the server listens besides stdio. -/
structure Listen where
  /-- `--infoview SOCK`: a Unix socket for infoviews (§8.1) -/
  infoview : Option String := none
  /-- `--ws [ADDR:]PORT`: a WebSocket (§8.2) on (address, port); port 0 takes a free one -/
  ws : Option (UInt32 × UInt16) := none
  /-- (11w) the directory of the web infoview's files (`web/build.sh`'s output), which the
  WebSocket's port also serves over HTTP (`WebSocket.webAssets`) -/
  web : Option String := none
  /-- (#430) the token a WebSocket client must present (`--token-file`); `none`: a fresh
  random one per launch, which `ready` reports -/
  token : Option String := none
  /-- (#430) `--ws-insecure`: no token at all (any local process gets a full client) -/
  insecure : Bool := false

/-- Handle a message from a WebSocket client: like an infoview's, but documents may be
opened and edited, and every request is answered. Its `initialize` changes only its own
settings: `wizElaborated` (`wants`, returned updated) asks for `wiz/elaborated` after each
elaboration of a document it opened or changed. -/
def handleWs (srv : Server) (wants : Bool) (msg : Json) : IO (Server × Array Json × Bool) := do
  if getStr msg ["method"] == "initialize" then
    let (srv, out) ← handleInfoview srv msg
    pure (srv, out, get? msg ["params", "capabilities", "experimental", "wizElaborated"] == some (Json.bool true))
  else
    let (srv', out) ← handle { srv with elaboratedNotes := wants } msg
    pure ({ srv' with elaboratedNotes := srv.elaboratedNotes }, out, wants)

/-- Serve the editor on `stdio` (if any) until `exit`, and infoviews on the sockets of
`listen`: several kinds of threads (the editor's reader, an acceptor per socket, a reader
per infoview) feed one channel, and this loop handles the messages in order, so the
server's state is never shared. `ready` gets the WebSocket's port once it listens, and
the token its clients must present (#430; `none` only with `listen.insecure`).
Without `stdio`, the server runs until it is killed. -/
partial def serveWith (libs : Std.HashMap String (String × String)) (stdio : Option (IO.FS.Stream × IO.FS.Stream))
    (listen : Listen) (ready : UInt16 → Option String → IO Unit := fun _ _ => pure ()) (trusted : List String := [])
    (native : Bool × Nat := (false, NativeRun.defaultFuel)) (smt : Smt.Config := {}) : IO Unit := do
  let ch ← Std.Channel.Sync.new (α := Event)
  let next ← IO.mkRef 0
  let fresh : IO Nat := next.modifyGet fun k => (k, k + 1)
  -- (#430) the WebSocket's token: given, or fresh for this launch
  let token : Option String ← if listen.insecure then pure none else
    match listen.token with
    | some t => pure (some t)
    | none => some <$> WebSocket.freshToken
  let rec readEditor (input : IO.FS.Stream) : IO Unit := do
    match ← readMessage input with
    | .ok none => ch.send .editorDone
    | .ok (some m) => ch.send (.editor m); if getStr m ["method"] == "exit" then pure () else readEditor input
    | .error why =>
      -- the framing is broken, so the rest of this stream cannot be trusted: end it with a
      -- diagnostic instead of panicking or reading a body's bytes as the next head
      IO.eprintln s!"wiz lsp: {why}"
      ch.send .editorDone
  let rec readLoop (k : Nat) (recv : IO (Except String (Option Json))) : IO Unit := do
    match ← (try recv catch e => pure (.error (toString e))) with
    | .ok none => ch.send (.disconnected k)
    | .ok (some m) => ch.send (.infoview k m); readLoop k recv
    | .error why =>
      IO.eprintln s!"wiz lsp: connection {k}: {why}"
      ch.send (.disconnected k)
  -- the Unix socket: Content-Length framing, as on stdio
  let unixConn (fd : UInt32) (r w : IO.FS.Handle) : IO Unit := do
    let k ← fresh
    let out := IO.FS.Stream.ofHandle w
    ch.send (.connected k { fd, handle := r, send := writeMessage out })
    readLoop k (readMessage (IO.FS.Stream.ofHandle r))
  -- a WebSocket: the handshake (on this connection's own thread), then a message per frame
  let wsConn (fd : UInt32) (r w : IO.FS.Handle) : IO Unit := do
    let (rs, ws) := (IO.FS.Stream.ofHandle r, IO.FS.Stream.ofHandle w)
    unless ← (try WebSocket.accept rs ws token listen.web catch _ => pure false) do Socket.shutdown fd; return
    let k ← fresh
    ch.send (.connected k { fd, handle := r, send := fun j => WebSocket.sendText ws j.compress, editing := true })
    readLoop k do
      let some text ← WebSocket.recvText rs ws | return .ok none
      pure (.ok (some ((Json.parse text).toOption.getD Json.null)))
  -- A closed listener is how the server stops: `Socket.close`/`closeFd` shuts it down and
  -- closes it (EBADF, or EINVAL for an accept already under way). Any other error (EMFILE,
  -- ECONNABORTED, …) is transient: retry instead of ending the acceptor for good, and
  -- report the first failure of an episode (the condition can persist, so not every retry).
  let listenerClosed (e : IO.Error) : Bool :=
    match e with
    | .invalidArgument _ code _ => code == 9 || code == 22 -- EBADF | EINVAL
    | _ => false
  let rec acceptLoop (lfd : UInt32) (serveConn : UInt32 → IO.FS.Handle → IO.FS.Handle → IO Unit)
      (warned : IO.Ref Bool) : IO Unit := do
    let accepted : Except IO.Error (UInt32 × IO.FS.Handle × IO.FS.Handle) ←
      try pure (.ok (← Socket.accept lfd)) catch e => pure (.error e)
    match accepted with
    | .ok (fd, r, w) =>
      warned.set false
      let _ ← IO.asTask (prio := .dedicated) (serveConn fd r w)
      acceptLoop lfd serveConn warned
    | .error e =>
      unless listenerClosed e do
        unless ← warned.get do
          warned.set true
          IO.eprintln s!"wiz lsp: accept failed ({e}); retrying"
        IO.sleep 20
        acceptLoop lfd serveConn warned
  let unixFd ← listen.infoview.mapM Socket.listen
  if let (some fd, some _) := (unixFd, listen.infoview) then
    let warned ← IO.mkRef false
    let _ ← IO.asTask (prio := .dedicated) (acceptLoop fd unixConn warned)
  let wsFd ← listen.ws.mapM fun (addr, port) => Socket.tcpListen addr port
  -- the WebSocket listener: from `--ws`, or (11w) started by `wiz/browserInfoview`
  let wsRef ← IO.mkRef wsFd
  if let some (fd, port) := wsFd then
    let warned ← IO.mkRef false
    let _ ← IO.asTask (prio := .dedicated) (acceptLoop fd wsConn warned)
    ready port token
  -- (11w) `wiz/browserInfoview` from the editor: listen on a WebSocket (on 127.0.0.1, a
  -- free port) unless already listening, and say where the page is
  let browser (msg : Json) : IO Json := do
    let port ← match ← wsRef.get with
      | some (_, p) => pure p
      | none =>
        let (fd, p) ← Socket.tcpListen Socket.loopback 0
        wsRef.set (some (fd, p))
        let warned ← IO.mkRef false
        let _ ← IO.asTask (prio := .dedicated) (acceptLoop fd wsConn warned)
        ready p token
        pure p
    -- (#430) the page passes the token on to its WebSocket (`web/infoview.js`)
    let tokenArg := match token with | some t => s!"&token={t}" | none => ""
    let tokenField : List (String × Json) := match token with | some t => [("token", Json.str t)] | none => []
    let res : Json := match listen.web with
      | some _ => Json.mkObj (([("port", port.toNat), ("url", s!"http://127.0.0.1:{port}/infoview.html?port={port}&follow=1{tokenArg}")] : List (String × Json)) ++ tokenField)
      | none => Json.mkObj (([("port", port.toNat), ("url", Json.null),
          ("message", "the web infoview is not built: run web/build.sh in a checkout, or use a release toolchain")] : List (String × Json)) ++ tokenField)
    pure (Json.mkObj [("jsonrpc", "2.0"), ("id", (msg.getObjVal? "id").toOption.getD Json.null), ("result", res)])
  if let some (input, _) := stdio then
    let _ ← IO.asTask (prio := .dedicated) (readEditor input)
  let rec loop (srv : Server) (conns : Std.HashMap Nat Conn) : IO (Std.HashMap Nat Conn) := do
    -- send to one infoview; a failed write drops it
    let sendTo (conns : Std.HashMap Nat Conn) (k : Nat) (js : Array Json) := do
      let some c := conns.get? k | pure conns
      try for j in js do c.send j
          pure conns
      catch _ => Socket.shutdown c.fd; pure (conns.erase k)
    let broadcast (conns : Std.HashMap Nat Conn) (note : Option Json) := do
      let mut conns := conns
      if let some n := note then
        for k in conns.keys do conns ← sendTo conns k #[n]
      pure conns
    match ← ch.recv with
    | .editorDone => pure conns
    | .editor msg =>
      if getStr msg ["method"] == "exit" then return conns
      if getStr msg ["method"] == "wiz/browserInfoview" then
        let r ← try browser msg catch e =>
          pure (Json.mkObj [("jsonrpc", "2.0"), ("id", (msg.getObjVal? "id").toOption.getD Json.null),
            ("error", Json.mkObj [("code", (-32603 : Int)), ("message", s!"cannot listen: {e}")])])
        if let some (_, output) := stdio then writeMessage output r
        return ← loop srv conns
      let (srv, out) ← handle srv msg
      if let some (_, output) := stdio then
        for j in out do writeMessage output j
      let (srv, note) := infoviewCursor srv msg
      loop srv (← broadcast conns note)
    | .connected k c =>
      let conns := conns.insert k c
      let conns ← match srv.cursor with
        | some (u, p) => sendTo conns k #[cursorNote srv u p]
        | none => pure conns
      loop srv conns
    | .infoview k msg =>
      let some c := conns.get? k | loop srv conns
      if !c.editing then
        let (srv, out) ← handleInfoview srv msg
        return ← loop srv (← sendTo conns k out)
      -- a WebSocket client: its `exit` closes its connection only
      if getStr msg ["method"] == "exit" then
        Socket.shutdown c.fd
        return ← loop srv (conns.erase k)
      let (srv, out, wants) ← handleWs srv c.elaborated msg
      let conns ← sendTo (conns.insert k { c with elaborated := wants }) k out
      let (srv, note) := infoviewCursor srv msg
      loop srv (← broadcast conns note)
    | .disconnected k =>
      if let some c := conns.get? k then Socket.shutdown c.fd
      loop srv (conns.erase k)
  let conns ← loop { libs, trusted, trustNative := native.1, nativeFuel := native.2, smt } {}
  -- stop the other threads: the acceptors and every infoview's reader see the end
  if let (some fd, some sock) := (unixFd, listen.infoview) then Socket.close fd sock
  if let some (fd, _) ← wsRef.get then Socket.closeFd fd
  for (_, c) in conns do Socket.shutdown c.fd

/-- `serveWith` for the editor on `input`/`output` and infoviews on the Unix socket `sock`. -/
def serveInfoview (libs : Std.HashMap String (String × String)) (input output : IO.FS.Stream) (sock : String)
    (trusted : List String := []) : IO Unit :=
  serveWith libs (some (input, output)) { infoview := some sock } (trusted := trusted)

/-- Serve until `exit`: on stdin/stdout (unless `stdio := false`), and on the sockets of
`listen`. -/
partial def serve (libs : Std.HashMap String (String × String)) (listen : Listen := {}) (stdio : Bool := true)
    (trusted : List String := []) (native : Bool × Nat := (false, NativeRun.defaultFuel)) (smt : Smt.Config := {}) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- (11w) always through `serveWith`: `wiz/browserInfoview` may start a WebSocket later
  let ready (port : UInt16) (token : Option String) : IO Unit := do
    IO.eprintln s!"wiz lsp: WebSocket on port {port}"
    -- (#430) a fresh token is printed, for the person who started the server; one from
    -- `--token-file` is not (they have it)
    match token, listen.token with
    | some t, none => IO.eprintln s!"wiz lsp: WebSocket token {t} (clients connect to /?token={t}; the web infoview: http://127.0.0.1:{port}/infoview.html?port={port}&token={t})"
    | some _, some _ => IO.eprintln "wiz lsp: WebSocket token from --token-file"
    | none, _ => IO.eprintln "wiz lsp: warning: --ws-insecure: any local process may connect and edit as you"
  serveWith libs (if stdio then some (stdin, stdout) else none) listen ready trusted native smt

end Wiz.LSP
