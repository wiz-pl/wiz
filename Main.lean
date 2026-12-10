import Wiz
import Wiz.LegacyNamesData
import Wiz.Attest
import Wiz.Version
import Wiz.Doc.Build
import Wiz.Doc.Serve
import Lean.Data.Json

open Wiz

def usage : String := "usage:
  wiz --version           print the version (and, for a release, its commit)
  wiz parse FILE          print the syntax tree of every command
  wiz parse --imports FILE  print the header's imports, one per line (no elaboration)
  wiz check [-I DIR] FILE elaborate and type check (quantities: 0, 1, ω); -I DIR: another
                          module root (a package's src/), before or after FILE
  wiz lint [-I DIR] FILE|- [--json] [--deny] [--rule Wxxx]...
                          [--public-roots DIR]... [--package-lint FILE]... [--set NAME]...
                          [--lint-baseline FILE | --lint-baseline-write FILE]
                          post-elaboration lint warnings (`W101`, `W102`, `W103`, `W301`,
                          `W302`); a package lint module adds its own `W5xx` rules when
                          the consumer enables the set with `--set`; exit 0 on warnings
                          unless --deny; --json carries the stable `W` code; `-` reads
                          standard input; --lint-baseline reports (and fails on) only
                          findings whose path/rule/anchor key is not in FILE, and
                          --lint-baseline-write records this run as that file
  wiz build FILE -o OUT [--target c|llvm|wasm|bpf|js|ebpf]  compile the definition
                                   `main` to an executable (C or LLVM) or a WebAssembly
                                   module (stage 8f: no IO, Nat/Int, closures, arrays;
                                   run it with web/wasm-host.mjs). `--llvm` and
                                   `--wasm` still work. `--target bpf` (alias `ebpf`)
                                   takes a manifest (`bpf.toml`) and its `bpf-core/1`
                                   typed core, and writes freestanding C plus
                                   `bpf_rt.h`; a tracepoint/uprobe program also writes
                                   `OUT.probe.json` (`wiz-probe/1`). Run
                                   `clang -target bpf` yourself. `--target js` writes
                                   a self-contained ES module (`OUT.mjs`, the runtime
                                   pasted in) that Node runs and a browser can import
                                   (`export function main`).
  wiz build FILE -o OUT [--attest [FILE]]  … and write a build attestation (default
                                   OUT.attest.json: an unsigned in-toto statement, see
                                   stage 11ae and docs/building.md); c and llvm only
  wiz verify [--attest FILE] [--artifact-only] ARTIFACT
                                   check an attestation against ARTIFACT (default FILE:
                                   ARTIFACT.attest.json); non-zero on a mismatch;
                                   --artifact-only skips re-hashing the inputs
  wiz build FILE -o OUT [--split N]  compile the program as N C units in parallel
                                   (default 1: one unit; a split build is faster but the
                                   generated program runs somewhat slower, stage 15k)
  wiz build FILE -o OUT --build-dir DIR
                                   also write the per-module C tree DIR/<module>.c/.o
                                   (one unit per module; implies the C per-module build,
                                   not --split/--lib/--no-main); the .owiz/.iwiz artifacts
                                   are written beside the .wiz sources by default
  wiz symbols MODULE [--iwiz-dir DIR] [--json]
                                   print a module's declarations, sites and docs from
                                   its .iwiz (DIR/<module>.iwiz, else <source>.iwiz),
                                   falling back to elaboration when it is stale/missing
  wiz build FILE -o OUT --lib      … or the exported functions to an object file, with OUT.h
  wiz build FILE -o OUT --no-main  … or the exported functions, linked without a `main`
                                   (say, a Wasm module: --cc emcc --ldflags --no-entry)
  wiz run FILE [--target c|llvm|wasm|js]  build and run `main`, printing its value
                                   (`--llvm` and `--wasm` are aliases)
  wiz repl [--llvm] [--prelude M] [--script FILE] [--init CMD]
                                   read one command per line, keeping definitions (`:help`;
                                   a pipe: one command per line, no prompt; `:type EXPR`,
                                   `:load FILE`; `--prelude M` imports M at the start,
                                   `--script` reads FILE, `--init` runs CMD first)
  wiz test-driver [--driver PATH] [GROUPS…] [--jobs N] [--list]
                                   run the test driver (`.lake/build/bin/tests`, or PATH)
  wiz doc [MODULE|FILE|DIR…] -o OUT [--lib] [--source-url URL] [--title T] [--web DIR]
                                  [--serve [--port N] [--lsp PORT]] [--jobs N] [-v|-q]
                                  [--no-highlight] [--languages FILE] [--iwiz-dir DIR]
                                   documentation: a static site (one page per module,
                                   index, search, reference); --lib: the toolchain's library;
                                   source links are URL + path in its root + #L<line>;
                                   --serve: also serve OUT on 127.0.0.1 (default port
                                   8000); --lsp PORT: the pages ask `wiz lsp --ws PORT`
                                   for live types and docs in a panel; --jobs N: elaborate
                                   and render N modules at once (0: auto); -v: a progress
                                   log on stderr (-vv: every declaration), -q: quiet;
                                   --no-highlight: plain fences, the pre-highlighting bytes;
                                   --languages FILE: merge a `wiz.doc.languages/1` registry
                                   after the built-ins (repeatable; `wiz` reserved)
  wiz doc … --reference DIR [--check]
                                   also the reference manual (full signatures, doc comments,
                                   class instances, notation table) into DIR/index.md;
                                   --check: change nothing, exit 1 when DIR/index.md differs
  wiz fmt [FILE|-] [--check] [--width N] [--explain] [--self-test]
                                   reprint a file from its syntax tree (stdin/stdout;
                                   --check: change nothing, exit 1 when it differs;
                                   --self-test: run the built-in fixtures)
  wiz cache prune [--days N] [--dry-run]
                                    remove keyed cache files (.wizc/.wizm/.wizr) older than
                                    N days (default 30) from the write cache; a pruned file is
                                    just a miss, and --cache-ro layers are never touched
  wiz cache verify [--strict]        check every cache entry against its output manifest
                                    (a full scan; integrity, not authenticity); exit 1 on a
                                    mismatch or missing file, and --strict also fails on an
                                    unmanifested keyed file
  wiz cache manifest                 rebuild the write cache's manifest.sexpr generation
                                    index from its per-module manifests
  wiz lsp                          a language server on stdin/stdout
  wiz lsp --infoview SOCK          … and for infoviews on the Unix socket SOCK
  wiz lsp --ws [ADDR:]PORT         … and on a WebSocket (127.0.0.1 unless ADDR is given;
                                   both flags may be given; --no-stdio: no editor on stdin);
                                   clients present a token (`/?token=T` or `Authorization:
                                   Bearer T`): a fresh one per launch, printed on stderr
  wiz lsp … --token-file FILE      the token in FILE (created with mode 0600 and a fresh
                                   token when FILE does not exist)
  wiz lsp … --ws-insecure          no token: any local process may connect (loopback only)
  wiz lsp … --web DIR              the web infoview's files, served on the WebSocket's port
                                   (default: share/wiz/web, or web/out in a checkout)
options: --stats (print the core evaluator's counters on stderr at exit; a development
measurement, and not part of a cache key or a result),
--cache DIR (the elaboration cache, default ~/.cache/wiz; shared, since it is
content-addressed), --cache-ro DIR (repeatable: a read-only cache, searched in order
after the write cache and never written, as in a Nix package's share/wiz/cache; its
manifests are self-signed, so the layer is refused unless --cache-ro-unsigned),
--cache-ro-unsigned (serve the --cache-ro layer just before it although it is
unauthenticated; it does not cover a later --cache-ro),
--no-cache (both), -I DIR (another module root, after lib/),
--set-option NAME=VALUE (a registered option, e.g. test.runner=true: parsed by the
  option's declared kind and wins over the file's set_option),
--cache-prune DAYS (before the run: from the write cache only, remove keyed
  .wizc/.wizm/.wizr files older than DAYS days; a pruned entry is just a miss, and
  --cache-ro layers are never pruned)
  --region-cache (experimental: also serve cached modules from mmap'ed .wizr regions,
  read from the same caches and written to the write cache), --region-stats (print what
  the regions served, with --region-cache)
--cache-verify off|warn|strict (default warn: check an entry's bytes against its output
  manifest before using it; strict: an unlisted entry is a mismatch too. Neither is an
  authenticity check: a manifest is a self-signed digest; a read-only layer needs
  --cache-ro-unsigned or --cache-verify off; --cache-verify=strict works too),
--cache-verify-stats (print what the manifests verified)
trust: --trust-native (27a: `def X : a = b := native_refl` is decided by running a and b;
the kernel does not check it, `#print axioms` lists it), --native-fuel N (its step limit)
experimental kernel options (D1, they turn the cache off): --regularity off|full (full:
Cast-Refl at every type, decided in conversion; default off),
--predicative-prop, --eager-proofs (P2: the evaluator runs proofs, as it did before; the
default never evaluates them),
--inert ground|conv (P1: regularity at inert types, decided by conversion (conv, the
default) or only by the evaluator's fast path (ground))
compiler option (turns the cache off): --unbox-structs (22i: a structure's last field is
unboxed; not stable under substitution, so off by default)
--strict-privacy (13b, an experiment; turns the cache off): check each declaration again with
  the definitions of other modules' types with private parts hidden
--pp-all (11r; turns the cache off): print terms without notation (as `set_option pp.all true`)
--trace-guess-fallback (13b, a diagnostic; turns the cache off): print (stderr) each declaration
  whose guessed hole solutions reach the whole-declaration recheck, and why
toolchain: --cc X (default: a release's own share/wiz/cc, else cc), --cflags \"…\" --ldflags \"…\" (where GMP lives),
  --libs \"…\" (say -lm), --gmp \"…\" (default -lgmp), --llc X (default llc),
  --no-owiz (write only the .iwiz info artifact, not the .owiz environment delta; a
  build that does not need the source-colocated environment deltas)"

def parseCmd (path : String) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let r := parseFile input
  for cmd in r.commands do
    IO.println cmd.toSExpr
  for m in r.messages do
    IO.eprintln s!"{path}:{m.render input}"
  pure (if r.messages.isEmpty then 0 else 1)

/-- `wiz parse --imports FILE`: the file's dependency fact. The imports are the fixed
header, so this parses only the header (no elaboration, no module lookup, and it does not
parse the rest of the file): one module name per line, in source order. -/
def importsCmd (path : String) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let (imports, messages) := parseImports input
  for m in imports do
    IO.println m
  for m in messages do
    IO.eprintln s!"{path}:{m.render input}"
  pure (if messages.isEmpty then 0 else 1)

/-- The module roots: the toolchain's library (`Module.toolchainLib`, the binary's own,
whatever the current directory; `./lib` only when there is none), then the `-I`
directories. Only the first root's modules are trusted (stage 22f), and since the first
root that has a module wins, no other directory can stand in for one of them. (`./lib`
is not searched besides: run in another checkout, every module of its `lib/` would be
reported as shadowed.) -/
def moduleRoots (tc : Toolchain) : IO (List System.FilePath) :=
  Module.roots tc.searchPath

/-- The library modules from the toolchain's own `lib/` (the first root): their
`builtin` registrations are trusted. -/
def libTrusted (tc : Toolchain) : IO (List String) := do
  let roots ← moduleRoots tc
  return Module.fromFirstRoot roots (← Module.loadAll roots)

/-- Library modules with their paths (for the language server's go-to-definition). -/
def loadLibraryPaths (tc : Toolchain) : IO (Std.HashMap String (String × String)) := do
  let mut m : Std.HashMap String (String × String) := {}
  for (n, p, src) in (← Module.loadAll (← moduleRoots tc)).toList do
    m := m.insert n ((← IO.FS.realPath p).toString, src)
  pure m

/-- `wiz lsp`'s options: `--infoview SOCK`, `--ws [ADDR:]PORT`, `--no-stdio`, `--web DIR`,
and (#430) `--token-file FILE` (returned apart: it is read later) and `--ws-insecure`. -/
def lspOptions : List String → Option (LSP.Listen × Bool × Option String)
  | [] => some ({}, true, none)
  | "--infoview" :: sock :: rest => do let (l, io, t) ← lspOptions rest; pure ({ l with infoview := some sock }, io, t)
  | "--ws" :: spec :: rest => do
    let (l, io, t) ← lspOptions rest
    let (addr, port) ← match spec.splitOn ":" with
      | [p] => pure (Socket.loopback, p)
      | [a, p] => do pure (← Socket.parseIPv4 a, p)
      | _ => none
    let port ← port.toNat?
    if port ≥ 65536 then none
    pure ({ l with ws := some (addr, port.toUInt16) }, io, t)
  | "--no-stdio" :: rest => do let (l, _, t) ← lspOptions rest; pure (l, false, t)
  | "--web" :: dir :: rest => do let (l, io, t) ← lspOptions rest; pure ({ l with web := some dir }, io, t)
  | "--token-file" :: f :: rest => do let (l, io, _) ← lspOptions rest; pure (l, io, some f)
  | "--ws-insecure" :: rest => do let (l, io, t) ← lspOptions rest; pure ({ l with insecure := true }, io, t)
  | _ => none

/-- (#430) The token in `file` (its first line, trimmed); a file that does not exist is
created with mode 0600 (before anything is written to it) and gets a fresh token. -/
def lspTokenFromFile (file : System.FilePath) : IO String := do
  if ← file.pathExists then
    let t := ((← IO.FS.readFile file).splitOn "\n").headD "" |>.trimAscii.toString
    if t.isEmpty then throw (IO.userError s!"{file}: empty token file")
    return t
  let t ← WebSocket.freshToken
  IO.FS.withFile file .writeNew fun h => do
    IO.setAccessRights file { user := { read := true, write := true } }
    h.putStrLn t
  pure t

/-- (11w) The web infoview's files (`web/build.sh`'s output) beside the toolchain's
library: `share/wiz/web` in a release, `web/out` in a checkout. -/
def webDir : IO (Option String) := do
  let lib ← Module.toolchainLib
  let base := (lib.parent.getD ".")
  for d in [base / "web", base / "web" / "out"] do
    if ← (d / "wiz-infoview.mjs").pathExists then return some (← IO.FS.realPath d).toString
  pure none

/-- The experimental kernel options (D1): `--regularity MODE`, `--predicative-prop`. -/
initialize kernelOpts : IO.Ref (Regularity × Bool) ← IO.mkRef (.off, false)

/-- `--strict-privacy` (13b, an experiment): the second check of every declaration against
the elaborator's view. Off by default. -/
initialize strictPrivacyOpt : IO.Ref Bool ← IO.mkRef false

/-- (11r) `--pp-all`: terms print without notation. -/
initialize ppAllOpt : IO.Ref Bool ← IO.mkRef false

/-- `--set-option NAME=VALUE` (repeatable): a registered option's value, as written. It
wins over the file's `set_option`; the value is parsed by the declared kind when the
option is read, so the command line does not need to know a module's registry. -/
initialize setOptionArgsRef : IO.Ref (List (Name × String)) ← IO.mkRef []

/-- Take `--set-option NAME=VALUE` out of the arguments; the value may contain `=`. -/
def takeSetOptions : List String → Except String (List (Name × String) × List String)
  | "--set-option" :: spec :: rest => do
    let (n, v) ← match spec.splitOn "=" with
      | [] => throw "--set-option needs NAME=VALUE"
      | n :: parts =>
        if n.isEmpty then throw s!"--set-option needs NAME=VALUE, not '{spec}'"
        else pure (n, "=".intercalate parts)
    let (more, args) ← takeSetOptions rest
    return ((n, v) :: more, args)
  | ["--set-option"] => throw "--set-option needs NAME=VALUE"
  | a :: rest => do
    let (more, args) ← takeSetOptions rest
    return (more, a :: args)
  | [] => return ([], [])

/-- P2: proofs are never evaluated, unless `--eager-proofs` (the old behaviour). -/
initialize lazyProofsOpt : IO.Ref Bool ← IO.mkRef true

/-- (P2) `--proof-steps N`: the step budget for reading one proof back, outside the kernel
(`Budget`); and `--trace-proof-steps`, which prints what each read-back took. -/
initialize proofStepsOpt : IO.Ref (Nat × Bool) ← IO.mkRef (Budget.defaultSteps, false)

/-- Take `--proof-steps N` and `--trace-proof-steps` out of the arguments. -/
def takeProofSteps : List String → Except String (Option Nat × Bool × List String)
  | "--proof-steps" :: n :: rest => do
    let some k := n.toNat? | throw s!"--proof-steps needs a number, not {n}"
    let (_, t, rest) ← takeProofSteps rest
    return (some k, t, rest)
  | "--trace-proof-steps" :: rest => do
    let (k, _, rest) ← takeProofSteps rest
    return (k, true, rest)
  | a :: rest => do
    let (k, t, rest) ← takeProofSteps rest
    return (k, t, a :: rest)
  | [] => return (none, false, [])

/-- (P1) `--inert MODE`: regularity at inert types. -/
initialize inertOpt : IO.Ref InertReg ← IO.mkRef .conv

/-- `--unbox-structs` (22i): the last field of a structure is unboxed. Off by default: the
representation is not stable under substitution (`unboxedSigma` in `Erase.lean`). -/
initialize unboxOpt : IO.Ref Bool ← IO.mkRef false

/-- `--region-cache` (experimental): serve a module's cached effects from an mmap'ed `.wizr`
region instead of decoding its `.wizc` entries. The text entries stay the authority and the
fallback; off by default. -/
initialize regionCacheOpt : IO.Ref Bool ← IO.mkRef false

/-- `--region-stats`: with `--region-cache`, print what the regions served (to stderr). -/
initialize regionStatsOpt : IO.Ref Bool ← IO.mkRef false

/-- `--region-stats`' counters (per process). -/
initialize regionStats : IO.Ref Cache.RegionCounts ← IO.mkRef {}

/-- `--cache-verify`'s counters (per process). -/
initialize verifyStats : IO.Ref Cache.VerifyCounts ← IO.mkRef {}

/-- `--cache-verify-stats`: print what output manifests verified (to stderr). -/
initialize verifyStatsOpt : IO.Ref Bool ← IO.mkRef false

/-- `--cache-prune DAYS`: remove keyed files older than DAYS days from the write cache
before the run (never from `--cache-ro`; a pruned file is just a miss). -/
initialize cachePruneOpt : IO.Ref (Option Nat) ← IO.mkRef none

/-- Take `--cache-prune DAYS` out of the arguments (at least one day: a shorter age would
delete the files this run is about to use). -/
def takeCachePrune : List String → Except String (Option Nat × List String)
  | "--cache-prune" :: n :: rest => do
    let some k := n.toNat? | throw s!"--cache-prune needs a number of days, not {n}"
    if k == 0 then throw "--cache-prune needs at least one day"
    let (_, rest) ← takeCachePrune rest
    return (some k, rest)
  | a :: rest => do
    let (k, rest) ← takeCachePrune rest
    return (k, a :: rest)
  | [] => return (none, [])

/-- (15k) `--split N`: compile a large program as `N` C translation units in parallel
(0: automatically, for a large program; 1: one unit). -/
initialize splitOpt : IO.Ref Nat ← IO.mkRef 0

/-- Take `--split N` out of the arguments. -/
def takeSplitOpt : List String → Except String (Option Nat × List String)
  | "--split" :: n :: rest => do
    let some k := n.toNat? | throw s!"bad --split {n}"
    let (_, rest) ← takeSplitOpt rest
    return (some k, rest)
  | a :: rest => do
    let (k, rest) ← takeSplitOpt rest
    return (k, a :: rest)
  | [] => return (none, [])

/-- `wiz build --build-dir DIR`: the per-module C tree; the `.owiz`/`.iwiz` artifacts are
colocated with the sources by default. -/
initialize buildDirOpt : IO.Ref (Option String) ← IO.mkRef none

/-- Take `--build-dir DIR` out of the arguments. -/
def takeBuildDirOpt : List String → Except String (Option String × List String)
  | "--build-dir" :: d :: rest => do
    if d.startsWith "-" then throw "--build-dir needs a directory"
    let (_, rest) ← takeBuildDirOpt rest
    return (some d, rest)
  | "--build-dir" :: [] => throw "--build-dir needs a directory"
  | a :: rest => do
    let (d, rest) ← takeBuildDirOpt rest
    return (d, a :: rest)
  | [] => return (none, [])

/-- Take `--attest [FILE]` out of the arguments: `some FILE` when a file is given,
`some ""` for the bare flag (the default path, `OUT.attest.json`), `none` without it.
`--attest` also takes no file when the next word is another flag. -/
partial def takeAttestOpt : List String → Except String (Option String × List String)
  | "--attest" :: rest =>
    match rest with
    | f :: more =>
      if f.startsWith "-" then do
        let (o, a) ← takeAttestOpt rest
        return (o.orElse (fun _ => some ""), a)
      else do
        let (_, a) ← takeAttestOpt more
        return (some f, a)
    | [] => return (some "", [])
  | a :: rest => do
    let (o, r) ← takeAttestOpt rest
    return (o, a :: r)
  | [] => return (none, [])

/-- Take `--inert MODE` out of the arguments. -/
def takeInertOpt : List String → Except String (Option InertReg × List String)
  | "--inert" :: m :: rest => do
    let r ← match m with
      | "ground" => pure InertReg.ground | "conv" => pure .conv
      | _ => throw s!"unknown inert mode {m}"
    let (_, rest) ← takeInertOpt rest
    return (some r, rest)
  | a :: rest => do
    let (r, rest) ← takeInertOpt rest
    return (r, a :: rest)
  | [] => return (none, [])

/-- The lint driver's options (`wiz lint`); the default is off, so `wiz check`, `wiz
build` and the language server run no lint rules. -/
structure LintOptions where
  enabled : Bool := false
  path : String := ""
  publicRoots : List String := ["lib"]
  rules : List String := []
  /-- (P1) package lint modules to load (`--package-lint FILE`) -/
  packageLints : List String := []
  /-- (P1) package set names the consumer enabled (`--set NAME`); empty: none -/
  sets : List String := []

/-- The state every elaboration starts from: the kernel and printing options, the
`builtin` registrations trusted (the toolchain's own modules), and the hooks the pure
frontend needs (the loader, the C headers, the `link_c` files, `include_str`). -/
def initStateOf (tc : Toolchain) (lib : Std.HashMap Name String) (headers : Std.HashMap String String)
    (cSources : Option (String → String → Option String))
    (includes : Option (String → String → Except String String)) (own : List Name)
    (messages : Array Msg := #[]) (lint : LintOptions := {}) : IO (CommandState ZeroOneMany) := do
  let (regularity, predicativeProp) ← kernelOpts.get
  let lazyProofs ← lazyProofsOpt.get
  let inertReg ← inertOpt.get
  let (proofSteps, traceProofSteps) ← proofStepsOpt.get
  let unboxStructs ← unboxOpt.get
  let cliOptions ← setOptionArgsRef.get
  let init : CommandState ZeroOneMany :=
    { loader := (lib[·]?), cHeaders := (headers[·]?), cSources, includes,
      messages,
      globals := { regularity, predicativeProp, lazyProofs, inertReg, unboxStructs, proofSteps, traceProofSteps,
                   strictPrivacy := ← strictPrivacyOpt.get, pp := { useNotation := !(← ppAllOpt.get) } },
      modulePrefix := true, legacy := Wiz.LegacyNames.legacy,
      trustedModule := own.contains, trustNative := tc.trustNative,
      nativeFuel := tc.nativeFuel.getD NativeRun.defaultFuel, smt := ← tc.smt.resolve,
      lintEnabled := lint.enabled, lintPath := lint.path,
      lintPublicRoots := lint.publicRoots, lintRules := lint.rules,
      lintSets := lint.sets, cliOptions }
  pure init

/-- The initial state the frontend runs from: the module loader (every module the file can
reach, `import A.B` is `A/B.wiz` under a root, read up front: the frontend is pure), the
C headers, `link_c` sources and `include_str` files, and the kernel/printing options. -/
def initState (tc : Toolchain) (path : String) (input : String) (lint : LintOptions := {}) :
    IO (CommandState ZeroOneMany × Std.HashMap String String × Std.HashMap Name System.FilePath) := do
  let roots ← moduleRoots tc
  let closure ← Module.loadClosure roots input
  let lib : Std.HashMap Name String := closure.fold (fun m n (_, src) => m.insert n src) {}
  let srcPaths : Std.HashMap Name System.FilePath :=
    closure.fold (fun m n (p, _) => m.insert n p) {}
  -- the C headers of the file and of the modules it imports
  let headers ← Build.preprocessHeaders tc (String.join (input :: lib.values))
  -- (9f) the `link_c` files, each relative to its own file
  let sources ← Module.cSourceTable tc.linkPath ((System.FilePath.mk path).parent.getD ".") input closure
  -- (include-str) the `include_str` files, each relative to its own file
  let includes ← Module.includeTable ((System.FilePath.mk path).parent.getD ".") input closure
  -- `builtin` registrations are trusted only in the toolchain's own library
  let own := Module.fromFirstRoot roots closure
  -- a file that would replace one of them is ignored: say so (loudly: it may be meant
  -- to stand in for the toolchain's module, `builtin`s and all)
  let shadow := (← Module.shadowed roots closure).map fun (n, p) =>
    ({ info := {}, severity := .warning,
       text := s!"{p} is ignored: module {n} is the toolchain's own ({roots.head!}), which a module root cannot replace" } : Msg)
  let init ← initStateOf tc lib headers (some (Module.cSourceResolver sources))
    (some (Module.includeResolver includes)) own shadow.toArray lint
  pure (init, headers, srcPaths)

/-- Elaborate a file, through the toolchain's cache (if any); the number is the cache hits
(one per command replayed from the cache), for `wiz doc -v`. `sets` are the already
loaded package lint sets; `fresh` keeps a lint set module out of the cache (the cache
does not replay its `lint`/`lint-set` commands). -/
def elaborateHitsCore (tc : Toolchain) (path : String) (input : String)
    (lint : LintOptions := {}) (sets : Array LintPackageSet := #[]) (fresh : Bool := false) :
    IO (CommandState ZeroOneMany × Nat) := do
  let (init, headers, srcPaths) ← initState tc path input lint
  let init := { init with lintPackageSets := sets, lintSets := lint.sets }
  let (regularity, predicativeProp) ← kernelOpts.get
  let lazyProofs ← lazyProofsOpt.get
  let inertReg ← inertOpt.get
  let (proofSteps, traceProofSteps) ← proofStepsOpt.get
  let unboxStructs ← unboxOpt.get
  -- (the module artifacts are colocated with the sources by default; a source outside
  -- the working tree — a toolchain's read-only `lib/` — is read but not written)
  let cwd ← IO.currentDir
  let underCwd (p : System.FilePath) : Bool :=
    let s := p.toString
    !s.startsWith "/" || s.startsWith (cwd.toString ++ "/") || s == cwd.toString
  let rootPath := System.FilePath.mk path
  let rootSource : Option System.FilePath :=
    if path.endsWith ".wiz" && underCwd rootPath then some rootPath else none
  -- the cache doesn't know the experimental options
  let cacheOn := regularity == .off && !predicativeProp && lazyProofs && inertReg == .conv && !unboxStructs &&
      proofSteps == Budget.defaultSteps && !traceProofSteps && !(← strictPrivacyOpt.get) && !(← ppAllOpt.get) &&
      !(← traceGuessesRef.get) && !lint.enabled && !fresh
  if cacheOn then
    -- the key starts from the headers the file sees; modules enter it by their own keys
    let key₀ := hash (toString (headers.toList.map (·.2)))
    let key₀Tag := Smt.Sha256.hexFramed "wiz-cache/root-headers-v1"
      (headers.toList.flatMap fun (n, t) => [n, t])
    let content ← regionCacheOpt.get
    -- (a read-only cache layer, or `--region-cache`, is an explicit cache mode: the
    -- content `.wizr`/text layers are used, not the source-colocated build outputs)
    let source := tc.readCaches.isEmpty && !content
    let region :=
      if content || source then
        some ({ rig := RigTag.tag (R := ZeroOneMany), stats := some regionStats,
                owizDir := if source then some (System.FilePath.mk ".") else none,
                owiz := tc.owiz, iwiz := source,
                sourceOf := if source then fun m => srcPaths[m]? else fun _ => none,
                writeSource := if source then (fun m =>
                  match srcPaths[m]? with
                  | some p => underCwd p
                  | none => true) else fun _ => false,
                modulePaths := !source, strict := !source, content,
                rootSource := if source then rootSource else none } : Cache.RegionOptions)
      else none
    let verify := (Cache.VerifyMode.ofString? tc.cacheVerify).getD .warn
    pure (← Cache.elaborateCached tc.cacheDir tc.readCaches input init key₀
      (toolchain := tc.id) (region := region)
      (verify := verify) (rig := RigTag.tag (R := ZeroOneMany))
      (stats := if verify == .off then none else some verifyStats)
      (strongToolchain := tc.tag) (targetTag := tc.targetTag) (rootTag := key₀Tag)
      (rootPath := path) (unsignedReads := tc.unsignedReads))
  else
    pure ((← Cache.elaborateUncached input init), 0)

/-- Load and check package lint modules: each is elaborated fresh (its `lint-set` and
`lint` commands are state, not cache effects), then the registry checks the code block,
the capability declarations and the runner's closure. A bad set is a hard error, never a
rule that quietly does nothing. -/
def loadLintSets (tc : Toolchain) (files : List String) : IO (Array LintPackageSet) := do
  let mut states : Array (CommandState ZeroOneMany) := #[]
  for f in files do
    let input ← IO.FS.readFile f
    let (s, _) ← elaborateHitsCore tc f input {} #[] (fresh := true)
    let errs := s.messages.filter (·.severity == .error)
    unless errs.isEmpty do
      throw (IO.userError s!"package lint set {f}: {String.intercalate "; " (errs.toList.map (·.text))}")
    states := states.push s
  match Wiz.Lint.loadPackageSets states with
  | Except.ok sets => pure sets
  | Except.error e => throw (IO.userError e)

/-- Elaborate a file, through the toolchain's cache (if any; a lint run is fresh, so a
changed rule set is never replayed from a stale entry). -/
def elaborateHits (tc : Toolchain) (path : String) (input : String) (lint : LintOptions := {}) :
    IO (CommandState ZeroOneMany × Nat) := do
  let sets ← loadLintSets tc lint.packageLints
  elaborateHitsCore tc path input lint sets

/-- Elaborate a file with the lint options (and any package lint sets they name). -/
def elaborate (tc : Toolchain) (path : String) (input : String) (lint : LintOptions := {}) :
    IO (CommandState ZeroOneMany) :=
  return (← elaborateHits tc path input lint).1
/-- (27a) `--trust-native` and `--native-fuel N`. -/
def nativeOpts (tc : Toolchain) : Bool × Nat := (tc.trustNative, tc.nativeFuel.getD NativeRun.defaultFuel)

/-- (11s) `wiz doc`'s options. -/
structure DocArgs where
  out : Option String := none
  lib : Bool := false
  sourceUrl : Option String := none
  title : Option String := none
  web : Option String := none
  /-- `-v` (1), `-vv` (2): the progress log on stderr -/
  verbose : Nat := 0
  /-- `--jobs N` (0: the CPUs available): modules elaborated and rendered at once -/
  jobs : Nat := 1
  /-- (11s) serve the generated site on the loopback -/
  serve : Bool := false
  port : Option Nat := none
  /-- the port of the language server the pages ask (`wiz lsp --ws PORT`) -/
  lsp : Option Nat := none
  reference : Option String := none
  check : Bool := false
  /-- `--no-highlight`: the pages are byte-identical to the pre-highlighting output -/
  highlight : Bool := true
  /-- `--languages FILE` (repeatable): external `wiz.doc.languages/1` registries -/
  languages : List String := []
  /-- `--iwiz-dir DIR`: take declaration docs from `DIR/<module>.iwiz` when its header
  fits (by default the `.iwiz` next to the module's source) -/
  iwizDir : Option String := none
  inputs : List String := []

def docArgs (a : DocArgs) : List String → Except String DocArgs
  | [] => pure { a with inputs := a.inputs.reverse }
  | "-o" :: o :: rest => docArgs { a with out := some o } rest
  | "--lib" :: rest => docArgs { a with lib := true } rest
  | "-v" :: rest => docArgs { a with verbose := max a.verbose 1 } rest
  | "--verbose" :: rest => docArgs { a with verbose := max a.verbose 1 } rest
  | "-vv" :: rest => docArgs { a with verbose := 2 } rest
  | "-q" :: rest => docArgs { a with verbose := 0 } rest
  | "--quiet" :: rest => docArgs { a with verbose := 0 } rest
  | "--jobs" :: n :: rest => do
    let k ← match n.toNat? with
      | some k => pure k
      | none => if n == "auto" then pure 0 else throw s!"wiz doc: --jobs needs a number or auto, not {n}"
    docArgs { a with jobs := k } rest
  | "--source-url" :: u :: rest => docArgs { a with sourceUrl := some u } rest
  | "--title" :: t :: rest => docArgs { a with title := some t } rest
  | "--web" :: w :: rest => docArgs { a with web := some w } rest
  | "--serve" :: rest => docArgs { a with serve := true } rest
  | "--port" :: n :: rest => do
    let some p := n.toNat? | throw s!"wiz doc: --port needs a number, not {n}"
    if p ≥ 65536 then throw s!"wiz doc: --port must be below 65536, not {n}"
    docArgs { a with port := some p } rest
  | "--lsp" :: n :: rest => do
    let some p := n.toNat? | throw s!"wiz doc: --lsp needs a port number, not {n}"
    if p ≥ 65536 then throw s!"wiz doc: --lsp port must be below 65536, not {n}"
    docArgs { a with lsp := some p } rest
  | "--reference" :: d :: rest => docArgs { a with reference := some d } rest
  | "--check" :: rest => docArgs { a with check := true } rest
  | "--no-highlight" :: rest => docArgs { a with highlight := false } rest
  | "--languages" :: f :: rest => docArgs { a with languages := a.languages ++ [f] } rest
  | "--iwiz-dir" :: d :: rest => docArgs { a with iwizDir := some d } rest
  | x :: rest => if x.startsWith "-" then throw s!"wiz doc: unknown option {x}" else docArgs { a with inputs := x :: a.inputs } rest

/-- The path of `p` relative to `root` (`p` itself if it isn't under it). -/
def relativeTo (root p : System.FilePath) : IO String := do
  let r := (← IO.FS.realPath root).toString
  let q := (← IO.FS.realPath p).toString
  pure (if q.startsWith (r ++ "/") then (q.drop (r.length + 1)).toString else p.toString)

/-- The CPUs this process may run on, from `/proc/self/status` (`Cpus_allowed_list`, so a
cgroup or `taskset` is respected), else `/proc/cpuinfo`, else 1. -/
def cpuCount : IO Nat := do
  let countList (s : String) : Nat :=
    s.trimAscii.toString.splitOn "," |>.foldl (init := 0) fun acc part =>
      match part.splitOn "-" with
      | [one] => acc + (one.toNat?.map (fun _ => 1) |>.getD 0)
      | [lo, hi] => match lo.toNat?, hi.toNat? with
        | some a, some b => acc + (if b ≥ a then b - a + 1 else 0)
        | _, _ => acc
      | _ => acc
  try
    let text ← IO.FS.readFile "/proc/self/status"
    for line in text.splitOn "\n" do
      if line.startsWith "Cpus_allowed_list:" then
        let n := countList ((line.drop 18).toString)
        if n > 0 then return n
  catch _ => pure ()
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    let n := (text.splitOn "\n").filter (·.startsWith "processor") |>.length
    pure (max 1 n)
  catch _ => pure 1

/-- `--jobs 0` (auto): the CPUs available, at most 8 (each job holds a full elaboration
state, so the cap bounds the memory as well as the cores). -/
def autoJobs : IO Nat := do
  let cores ← cpuCount
  pure (min cores 8)

/-- The module key the elaborator computes for `m` from an initialized state: the same
fast mix (options), strong toolchain tag and import closure as `Cache.elaborateWith`'s
`keyOf`, so a `.iwiz` written by a build checks against a later consumer. -/
def moduleKeyOf (tc : Toolchain) (s : CommandState ZeroOneMany) (m : Name) : Cache.Key :=
  let includes := s.includes.getD (fun _ rel => .error s!"include_str: no file {rel}")
  let stc := Cache.toolchainOptionsTag tc.tag s.termInfo s.trustNative s.nativeFuel
    (Cache.smtKey s.smt)
  let tcFast := if s.termInfo then mixHash tc.id 1 else tc.id
  let tcFast := if s.trustNative then
      mixHash tcFast (mixHash (hash "trust-native") (hash s.nativeFuel))
    else tcFast
  let tcFast := match Cache.smtKey s.smt with | some k => mixHash tcFast k | none => tcFast
  { fast := Cache.moduleKey s.loader s.cHeaders tcFast m s.trustedModule includes
    strong := Cache.moduleKeyStrong s.loader s.cHeaders tcFast m s.trustedModule stc
      tc.targetTag includes
    toolchain := stc, target := tc.targetTag }

/-- `wiz symbols`' arguments: a module, and where to find its `.iwiz` (by default next to
its source). -/
structure SymbolsArgs where
  module : Option String := none
  iwizDir : Option String := none
  json : Bool := false
  deriving Inhabited

partial def symbolsArgs : List String → Except String SymbolsArgs
  | [] => pure {}
  | "--json" :: rest => do
    let a ← symbolsArgs rest
    pure { a with json := true }
  | "--iwiz-dir" :: d :: rest => do
    if d.startsWith "-" then throw "--iwiz-dir needs a directory"
    let a ← symbolsArgs rest
    pure { a with iwizDir := some d }
  | "--iwiz-dir" :: [] => throw "--iwiz-dir needs a directory"
  | a :: rest => do
    let cur ← symbolsArgs rest
    if let some m := cur.module then throw s!"wiz symbols: one module, not {a} and {m}"
    pure { cur with module := some a }

/-- The declaration's doc record from an `.iwiz` facts array. -/
def findDoc? (docs : Array (Name × DeclDoc)) (n : Name) : Option DeclDoc :=
  (docs.find? fun (m, _) => m == n).map (·.2)

/-- `wiz symbols MODULE [--iwiz-dir DIR] [--json]`: print a module's declarations, their
sites and docs. The file `DIR/<module>.iwiz` (or `<source>.iwiz` when no dir is given) is
read when its header fits the source's current key; a stale or missing artifact is a miss
and the module is elaborated as a fallback. The `.iwiz` is info only: it never elaborates
or checks the module. -/
def symbolsCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let a ← match symbolsArgs args with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  let some name := a.module | do
    IO.eprintln "wiz symbols: give a module name"; pure 2
  let roots ← moduleRoots tc
  let all ← Module.loadAll roots
  let some (f, src) := all.get? name | do
    IO.eprintln s!"wiz symbols: no module {name}"; pure 1
  let path := f.toString
  -- the module's key, from the same loader/headers/options as the build
  let (init, _, _) ← initState tc path s!"import {name}\n"
  let key := moduleKeyOf tc init name
  let iwFile := match a.iwizDir with
    | some d => Cache.iwizFile (System.FilePath.mk d) name
    | none => Cache.iwizOfSource f
  let iw? ← Cache.readIwizFile iwFile
  let iw? := match iw? with
    | some iw =>
      let importsFit := iw.imports.all fun (n, kf, ks) =>
        let kn := moduleKeyOf tc init n
        kn.fast == kf && (ks.isEmpty || kn.strong == ks)
      if iw.fits name key && importsFit then some iw else none
    | none => none
  let (decls, docs, fromIwiz) ← match iw? with
    | some iw => pure (iw.decls, iw.docs, true)
    | none => do
      -- (a stale/missing info artifact: the source is the authority)
      let (s, _) ← elaborateHits tc path s!"import {name}\n"
      let ds := s.globals.order.filterMap fun n =>
        match s.declSites.get? n with
        | some (i, md) => if md == name then some (n, i, md) else none
        | none => none
      let dcs := ds.filterMap fun (n, _, _) =>
        (s.declDocs.get? n).map fun d => (n, d)
      pure (ds, dcs, false)
  let rows := decls.map fun (n, info, md) =>
    let (l, c) := lineCol src info.start
    let d := findDoc? docs n
    (n, md, l + 1, c + 1, d.map (·.kind) |>.getD "", d.bind (·.doc) |>.getD "")
  if a.json then
    let json := rows.map fun (n, md, l, c, kind, doc) =>
      Lean.Json.mkObj [("name", Lean.Json.str n), ("kind", Lean.Json.str kind),
        ("module", Lean.Json.str md),
        ("line", Lean.Json.num (Lean.JsonNumber.fromNat l)),
        ("column", Lean.Json.num (Lean.JsonNumber.fromNat c)),
        ("doc", Lean.Json.str doc)]
    IO.println (Lean.Json.arr json).compress
  else
    IO.println s!"module {name}: {rows.size} declarations ({(if fromIwiz then ".iwiz" else "elaborated")})"
    for (n, md, l, c, kind, doc) in rows do
      let doc := if doc.isEmpty then "" else "\t" ++ doc
      IO.println s!"{n}\t{kind}\t{md}:{l}:{c}{doc}"
  pure 0

/-- (11s) `wiz doc`: the modules to document, then the site (`Wiz.Doc.run`). -/
def docCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let a ← match docArgs {} args with
    | .ok a => pure a
    | .error e => do IO.eprintln e; return 2
  let some out := a.out | IO.eprintln "wiz doc: -o OUT is required"; return 2
  if !a.serve && (a.port.isSome || a.lsp.isSome) then
    IO.eprintln "wiz doc: --port and --lsp need --serve"; return 2
  if a.check && a.reference.isNone then
    IO.eprintln "wiz doc: --check needs --reference DIR"; return 2
  let jobs ← if a.jobs == 0 then autoJobs else pure a.jobs
  -- every input that is a directory or a file is a module root
  let tDisc ← IO.monoMsNow
  let mut tc := tc
  let mut wanted : Array (String × System.FilePath × System.FilePath) := #[]
  let lib ← Module.toolchainLib
  if a.lib then
    for (n, p) in ← Module.listRoot lib do wanted := wanted.push (n, p, lib)
  for i in a.inputs do
    let p : System.FilePath := i
    if ← p.isDir then
      tc := { tc with searchPath := tc.searchPath ++ [p] }
      for (n, f) in ← Module.listRoot p do wanted := wanted.push (n, f, p)
    else if p.extension == some "wiz" then
      let root := p.parent.getD "."
      tc := { tc with searchPath := tc.searchPath ++ [root] }
      wanted := wanted.push ((p.fileStem.getD i), p, root)
    else
      let all ← Module.loadAll (← moduleRoots tc)
      match all.get? i with
      | some (f, _) => wanted := wanted.push (i, f, f.parent.getD ".")
      | none => IO.eprintln s!"wiz doc: no module {i}"; return 1
  if wanted.isEmpty then IO.eprintln "wiz doc: nothing to document (give modules, files, directories or --lib)"; return 2
  -- (a module found twice, as a file and in a directory: once)
  let mut mods : Array Doc.Module := #[]
  for (n, f, root) in wanted do
    if mods.any (·.name == n) then continue
    let src ← IO.FS.readFile f
    if a.verbose > 0 then
      IO.eprintln s!"doc: module {n} <- {f} ({src.utf8ByteSize} bytes)"
    mods := mods.push { name := n, src, rel := ← relativeTo root f }
  if a.verbose > 0 then
    IO.eprintln s!"doc: phase discovery: {mods.size} module(s), jobs {jobs} \
      ({Doc.secs ((← IO.monoMsNow) - tDisc)})"
  let web ← match a.web with
    | some w => pure (some (System.FilePath.mk w))
    | none => do pure ((← webDir).map System.FilePath.mk)
  -- the site's own files: `--web` wins, then web/ of the checkout the command runs in,
  -- then share/wiz/web of a release (beside the toolchain's lib). The checkout directory
  -- has to be a candidate in its own right: with a packaged `wiz`, `toolchainLib` points
  -- into the store, and deriving "the checkout" from it never finds the working tree.
  let base := lib.parent.getD "."
  let assets : List System.FilePath :=
    (web.toList ++ [System.FilePath.mk "web", base / "web"]).eraseDups -- complexity: ok (at most three candidate directories)
  -- (the site keeps its title with --reference; the manual has its own)
  let o : Doc.Options := { out := out, sourceUrl := a.sourceUrl, title := a.title.getD "Wiz documentation", web := web, assets := assets, serve := a.serve, lsp := a.lsp, reference := a.reference.map System.FilePath.mk, check := a.check, referenceTitle := a.title.getD "Wiz standard library reference", verbose := a.verbose, jobs := jobs, highlight := a.highlight, languages := a.languages.map System.FilePath.mk }
  -- (`--iwiz-dir` / the colocated `.iwiz`: the declaration docs come from the info
  -- artifact when its header fits; the page's types still come from elaboration)
  let sourceOf (m : String) : Option System.FilePath :=
    (wanted.find? fun (n, _, _) => n == m).map fun (_, f, _) => f
  let elabMod (m : String) : IO (Doc.St × Nat) := do
    let (s, h) ← elaborateHits tc "<doc>" s!"import {m}\n"
    let some f := sourceOf m | pure (s, h)
    let iwFile := match a.iwizDir with
      | some d => Cache.iwizFile (System.FilePath.mk d) m
      | none => Cache.iwizOfSource f
    let some iw ← Cache.readIwizFile iwFile | pure (s, h)
    let key := moduleKeyOf tc s m
    if iw.fits m key then
      let s := iw.docs.foldl (fun s (n, d) => { s with declDocs := s.declDocs.insert n d }) s
      pure (s, h)
    else pure (s, h)
  let r ← Doc.run elabMod mods o
  IO.println s!"wiz doc: {r.pages} modules, {out}/index.html"
  for f in r.written do IO.println s!"wiz doc: wrote {f}"
  if web.isNone then IO.println "wiz doc: no Wasm module (web/build.sh): the pages are plain HTML"
  if !r.stale.isEmpty then
    for f in r.stale do
      IO.eprintln s!"wiz doc --check: {f} is out of date (regenerate with `wiz doc --lib --reference {a.reference.getD ""}`)"
    return 1
  if a.check then IO.println s!"wiz doc --check: {a.reference.getD ""}/index.md is up to date"
  unless a.serve do return 0
  -- (11s) serve the tree; the module sources go with it, for the live client to open
  let site : Doc.Serve.Site :=
    { root := System.FilePath.mk out,
      sources := mods.foldl (fun m x => m.insert x.name x.src) (∅ : Std.HashMap String String) }
  let port : UInt16 := (a.port.getD 8000).toUInt16
  let (fd, p) ← try Doc.Serve.listen site port catch e => do
    IO.eprintln s!"wiz doc: cannot listen on 127.0.0.1:{port}: {e}"
    return 1
  IO.println s!"wiz doc: serving http://127.0.0.1:{p}/ (Ctrl-C to stop)"
  match a.lsp with
  | some lp => IO.println s!"wiz doc: the live panel asks wiz lsp --ws {lp}; start it with `wiz lsp --ws {lp} --no-stdio` and open the pages with ?token=T (the token it prints)"
  | none => IO.println "wiz doc: static pages; --lsp PORT shows live types and docs from `wiz lsp --ws PORT`"
  Doc.Serve.acceptLoop fd site
  pure 0

/-- (11aa) `wiz fmt`'s options: the file (or stdin), `--check`, `--width`,
`--explain`, `--self-test`, and `--wiz` (the Wiz formatter). -/
structure FmtArgs where
  input : Option String := none
  check : Bool := false
  width : Nat := 100
  explain : Bool := false
  selfTest : Bool := false
  /-- run the Wiz formatter (`lib/Fmt.wiz`) above `Elab.HostM` instead of the Lean
  reference formatter; the two are compared by the `=fmt` differential -/
  wiz : Bool := false

def fmtArgs (a : FmtArgs) : List String → Except String FmtArgs
  | [] => pure a
  | "--check" :: rest => fmtArgs { a with check := true } rest
  | "--explain" :: rest => fmtArgs { a with explain := true } rest
  | "--self-test" :: rest => fmtArgs { a with selfTest := true } rest
  | "--wiz" :: rest => fmtArgs { a with wiz := true } rest
  | "--width" :: n :: rest => do
    let some w := n.toNat? | throw s!"wiz fmt: --width needs a number, not {n}"
    fmtArgs { a with width := w } rest
  | x :: rest =>
    if x.startsWith "-" && x != "-" then throw s!"wiz fmt: unknown option {x}"
    else match a.input with
      | some _ => throw "wiz fmt: one file at a time (and `-` for stdin)"
      | none => fmtArgs { a with input := some x } rest

/-- (11aa) `wiz fmt`: reprint a file from its syntax tree (stdin/stdout). -/
def fmtCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let a ← match fmtArgs {} args with
    | .ok a => pure a
    | .error e => do IO.eprintln e; return 2
  if a.selfTest then
    let bad := Fmt.selfTest
    for b in bad do IO.eprintln s!"wiz fmt --self-test: {b}"
    if bad.isEmpty then
      IO.println s!"wiz fmt --self-test: {Fmt.selfTestFixtures.size} fixtures ok"
      pure 0
    else pure 1
  else
    let path := a.input.getD "-"
    let input ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
    let (init, _, _) ← initState tc (if path == "-" then "<stdin>" else path) input
    let r? ← if a.wiz then
        -- the Wiz implementation, compiled from a state that has `import Fmt`
        let (fmtInit, _, _) ← initState tc "<fmt>" "import Fmt\n"
        -- the formatter is compiled by name; the CLI's state prefixes module
        -- declarations (`modulePrefix := true`), which would name it `Fmt.Fmt.driver`,
        -- and `initState` only loads the loader: elaborate `import Fmt` to fill the
        -- globals `prepareWiz` compiles
        let fmtInit := runFrontend "import Fmt\n" { fmtInit with modulePrefix := false }
        match Fmt.prepareWiz fmtInit with
        | .error e => do
          IO.eprintln s!"wiz fmt --wiz: {e}"
          pure none
        | .ok w => do
          unless w.failed.isEmpty do
            IO.eprintln s!"wiz fmt --wiz: unerasable declarations: {w.failed}"
          pure (some (Fmt.runWiz w init input { width := a.width, explain := a.explain }))
      else pure (some (Fmt.run init input { width := a.width, explain := a.explain }))
    let some r := r? | return 1
    unless r.errors.isEmpty do
      for e in r.errors do IO.eprintln s!"{path}:{e}"
      IO.eprintln s!"wiz fmt: {path}: not formatted (the file did not parse)"
      return 2
    for m in r.refused do IO.eprintln s!"{path}:{m}"
    if a.check then
      if r.text == input then pure 0
      else
        IO.eprintln s!"wiz fmt: {path}: not formatted"
        pure 1
    else
      IO.print r.text
      pure (if r.refused.isEmpty then 0 else 1)
/-- `wiz cache prune [--days N] [--dry-run]`: remove keyed files older than N days (default
30) from the write cache. Only the write cache: read-only layers are never touched. -/
def cachePruneCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let rec parse (days : Nat) (dry : Bool) : List String → Except String (Nat × Bool)
    | [] => pure (days, dry)
    | "--days" :: n :: rest => do
      let some k := n.toNat? | throw s!"--days needs a number of days, not {n}"
      if k == 0 then throw "--days must be at least 1"
      parse k dry rest
    | "--dry-run" :: rest => parse days true rest
    | a :: _ => throw s!"cache prune: unknown argument {a}"
  let (days, dry) ← match parse 30 false args with
    | .ok r => pure r
    | .error e => do IO.eprintln e; return 2
  unless tc.readCaches.isEmpty do
    IO.eprintln "cache prune: --cache-ro layers are read-only and never pruned"
  match tc.cacheDir with
  | none => do IO.eprintln "cache prune: no write cache (--cache DIR)"; pure 1
  | some dir => do IO.println (← Cache.pruneSummary dir days dry); pure 0

/-- `wiz cache verify`: check every manifest in each cache layer against the bytes beside
it (a full scan; normal runs verify only what they read). Exit 1 on a mismatch or a missing
file, and in `strict`/`--strict` also on an unmanifested keyed file. A `--cache-ro` layer
is always scanned as if `--strict` (a manifest, never an unverified file, is its only
integrity claim). This is an integrity scan: a manifest is a self-signed digest, so it does
not show that a writer and a builder are the same party. -/
def cacheVerifyCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  -- (A read-only layer is scanned as if `strict`: "has a manifest" is all it claims, and
  -- that is integrity, not authenticity. The name `strict` is about manifest presence
  -- only; it is not a signature check.)
  let requireManifest := tc.cacheVerify == "strict" || args.contains "--strict" || !tc.readCaches.isEmpty
  for a in args do
    unless a == "--strict" do
      IO.eprintln s!"cache verify: unknown argument {a}"
      return 2
  let dirs := tc.cacheDir.toList ++ tc.readCaches
  if dirs.isEmpty then
    IO.eprintln "cache verify: no cache (--cache DIR, --cache-ro DIR)"
    return 2
  let mut bad := 0
  -- (who is asking: a manifest written by another toolchain, for another rig or another
  -- target is a refusal, not a byte mismatch — U2. `tc` here is the resolved toolchain,
  -- with the `--target` entry's canonical name already in `backend`.)
  let tag ← Cache.toolchainTag tc.cacheDir
  let rig := RigTag.tag (R := ZeroOneMany)
  let targetTag := tc.targetTag
  for dir in dirs do
    let c ← Cache.verifyLayer dir (← Cache.binaryId tc.cacheDir) tag rig targetTag
    let note := if tc.readCaches.any (·.toString == dir.toString) then
      " (read-only: a manifest is integrity, not authenticity)"
    else ""
    IO.println (s!"cache verify: {dir}: {c.modules} modules, {c.entries} entries, {c.regions} regions, " ++
      s!"{c.mismatches} mismatched, {c.missing} missing, {c.expired} expired, {c.foreign} foreign, " ++
      s!"{c.unmanifested} unmanifested" ++ note)
    if c.mismatches + c.missing + c.expired + c.foreign > 0 ||
        (requireManifest && c.unmanifested > 0) then bad := bad + 1
  pure (if bad == 0 then 0 else 1)

/-- `wiz cache manifest`: rebuild (or, for a read-only layer, report) the generation index
`manifest.sexpr` from a layer's per-module manifests. -/
def cacheManifestCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let rec parse (days : Option Nat) : List String → Except String (Option Nat)
    | [] => pure days
    | "--valid-days" :: n :: rest => do
      let some k := n.toNat? | throw s!"--valid-days needs a number, not {n}"
      if k == 0 then throw "--valid-days must be at least 1"
      parse (some k) rest
    | a :: _ => throw s!"cache manifest: unknown argument {a}"
  let days ← match parse none args with
    | .ok d => pure d
    | .error e => do IO.eprintln e; return 2
  let validUntil ← match days with
    | some d => do pure ((← Cache.unixNow) + d * 86400)
    | none => pure 0
  let dirs := tc.cacheDir.toList ++ tc.readCaches
  if dirs.isEmpty then
    IO.eprintln "cache manifest: no cache (--cache DIR, --cache-ro DIR)"
    return 2
  let tag ← Cache.toolchainTag tc.cacheDir
  let rig := RigTag.tag (R := ZeroOneMany)
  for dir in dirs do
    let write := some dir.toString == tc.cacheDir.map (·.toString)
    let (mods, entries, foreign) ← Cache.sealLayer dir (← Cache.binaryId tc.cacheDir) tag rig
      tc.targetTag write validUntil
    let what := if write then "generation written" else "read-only"
    let skipped := if foreign == 0 then "" else s!", {foreign} foreign (another toolchain, rig or target: not sealed)"
    IO.println s!"cache manifest: {dir}: {mods} modules, {entries} entries ({what}){skipped}"
  pure 0

/-- Read the file a command names. A missing one is one diagnostic at `1:1` (the
`no-such-file` code, D6), as the self-hosted driver reports it, not an uncaught
`IO.FS.readFile` exception. -/
def readSourceDiag (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then pure (some (← IO.FS.readFile path))
  else
    IO.eprintln s!"{path}:1:1: error: no such file"
    pure none

def checkCmd (tc : Toolchain) (path : String) : IO UInt32 := do
  let some input ← readSourceDiag path | pure 1
  let s ← elaborate tc path input
  for m in s.messages do
    let line := s!"{path}:{m.render input}"
    if m.severity == .error then IO.eprintln line else IO.println line
  if ← regionStatsOpt.get then
    let c ← regionStats.get
    IO.eprintln s!"region cache: {c.hits} modules from a region, {c.misses} without, {c.commands} commands"
  if ← verifyStatsOpt.get then
    let c ← verifyStats.get
    IO.eprintln (s!"cache verify: {c.manifests} manifests, {c.hits} entries, {c.regions} regions, " ++
      s!"{c.mismatches} mismatches, {c.unverified} unverified")
  pure (if s.messages.any (·.severity == .error) then 1 else 0)

/-- `wiz lint`'s options. -/
structure LintArgs where
  file : Option String := none
  json : Bool := false
  deny : Bool := false
  rules : List String := []
  publicRoots : List String := ["lib"]
  packageLints : List String := []
  sets : List String := []
  /-- (P2) compare with a baseline and report only findings it does not name -/
  baseline : Option String := none
  /-- (P2) write this run's findings as a baseline -/
  baselineWrite : Option String := none

def parseLintArgs : List String → Except String LintArgs
  | [] => pure {}
  | "--json" :: rest => do
      pure { (← parseLintArgs rest) with json := true }
  | "--deny" :: rest => do
      pure { (← parseLintArgs rest) with deny := true }
  | "--rule" :: r :: rest => do
      let a ← parseLintArgs rest
      pure { a with rules := r :: a.rules }
  | "--public-roots" :: r :: rest => do
      let a ← parseLintArgs rest
      pure { a with publicRoots := r :: a.publicRoots }
  | "--package-lint" :: f :: rest => do
      let a ← parseLintArgs rest
      pure { a with packageLints := f :: a.packageLints }
  | "--set" :: n :: rest => do
      let a ← parseLintArgs rest
      pure { a with sets := n :: a.sets }
  | "--lint-baseline" :: f :: rest => do
      let a ← parseLintArgs rest
      pure { a with baseline := some f }
  | "--lint-baseline" :: [] => throw "wiz lint: --lint-baseline needs a file"
  | "--lint-baseline-write" :: f :: rest => do
      let a ← parseLintArgs rest
      pure { a with baselineWrite := some f }
  | "--lint-baseline-write" :: [] => throw "wiz lint: --lint-baseline-write needs a file"
  | a :: rest =>
    if a.startsWith "-" && a != "-" then throw s!"wiz lint: unknown option {a}" else do
      let args ← parseLintArgs rest
      match args.file with
      | none => pure { args with file := some a }
      | some _ => throw "wiz lint: one file (or - for standard input)"

def lintSeverity (s : Severity) : String :=
  match s with | .error => "error" | .warning => "warning" | .info => "info"

def lintMsgJson (input : String) (m : Msg) : Lean.Json :=
  let (l, c) := lineCol input m.info.start
  let (l₂, c₂) := lineCol input (max m.info.stop (m.info.start + 1))
  Lean.Json.mkObj [
    ("severity", Lean.Json.str (lintSeverity m.severity)),
    ("code", Lean.Json.str m.code),
    ("message", Lean.Json.str m.text),
    ("line", Lean.Json.num (Lean.JsonNumber.fromNat (l + 1))),
    ("column", Lean.Json.num (Lean.JsonNumber.fromNat (c + 1))),
    ("endLine", Lean.Json.num (Lean.JsonNumber.fromNat (l₂ + 1))),
    ("endColumn", Lean.Json.num (Lean.JsonNumber.fromNat (c₂ + 1)))]

/-- `wiz lint FILE|-`: elaborate the target fresh with the lint pass on, and print the
messages. A warning does not fail the run unless `--deny`; an elaboration error does.
`--json` carries each message's stable code (`W101`, …). -/
def lintCmd (tc : Toolchain) (args : List String) : IO UInt32 := do
  let a ← match parseLintArgs args with
    | .ok a => pure a
    | .error e => do IO.eprintln e; return 2
  let some file := a.file
    | IO.eprintln "wiz lint: no file (or - for standard input)"; return 2
  let (path, input) ←
    if file == "-" then
      pure ("<stdin>", ← (← IO.getStdin).readToEnd)
    else do
      let some text ← readSourceDiag file | return 1
      pure (file, text)
  -- a bad package set is a registration error: report it, do not crash with the
  -- runtime's "uncaught exception" text
  let s? ← try
      pure (some (← elaborate tc (if file == "-" then "<stdin>" else file) input
        { enabled := true, path := (if file == "-" then "<stdin>" else file),
          publicRoots := a.publicRoots.reverse, rules := a.rules.reverse,
          packageLints := a.packageLints.reverse, sets := a.sets.reverse }))
    catch e =>
      IO.eprintln s!"wiz lint: {e}"
      pure none
  let some s := s? | return 1
  let lintMsgs := s.messages.filter fun m => m.code.startsWith "W"
  let errors := s.messages.filter (fun m => m.severity == .error)
  -- (P2) write mode: a baseline records a finished run, never one with errors
  if let some baselineFile := a.baselineWrite then
    if !errors.isEmpty then
      IO.eprintln s!"wiz lint: not writing {baselineFile}: the run has {errors.size} error(s)"
      return 1
    let fpath : System.FilePath := baselineFile
    IO.FS.createDirAll (fpath.parent.getD ".")
    IO.FS.writeFile fpath (Wiz.Lint.baselineText path lintMsgs)
    IO.eprintln s!"wiz lint: wrote {lintMsgs.size} finding(s) to {baselineFile}"
    return 0
  -- (P2) diff mode: a finding whose stable key the baseline does not name is new
  let mut fresh : Array Msg := #[]
  let mut baselineError := false
  if let some baselineFile := a.baseline then
    let bpath : System.FilePath := baselineFile
    if !(← bpath.pathExists) then
      IO.eprintln s!"wiz lint: cannot read the baseline {baselineFile} (write one with --lint-baseline-write)"
      baselineError := true
    else
      let text ← IO.FS.readFile bpath
      fresh := Wiz.Lint.newFindings (Wiz.Lint.parseBaseline text) path lintMsgs
      if fresh.isEmpty then
        IO.eprintln s!"wiz lint: no new findings against {baselineFile}"
      else
        IO.eprintln s!"wiz lint: {fresh.size} new finding(s) not in {baselineFile}"
  let shown := if a.baseline.isSome then fresh else lintMsgs
  if a.json then
    IO.println (Lean.Json.mkObj [
      ("file", Lean.Json.str path),
      ("diagnostics", Lean.Json.arr (shown.map (lintMsgJson input))),
      ("warnings", Lean.Json.num (Lean.JsonNumber.fromNat (shown.filter (fun m => m.severity == .warning)).size)),
      ("errors", Lean.Json.num (Lean.JsonNumber.fromNat errors.size))]).compress
  else do
    let freshKeys := (fresh.map (Wiz.Lint.findingKey path)).toList
    for m in s.messages do
      -- a baselined finding is not reported in diff mode (only a new one is)
      if a.baseline.isSome && m.code.startsWith "W" &&
          !freshKeys.contains (Wiz.Lint.findingKey path m) then continue
      let line := s!"{path}:{m.render input}"
      let line := if m.code.isEmpty then line else line ++ s!" [{m.code}]"
      if m.severity == .error then IO.eprintln line else IO.println line
  if baselineError then pure 3
  else if !errors.isEmpty then pure 1
  else if a.deny && !shown.isEmpty then pure 1
  else if a.baseline.isSome && !fresh.isEmpty then pure 1
  else pure 0

def elabFile (tc : Toolchain) (path : String) : IO (Option (CommandState ZeroOneMany)) := do
  let some input ← readSourceDiag path | pure none
  let s ← elaborate tc path input
  for m in s.messages do
    if m.severity == .error then IO.eprintln s!"{path}:{m.render input}"
  pure (if s.messages.any (·.severity == .error) then none else some s)

/-- `wiz verify [--attest FILE] [--artifact-only] ARTIFACT`. -/
def verifyCmd (tc : Toolchain) (attest : Option String) (args : List String) : IO UInt32 := do
  let artifactOnly := args.contains "--artifact-only"
  let args := args.filter (· != "--artifact-only")
  match args with
  | [artifact] =>
    let file := match attest with
      | some f => if f.isEmpty then artifact ++ ".attest.json" else f
      | none => artifact ++ ".attest.json"
    match ← Attest.verify (System.FilePath.mk file) (System.FilePath.mk artifact) (!artifactOnly) tc with
    | .ok v => IO.println v; pure 0
    | .error e => IO.eprintln s!"verify: {e}"; pure 1
  | _ =>
    IO.eprintln "usage: wiz verify [--attest FILE] [--artifact-only] ARTIFACT"
    pure 2

/-- Resolve one `--target` spelling through the core table. The resolver's message is the
CLI's message, so `unknown target …` and the capability refusals have one wording. -/
def resolveTarget (name : String) : Except String Wiz.Ext.Entry :=
  match Wiz.Ext.resolveBackend name with
  | .ok e => pure e
  | .error d => throw d.message

/-- Take `--target NAME`, `--llvm` and `--wasm` out of the arguments; return the selected
entry (with the spelling it was given, for a conflict message) and the rest. A flag and
a conflicting `--target` are an error, as is two different targets. Resolution is through
`Wiz.Ext`; a name that is not in the table never reaches a command. -/
def takeTarget : List String → Except String (Option (String × Wiz.Ext.Entry) × List String)
  | [] => pure (none, [])
  | "--target" :: [] => throw s!"--target needs {Wiz.Ext.backendChoices}"
  | "--target" :: t :: rest => do
    let e ← resolveTarget t
    let (other, rest) ← takeTarget rest
    match other with
    | some (u, _) => if u != t then throw s!"two targets: {t} and {u}" else pure (some (t, e), rest)
    | none => pure (some (t, e), rest)
  | "--llvm" :: rest => do
    let e ← resolveTarget "llvm"
    let (other, rest) ← takeTarget rest
    match other with
    | some (u, _) => if u != "llvm" then throw s!"two targets: llvm and {u}" else pure (some ("llvm", e), rest)
    | none => pure (some ("llvm", e), rest)
  | "--wasm" :: rest => do
    let e ← resolveTarget "wasm"
    let (other, rest) ← takeTarget rest
    match other with
    | some (u, _) => if u != "wasm" then throw s!"two targets: wasm and {u}" else pure (some ("wasm", e), rest)
    | none => pure (some ("wasm", e), rest)
  | a :: rest => do
    let (t, rest) ← takeTarget rest
    pure (t, a :: rest)

/-- Print a refusal and exit with the driver's status: a missing capability is a usage
error (2); an unknown/duplicate/unsupported entry is 1. The line carries the stable code;
the legacy `--target NAME` refusal is thrown by `takeTarget` as its message alone (the
selfhost prints the same sentence, and `=selfhost-cli-diff` compares them). -/
def refuseTarget (d : Wiz.Ext.Diagnostic) : IO UInt32 := do
  IO.eprintln s!"{d.code}: {d.message}"
  pure (if d.code.endsWith "-capability" then 2 else 1)

/-- The capabilities a build invocation needs. A build always emits; `--lib`/`--no-main`
need `library`, `--split` needs `split`, `--attest` needs `attest`. -/
def buildNeeds (lib noMain : Bool) (split : Nat) (attest : Option String) : List Wiz.Ext.Capability :=
  [.emit] ++ (if lib || noMain then [.library] else []) ++
    (if split != 0 then [.split] else []) ++ (if attest.isSome then [.attest] else [])

/-- Build `main` through the entry's core driver. Every capability the invocation needs
is checked by the resolver first; the payload's own code then runs. There is no `else`
that means C: a payload this driver cannot run was already refused with
`entry-unsupported`, and a new `CoreDriver` constructor is a compile error here. -/
def buildCmd (tc : Toolchain) (path out : String) (entry : Wiz.Ext.Entry) (lib : Bool := false)
    (noMain : Bool := false) (split : Nat := 0) (attest : Option String := none)
    (buildDir : Option String := none) : IO UInt32 := do
  match Wiz.Ext.resolveBackendFor entry.name (buildNeeds lib noMain split attest) with
  | .error d => refuseTarget d
  | .ok entry =>
    match entry.coreDriver? with
    | .error d => refuseTarget d
    | .ok driver => do
      if buildDir.isSome && (lib || noMain || split != 0) then
        IO.eprintln "--build-dir writes one C unit per module: it cannot be combined with --lib, --no-main or --split"
        return 2
      if buildDir.isSome then
        match driver with
        | .c => pure ()
        | _ =>
          IO.eprintln "--build-dir writes the C per-module tree; use --target c"
          return 2
      match driver with
      | .bpf =>
        -- the input is the typed core (`bpf.toml` + `bpf-core/1`), not the untyped IR;
        -- a tracepoint/uprobe program also writes the `wiz-probe/1` descriptor
        Wiz.Compiler.Bpf.buildCmd path out lib noMain split
      | .js => do
        let some s ← elabFile tc path | pure 1
        match ← Build.buildJs s "main" (System.FilePath.mk out) with
        | .error e => IO.eprintln e; pure 1
        | .ok _ => pure 0
      | .wasm => do
        let some s ← elabFile tc path | pure 1
        match ← Build.build tc s "main" out false lib noMain split true with
        | .error e => IO.eprintln e; pure 1
        | .ok _ => pure 0
      | .llvm => do
        let some s ← elabFile tc path | pure 1
        match ← Build.build tc s "main" out true lib noMain split false with
        | .error e => IO.eprintln e; pure 1
        | .ok _ =>
          match attest with
          | none => pure 0
          | some file =>
            let file : System.FilePath := System.FilePath.mk (if file.isEmpty then out ++ ".attest.json" else file)
            match ← Attest.emit tc path (System.FilePath.mk out) true lib noMain split file with
            | .error e => IO.eprintln s!"attest: {e}"; pure 1
            | .ok () => IO.eprintln s!"wiz: attestation written to {file}"; pure 0
      | .c => do
        let some s ← elabFile tc path | pure 1
        match ← Build.build tc s "main" out false lib noMain split false
            (tree := buildDir.map System.FilePath.mk) with
        | .error e => IO.eprintln e; pure 1
        | .ok _ =>
          match attest with
          | none => pure 0
          | some file =>
            let file : System.FilePath := System.FilePath.mk (if file.isEmpty then out ++ ".attest.json" else file)
            match ← Attest.emit tc path (System.FilePath.mk out) false lib noMain split file with
            | .error e => IO.eprintln s!"attest: {e}"; pure 1
            | .ok () => IO.eprintln s!"wiz: attestation written to {file}"; pure 0

/-- Build and run `main` through the entry's core driver. `.run` (and `.split` for a
split build) is refused by the resolver before a module is read. -/
def runCmd (tc : Toolchain) (path : String) (entry : Wiz.Ext.Entry) (split : Nat := 0) : IO UInt32 := do
  match Wiz.Ext.resolveBackendFor entry.name ([.run] ++ (if split != 0 then [.split] else [])) with
  | .error d => refuseTarget d
  | .ok entry =>
    match entry.coreDriver? with
    | .error d => refuseTarget d
    | .ok driver => do
      let some s ← elabFile tc path | pure 1
      let dir ← IO.FS.createTempDir
      -- (F11) the build's scratch directory is removed on every path: the run's output and
      -- exit status are the same either way, and a failed cleanup is not the program's error
      try
        let print (v : String) : IO UInt32 := do
          IO.print (if v.endsWith "\n" then v else v ++ "\n"); pure 0
        match driver with
        | .wasm =>
          match ← Build.runWasmGlobal s "main" dir with
          | .error e => IO.eprintln e; pure 1
          | .ok v => print v
        | .js =>
          match ← Build.runJsGlobal s "main" dir with
          | .error e => IO.eprintln e; pure 1
          | .ok v => print v
        | .llvm =>
          match ← Build.runGlobal tc s "main" dir true (split := split) with
          | .error e => IO.eprintln e.message; pure 1
          | .ok v => print v
        | .c =>
          match ← Build.runGlobal tc s "main" dir false (split := split) with
          | .error e => IO.eprintln e.message; pure 1
          | .ok v => print v
        | .bpf =>
          -- (defensive: `bpf` does not declare `.run`, so the resolver refuses above; a
          -- future entry that does gets the honest answer rather than a C fallback)
          IO.eprintln "wiz run --target bpf: the bpf backend builds an object; the ubpf/hosted \
oracle is not wired in P0 (it needs the ELF reader and the helper harness)"
          pure 2
      finally
        try IO.FS.removeDirAll dir catch _ => pure ()

/-- The modules the REPL can import, and the hooks the frontend needs: every module under
the roots (so a `:reset` need not read them again), its C headers and `link_c` files. -/
def replInit (tc : Toolchain) : IO (CommandState ZeroOneMany) := do
  let roots ← moduleRoots tc
  let all ← Module.loadAll roots
  let lib : Std.HashMap Name String := all.fold (fun m n (_, src) => m.insert n src) {}
  let headers ← Build.preprocessHeaders tc (String.join (all.values.map (·.2)))
  let sources ← Module.cSourceTable tc.linkPath "." "" all
  let includes ← Module.includeTable "." "" all
  initStateOf tc lib headers (some (Module.cSourceResolver sources))
    (some (Module.includeResolver includes)) (Module.fromFirstRoot roots all)

/-- `wiz repl [--llvm] [--prelude MODULE]`: read one command per line from stdin,
elaborate it against the accumulated `CommandState` (definitions persist), print its
messages and go on after an error. `:quit`/EOF exit, `:reset` forgets every definition,
`:help` lists the commands; `:type EXPR` prints a type and `:load FILE` elaborates a file
into the session. With `--llvm`, `:run NAME` builds through LLVM instead of C.

`--prelude`/`-p` (repeatable, comma-separated) imports its modules after the Prelude and
before the first prompt: a tool can ship a prelude module and be "the ordinary REPL with
an extra prelude" (`scry repl` is `wiz repl --prelude Scry.Repl`). A module that does not
resolve is reported at startup (exit 2), not on the first input.

The base state stays pristine, so an `import` is checked in isolation as in a file, then
elaborated into the session's state. A pipe has one command per line and no prompt. -/
def replCmd (tc : Toolchain) (llvm : Bool) (preludes : List String := [])
    (script : Option String := none) (init : List String := []) : IO UInt32 := do
  let base ← replInit tc
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let tty ← stdin.isTty
  -- a session starts with the Prelude, as a file's first line would import it
  let preloaded := match base.loader "Prelude" with
    | some _ => runFrontend.go "import Prelude" base "import Prelude".toList.toArray 0 base
    | none => base
  -- the `--prelude` modules, on top of the Prelude, before the first prompt: an implicit
  -- `import` each, in the order given (a missing one is a startup error)
  let extra := preludes.flatMap (fun s => (s.splitOn ",").map (fun m => m.trimAscii.toString))
    |>.filter (!·.isEmpty)
  let mut preloaded := preloaded
  let mut preludeErrors := 0
  for m in extra do
    let text := s!"import {m}"
    let s' := runFrontend.go text base text.toList.toArray 0 preloaded
    let msgs := s'.messages.extract preloaded.messages.size s'.messages.size
    for msg in msgs do
      let line := msg.render text
      if msg.severity == .error then
        preludeErrors := preludeErrors + 1
        stderr.putStrLn line
      else stdout.putStrLn line
    preloaded := { s' with messages := #[] }
  if preludeErrors > 0 then
    let names := ", ".intercalate extra
    stderr.putStrLn s!"wiz repl: --prelude {names}: not imported (see the errors above)"
    return 2
  let help := "commands:\n" ++
    "  LINE          elaborate a command (`def`, `#check`, `#eval`, `import`, …)\n" ++
    "  :type EXPR    print the type of EXPR (like #check)\n" ++
    "  :load FILE    elaborate FILE into this session (its definitions stay)\n" ++
    "  :run NAME     build and run the definition NAME (" ++ (if llvm then "LLVM" else "C") ++ ")\n" ++
    "  :reset        forget every definition\n" ++
    "  :help         this list\n" ++
    "  :quit         leave (EOF does too)\n" ++
    "The Prelude is imported at the start; errors are reported and the session goes on."
  -- print the messages an input added (with its path, for `:load`), then forget them so
  -- the next input does not print them again
  let report (before : Nat) (s' : CommandState ZeroOneMany) (input : String)
      (path? : Option String) : IO Unit := do
    for m in s'.messages.extract before s'.messages.size do
      let text := match path? with
        | some p => s!"{p}:{m.render input}"
        | none => m.render input
      if m.severity == .error then stderr.putStrLn text else stdout.putStrLn text
  -- one input line: `none` when it ends the session (`:quit`), else the next state
  let process (state : CommandState ZeroOneMany) (raw : String) :
      IO (Option (CommandState ZeroOneMany)) := do
    let line := raw.trimAscii.toString
    if line.isEmpty then return some state
    match line with
    | ":quit" | ":q" => return none
    | ":help" | ":h" | ":?" => stdout.putStrLn help; stdout.flush; return some state
    | ":reset" => stdout.putStrLn "reset"; stdout.flush; return some preloaded
    | c =>
      if c.startsWith ":" then
        if c == ":type" then
          stderr.putStrLn "usage: :type EXPR"
          return some state
        else if c.startsWith ":type " then
          let text := s!"#check {(c.drop 6).trimAscii.toString}"
          let s' := runFrontend.go text base text.toList.toArray 0 state
          report state.messages.size s' text none
          return some { s' with messages := #[] }
        else if c == ":load" then
          stderr.putStrLn "usage: :load FILE"
          return some state
        else if c.startsWith ":load " then
          let path := (c.drop 6).trimAscii.toString
          let text? ← try
            pure (some (← IO.FS.readFile path))
          catch e =>
            stderr.putStrLn s!"cannot read {path}: {e}"
            pure none
          match text? with
          | none => return some state
          | some text =>
            let s' := runFrontend.go text base text.toList.toArray 0 state
            report state.messages.size s' text (some path)
            return some { s' with messages := #[] }
        else
          match c.splitOn " " with
          | [":run", name] =>
            let dir ← IO.FS.createTempDir
            -- (F11) remove the scratch directory on success and failure alike
            try
              match ← Build.runGlobal tc state name dir llvm with
              | .error e => stderr.putStrLn e.message
              | .ok v => stdout.putStr (if v.endsWith "\n" then v else v ++ "\n")
            finally
              try IO.FS.removeDirAll dir catch _ => pure ()
            stdout.flush
            return some state
          | _ => stderr.putStrLn s!"unknown command {c} (`:help`)"; return some state
      else
        -- the line is one command: elaborate it into the session, from the pristine base
        let s' := runFrontend.go line base line.toList.toArray 0 state
        report state.messages.size s' line none
        stdout.flush
        stderr.flush
        return some { s' with messages := #[] }
  let mut state := preloaded
  let mut reading := true
  -- `--init CMD`s first, then `--script FILE`'s lines (instead of stdin)
  for c in init do
    if reading then
      match ← process state c with
      | some s => state := s
      | none => reading := false
  if let some f := script then
    let text? ← try
      pure (some (← IO.FS.readFile f))
    catch e =>
      stderr.putStrLn s!"wiz repl: cannot read {f}: {e}"
      pure none
    let some text := text? | return 2
    for raw in text.splitOn "\n" do
      if reading then
        match ← process state raw with
        | some s => state := s
        | none => reading := false
    return 0
  while reading do
    if tty then
      stdout.putStr "wiz> "
      stdout.flush
    let raw ← stdin.getLine
    if raw.isEmpty then
      -- EOF (an empty line is "\n": `getLine` includes the newline)
      if tty then IO.println ""
      reading := false
    else
      match ← process state raw with
      | some s => state := s
      | none => reading := false
  return 0

/-- `--prelude MODULE` / `-p MODULE` (`--prelude=MODULE` too; repeatable and
comma-separated): the modules `wiz repl` imports after the Prelude. Returns them in the
order given, with the rest of the arguments. -/
def takePrelude : List String → Except String (List String × List String)
  | [] => pure ([], [])
  | "--prelude" :: [] | "-p" :: [] => throw "--prelude needs a module name"
  | "--prelude" :: m :: rest | "-p" :: m :: rest => do
    let (ps, rest) ← takePrelude rest
    pure (m :: ps, rest)
  | a :: rest => do
    let (ps, rest) ← takePrelude rest
    if a.startsWith "--prelude=" then pure ((a.drop 10).toString :: ps, rest)
    else if a.startsWith "-p" && a.length > 2 && !(a.startsWith "--") then
      pure ((a.drop 2).toString :: ps, rest)
    else pure (ps, a :: rest)

/-- `--script FILE` (the commands, one per line, from FILE instead of stdin) and
`--init CMD` (repeatable: run before the first input) for `wiz repl`, taken out of the
arguments. -/
def takeReplScript : List String → Except String (Option String × List String × List String)
  | [] => pure (none, [], [])
  | "--script" :: [] => throw "--script needs a file"
  | "--init" :: [] => throw "--init needs a command"
  | "--script" :: f :: rest => do
    let (_, init, rest) ← takeReplScript rest
    pure (some f, init, rest)
  | "--init" :: c :: rest => do
    let (script, init, rest) ← takeReplScript rest
    pure (script, c :: init, rest)
  | a :: rest => do
    let (script, init, rest) ← takeReplScript rest
    pure (script, init, a :: rest)

/-- The test driver: the `--driver PATH` flag (when it is a file), else beside this
binary (a checkout's `.lake/build/bin/tests`), else `.lake/build/bin/tests` under the
current directory. A flag, not an environment variable: `wiz` reads none (23a). -/
def testDriver (explicit : Option System.FilePath) : IO (Option System.FilePath) := do
  if let some p := explicit then
    return (if (← p.pathExists) && !(← p.isDir) then some p else none)
  let beside := (← IO.appPath).parent.getD "." / "tests"
  if (← beside.pathExists) && !(← beside.isDir) then return some beside
  let localPath : System.FilePath := ".lake/build/bin/tests"
  return (if (← localPath.pathExists) && !(← localPath.isDir) then some localPath else none)

/-- `--driver PATH` / `--driver=PATH`, taken out of the arguments (the rest go to the
driver unchanged). -/
def takeDriver : List String → Option System.FilePath × List String
  | [] => (none, [])
  | "--driver" :: p :: rest => let (_, r) := takeDriver rest; (some (System.FilePath.mk p), r)
  | a :: rest =>
    let (d, r) := takeDriver rest
    if a.startsWith "--driver=" then (some (System.FilePath.mk (a.drop 9).toString), r) else (d, a :: r)

/-- `wiz test-driver [--driver PATH] [GROUPS…] [--jobs N] [--list]`: run the test driver
with the other arguments (`lake build wiz tests` builds it). A convenience wrapper: the
driver is the runner. (`wiz test FILE` is the single-file form, stage 11ah.) -/
def testDriverCmd (args : List String) : IO UInt32 := do
  let (explicit, args) := takeDriver args
  let some driver ← testDriver explicit
    | IO.eprintln "wiz test-driver: no test driver: build it with `lake build wiz tests`, or pass --driver PATH"
      return 2
  let child ← IO.Process.spawn { cmd := driver.toString, args := args.toArray }
  child.wait

/-- The experimental kernel options, taken out of the arguments. -/
def kernelOpt : List String → Except String (Regularity × Bool × List String)
  | "--regularity" :: m :: rest => do
    let r ← match m with
      | "full" => pure Regularity.full
      | "off" => pure .off | _ => throw s!"unknown regularity mode {m}"
    let (_, p, rest) ← kernelOpt rest
    return (r, p, rest)
  | "--predicative-prop" :: rest => do
    let (r, _, rest) ← kernelOpt rest
    return (r, true, rest)
  | a :: rest => do
    let (r, p, rest) ← kernelOpt rest
    return (r, p, a :: rest)
  | [] => return (.off, false, [])

/-- `--selfhost-paths NAME` (`frontend`, `backend`, `compiler`): the derived module
paths, one per line, from `Wiz.Selfhost` (the same closure the builds use). The
playground build uses this instead of a hand list or a second derivation. -/
def selfhostPaths (name : String) : IO UInt32 := do
  let ps? ← match name with
    | "frontend" => pure (some (← Wiz.Selfhost.frontendModules))
    | "backend" => pure (some (← Wiz.Selfhost.backendModules))
    | "compiler" => pure (some (← Wiz.Selfhost.compilerModules))
    | _ => pure none
  let some ps := ps? | do
    IO.eprintln s!"--selfhost-paths: frontend|backend|compiler, not '{name}'"
    return 2
  for (_, p) in ps do IO.println p.toString
  pure 0

def mainImpl (args : List String) : IO UInt32 := do
  -- (after the toolchain flags: the tarball's and tower's wrappers put `-I LIB` and
  -- their flags before the user's arguments)
  if ((({} : Toolchain).parseFlags args).2) == ["--version"] then
    IO.println (← versionLine "wiz"); return 0
  let home := (← IO.getEnv "HOME").getD "."
  -- the toolchain comes from flags only (no environment variables)
  -- (26f) a release toolchain's own C compiler, GMP and GC are the defaults
  let defaults ← ({ cacheDir := some (System.FilePath.mk home / ".cache" / "wiz") } : Toolchain).withBundled
  let (tc, args) := defaults.parseFlags args
  regionCacheOpt.set tc.regionCache
  -- (`--stats`: print the core evaluator counters at exit; a flag, not an environment
  -- variable, so a check's output never depends on the process environment)
  if args.contains "--stats" then Wiz.Stats.enable
  let args := args.filter (· != "--stats")
  if args.contains "--strict-privacy" then strictPrivacyOpt.set true
  let args := args.filter (· != "--strict-privacy")
  if args.contains "--pp-all" then ppAllOpt.set true
  let args := args.filter (· != "--pp-all")
  if args.contains "--trace-guess-fallback" then traceGuessesRef.set true
  let args := args.filter (· != "--trace-guess-fallback")
  if args.contains "--unbox-structs" then unboxOpt.set true
  let args := args.filter (· != "--unbox-structs")
  -- (`--region-stats` is a toolchain flag, so `parseFlags` above has consumed it; a
  -- grail job gets it from `Toolchain.toFlags`)
  regionStatsOpt.set tc.regionStats
  let args := args.filter (· != "--region-stats")
  verifyStatsOpt.set (args.contains "--cache-verify-stats")
  let args := args.filter (· != "--cache-verify-stats")
  if (Cache.VerifyMode.ofString? tc.cacheVerify).isNone then
    IO.eprintln s!"--cache-verify: unknown mode {tc.cacheVerify} (off, warn, strict)"
    return 2
  lazyProofsOpt.set (!args.contains "--eager-proofs")
  let args := args.filter (· != "--eager-proofs")
  let args ← match takeProofSteps args with
    | .ok (k, t, a) => do proofStepsOpt.set (k.getD Budget.defaultSteps, t); pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeInertOpt args with
    | .ok (r, a) => do if let some r := r then inertOpt.set r
                       pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeSplitOpt args with
    | .ok (k, a) => do
      if let some k := k then splitOpt.set k
      pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeBuildDirOpt args with
    | .ok (d, a) => do
      if let some d := d then buildDirOpt.set (some d)
      pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeAttestOpt args with
    | .ok (o, a) => pure (a, o)
    | .error e => do IO.eprintln e; return 1
  let (args, attest) := args
  let args ← match kernelOpt args with
    | .ok (r, p, a) => do kernelOpts.set (r, p); pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeCachePrune args with
    | .ok (k, a) => do
      if let some k := k then cachePruneOpt.set (some k)
      pure a
    | .error e => do IO.eprintln e; return 1
  let args ← match takeSetOptions args with
    | .ok (opts, a) => do setOptionArgsRef.set opts; pure a
    | .error e => do IO.eprintln e; return 1
  -- a `panic!` (a kernel-internal failure) ends a batch command with status 1 instead of
  -- going on with a default value; the language server keeps running
  unless args.head? == some "lsp" do exitOnPanic
  -- (`--cache-prune`: before the run, so this process has not mapped a region from the
  -- files it deletes; a pruned entry is just a miss)
  if let some days ← cachePruneOpt.get then
    if let some dir := tc.cacheDir then IO.eprintln (← Cache.pruneSummary dir days)
  let split ← splitOpt.get
  let (target?, args) ← match takeTarget args with
    | .ok r => pure r
    | .error e => do IO.eprintln e; return 1
  -- the entry, not its spelling: `--target ebpf` and `--target bpf` are one target, and
  -- the canonical name is what enters the cache's target namespace
  let targetEntry ← match target? with
    | some (_, e) => pure e
    | none =>
      match Wiz.Ext.resolveBackend "c" with
      | .ok e => pure e
      | .error d => do IO.eprintln d.message; return 1
  let tc := { tc with backend := targetEntry.name }
  let buildDir ← buildDirOpt.get
  match args with
  | "--selfhost-paths" :: rest => selfhostPaths (rest.headD "")
  | ["parse", "--imports", path] => importsCmd path
  | ["parse", path] => parseCmd path
  | "cache" :: "prune" :: rest => cachePruneCmd tc rest
  | "cache" :: "verify" :: rest => cacheVerifyCmd tc rest
  | "cache" :: "manifest" :: rest => cacheManifestCmd tc rest
  | ["check", path] => checkCmd tc path
  | "lint" :: rest => lintCmd tc rest
  | ["build", path, "-o", out] =>
    buildCmd tc path out targetEntry (split := split) (attest := attest) (buildDir := buildDir)
  | ["build", path, "-o", out, "--lib"] =>
    buildCmd tc path out targetEntry true (split := split) (attest := attest) (buildDir := buildDir)
  | ["build", path, "-o", out, "--no-main"] =>
    buildCmd tc path out targetEntry (noMain := true) (split := split) (attest := attest) (buildDir := buildDir)
  | "verify" :: rest => verifyCmd tc attest rest
  | "doc" :: rest => docCmd tc rest
  | "symbols" :: rest => symbolsCmd tc rest
  | "fmt" :: rest => fmtCmd tc rest
  | ["run", path] => runCmd tc path targetEntry (split := split)
  -- `--llvm`/`--target llvm` are taken out above (`takeTarget`); the REPL needs the
  -- entry's `.repl` capability, so wasm/js/bpf are refused by the resolver, not by name
  | "repl" :: rest => do
    match Wiz.Ext.resolveBackendFor targetEntry.name [.repl] with
    | .error d => refuseTarget d
    | .ok entry =>
      match entry.coreDriver? with
      | .error d => refuseTarget d
      | .ok driver => match takePrelude rest with
        | .error e => IO.eprintln e; pure 2
        | .ok (preludes, rest) => match takeReplScript rest with
          | .error e => IO.eprintln e; pure 2
          | .ok (script, init, []) => replCmd tc (driver == .llvm) preludes script init
          | .ok (_, _, a :: _) =>
            IO.eprintln s!"wiz repl: unknown argument {a}"
            pure 2
  | "test-driver" :: rest => testDriverCmd rest
  | "lsp" :: opts => do
    match lspOptions opts with
    | none => IO.println usage; pure 2
    | some (listen, stdio, tokenFile) =>
      let listen ← if listen.web.isSome then pure listen else do pure { listen with web := ← webDir }
      -- (#430) no token is only for the loopback address, and not with a token file
      if listen.insecure then
        if tokenFile.isSome then
          IO.eprintln "wiz lsp: --ws-insecure and --token-file contradict each other"
          return 2
        if let some (addr, _) := listen.ws then
          unless addr == Socket.loopback do
            IO.eprintln "wiz lsp: --ws-insecure is only for the loopback address (127.0.0.1)"
            return 2
      let mut listen := listen
      if let some f := tokenFile then
        try listen := { listen with token := some (← lspTokenFromFile f) }
        catch e =>
          IO.eprintln s!"wiz lsp: --token-file: {e}"
          return 2
      LSP.serve (← loadLibraryPaths tc) listen stdio (← libTrusted tc) (nativeOpts tc) (← tc.smt.resolve)
      -- (an infoview's reader thread may still be blocked: don't wait for it)
      IO.Process.exit 0
  | [] | ["help"] | ["--help"] | ["-h"] => do IO.println usage; pure 0
  | _ => do
    -- (an unknown flag, `--impl` say, or a command used wrongly: an error, not the usage
    -- with success)
    match args.find? (·.startsWith "-") with
    | some f => IO.eprintln s!"unknown flag: {f}"
    | none => IO.eprintln s!"unknown command: {" ".intercalate args}"
    IO.eprintln usage
    pure 2

/-- The executable: `--stats` prints the core counters at exit (`wiz` is one process per
file, so this is the whole check). -/
def main (args : List String) : IO UInt32 := do
  let rc ← mainImpl args
  Wiz.Stats.report
  return rc
