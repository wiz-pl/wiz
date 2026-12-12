import Tests.Grail

/-!
# Cache and region invariants

The spec is `wiz-notes/cache-invariants.md`. Each case pins one invariant of the
elaboration cache's containment boundary (commit `bd6a330df`):

* a fast-only key is an index, not an identity (I1/I2);
* a region is never served without a manifest entry (I3);
* a foreign `--cache-ro` layer is refused unless opted in (I5);
* a tampered manifest or region is a miss (I2/I3/I10);
* pruning and every read-only command leave a `--cache-ro` layer alone (I6/I9);
* `--cache-verify off` reads and writes no regions (I7);
* the generation index only expires a layer, it never selects an entry (I8);
* a manifest cannot name a file outside its layer (I4);
* the write cache is integrity, not authenticity (I11): a self-consistent rewrite is
  served, and that is the documented limit, not a bug to "fix" by weakening the default;
* region repair converges (K1): after a tamper, a further run hits, and two writes of one
  artifact give one SHA-256 (T4/T4b);
* poison is global per key (I12 option a, T11);
* per-layer `--cache-ro-unsigned` (T12) and refused-marker filtering (T13).

The cases are independent of `=toolchain`/`=modules`; those groups keep their own
end-to-end coverage. This group is the spec's executable form.
-/

namespace Tests.Grail
open Wiz Tests

/-- The module key `Cache.elaborateCached` uses for `n` with its default options. -/
def invModuleKey (m : Std.HashMap Name (System.FilePath × String)) (n : Name) : Cache.Key :=
  let loader := loaderOf m
  let strongToolchain := Cache.toolchainOptionsTag "" false false NativeRun.defaultFuel none
  { fast := Cache.moduleKey loader (fun _ => none) 0 n (trusted := Tests.libModule)
    strong := Cache.moduleKeyStrong loader (fun _ => none) 0 n (trusted := Tests.libModule)
      (strongToolchain := strongToolchain)
    toolchain := strongToolchain }

/-- An effect that declares `name : Nat := n` (or a `False` claim when `n` is none). -/
def invEffect (name : Name) (n : Option Nat) : Cache.Effect ZeroOneMany :=
  match n with
  | some k => { decls := #[{ name, type := .const "Nat" [], value := some (.natLit k) }] }
  | none => { decls := #[{ name, type := .const "False" [],
                           value := some (.const "Nat.zero" []) }] }

/-- The literal a declaration's value is, for checking a forged replay. -/
def invNatValue? (s : CommandState ZeroOneMany) (n : Name) : Option Nat :=
  match s.globals.find? n with
  | some d => match d.value with | some (.natLit k) => some k | _ => none
  | none => none

/-- A state's declarations in order, with their full representation: the cold (text)
build and a warm `.owiz` build must agree on this, which is stronger than "the `#eval`
printed the same number". -/
def invStateSig (s : CommandState ZeroOneMany) : List String :=
  s.globals.order.toList.map fun n => s!"{n}:{repr (s.globals.find? n)}"

/-- The `#eval` message texts of a state, in order. -/
def invEvalTexts (s : CommandState ZeroOneMany) : List String :=
  s.messages.toList.filter (·.severity == .info) |>.map (·.text)

/-- The last info message: the root file's `#eval` (an imported module may have its own
`#term`/`#eval` infos, which come first). -/
def invLastEval (s : CommandState ZeroOneMany) : List String :=
  (invEvalTexts s).reverse.take 1

/-- A two-module fixture: `B` imports `A`, and `A` imports the toolchain's `Prelude`. -/
def invAbFiles (aValue : Nat) : List (String × String) :=
  [("A.wiz", s!"import Prelude\ndef one : Nat := {aValue}\n"),
   ("B.wiz", "import A\ndef two : Nat := Nat.add A.one A.one\n")]

/-- Elaborate the fixture's root through a fresh write cache, with the build tree `tree`
as the module-artifact source (and writer). -/
def invAbRun (cache tree : System.FilePath) (init : CommandState ZeroOneMany)
    (rig : String) (stats : IO.Ref Cache.RegionCounts) : IO (CommandState ZeroOneMany) := do
  let opts : Cache.RegionOptions := { rig, stats := some stats, owizDir := some tree, iwiz := true }
  let (s, _) ← Cache.elaborateCached (some cache) [] "import B\nimport Deriving\n#eval B.two\n" init 0
    (region := some opts) (verify := .off)
  pure s

/-- Every file under `dir`, recursively. -/
partial def invEveryFile (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← invEveryFile e.path)
    else out := out.push e.path
  pure out

/-- Change the first digit of a manifest's root, so its own root no longer matches. -/
def invTamperRoot (f : System.FilePath) : IO Unit := do
  let text ← IO.FS.readFile f
  match text.splitOn "(root " with
  | before :: after :: _ =>
    let after := after.drop 1
    let bad := if after.startsWith "0" then "1" else "0"
    IO.FS.writeFile f (before ++ "(root " ++ bad ++ after.drop 1)
  | _ => throw (IO.userError s!"{f}: no root field")

/-- The first `.wizc`/`.wizr` file in a layer (a tamper target, without depending on a
manifest's field order). -/
def invFirstKeyedFile (dir : System.FilePath) : IO (Option System.FilePath) := do
  (← invEveryFile dir).foldlM (init := none) fun acc f => do
    if acc.isSome then return acc
    let n := f.fileName.getD ""
    return if n.endsWith ".wizc" || n.endsWith ".wizr" then some f else none

/-- A self-consistent manifest holding `entries` (and no region), with its root computed. -/
def invManifest (binary : UInt64) (key : Cache.Key) (entries : Array Cache.ManifestEntry) :
    Cache.ModuleManifest :=
  let m0 : Cache.ModuleManifest :=
    { module := "M", key := key.fast, keySha := key.strong, binary, entries }
  { m0 with root := m0.rootOf }

/-- The `wiz` binary the suite builds. -/
def invWiz : IO String := do
  -- the unwrapped compiler when the tests package ships it (the CI's .lake points at
  -- that package): the user-facing `wiz` wrapper serves --cache-ro, where the
  -- source-colocated artifacts are off by design, and the cases below write them
  let u : System.FilePath := ".lake/build/bin/wiz-unwrapped"
  if ← u.pathExists then pure (← IO.FS.realPath u).toString
  else pure (← IO.FS.realPath ".lake/build/bin/wiz").toString

/-- The toolchain tag of `wiz` itself: the SHA-256 of the executable that writes the layers
these cases verify. `Cache.toolchainTag` hashes `IO.appPath`, which in a test process is the
tests executable, not `wiz` — so a layer written by a `wiz` subprocess would look foreign
under it. -/
def invWizToolchain : IO String := do
  pure ("sha256:" ++ Smt.Sha256.hexBytes (← IO.FS.readBinFile (← invWiz)))

/-- Who is asking, for the calls that now have to say: a manifest's expected digest of the
executable (`toolchain`) and target namespace (`targetTag`). U2 made these mandatory, so a
caller cannot pass `""` and get the check skipped. -/
def invToolchain : String := Smt.Sha256.hexFramed "wiz-toolchain-id-v1" ["a test toolchain"]
def invTarget : String := Smt.Sha256.hexFramed "wiz-target-id-v1" ["a test target"]

/-- A cold `elaborateCached` run into `cache` (warn, region cache on). -/
def invCold (cache : System.FilePath) (src : String) (init : CommandState ZeroOneMany)
    (rig : String) (opts : Cache.RegionOptions := { rig := "" })
    (verify : Cache.VerifyMode := .warn) : IO (CommandState ZeroOneMany) := do
  let opts := if opts.rig.isEmpty then { opts with rig := rig } else opts
  pure (← Cache.elaborateCached (some cache) [] src init 0 (region := some opts)
    (verify := verify) (rig := rig)).1

/-- The number before `label` on the stats line that starts with `pfx` in `err`
(none: no such line). Exact field, so "10 modules" is not "0 modules". -/
def invStat (err pfx label : String) : Option Nat := do
  let line : String ← (err.splitOn "\n").find? (·.startsWith pfx)
  let parts : List String := (line.drop pfx.length).toString.splitOn ", "
  let field : String ← parts.find? (fun (p : String) =>
    let words := p.splitOn " "
    (" ".intercalate (words.drop 1)).startsWith label)
  (field.splitOn " ").head?.bind String.toNat?

def cacheInvariantsGroup : Group where
  name := "cache-invariants"
  exercise := "Stage 23a–c (cache containment)"
  shard := "library"
  cases := [
    /- I1/I2 — the fast half names a file, the strong half is the identity. -/
    { name := "a fast-only key is a miss: an index cannot select a manifested effect", run := fun _ => do
        let write ← IO.FS.createTempDir
        let binary : UInt64 := 4242
        let fast : UInt64 := 7
        let forged := invEffect "forgedFast" none
        IO.FS.writeFile (write / s!"{mixHash binary fast}.wizc") forged.toSx.render
        -- (an unmanifested fast-only entry is a miss in warn and strict; off is the
        -- explicit unverified mode)
        for mode in [Cache.VerifyMode.warn, .strict] do
          let store ← Cache.Store.layered (R := ZeroOneMany) (some write) [] binary mode
          check (← store.get fast).isNone s!"{repr mode}: a fast-only entry was served"
          check (← store.getEntry (Cache.Key.ofFast fast)).isNone
            s!"{repr mode}: a fast-only entry was served by getEntry"
        let off ← Cache.Store.layered (R := ZeroOneMany) (some write) [] binary .off
        check (← off.get fast).isSome "the explicit off mode lost the old lookup"
        -- (a manifested strong key is served under its strong id, and only that id:
        -- Key.ofFast and a colliding strong key select nothing)
        let strongA := String.ofList (List.replicate 64 'a')
        let strongB := String.ofList (List.replicate 64 'b')
        let keyA : Cache.Key := { fast, strong := strongA }
        let eA := invEffect "strongA" (some 1)
        IO.FS.writeFile (write / s!"{mixHash binary fast}.wizc") eA.toSx.render
        let ms ← Cache.ManifestStore.create (some write) [] binary "" "" .warn
        ms.writeManifest keyA "M" #[Cache.ManifestEntry.ofEffect binary keyA eA] none
        ms.load keyA
        check (← ms.entryFor keyA).isSome "the manifested strong key was not indexed"
        check (← ms.entryFor (Cache.Key.ofFast fast)).isNone
          "Key.ofFast found a strong-keyed entry"
        check (← ms.entryFor { keyA with strong := strongB }).isNone
          "a colliding strong key found another entry" },
    /- I3 — a region is a type-erased image; only a manifest entry binds it. -/
    { name := "a region with no manifest entry is never served (warn, strict, off)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n")]
        let ms ← Module.loadAll ["lib", dir]
        let cache ← IO.FS.createTempDir
        let binary ← Cache.binaryId (some cache)
        let k := invModuleKey ms "M"
        let rig := RigTag.tag (R := ZeroOneMany)
        let opts : Cache.RegionOptions := { rig }
        let forged := invEffect "forgedRegion" none
        -- (a valid, correctly tagged region: the file itself is intact)
        let _ ← Cache.writeModuleRegion (R := ZeroOneMany) cache binary rig k "M"
          #[forged] #[k.fast]
        check ((← regionFiles cache).size == 1) "no region was written"
        check (← Cache.readModuleRegion (R := ZeroOneMany) cache binary rig k).isSome
          "the region fixture is not readable"
        for mode in [Cache.VerifyMode.warn, .strict, .off] do
          let store ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
            mode rig
          check (← store.getRegion k).isNone
            s!"{repr mode}: an unmanifested region was served"
        -- (a read-only layer is not served by off either: no region, no manifest)
        let roStore ← Cache.Store.layeredRegion (R := ZeroOneMany) none [cache] binary opts
          .off rig
        check (← roStore.getRegion k).isNone
          "an unmanifested region was served from a read-only layer"
        -- (a manifest for the module that omits the region does not make it servable)
        let tag ← Cache.toolchainTag (some cache)
        let ms0 ← Cache.ManifestStore.create (some cache) [] binary tag rig .warn
        ms0.writeManifest k "M" #[] none
        let store0 ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
          .warn rig
        check (← store0.getRegion k).isNone "a region a manifest omits was served"
        -- (a manifest that lists the region and then fails its root poisons the key)
        let rf := cache / Cache.regionFileName binary k
        let bytes ← IO.FS.readBinFile rf
        let rent := Cache.ManifestEntry.ofBytes "wizr" k (rf.fileName.getD "") bytes
        let ms1 ← Cache.ManifestStore.create (some cache) [] binary tag rig .warn
        ms1.writeManifest k "M" #[] (some rent)
        let store1 ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
          .warn rig
        check (← store1.getRegion k).isSome "the listed region was not served"
        let some mf ← manifestFor cache "M"
          | throw (IO.userError "no manifest for M")
        invTamperRoot mf
        let store2 ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
          .warn rig
        check (← store2.getRegion k).isNone "a region named by a poisoned manifest was served" },
    /- I5/I12 — a foreign layer is default-deny; only an explicit opt-in serves it. -/
    { name := "a foreign --cache-ro layer is refused by default; the opt-ins serve it", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 2\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        -- (the API path: cold write into a layer, then read it as a foreign layer)
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let ro ← IO.FS.createTempDir
        let src := "import M\n#term M.x\n"
        let cold ← invCold ro src init rig
        let expected := cold.messages.toList.map (·.render src)
        check (!cold.messages.any (·.severity == .error)) s!"cold: {expected}"
        let before ← snapshot ro
        -- (default: no manifest is loaded from the layer, so every command misses)
        let stats0 ← IO.mkRef ({} : Cache.VerifyCounts)
        let rstats0 ← IO.mkRef ({} : Cache.RegionCounts)
        let (s0, hits0) ← Cache.elaborateCached none [ro] src init 0
          (region := some { rig, stats := some rstats0 })
          (verify := .warn) (rig := rig) (stats := some stats0)
        checkEq expected (s0.messages.toList.map (·.render src))
        checkEq 0 hits0
        checkEq 0 (← stats0.get).regions
        checkEq before (← snapshot ro)
        -- (`--cache-verify off` is the other explicit opt-in: text only, no regions)
        let stats2 ← IO.mkRef ({} : Cache.VerifyCounts)
        let rstats2 ← IO.mkRef ({} : Cache.RegionCounts)
        let (s2, hits2) ← Cache.elaborateCached none [ro] src init 0
          (region := some { rig, stats := some rstats2 }) (verify := .off) (rig := rig)
          (stats := some stats2)
        checkEq expected (s2.messages.toList.map (·.render src))
        check (hits2 > 0) "off did not read the text entries"
        checkEq 0 (← stats2.get).regions
        checkEq 0 (← rstats2.get).hits
        checkEq before (← snapshot ro)
        -- (the CLI default: refused, with the opt-in named, and the layer unchanged)
        let wiz ← invWiz
        let run (args : Array String) := IO.Process.output { cmd := wiz, args, cwd := some dir }
        let coldCli ← run #["check", "main.wiz", "-I", dir.toString, "--cache", ro.toString,
                             "--region-cache"]
        checkEq 0 coldCli.exitCode
        checkEq "main.wiz:2:1: info: 2\n" coldCli.stdout
        let beforeCli ← snapshot ro
        let base : Array String := #["check", "main.wiz", "-I", dir.toString, "--no-cache",
                                     "--region-cache"]
        let refused ← run (base ++ #["--cache-ro", ro.toString, "--region-stats",
                                     "--cache-verify-stats"])
        checkEq 0 refused.exitCode
        checkEq coldCli.stdout refused.stdout
        check ((refused.stderr.splitOn "refusing an unauthenticated layer").length > 1)
          s!"the read-only layer was not refused: {refused.stderr}"
        check ((refused.stderr.splitOn "--cache-ro-unsigned").length > 1)
          s!"no opt-in named: {refused.stderr}"
        checkEq (some 0) (invStat refused.stderr "region cache: " "modules from a region")
        checkEq beforeCli (← snapshot ro)
        let served ← run (base ++ #["--cache-ro", ro.toString, "--cache-ro-unsigned",
                                    "--region-stats", "--cache-verify-stats"])
        checkEq 0 served.exitCode
        checkEq coldCli.stdout served.stdout
        let some sHits := invStat served.stderr "region cache: " "modules from a region"
          | throw (IO.userError s!"no region stats line: {served.stderr}")
        check (sHits > 0) s!"no region was served by the opt-in: {served.stderr}"
        let some sMan := invStat served.stderr "cache verify: " "manifests"
          | throw (IO.userError s!"no verify stats line: {served.stderr}")
        check (sMan > 0) s!"no manifest was loaded by the opt-in: {served.stderr}"
        checkEq beforeCli (← snapshot ro) },
    /- I2/I3/I10 — digest checks are at the file boundary. -/
    { name := "a tampered manifest or region is a miss (the text path answers)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n")]
        let ms ← Module.loadAll ["lib", dir]
        let cache ← IO.FS.createTempDir
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let stats ← IO.mkRef ({} : Cache.RegionCounts)
        let opts : Cache.RegionOptions := { rig, stats := some stats }
        let src := "import M\n#term M.x\n"
        let cold ← invCold cache src init rig opts
        let good := cold.messages.toList.map (·.render src)
        check (!cold.messages.any (·.severity == .error)) s!"cold: {good}"
        let binary ← Cache.binaryId (some cache)
        let k := invModuleKey ms "M"
        let f := cache / Cache.regionFileName binary k
        check (← Cache.regionFileChecksum f).isSome "a fresh region has no checksum"
        -- (a same-size bit flip: the sidecar is checked before the image is mapped)
        let _ ← flipByte f
        let m0 ← stats.get
        let s1 ← invCold cache src init rig opts
        checkEq good (s1.messages.toList.map (·.render src))
        check ((← stats.get).misses > m0.misses) "a flipped region byte was not a miss"
        -- (the repair must converge: one more run serves the region again)
        let r1 ← stats.get
        let s1b ← invCold cache src init rig opts
        checkEq good (s1b.messages.toList.map (·.render src))
        check ((← stats.get).hits > r1.hits)
          "the repaired region was not served on the next run (§6.5)"
        -- (the sidecar is not the manifest: recompute it after a flip, and the SHA-256
        -- in the module manifest must still reject the bytes. A fresh cache keeps this
        -- independent of the first tamper's dropped region.)
        let cache2 ← IO.FS.createTempDir
        let stats2 ← IO.mkRef ({} : Cache.RegionCounts)
        let opts2 : Cache.RegionOptions := { rig, stats := some stats2 }
        let cold2 ← invCold cache2 src init rig opts2
        check (!cold2.messages.any (·.severity == .error)) s!"cold2: {cold2.messages.toList.map (·.text)}"
        let binary2 ← Cache.binaryId (some cache2)
        let f2 := cache2 / Cache.regionFileName binary2 k
        check (← Cache.regionFileChecksum f2).isSome "the second fixture region has no checksum"
        let _ ← flipByte f2
        let sum ← Cache.checksumFile f2
        IO.FS.writeBinFile (Cache.regionSumFile f2) (Cache.u64Bytes sum)
        check (← Cache.regionFileChecksum f2).isSome "the forged sidecar does not match"
        let m1 ← stats2.get
        let s2 ← invCold cache2 src init rig opts2
        checkEq good (s2.messages.toList.map (·.render src))
        check ((← stats2.get).misses > m1.misses)
          "a region with a recomputed sidecar but a stale manifest digest was served"
        let r2 ← stats2.get
        let s2b ← invCold cache2 src init rig opts2
        checkEq good (s2b.messages.toList.map (·.render src))
        check ((← stats2.get).hits > r2.hits)
          "the repaired region was not served on the next run (§6.5)"
        -- (a tampered manifest root: its keys are poisoned, the text path answers)
        let some mf ← manifestFor cache2 "M"
          | throw (IO.userError "no manifest for M")
        invTamperRoot mf
        let h0 ← stats2.get
        let s3 ← invCold cache2 src init rig opts2
        checkEq good (s3.messages.toList.map (·.render src))
        check ((← stats2.get).misses > h0.misses) "a tampered manifest was trusted"
        let some man := Cache.parseManifest (← IO.FS.readFile mf)
          | throw (IO.userError "the manifest was not rewritten")
        check (man.valid { fast := man.key, strong := man.keySha,
                           toolchain := man.toolchainTag, target := man.targetTag }
          man.binary man.toolchain man.rig) "the rewritten manifest is not valid"
        let r3 ← stats2.get
        let s3b ← invCold cache2 src init rig opts2
        checkEq good (s3b.messages.toList.map (·.render src))
        check ((← stats2.get).hits > r3.hits)
          "the manifest repair did not converge to a region hit" },
    /- I10 — the determinism question behind §6.5 (K1). -/
    { name := "a module region's bytes are deterministic (two writes, one SHA-256)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n")]
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let c1 ← IO.FS.createTempDir
        let _ ← invCold c1 "import M\n" init rig
        let binary ← Cache.binaryId (some c1)
        let k := invModuleKey ms "M"
        let some a ← Cache.readModuleRegion (R := ZeroOneMany) c1 binary rig k
          | throw (IO.userError "M has no region")
        let c2 ← IO.FS.createTempDir
        let some e1 ← Cache.writeModuleRegion (R := ZeroOneMany) c2 binary rig k "M"
          a.effects a.keys a.complete a.rerun
          | throw (IO.userError "write 1 failed")
        let some e2 ← Cache.writeModuleRegion (R := ZeroOneMany) c2 binary rig k "M"
          a.effects a.keys a.complete a.rerun
          | throw (IO.userError "write 2 failed")
        checkEq e1.sha256 e2.sha256 },
    /- I6/I9 — pruning is write-cache-only. -/
    { name := "prune never rewrites or prunes a read-only layer (command and pre-run)", run := fun _ => do
        let wiz ← invWiz
        let run (args : Array String) := IO.Process.output { cmd := wiz, args }
        let write ← IO.FS.createTempDir
        let ro ← IO.FS.createTempDir
        let old (dir : System.FilePath) (name : String) : IO System.FilePath := do
          let f := dir / name
          IO.FS.writeFile f "x"
          touchAgo f "40 days ago"
          pure f
        let oldEntry ← old write "old.wizc"
        let oldRegion ← old write "old.wizr"
        let oldSum ← old write "old.wizs"
        let keep ← old write "notes.txt"
        let roEntry ← old ro "ro.wizc"
        let roRegion ← old ro "ro.wizr"
        let roSum ← old ro "ro.wizs"
        let before ← snapshot ro
        let o ← run #["cache", "prune", "--cache", write.toString, "--cache-ro", ro.toString,
                       "--days", "7"]
        -- (a refusal's reason is on stderr; `checkEq` on the code alone hides it)
        if o.exitCode != 0 then
          throw (IO.userError s!"prune: exit {o.exitCode}\nstdout: {o.stdout}\nstderr: {o.stderr}")
        check ((o.stdout.splitOn "cache prune: removed 3 files").length > 1) s!"stdout: {o.stdout}"
        check ((o.stderr.splitOn "never pruned").length > 1) s!"stderr: {o.stderr}"
        check (!(← oldEntry.pathExists) && !(← oldRegion.pathExists) &&
          !(← oldSum.pathExists)) "an old keyed file survived"
        check ((← keep.pathExists)) "a non-keyed file was pruned"
        check (← roEntry.pathExists) "a read-only .wizc was pruned"
        check (← roRegion.pathExists) "a read-only .wizr was pruned"
        check (← roSum.pathExists) "a read-only .wizs was pruned"
        checkEq before (← snapshot ro)
        -- (no write cache: the command refuses and touches nothing)
        let o2 ← run #["cache", "prune", "--no-cache", "--cache-ro", ro.toString, "--days", "7"]
        checkEq 1 o2.exitCode
        check ((o2.stdout.splitOn "no write cache").length > 1 ||
          (o2.stderr.splitOn "no write cache").length > 1) s!"stdout: {o2.stdout}{o2.stderr}"
        checkEq before (← snapshot ro)
        -- (`--cache-prune DAYS` runs before the elaboration, on the write cache only)
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 2\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let w2 ← IO.FS.createTempDir
        let ro2 ← IO.FS.createTempDir
        let cold ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", ro2.toString,
                    "--region-cache"] }
        checkEq 0 cold.exitCode
        checkEq "main.wiz:2:1: info: 2\n" cold.stdout
        let old2 ← old w2 "stale.wizc"
        for f in ← invEveryFile ro2 do
          let name := f.fileName.getD ""
          if [".wizc", ".wizm", ".wizr", ".wizs"].any (fun e => name.endsWith e) then
            touchAgo f "40 days ago"
        let before2 ← snapshot ro2
        let o3 ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", w2.toString,
                    "--cache-ro", ro2.toString, "--cache-ro-unsigned", "--region-cache",
                    "--cache-prune", "7"] }
        checkEq 0 o3.exitCode
        checkEq cold.stdout o3.stdout
        check ((o3.stderr.splitOn "cache prune: removed").length > 1) s!"stderr: {o3.stderr}"
        check ((o3.stderr.splitOn "removed 0 files").length == 1) s!"nothing was pruned: {o3.stderr}"
        check (!(← old2.pathExists)) "the stale write entry survived --cache-prune"
        checkEq before2 (← snapshot ro2) },
    /- I7 — off is the old unverified text store: no manifests, no regions. -/
    { name := "--cache-verify off reads and writes no regions (and writes no manifests)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let opts : Cache.RegionOptions := { rig }
        let src := "import M\n#term M.x\n"
        let offCache ← IO.FS.createTempDir
        let off ← invCold offCache src init rig opts .off
        let expected := off.messages.toList.map (·.render src)
        check (!off.messages.any (·.severity == .error)) s!"off: {expected}"
        let offRegions := (← regionFiles offCache).size
        let offManifests := (← manifestFiles offCache).size
        check (offRegions == 0) s!"off wrote {offRegions} regions"
        check (offManifests == 0) s!"off wrote {offManifests} manifests"
        check (!(← (offCache / "manifest.sexpr").pathExists)) "off wrote a generation index"
        let offSums := ((← invEveryFile offCache).filter
          (fun f => (f.fileName.getD "").endsWith ".wizs")).size
        check (offSums == 0) s!"off wrote {offSums} sidecars"
        check (((← invEveryFile offCache).filter
          (fun f => (f.fileName.getD "").endsWith ".wizc")).size > 0)
          "off wrote no text entries at all"
        -- (a valid region in another cache is not served by an off store)
        let cache ← IO.FS.createTempDir
        let cold ← invCold cache src init rig opts
        check (!cold.messages.any (·.severity == .error)) s!"cold: {cold.messages.toList.map (·.text)}"
        let binary ← Cache.binaryId (some cache)
        let k := invModuleKey ms "M"
        check (← Cache.readModuleRegion (R := ZeroOneMany) cache binary rig k).isSome
          "the region fixture is not readable"
        let storeOff ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
          .off rig
        check (← storeOff.getRegion k).isNone "an off store served a valid region"
        -- (the CLI: the same answer, no regions written, no region hits)
        let wiz ← invWiz
        let cliCache ← IO.FS.createTempDir
        let base : Array String := #["check", "main.wiz", "-I", dir.toString, "--cache",
                                     cliCache.toString, "--region-cache", "--region-stats",
                                     "--cache-verify", "off"]
        let o1 ← IO.Process.output { cmd := wiz, args := base, cwd := some dir }
        check (o1.exitCode == 0) s!"off cli exit {o1.exitCode}: {o1.stdout}{o1.stderr}"
        checkEq "main.wiz:2:1: info: 2\n" o1.stdout
        check ((o1.stderr.splitOn "0 modules from a region").length > 1) s!"stderr: {o1.stderr}"
        let cliRegions := (← regionFiles cliCache).size
        let cliManifests := (← manifestFiles cliCache).size
        check (cliRegions == 0) s!"off (cli) wrote {cliRegions} regions"
        check (cliManifests == 0) s!"off (cli) wrote {cliManifests} manifests"
        check (!(← (cliCache / "manifest.sexpr").pathExists)) "off wrote a generation index"
        let o2 ← IO.Process.output { cmd := wiz, args := base, cwd := some dir }
        check (o2.exitCode == 0) s!"off cli (warm) exit {o2.exitCode}: {o2.stdout}{o2.stderr}"
        checkEq o1.stdout o2.stdout
        let cliRegions2 := (← regionFiles cliCache).size
        check (cliRegions2 == 0) s!"off (cli, warm) wrote {cliRegions2} regions" },
    /- I8 — the generation index only expires a layer; it is not a lookup table. -/
    { name := "an expired generation index misses the whole layer; the index cannot substitute for a manifest", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n")]
        let ms ← Module.loadAll ["lib", dir]
        let cache ← IO.FS.createTempDir
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let stats ← IO.mkRef ({} : Cache.RegionCounts)
        let opts : Cache.RegionOptions := { rig, stats := some stats }
        let src := "import M\n#term M.x\n"
        let cold ← invCold cache src init rig opts
        let good := cold.messages.toList.map (·.render src)
        check (!cold.messages.any (·.severity == .error)) s!"cold: {good}"
        -- (a past `valid-until`: every manifest in the layer is a miss, text and region. The
        -- seal asks with the identity that wrote the layer, so the index really covers it.)
        let _ ← Cache.sealLayer cache (← Cache.binaryId (some cache))
          (← Cache.toolchainTag (some cache)) rig ({} : Toolchain).targetTag true 1
        let h0 ← stats.get
        let s1 ← invCold cache src init rig opts
        checkEq good (s1.messages.toList.map (·.render src))
        check ((← stats.get).misses > h0.misses) "an expired generation did not miss the layer"
        checkEq h0.hits (← stats.get).hits
        -- (without an index there is no expiry: the manifests are usable again)
        let gen := cache / "manifest.sexpr"
        check (← gen.pathExists) "no generation index was written"
        IO.FS.removeFile gen
        let h1 ← stats.get
        let s2 ← invCold cache src init rig opts
        checkEq good (s2.messages.toList.map (·.render src))
        check ((← stats.get).hits > h1.hits) "removing the index did not restore the layer"
        -- (the index never supplies a manifest: list M, delete its manifest, still a miss)
        let some mf ← manifestFor cache "M"
          | throw (IO.userError "no manifest for M")
        IO.FS.removeFile mf
        let k := invModuleKey ms "M"
        let fake : Cache.Generation :=
          { generation := 1, prev := "", validUntil := 0,
            modules := #[(k.fast, k.strong, "M", "not-there.wizmf",
              String.ofList (List.replicate 64 'd'))] }
        let fake := { fake with root := fake.rootOf }
        IO.FS.writeFile gen (fake.toSx.render ++ "\n")
        -- (the index is not consulted for a lookup: M has no manifest, so its region
        -- is not served even though the index names it)
        let binary ← Cache.binaryId (some cache)
        let store ← Cache.Store.layeredRegion (R := ZeroOneMany) (some cache) [] binary opts
          .warn rig
        check (← store.getRegion k).isNone
          "a record in the generation index served a region without a manifest"
        let h2 ← stats.get
        let s3 ← invCold cache src init rig opts
        checkEq good (s3.messages.toList.map (·.render src))
        check ((← stats.get).misses > h2.misses)
          "the generation index hid the missing manifest" },
    /- I4 — a manifest is authoritative only inside its layer. -/
    { name := "a manifest cannot name a file outside its layer (path escape is invalid)", run := fun _ => do
        let cache ← IO.FS.createTempDir
        let binary : UInt64 := 4242
        let key : Cache.Key := { fast := 9, strong := String.ofList (List.replicate 64 'a') }
        let sha := String.ofList (List.replicate 64 'c')
        let expectedFile := s!"{mixHash binary key.fast}.wizc"
        let tag := cache.fileName.getD "cache"
        let outside := cache.parent.getD cache / s!"{tag}-escape.wizc"
        let outName := outside.fileName.getD "escape.wizc"
        let escapeFile := s!"../{outName}"
        let entry (file : String) (kind : String) : Cache.ManifestEntry :=
          { kind, key := key.fast, keySha := key.strong, file, size := 1, sha256 := sha,
            format := if kind == "wizr" then Cache.regionFormat else Cache.salt.toNat }
        -- (each is self-consistent except for the containment fields)
        let bad : List (String × Cache.ManifestEntry) :=
          [("a path escape", entry escapeFile "wizc"),
           ("an absolute path", entry "/tmp/escape.wizc" "wizc"),
           ("a non-expected name", entry "other.wizc" "wizc"),
           ("a region in the entry list", entry expectedFile "wizr"),
           ("a short digest", { (entry expectedFile "wizc") with sha256 := "abc" }),
           ("a short key-sha", { (entry expectedFile "wizc") with keySha := "abc" })]
        for (what, e) in bad do
          check (!e.valid binary) s!"{what}: the entry passed ManifestEntry.valid"
          let m := invManifest binary key #[e]
          check (!m.valid key binary invToolchain invTarget) s!"{what}: the manifest passed ModuleManifest.valid"
        -- (a loaded bad manifest poisons its key; nothing outside the layer is read)
        let m := invManifest binary key #[entry escapeFile "wizc"]
        IO.FS.createDirAll (cache / "manifest.d")
        IO.FS.writeFile (Cache.manifestFile cache binary key) (m.toSx.render ++ "\n")
        let ms ← Cache.ManifestStore.create (some cache) [] binary "" "" .warn
        ms.load key
        check (← ms.poisonedFor key) "a manifest naming a path escape did not poison its key"
        check (← ms.entryFor key).isNone "a manifest naming a path escape was indexed"
        check (!(← outside.pathExists)) "a path-escape file was created or read" },
    /- I6 — every read-only command is a scan, never a repair. -/
    { name := "cache verify/manifest and a warm run leave a read-only layer byte-identical", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let ro ← IO.FS.createTempDir
        -- (the layer must be written by the same `wiz` that verifies it below: U2 makes a
        -- manifest from another executable `foreign`, and an in-process `invCold` would be
        -- stamped with this test binary's digest, not `wiz`'s)
        let wiz ← invWiz
        let coldRo ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", ro.toString] }
        checkEq 0 coldRo.exitCode
        checkEq "main.wiz:2:1: info: 2\n" coldRo.stdout
        let before ← snapshot ro
        -- (verify: a full scan; read-only layers are reported as integrity, not authenticity)
        let v ← IO.Process.output { cmd := wiz, args := #["cache", "verify", "--no-cache",
          "--cache-ro", ro.toString, "--cache-verify", "strict"] }
        checkEq 0 v.exitCode
        check ((v.stdout.splitOn "read-only: a manifest is integrity, not authenticity").length > 1)
          s!"no integrity note: {v.stdout}"
        checkEq before (← snapshot ro)
        -- (manifest: report only, never writes the generation index)
        let gen := ro / "manifest.sexpr"
        check (!(← gen.pathExists)) "the cold run wrote a generation index"
        let m ← IO.Process.output { cmd := wiz, args := #["cache", "manifest", "--no-cache",
          "--cache-ro", ro.toString] }
        checkEq 0 m.exitCode
        check ((m.stdout.splitOn "(read-only)").length > 1) s!"not report-only: {m.stdout}"
        check (!(← gen.pathExists)) "cache manifest wrote a read-only layer"
        checkEq before (← snapshot ro)
        -- (a corrupt read-only region: verify fails, a warm run misses, neither repairs.
        -- Use a layer written by `wiz` itself, so its keys are the run's binary id.)
        let roCli ← IO.FS.createTempDir
        let coldCli ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", roCli.toString,
                    "--region-cache"] }
        checkEq 0 coldCli.exitCode
        checkEq "main.wiz:2:1: info: 2\n" coldCli.stdout
        let regs ← regionFiles roCli
        check (regs.size > 0) "the CLI cold run wrote no region"
        for r in regs do
          let _ ← flipByte r
        let bad ← snapshot roCli
        let v2 ← IO.Process.output { cmd := wiz, args := #["cache", "verify", "--no-cache",
          "--cache-ro", roCli.toString] }
        checkEq 1 v2.exitCode
        checkEq bad (← snapshot roCli)
        let w ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--no-cache",
                    "--cache-ro", roCli.toString, "--cache-ro-unsigned", "--region-cache",
                    "--region-stats"] }
        checkEq 0 w.exitCode
        checkEq "main.wiz:2:1: info: 2\n" w.stdout
        let some without := invStat w.stderr "region cache: " "without"
          | throw (IO.userError s!"no region stats line: {w.stderr}")
        check (without > 0) s!"the corrupt read-only region was not a miss: {w.stderr}"
        checkEq (some 0) (invStat w.stderr "region cache: " "modules from a region")
        checkEq bad (← snapshot roCli) },
    /- I11 — the documented limit: a self-consistent rewrite in the write cache is served. -/
    { name := "a self-consistent rewrite is served: integrity is not authenticity (write cache)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 2\n")]
        let ms ← Module.loadAll ["lib", dir]
        let cache ← IO.FS.createTempDir
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let opts : Cache.RegionOptions := { rig }
        let src := "import M\n"
        let cold ← invCold cache src init rig opts
        checkEq (some 2) (invNatValue? cold "M.x")
        let binary ← Cache.binaryId (some cache)
        let tag ← Cache.toolchainTag (some cache)
        let k := invModuleKey ms "M"
        let some a ← Cache.readModuleRegion (R := ZeroOneMany) cache binary rig k
          | throw (IO.userError "M has no region")
        check (a.effects.size > 0) "M's region has no effects"
        checkEq k.fast a.key
        checkEq k.strong a.keySha
        -- (replace the module's effect with a different declaration, and make the
        -- manifest describe exactly the new bytes: the per-user write cache is trusted)
        let forged := invEffect "x" (some 3)
        let forgedArt : Cache.ModuleArtifact ZeroOneMany :=
          { a with effects := a.effects.set! 0 forged }
        let some ent ← Cache.writeModuleRegion (R := ZeroOneMany) cache binary rig k "M"
          forgedArt.effects forgedArt.keys forgedArt.complete forgedArt.rerun
          | throw (IO.userError "the forged region was not written")
        let some mf ← manifestFor cache "M"
          | throw (IO.userError "no manifest for M")
        let some man := Cache.parseManifest (← IO.FS.readFile mf)
          | throw (IO.userError "M's manifest does not parse")
        let man1 := { man with region := some ent }
        let man2 := { man1 with root := man1.rootOf }
        check (man2.valid k binary tag rig) "the forged manifest is not self-consistent"
        IO.FS.writeFile mf (man2.toSx.render ++ "\n")
        -- (a fresh store serves it: this is what a signature/key pin would have to stop)
        let warm ← invCold cache src init rig opts
        checkEq (some 3) (invNatValue? warm "M.x")
        let c ← Cache.verifyLayer cache binary tag rig man2.targetTag
        checkEq 0 c.mismatches
        checkEq 0 c.foreign
        check (c.regions > 0) "the forged region was not scanned" },
    /- I12 (§1.4 option a) — poison is global per `Key.id`: a bad manifest in any searched
    layer hides that key in every layer, for both lookups (text and region), and for both
    directions (bad read layer over a good write entry, bad write layer over a good read
    entry). It is scoped to the keys the manifest names, never to the layer, so another
    module in the same layer is unaffected. A *valid* layer hides nothing. The cost is
    availability only: the output does not change and no layer is modified. -/
    { name := "a poisoned read layer hides a valid write-cache region (global poison)", run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let opts : Cache.RegionOptions := { rig }
        let w ← IO.FS.createTempDir
        let ro ← IO.FS.createTempDir
        let src := "import M\n#term M.x\n"
        let coldW ← invCold w src init rig opts
        let coldRo ← invCold ro src init rig opts
        check (!coldW.messages.any (·.severity == .error)) s!"write cold: {coldW.messages.toList.map (·.text)}"
        check (!coldRo.messages.any (·.severity == .error)) s!"read cold: {coldRo.messages.toList.map (·.text)}"
        let expected := coldW.messages.toList.map (·.render src)
        let binary ← Cache.binaryId (some w)
        let k := invModuleKey ms "M"
        let kPrelude := invModuleKey ms "Prelude"
        -- (settle: the write cache is fully warm before any counter is read)
        let _ ← invCold w src init rig opts
        let some mfW ← manifestFor w "M"
          | throw (IO.userError "no manifest for M in the write layer")
        let some manW := Cache.parseManifest (← IO.FS.readFile mfW)
          | throw (IO.userError "M's write manifest does not parse")
        let some cmdEnt := manW.entries[0]?
          | throw (IO.userError "M's write manifest lists no command")
        let cmdKey : Cache.Key := { fast := cmdEnt.key, strong := cmdEnt.keySha }
        -- (control, write layer alone: both lookups answer)
        let storeW ← Cache.Store.layeredRegion (R := ZeroOneMany) (some w) [] binary opts
          .warn rig (unsignedReads := [])
        check (← storeW.getRegion k).isSome "the write layer's own region is not valid"
        check (← storeW.get cmdKey).isSome "the write layer's own command entry is not valid"
        -- (control, read layer alone: it is valid, so hiding it later is the poison)
        let storeRo ← Cache.Store.layeredRegion (R := ZeroOneMany) none [ro] binary opts
          .warn rig (unsignedReads := [ro])
        check (← storeRo.getRegion k).isSome "the read layer's own region is not valid"
        check (← storeRo.get cmdKey).isSome "the read layer's own command entry is not valid"
        -- (a *valid* read layer must not shadow a valid write entry; I12's other half)
        let storeOk ← Cache.Store.layeredRegion (R := ZeroOneMany) (some w) [ro] binary opts
          .warn rig (unsignedReads := [ro])
        check (← storeOk.getRegion k).isSome "a valid read layer hid the write cache's region"
        check (← storeOk.get cmdKey).isSome
          "a valid read layer hid the write cache's command entry"
        let base ← IO.mkRef ({} : Cache.RegionCounts)
        let baseOpts : Cache.RegionOptions := { rig, stats := some base }
        let (warm, _) ← Cache.elaborateCached (some w) [ro] src init 0
          (region := some baseOpts) (verify := .warn) (rig := rig)
          (unsignedReads := [ro])
        checkEq expected (warm.messages.toList.map (·.render src))
        let b0 ← base.get
        check (b0.hits > 0) s!"the warm write cache served no region: {repr b0}"
        -- (the read layer's manifest for M now fails its own root)
        let some mfRo ← manifestFor ro "M"
          | throw (IO.userError "no manifest for M in the read layer")
        let roSaved ← IO.FS.readFile mfRo
        invTamperRoot mfRo
        let beforeTampered ← snapshot ro
        let storeBad ← Cache.Store.layeredRegion (R := ZeroOneMany) (some w) [ro] binary opts
          .warn rig (unsignedReads := [ro])
        check (← storeBad.getRegion k).isNone
          "a poisoned read layer did not hide the write cache's valid region"
        check (← storeBad.get cmdKey).isNone
          "a poisoned read layer did not hide the write cache's valid command entry"
        -- (the scope is the ids the bad manifest names, not the layer and not the fast half)
        let tc ← Cache.toolchainTag (some w)
        let msBad ← Cache.ManifestStore.create (some w) [ro] binary tc rig .warn none [ro]
        let kOtherStrong : Cache.Key := { k with strong := String.ofList (List.replicate 64 'a') }
        msBad.load k
        check (← msBad.poisonedFor k) "the module key is not poisoned"
        check (← msBad.poisonedFor (Cache.Key.ofFast k.fast))
          "the fast-only compatibility id is not poisoned"
        check (!(← msBad.poisonedFor kPrelude))
          "M's bad manifest poisoned another module of the same layer"
        check (!(← msBad.poisonedFor kOtherStrong))
          "a different strong key for the same fast half is poisoned"
        let bad ← IO.mkRef ({} : Cache.RegionCounts)
        let badOpts : Cache.RegionOptions := { rig, stats := some bad }
        let (poisoned, _) ← Cache.elaborateCached (some w) [ro] src init 0
          (region := some badOpts) (verify := .warn) (rig := rig)
          (unsignedReads := [ro])
        checkEq expected (poisoned.messages.toList.map (·.render src))
        let p0 ← bad.get
        -- (one module lookup — the poisoned one — turned from a hit into a miss; the
        -- re-elaboration re-counts its imports, so compare the misses, not hits + misses)
        check (p0.misses == b0.misses + 1)
          s!"the poisoned module was not the one region miss: {repr b0} -> {repr p0}"
        check (p0.hits >= b0.hits)
          s!"the poison also cost another module its region hit: {repr b0} -> {repr p0}"
        checkEq beforeTampered (← snapshot ro)
        -- (it goes both ways: an invalid write-layer manifest hides the read layer's valid
        -- entry, and the same run repairs the write layer — the poison is per process)
        IO.FS.writeFile mfRo roSaved
        let some mfW2 ← manifestFor w "M"
          | throw (IO.userError "M's write manifest is gone after the repair")
        invTamperRoot mfW2
        let storeRev ← Cache.Store.layeredRegion (R := ZeroOneMany) (some w) [ro] binary opts
          .warn rig (unsignedReads := [ro])
        check (← storeRev.getRegion k).isNone
          "an invalid write-layer manifest did not hide the read layer's valid region"
        check (← storeRev.get cmdKey).isNone
          "an invalid write-layer manifest did not hide the read layer's valid command entry"
        let beforeRestored ← snapshot ro
        let rev ← IO.mkRef ({} : Cache.RegionCounts)
        let revOpts : Cache.RegionOptions := { rig, stats := some rev }
        let (repaired, _) ← Cache.elaborateCached (some w) [ro] src init 0
          (region := some revOpts) (verify := .warn) (rig := rig)
          (unsignedReads := [ro])
        checkEq expected (repaired.messages.toList.map (·.render src))
        let r0 ← rev.get
        check (r0.misses == b0.misses + 1)
          s!"an invalid write-layer manifest was not a region miss: {repr b0} -> {repr r0}"
        check (r0.hits >= b0.hits)
          s!"the poison also cost another module its region hit: {repr b0} -> {repr r0}"
        checkEq beforeRestored (← snapshot ro)
        let after ← IO.mkRef ({} : Cache.RegionCounts)
        let afterOpts : Cache.RegionOptions := { rig, stats := some after }
        let (again, _) ← Cache.elaborateCached (some w) [ro] src init 0
          (region := some afterOpts) (verify := .warn) (rig := rig)
          (unsignedReads := [ro])
        checkEq expected (again.messages.toList.map (·.render src))
        let a0 ← after.get
        check (a0.hits > 0) s!"the repaired write layer was not served: {repr a0}"
        check (a0.misses < r0.misses) s!"the write-layer repair did not converge: {repr a0}" },
    /- K3 (task 11): the opt-in covers only the layer before it. -/
    { name := "per-layer --cache-ro-unsigned: a later layer is refused", run := fun _ => do
        let dir ← mkTree [("A.wiz", "axiom a : Prop\n"),
                          ("B.wiz", "axiom b : Prop\n"),
                          ("mainA.wiz", "import A\n"),
                          ("mainB.wiz", "import B\n"),
                          ("main.wiz", "import A\nimport B\n")]
        let wiz ← invWiz
        let roA ← IO.FS.createTempDir
        let roB ← IO.FS.createTempDir
        let coldA ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "mainA.wiz", "-I", dir.toString, "--cache", roA.toString,
                    "--region-cache"] }
        checkEq 0 coldA.exitCode
        let coldB ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "mainB.wiz", "-I", dir.toString, "--cache", roB.toString,
                    "--region-cache"] }
        checkEq 0 coldB.exitCode
        let beforeA ← snapshot roA
        let beforeB ← snapshot roB
        let out ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--no-cache",
                    "--cache-ro", roA.toString, "--cache-ro-unsigned",
                    "--cache-ro", roB.toString, "--region-cache", "--region-stats"] }
        checkEq 0 out.exitCode
        checkEq "" out.stdout
        let warnedB := (out.stderr.splitOn "refusing an unauthenticated layer").length > 1 &&
                       (out.stderr.splitOn roB.toString).length > 1
        check warnedB s!"roB not refused: {out.stderr}"
        let some hits := invStat out.stderr "region cache: " "modules from a region"
          | throw (IO.userError s!"no region stats line: {out.stderr}")
        let expect := (← regionFiles roA).size
        check (hits == expect) s!"expected roA's regions only ({expect}), got {hits}: {out.stderr}"
        let some without := invStat out.stderr "region cache: " "without"
          | throw (IO.userError s!"no region stats line: {out.stderr}")
        check (without > 0) s!"roB's module was served: {out.stderr}"
        checkEq beforeA (← snapshot roA)
        checkEq beforeB (← snapshot roB) },
    { name := "a refused read-only layer's marker is not seen (K4)", run := fun _ => do
        let ro ← IO.FS.createTempDir
        let binary : UInt64 := 4242
        let k : Cache.Key := { fast := 7, strong := String.ofList (List.replicate 64 'a') }
        IO.FS.writeFile (ro / s!"{mixHash binary k.fast}-{k.strong}.wizm") "M"
        let store ← Cache.Store.layered (R := ZeroOneMany) none [ro] binary .warn "" none []
        check (!(← store.seen k)) "a refused layer's marker was seen"
        let storeU ← Cache.Store.layered (R := ZeroOneMany) none [ro] binary .warn "" none [ro]
        check (← storeU.seen k) "the opted-in layer's marker was not seen"
        let storeOff ← Cache.Store.layered (R := ZeroOneMany) none [ro] binary .off "" none []
        check (← storeOff.seen k) "off did not read the marker"
        let opts : Cache.RegionOptions := { rig := "zero-one-many" }
        let storeR ← Cache.Store.layeredRegion (R := ZeroOneMany) none [ro] binary opts .warn
          "zero-one-many" none []
        check (!(← storeR.seen k)) "layeredRegion's refused marker was seen" },
    /- U2 (`elegance-audit-2026-11-23.md`) — the scan says who is asking. A layer written by
    `wiz` verifies clean only under *that* binary's digest, *that* rig and *that* target; a
    self-consistent manifest from any other is `foreign` and fails `wiz cache verify`. Before
    this the scan compared the manifest with itself (toolchain `""`, rig `""`, and the
    manifest's own `target-tag`), so it only ever checked file digests. -/
    { name := "cache verify refuses a self-consistent layer from another toolchain, rig or target (U2)",
      run := fun _ => do
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let cache ← IO.FS.createTempDir
        let wiz ← invWiz
        let cold ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", cache.toString,
                    "--region-cache"] }
        checkEq 0 cold.exitCode
        checkEq "main.wiz:2:1: info: 2\n" cold.stdout
        -- (the identities the layer was written with — what `wiz cache verify` asks with.
        -- Both are read from the layer: `Cache.binaryId` and `Cache.toolchainTag` hash
        -- `IO.appPath`, which in this process is the tests executable, not the `wiz` that
        -- wrote the layer above — so `wiz`'s own digest is checked separately.)
        let rig := RigTag.tag (R := ZeroOneMany)
        let some mf ← manifestFor cache "M"
          | throw (IO.userError "no manifest for M")
        let some man := Cache.parseManifest (← IO.FS.readFile mf)
          | throw (IO.userError "M's manifest does not parse")
        -- (a packaged `wiz` is a `makeWrapper` script that execs the real binary, whose
        -- `IO.appPath` digest is the manifest's tag; hashing the wrapper would compare two
        -- different files. The CLI case below asks with the running binary's identity.)
        let wizBytes ← IO.FS.readBinFile wiz
        let wizIsWrapper := wizBytes.size >= 2 && wizBytes.get! 0 == 0x23 && wizBytes.get! 1 == 0x21
        let tag ← if wizIsWrapper then pure man.toolchain else invWizToolchain
        unless wizIsWrapper do checkEq tag man.toolchain
        if wizIsWrapper then
          Tests.note "wiz is a packaging wrapper (not the executable); its manifest tag is checked by `wiz cache verify` below"
        checkEq rig man.rig
        let binary := man.binary
        -- (the target the writing `wiz` recorded: `cache verify` asks with the resolved
        -- toolchain's `targetTag`, which is not the bare default this process would compute)
        let targetTag := man.targetTag
        let scan (b : UInt64) (tc r t : String) := Cache.verifyLayer cache b tc r t
        -- (control: its own identity is accepted, with no refusal counted)
        let own ← scan binary tag rig targetTag
        check (own.modules > 0 && own.mismatches == 0 && own.foreign == 0)
          s!"the layer's own identity was refused: {repr own}"
        -- (the file digests still matter: a flipped byte is a mismatch, not a refusal)
        let some entryFile ← invFirstKeyedFile cache
          | throw (IO.userError "no keyed file in the layer")
        let saved ← IO.FS.readBinFile entryFile
        let beforeContent := (← snapshot cache).map fun (p, _, h) => (p, h)
        let _ ← flipByte entryFile
        let bad ← scan binary tag rig targetTag
        check (bad.mismatches > 0 && bad.foreign == 0) s!"a flipped byte was not a mismatch: {repr bad}"
        -- (restored bytes only, so the identity cases below are not confused by the region's
        -- separate `-region-repair` copy. The comparison is contents-only: rewriting the saved
        -- bytes updates this file's mtime, which the case is not about.)
        IO.FS.writeBinFile entryFile saved
        checkEq beforeContent ((← snapshot cache).map fun (p, _, h) => (p, h))
        -- (each single difference is an identity refusal, not a byte problem)
        let cases : List (String × UInt64 × String × String × String) :=
          [("another toolchain", binary, invToolchain, rig, targetTag),
           ("another rig", binary, tag, "another-rig", targetTag),
           ("another target", binary, tag, rig, invTarget)]
        for (what, b, tc, r, t) in cases do
          let got ← scan b tc r t
          check (got.foreign > 0 && got.mismatches == 0)
            s!"{what}: not a foreign refusal: {repr got}"
          check (got.modules == 0) s!"{what}: a foreign manifest was counted as a module: {repr got}"
        -- (an empty *toolchain* is not "no check": it matches nothing, so it refuses too. An
        -- empty *rig* matches only manifests that record none, and this layer records one, so
        -- it is a rig refusal — never a skipped check.)
        for (what, tc, r) in [("an empty toolchain", "", rig), ("an empty rig", tag, "")] do
          let got ← scan binary tc r targetTag
          check (got.foreign > 0 && got.modules == 0)
            s!"{what}: an empty expectation was silently skipped: {repr got}"
        -- (`wiz cache verify` asks with the run's own identity, so its own layer passes ...)
        let v ← IO.Process.output { cmd := wiz, args := #["cache", "verify", "--no-cache",
          "--cache", cache.toString] }
        checkEq 0 v.exitCode
        check ((v.stdout.splitOn ", 0 foreign").length > 1) s!"no foreign field: {v.stdout}"
        -- (... and a layer sealed by another toolchain is not sealed into the index)
        let sealed ← IO.Process.output { cmd := wiz, args := #["cache", "manifest",
          "--no-cache", "--cache", cache.toString] }
        checkEq 0 sealed.exitCode
        check (!((sealed.stdout.splitOn "foreign").length > 1)) s!"a foreign manifest was sealed: {sealed.stdout}" },
    /- and the CLI refuses one, end to end: a layer copied after another toolchain wrote it is
    a failure, not a clean report. The copy keeps every file's bytes, so only the identity
    differs — which is exactly what the old scan could not see. -/
    { name := "wiz cache verify fails on a layer whose toolchain tag is not this binary's", run := fun _ => do
        let cache ← IO.FS.createTempDir
        let dir ← mkTree [("M.wiz", "import Prelude\ndef x : Nat := 1 + 1\n"),
                          ("main.wiz", "import M\n#term M.x\n")]
        let wiz ← invWiz
        let cold ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", cache.toString] }
        checkEq 0 cold.exitCode
        checkEq 0 (← IO.Process.output {
          cmd := wiz, args := #["cache", "verify", "--no-cache", "--cache", cache.toString] }).exitCode
        let some mf ← manifestFor cache "M"
          | throw (IO.userError "no manifest for M")
        let text ← IO.FS.readFile mf
        let some man := Cache.parseManifest text
          | throw (IO.userError "M's manifest does not parse")
        -- (rewrite the manifest for a different toolchain, then re-root it: every field is
        -- self-consistent and every file digest still matches)
        let other := invToolchain
        check (other != man.toolchain) "the fixture toolchain is the layer's own"
        let forged := { (man : Cache.ModuleManifest) with toolchain := other }
        let forged := { forged with root := forged.rootOf }
        IO.FS.writeFile mf (forged.toSx.render ++ "\n")
        let v ← IO.Process.output {
          cmd := wiz, args := #["cache", "verify", "--no-cache", "--cache", cache.toString] }
        checkEq 1 v.exitCode
        check ((v.stdout.splitOn ", 1 foreign").length > 1) s!"no refusal reported: {v.stdout}"
        check ((v.stdout.splitOn ", 0 mismatched").length > 1)
          s!"the refusal was reported as a byte mismatch, not an identity one: {v.stdout}" },

    /- The build tree: `wiz build --build-dir` writes one artifact per module, named by
    module path; a warm run loads the environment deltas directly (`direct`) and never
    replays the closure. -/
    { name := "a build tree writes <module>.owiz/.iwiz; a warm run applies them directly", run := fun _ => do
        let dir ← mkTree (invAbFiles 1)
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let cache0 ← IO.FS.createTempDir
        let tree ← IO.FS.createTempDir
        let stats0 ← IO.mkRef ({} : Cache.RegionCounts)
        let s0 ← invAbRun cache0 tree init rig stats0
        let errs := s0.messages.filter (·.severity == .error)
        check errs.isEmpty s!"cold: {errs.toList.map (·.text)}"
        checkEq ["2"] (invLastEval s0)
        for f in ["Prelude.owiz", "A.owiz", "B.owiz", "core.owiz",
                  "Prelude.iwiz", "A.iwiz", "B.iwiz", "core.iwiz"] do
          check (← (tree / f).pathExists) s!"{f} was not written"
        let binary ← Cache.binaryId (some cache0)
        let kA := invModuleKey ms "A"
        let kP := invModuleKey ms "Prelude"
        let some a ← Cache.readModuleArtifact (R := ZeroOneMany) tree "A" binary rig kA
          | throw (IO.userError "A.owiz does not read back")
        checkEq "A" a.module
        checkEq kA.fast a.key
        checkEq kA.strong a.keySha
        checkEq 1 a.imports.size
        checkEq "Prelude" a.imports[0]!.1
        check a.direct "A has only imports and defs: its artifact is a whole delta"
        check (a.effects.size > 0) "A.owiz holds no effects"
        check (a.importsFit #[("Prelude", kP.fast, kP.strong)]) "A's header lost its import key"
        check (!a.importsFit #[("Prelude", kP.fast + 1, kP.strong)]) "the import fast key is not checked"
        check (!a.importsFit #[("Prelude", kP.fast, "0000")]) "the import strong key is not checked"
        let some iw ← Cache.readIwizArtifact tree "A" kA
          | throw (IO.userError "A.iwiz does not read back")
        checkEq "A" iw.module
        checkEq kA.fast iw.key
        check (iw.decls.any fun (n, _, _) => n == "A.one") "A.iwiz has no site for `A.one`"
        check (iw.docs.any fun (n, _) => n == "A.one") "A.iwiz has no doc entry for `A.one`"
        check (iw.importsFit #[("Prelude", kP.fast, kP.strong)]) "A.iwiz lost its import key"
        check (!iw.importsFit #[("Prelude", kP.fast + 1, kP.strong)])
          "A.iwiz does not check its import key"
        -- a warm run with an empty write cache: B and A come from their `.owiz` without a
        -- text replay of the closure (Prelude has syntax/macros, so it is replayed, but
        -- from its own artifact, not from the importer's text)
        let cache1 ← IO.FS.createTempDir
        let stats1 ← IO.mkRef ({} : Cache.RegionCounts)
        let s1 ← invAbRun cache1 tree init rig stats1
        let errs1 := s1.messages.filter (·.severity == .error)
        check errs1.isEmpty s!"warm: {errs1.toList.map (·.text)}"
        check ((← stats1.get).directs >= 2) s!"no module was loaded directly: {repr (← stats1.get)}"
        check ((← stats1.get).commands > 0) "no command came from a .owiz"
        checkEq (invStateSig s0) (invStateSig s1)
        checkEq (invEvalTexts s0) (invEvalTexts s1) },
    { name := "a .owiz is a miss when its module's own text changed", run := fun _ => do
        let dir ← mkTree (invAbFiles 1)
        let ms1 ← Module.loadAll ["lib", dir]
        let init1 : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms1 }
        let rig := RigTag.tag (R := ZeroOneMany)
        let cache0 ← IO.FS.createTempDir
        let tree ← IO.FS.createTempDir
        let stats0 ← IO.mkRef ({} : Cache.RegionCounts)
        let s0 ← invAbRun cache0 tree init1 rig stats0
        checkEq ["2"] (invLastEval s0)
        let binary ← Cache.binaryId (some cache0)
        let kA1 := invModuleKey ms1 "A"
        let kP := invModuleKey ms1 "Prelude"
        -- forge A's artifact with a value the text does not say, under the *old* key
        Cache.writeModuleArtifact (R := ZeroOneMany) tree binary rig kA1 "A"
          #[invEffect "one" (some 999)] #[] #[("Prelude", kP.fast, kP.strong)] #[] true #[] true
        let some forged ← Cache.readModuleArtifact (R := ZeroOneMany) tree "A" binary rig kA1
          | throw (IO.userError "the forged A.owiz does not read back")
        checkEq (some 999) (invNatValue? (forged.effects.foldl (fun s e => e.apply s) {}) "A.one")
        -- change A: the old artifact is stale, and must not be served
        let (_, a41) := (invAbFiles 41).head!
        IO.FS.writeFile (dir / "A.wiz") a41
        let ms2 ← Module.loadAll ["lib", dir]
        let kA2 := invModuleKey ms2 "A"
        check (kA1.fast != kA2.fast) "A's key did not change with its text"
        check (← Cache.readModuleArtifact (R := ZeroOneMany) tree "A" binary rig kA2).isNone
          "a stale A.owiz was served"
        let cache1 ← IO.FS.createTempDir
        let stats1 ← IO.mkRef ({} : Cache.RegionCounts)
        let s1 ← invAbRun cache1 tree ({ init1 with loader := loaderOf ms2 }) rig stats1
        checkEq ["82"] (invLastEval s1)
        check (← Cache.readModuleArtifact (R := ZeroOneMany) tree "A" binary rig kA2).isSome
          "the stale A.owiz was not rewritten" },
    { name := "a .owiz is a miss when a direct import changed (the header's import keys)", run := fun _ => do
        let dir ← mkTree (invAbFiles 1)
        let ms1 ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms1 }
        let rig := RigTag.tag (R := ZeroOneMany)
        let cache0 ← IO.FS.createTempDir
        let tree ← IO.FS.createTempDir
        let stats0 ← IO.mkRef ({} : Cache.RegionCounts)
        let s0 ← invAbRun cache0 tree init rig stats0
        checkEq ["2"] (invLastEval s0)
        let binary ← Cache.binaryId (some cache0)
        let kA1 := invModuleKey ms1 "A"
        -- change A; B's text is unchanged, but its key changes through the import
        let (_, a41) := (invAbFiles 41).head!
        IO.FS.writeFile (dir / "A.wiz") a41
        let ms2 ← Module.loadAll ["lib", dir]
        let kA2 := invModuleKey ms2 "A"
        let kB2 := invModuleKey ms2 "B"
        check (kA1.fast != kA2.fast) "A's key did not change"
        -- forge B at its *new* transitive key, but with A's old key in the header: the
        -- transitive key check passes and the direct-import check must refuse it
        Cache.writeModuleArtifact (R := ZeroOneMany) tree binary rig kB2 "B"
          #[invEffect "two" (some 999)] #[] #[("A", kA1.fast, kA1.strong)] #[] true #[] true
        let some forged ← Cache.readModuleArtifact (R := ZeroOneMany) tree "B" binary rig kB2
          | throw (IO.userError "the forged B.owiz does not read back")
        check (forged.fits binary kB2 rig) "the fixture does not fit its key"
        check (!forged.importsFit #[("A", kA2.fast, kA2.strong)]) "the import header was not checked"
        let cache1 ← IO.FS.createTempDir
        let stats1 ← IO.mkRef ({} : Cache.RegionCounts)
        let s1 ← invAbRun cache1 tree ({ init with loader := loaderOf ms2 }) rig stats1
        checkEq ["82"] (invLastEval s1)
        let some b2 ← Cache.readModuleArtifact (R := ZeroOneMany) tree "B" binary rig kB2
          | throw (IO.userError "B.owiz was not rewritten")
        check (b2.importsFit #[("A", kA2.fast, kA2.strong)]) "the rewritten header still has the old import key" },
    { name := "a missing or stale .iwiz is a miss, and .iwiz is never authority for elaboration", run := fun _ => do
        let dir ← mkTree (invAbFiles 1)
        let ms ← Module.loadAll ["lib", dir]
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := loaderOf ms }
        let rig := RigTag.tag (R := ZeroOneMany)
        let cache0 ← IO.FS.createTempDir
        let tree ← IO.FS.createTempDir
        let stats0 ← IO.mkRef ({} : Cache.RegionCounts)
        let s0 ← invAbRun cache0 tree init rig stats0
        checkEq ["2"] (invLastEval s0)
        let kA := invModuleKey ms "A"
        let some iw ← Cache.readIwizArtifact tree "A" kA
          | throw (IO.userError "A.iwiz does not read back")
        -- (a stale key, another module's name, or garbage: none of them is served)
        Cache.writeIwizFile (tree / "A.iwiz") ({ iw with key := iw.key + 1 })
        check (← Cache.readIwizArtifact tree "A" kA).isNone "a stale .iwiz was served"
        Cache.writeIwizFile (tree / "A.iwiz") iw
        check (← Cache.readIwizArtifact tree "B" kA).isNone "another module's .iwiz was served"
        IO.FS.writeFile (tree / "A.iwiz") "(iwiz garbage"
        check (← Cache.readIwizArtifact tree "A" kA).isNone "garbage parsed as an .iwiz"
        -- (forged facts: an elaboration with the tree must not learn a `forged` declaration
        -- from the info artifact; it comes from the `.owiz`/text only)
        let forged : Cache.Iwiz :=
          { iw with decls := #[("forged", default, "A")] }
        Cache.writeIwizFile (tree / "A.iwiz") forged
        let cache1 ← IO.FS.createTempDir
        let stats1 ← IO.mkRef ({} : Cache.RegionCounts)
        let s1 ← invAbRun cache1 tree init rig stats1
        check (!s1.globals.contains "forged") "a .iwiz declaration entered the environment"
        checkEq ["2"] (invLastEval s1) },
    { name := "the default writes .owiz/.iwiz beside the sources; wiz symbols reads the .iwiz", run := fun _ => do
        let dir ← mkTree [("A.wiz", "import Prelude\ndef one : Nat := 1\n"),
                          ("main.wiz", "import A\n#term A.one\n")]
        let wiz ← invWiz
        let cache ← IO.FS.createTempDir
        let o ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", cache.toString,
                    "--cache-verify", "off"] }
        check (o.exitCode == 0) s!"check: {o.stderr}"
        for f in ["A.owiz", "A.iwiz", "main.owiz", "main.iwiz"] do
          check (← (dir / f).pathExists) s!"{f} was not written beside the source"
        -- (the consumer's default lookup is the source's sibling `.iwiz`)
        let sym (extra : Array String) := IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["symbols", "A", "-I", dir.toString, "--no-cache"] ++ extra }
        let s ← sym #[]
        check (s.exitCode == 0) s!"symbols: {s.stderr}"
        check ((s.stdout.splitOn "(.iwiz)").length > 1) s!"not served from .iwiz: {s.stdout}"
        check ((s.stdout.splitOn "A.one").length > 1) s!"no A.one: {s.stdout}"
        let j ← sym #["--json"]
        check (j.exitCode == 0) s!"symbols --json: {j.stderr}"
        check ((j.stdout.splitOn "\"name\":\"A.one\"").length > 1) s!"json: {j.stdout}"
        check ((j.stdout.splitOn "\"module\":\"A\"").length > 1) s!"json module: {j.stdout}"
        -- (the second consumer: `wiz doc --iwiz-dir` takes declaration docs from the .iwiz)
        let iwFile := dir / "A.iwiz"
        let some iw0 ← Cache.readIwizFile iwFile | throw (IO.userError "A.iwiz does not read back")
        let iw0 := { iw0 with docs := iw0.docs.map fun (n, d) =>
          if n == "A.one" then (n, { d with doc := some "FROM IWIZ" }) else (n, d) }
        Cache.writeIwizFile iwFile iw0
        let out := dir / "site"
        let d ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["doc", "A", "-o", out.toString, "-I", dir.toString,
                    "--no-highlight"] }
        check (d.exitCode == 0) s!"doc: {d.stderr}"
        let page ← IO.FS.readFile (out / "A.html")
        check ((page.splitOn "FROM IWIZ").length > 1) "the .iwiz doc did not reach the page"
        -- (a stale/missing artifact is a miss: the source is elaborated)
        IO.FS.writeFile (dir / "A.iwiz") "(iwiz garbage"
        let s2 ← sym #[]
        check (s2.exitCode == 0) s!"symbols stale: {s2.stderr}"
        check ((s2.stdout.splitOn "(elaborated)").length > 1) s!"stale .iwiz was served: {s2.stdout}"
        check ((s2.stdout.splitOn "A.one").length > 1) s!"no A.one after fallback: {s2.stdout}" },
    { name := "--no-owiz writes only the .iwiz info artifact; a warm run keeps it that way", run := fun _ => do
        let dir ← mkTree [("A.wiz", "import Prelude\ndef one : Nat := 1\n"),
                          ("main.wiz", "import A\n#term A.one\n")]
        let wiz ← invWiz
        let cache ← IO.FS.createTempDir
        let run (extra : Array String) := IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["check", "main.wiz", "-I", dir.toString, "--cache", cache.toString,
                    "--cache-verify", "off"] ++ extra }
        let o ← run #["--no-owiz"]
        check (o.exitCode == 0) s!"check --no-owiz: {o.stderr}"
        for f in ["A.owiz", "main.owiz"] do
          check (!(← (dir / f).pathExists)) s!"{f} was written with --no-owiz"
        for f in ["A.iwiz", "main.iwiz"] do
          check (← (dir / f).pathExists) s!"{f} was not written with --no-owiz"
        -- (the info consumer still reads the sibling `.iwiz`)
        let sym ← IO.Process.output {
          cmd := wiz, cwd := some dir,
          args := #["symbols", "A", "-I", dir.toString, "--no-cache"] }
        check (sym.exitCode == 0) s!"symbols: {sym.stderr}"
        check ((sym.stdout.splitOn "(.iwiz)").length > 1) s!"not served from .iwiz: {sym.stdout}"
        -- (a warm `--no-owiz` run is served by the text cache, not re-elaborated to write
        -- an `.owiz` it will not write; and no `.owiz` appears)
        let o2 ← run #["--no-owiz"]
        check (o2.exitCode == 0) s!"warm check --no-owiz: {o2.stderr}"
        for f in ["A.owiz", "main.owiz"] do
          check (!(← (dir / f).pathExists)) s!"{f} appeared on a warm --no-owiz run"
        -- (the opt-out is per run: the default still writes both)
        let o3 ← run #[]
        check (o3.exitCode == 0) s!"default check: {o3.stderr}"
        for f in ["A.owiz", "A.iwiz", "main.owiz", "main.iwiz"] do
          check (← (dir / f).pathExists) s!"{f} was not written by the default" },
    /- The CI's last-hit log: a hit appends the served file, so `cache-truncate.py
    --hit-log` can move its mtime forward before evicting. (The atime is not a reliable
    stamp: a noatime mount never updates it.) -/
    { name := "a served entry is recorded in the last-hit log", run := fun _ => do
        let cache ← IO.FS.createTempDir
        let log := cache / "hits.log"
        let store ← Cache.Store.layered (R := ZeroOneMany) (some cache) [] 7
        let key : Cache.Key := { fast := 12345, strong := "last-hit-test" }
        store.put key (invEffect "hit" (some 1))
        let old ← Cache.cacheHitLog.get
        Cache.cacheHitLog.set (some log)
        let got ← store.get key
        Cache.cacheHitLog.set old
        check got.isSome "the cache entry was not served"
        let text ← IO.FS.readFile log
        let lines := text.splitOn "\n" |>.filter (· != "")
        check (lines.length == 1) s!"expected one hit line, got {repr lines}"
        let line := lines.headD ""
        check (line.endsWith ".wizc") s!"the hit line is not a cache entry: {line}"
        check (line.startsWith cache.toString) s!"the hit is not this layer's: {line}" }

  ]

builtin_initialize registerGroup cacheInvariantsGroup

end Tests.Grail
