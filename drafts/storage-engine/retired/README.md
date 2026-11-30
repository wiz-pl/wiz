# Retired storage-engine drafts (quarantine)

These files are kept for their design prose and measurements, not as build inputs. No
target imports them: the package roots are `lib/` and `scry/src/`, and the `drafts/`
trees are only read by the shell harnesses that used to live here.

What was retired, and why:

* `QuireDurable.wiz` — slice 2's whole-chain writer (format 2 with its own meta slot,
  free list reserved but unimplemented, registry). Every commit rewrites the record
  chain, so an append is `O(nodes)` pages. `Scry.Quire` writes the same records with a
  constant-page COW commit and is now the only writer.
* `QuireCompact.wiz` — the two-file compactor for that writer; `Quire.compactQ` is the
  one compactor now.
* `Multiproc.wiz`, `MultiprocTest.wiz`, `DurableTest.wiz`, `CompactTest.wiz`,
  `CompactPure.wiz`, `RegistryTest.wiz`, `CompatSeed.wiz`, `CompatRead.wiz`,
  `CrashHarness.wiz`, `BeforeBench.wiz` and the shell harnesses (`test-durable.sh`,
  `test-compact.sh`, `test-registry.sh`, `test-multiproc.sh`, `crash-matrix.sh`,
  `crash_shim.c`) — they imported the retired writer.
* `scry-quire/` — the 2026-11-19 workflow-store prototype (stage 0). The real store is
  the Quire index + `finding.json` body in `scry/src/Scry/WorkflowCmd.wiz`; see
  `wiz-notes/scry-quire.md` §5.

`Multiproc.wiz`'s lock boundary (shared meta handshake, exclusive commit section,
validation inside the lock, compaction offline) is implemented in `lib/Scry/Quire.wiz`;
`QuireTest.wiz`'s `multiprocCheck` is the test.
