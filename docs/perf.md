# Performance and complexity

A millisecond bound does not catch a complexity regression: a quadratic
implementation passes it on small inputs. The nightly `perf` workflow
(`.github/workflows/perf.yml`) therefore measures the *shape* of the six
workloads below and gates their ratios.

The report is a job summary and a `perf-report` artifact, **never a commit**:
a run measures one commit, and a checked-in table would claim yesterday's
numbers are today's. This page describes the workloads, the rules and how to
run them; it has no numbers.

## The six workloads

| workload | what | number |
|---|---|---|
| `cx-structure` | a structure with `n` fields, elaborated | `t(2n)/t(n)` |
| `cx-inductive` | an inductive with `n` constructors | `t(2n)/t(n)` |
| `cx-match` | a `match` with `n` columns | `t(2n)/t(n)` |
| `scry-scale` | `scry taint` on the vendored 3.9 MB tree-sitter-c `parser.c` | absolute |
| `wiz-doc` | `wiz doc` on one library module | absolute |
| `trust-ledger` | `scripts/trust-ledger.sh --lib-only`, the `native` group's walk | absolute |

The three size sweeps are the ones measured in
`reviews/2026-11-18-complexity-patterns.md` §A.1. Their inputs are generated
from `n` by the script, never checked in. Each is timed at `n` and `2n`, best
of three, with the start-up floor (a one-definition file) subtracted from both
sizes — a ~1 s process start otherwise hides a 2× ratio at small `n`. This is
the same subtraction `Tests.checkScaling` uses.

## Rules and gates

A ratio workload has two numbers:

* the **rule** — 3× per doubling is linear; 6× is `n log n`;
* the **ceiling** — the gate: a ratchet on today's measured shape, with headroom.

A row is *red* in the report when it is over its rule. The gate **fails** only
when a row is over its ceiling. The distinction is deliberate: the three `cx`
workloads were measured superlinear on 2026-11-18, so the report says so every
night, while the gate catches a further regression instead of failing on a
known bug. When one is fixed, lower its ceiling to its rule in
`scripts/perf-report.py` (`RATIO_WORKLOADS`).

## Running it

The toolchain is not built by the script. Point it at a build of the revision
under test (the nightly uses the Nix store paths; a local checkout can use
`.lake/build/bin/`):

```sh
python3 scripts/perf-report.py                 # the table on stdout
python3 scripts/perf-report.py --check         # exit 1 if a gate fails
python3 scripts/perf-report.py --json bench-out/perf.json \
  --markdown "$GITHUB_STEP_SUMMARY"            # machine data + CI summary
```

`--out docs/perf.md` writes a generated page locally; do not commit it (the
numbers belong to the run). `--runs` and `--timeout` override the repetitions
and per-command timeout; `--wiz`, `--grail`, `--tests` and `--scry` choose the
executables (defaults: `$WIZ`/`.lake/build/bin/wiz`, `$GRAIL`, `$TESTS_BIN`,
`scry/.grail/bin/scry`).

## The nightly

`perf.yml` runs on `master` once a night (after `bench.yml`) and from "Run
workflow"; never on a pull request, because it needs an idle self-hosted runner
(`WIZ_RUNNER_HEAVY`, the same preflight as `bench.yml`). It substitutes `.#wiz`
and `.#tests`, builds `scry`, and takes about 6 minutes of measurement. The
three size sweeps hold their input in one process; the cap is 8 GiB
(`WIZ_PERF_MEM_GIB`), with the largest measured sweep at 469 MiB.

The report row for a workload is its ratio or time, its rule and ceiling, and
the gate's verdict. A ratio over the rule is red; a ratio over the ceiling, or
a one-size workload over its budget, fails `--check`.
