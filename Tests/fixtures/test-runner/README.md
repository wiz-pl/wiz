# The `Test` DSL fixtures

A test file is a normal Wiz file: `import Test`, `set_option test.runner true`, then
`test … end` blocks and `#expect` commands (see `lib/Test.wiz` and `docs/dsls.md`,
"The test DSL"). With the option on, the frontend runs each registered case and prints
one stable line per case plus a summary; a failed case is an error (`test-failure`,
exit 1).

* `passing.wiz` — two block cases (a `#check` body, an output expectation), one
  `impl wiz` case the host skips, and three expectation cases (`#expect`, the
  `#eval_expecting` alias with the command first, and a `String` output whose `Repr` is
  quoted); exit 0, summary `5 passed, 0 failed, 1 skipped`.
* `mixed.wiz` — one passing block case, one whose `expect failure` holds no error, one
  passing `#expect` and one failing `#expect`; exit 1, summary
  `2 passed, 2 failed, 0 skipped`.
* `forced.wiz` — no `set_option` line: the runner sets it with
  `--set-option test.runner=true`; two passing cases with the flag, no runner output
  without it.

Run them from the repository root with the built host:

    .lake/build/bin/wiz check Tests/fixtures/test-runner/passing.wiz
    .lake/build/bin/wiz check Tests/fixtures/test-runner/mixed.wiz
    .lake/build/bin/wiz check --set-option test.runner=true Tests/fixtures/test-runner/forced.wiz

The out-of-process runner (`tools/test-runner.wiz`, built with `wiz build`) walks a
directory for `*.wiz` files importing `Test`, sets `test.runner=true` per file for the
host, applies a `timeout`, and reports one line per file plus `--jsonl` records per
case:

    .lake/build/bin/wiz build tools/test-runner.wiz -o .lake/build/bin/wiz-test
    .lake/build/bin/wiz-test --lean .lake/build/bin/wiz --impl lean \
        Tests/fixtures/test-runner/passing.wiz Tests/fixtures/test-runner/forced.wiz
    .lake/build/bin/wiz-test --lean .lake/build/bin/wiz --impl lean --jsonl Tests/fixtures/test-runner

`--impl wiz|both` runs the self-hosted compiler (`--wiz PATH`); it reports the DSL's
current selfhost gap as an error, not a pass. The `impl wiz` case under `passing.wiz`
is skipped by the Lean host and says so; the self-hosted compiler does not run the
test DSL yet (`docs/dsls.md`).
