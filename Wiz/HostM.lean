import Wiz.Elab.Command
/-!
# The Lean host's implementation of `lib/Elab.wiz`

The implementation lives in `Wiz/Elab/Command.lean` (namespace `Wiz.HostM`) so the
command elaborator can run `Elab.HostM` actions (the `test` DSL's expectation handlers)
and so the host state is a `HostEnv`: a persistent `CommandEnv` snapshot plus the
continuation-local metavariable and request state, kept separate from `CommandState` so
HostM terms/metavariables do not linger unless stored in a declaration. The typed-witness
values are opaque host references (`RVal.host`), so there is no handle table to thread
through the run. This module keeps the import path used by the formatter and the tests;
`lib/Elab.wiz` is the contract.
-/
