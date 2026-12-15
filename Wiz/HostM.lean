import Wiz.Elab.Command
/-!
# The Lean host's implementation of `lib/Elab.wiz`

The implementation lives in `Wiz/Elab/Command.lean` (namespace `Wiz.HostM`) so the
command elaborator can run `Elab.HostM` actions (the `test` DSL's expectation handlers)
and so the host state is the elaborator state itself. This module keeps the import path
used by the formatter and the tests; `lib/Elab.wiz` is the contract.
-/
