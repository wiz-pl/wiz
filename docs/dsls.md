# DSLs in Wiz

Wiz's surface syntax is extensible (stage 6: `syntax`, `notation`, `macro_rules`,
procedural macros; 13j keyword scopes; 13m `local`; 11r printing), and several libraries
use that to embed a language of their own. This page is the overview: which DSLs exist,
how to enter each, the symbols they take, how they print and report errors, and the
conventions a new one follows. Details are in the stage sections cited.

## The DSLs

| DSL | `import` | entered by | notation | details |
|---|---|---|---|---|
| core notation | (Prelude) | always | `+ - * / %`, `-x`, `\|>`, `if … then … else`, `&&`, `\|\|`, `!`, `do`, `[a, b]`, `++` | 6b, 13c, 13k, 13l |
| logic | `Logic` | import | `∧ ∨ ¬ ↔ ∃` (ASCII `/\ \/ <-> exists`) | 13e, 24a |
| functors | `Functor` | import | `<$> <*>` | 13d |
| tactics | (Prelude) | `by` | `intro`, `exact`, `apply`, `rw`, `unfold` … | 6c–6f |
| separation logic | `HProp`, `Hoare` | import | `⊢ ↦ ⋆ −∗`, `⌜P⌝`, `∃ʰ x, H`, `⦃P⦄ c ⦃r, Q⦄` | 24b–c, 24e |
| x-tactics | `HoareTactics` | `by` | `xsimpl xpull xwp xstep xval xseq xapp xchange xunfold xgo` | 24d |
| Feral (Rust-like) | `Feral` | `feral … end`, `#lower feral … end`, `#unchecked feral … end` | its own grammar (keyword scope `feral_kw`) | 22j |
| HDL | `Hdl.Core` | import | `Hdl.Core`: none (combinators `Hw.add`, `Hw.mux`, `Circuit.mk` …); `Hdl.Pipe`: `\|>>` `***` `&>` | libraries.md, H14 |
| optics | `Optic` | import | none (the target of Feral's lowering) | libraries.md |
| tests | `Test` | `test … expect (handler) … end`, `#expect (handler) <command>` | none (a block command; no word is reserved) | this page, "The test DSL" |

**Entering a DSL.** `open` (13t) scopes names, not notation: a library's notation is on
from its `import` to the end of the file, whether or not a namespace is open. A language
with a grammar of its own is a block command
(`feral … end`) whose categories share one *keyword scope* (13j), so its words (`fn`,
`mut`, `while` …) are keywords inside the block and ordinary identifiers outside it. The
block's entry word (`feral`) is the one word it reserves everywhere.

## The test DSL (`Test`)

`import Test` adds a block command for tests of a Wiz file itself:

```
import Test
set_option test.runner true

test "a definition and its #check" impl lean timeout 100s expect (Test.expectSuccess)
  def twice (n : Nat) : Nat := n + n
  #check twice
end

#expect (Test.expectOutput "42")
#eval 40 + 2
```

`test` is a command syntax rule with a `command*` body (the shape of `command.mutual`,
`Wiz/Parser/Builtin.lean`), and a `macro_rules` rule quotes the body into the
registration command `_test_begin`. The primitive captures the body's messages
(severity, text, code, rendered form) and the declarations it added into a
`Test.Output`, and calls the expectation term — a Wiz function
`Test.Output → Elab.HostM Test.Result`, written with the combinators in `lib/Test.wiz`
(`Test.expectSuccess`, `Test.expectFailure`, `Test.expectFailureText "fragment"`,
`Test.expectOutput "text"`) or as a lambda. The handler is elaborated in the full
environment after the block, so it can name the block's declarations; further
environment inspection uses the existing `Elab.HostM` query interface (`lookup`,
`option`, …), not a represented environment value. The body is **not** elaborated
where it was written. With `set_option test.runner true` the frontend runs each body in
a captured scope, applies its expectation, and prints one stable line per case plus a
summary:

    test passed: "a passing case" (impl both)
    test failed: "a failing expectation" (impl both): expected failure, got no error
    test skipped: "a wiz case" (impl wiz)
    test summary: 2 passed, 1 failed, 0 skipped

`#expect (<handler>)` is the same primitive for the single command that follows it —
any command (`#eval`, `#check`, `#reduce`, a `def`, …). `#eval_expecting <command> =>
(<handler>)` is the same with the command first.

A failed case is an error (`test-failure`, exit 1). With the option off the body is
ordinary code of the file, so a test file is still a normal `.wiz` file.

`impl lean|wiz|both` names the implementation: the Lean-hosted `wiz` runs `lean` and
`both` and skips (with a line) a case for the other one; the self-hosted compiler is
`wiz`, so `both` is the same file checked by both toolchains, not a second executor. `timeout N s` is recorded for an
out-of-process driver; the in-process check is bounded by the checker itself.

No word is reserved by the import: the block rule is a `test_block` category wrapped by
a thin `command` rule, and a declared category's words are `nonReserved` (only `term`
and `command` reserve), so `test` stays an ordinary identifier (`def test : Nat := 1`
works) and the option words (`impl`, `expect`, `expecting`, `timeout`) are ordinary
identifiers too. `#expect (Test.expectOutput "42")` takes the command as its second
item, so the two lines are one command. `#eval_expecting` needs the `=>` before the
handler because the command's last term is greedy (`2 "42"` is an application).
`#eval` prints a `String` through its `Repr` instance, quoted: `#eval "as" ++ "df"`
prints `"asdf"`, so that expectation is written
`#expect (Test.expectOutput "\"asdf\"")`.

`wiz fmt` does not know the block is one (a user rule), so it joins the closing `end` to
the last body command (`#check twice end`). That re-parses the same way; the fixtures are
kept in the formatter's output so `wiz fmt --check` passes.

The option can be set from the command line, without editing the file:
`wiz check --set-option test.runner=true FILE` (repeatable; the value is parsed by the
option's declared kind and wins over the file's `set_option`, so a mistyped value is
reported at the `register_option`). `tools/test-runner.wiz` is the out-of-process
runner: it walks a directory for `*.wiz` files importing `Test`, sets the option per
file, runs the host (or the self-hosted compiler with `--wiz PATH`), adds `-I DIR` for
each comma-separated root in `--include DIRS`, applies `--timeout SECS`, and reports
one line per file plus `--jsonl` records per case. It
exits 1 on a failed case, a timeout, or a file that ran no cases. Build it with
`wiz build tools/test-runner.wiz -o .lake/build/bin/wiz-test`.

Both toolchains implement the runner: the Lean host interprets the handler through
`Elab.HostM`, and the self-hosted frontend (`selfhost/TestDsl.wiz`) captures the body's
messages and declarations, evaluates the handler in its kernel evaluator, and prints the
same result lines and summary. The host skips `impl wiz` cases with the `test skipped:`
line; the self-hosted compiler skips `impl lean` cases the same way.

## Symbols and precedence

One meaning per symbol across the libraries. The levels (higher binds tighter):

| level | symbols | library |
|---|---|---|
| 10 | `\|>` | Prelude |
| 15 | `⊢` (entailment of heap predicates) | HProp |
| 20 | `↔` `<->` | Logic |
| 20 | `\|>>` | Hdl.Pipe |
| 30 | `***` `&>` | Hdl.Pipe |
| 30 | `∨` `\/` `\|\|` | Logic, Prelude |
| 35 | `∧` `/\` `&&` | Logic, Prelude |
| 52 | `−∗` | HProp |
| 55 | `⋆` | HProp |
| 60 | `↦` | HProp |
| 65 | `+` `-` | Prelude |
| 67 | `++` | Prelude |
| 70 | `*` `/` `%` | Prelude |
| 75 | `-x` | Prelude |
| 100 | `<$>`; `<*>` is 60 | Functor |
| max | `!` `¬` `[…]`, `⌜P⌝`, `⦃P⦄ c ⦃r, Q⦄` | Prelude, Logic, HProp, Hoare |
| lead (extends right) | `∃ x, P`, `∃ʰ x, H`, `if`, `fun` | Logic, HProp, Prelude |

Words reserved by an import: `exists` (Logic, as in Lean) and `feral` (Feral). Using one
as a name is an error that says which syntax reserved it:
`expected identifier ('exists' is a keyword: the notation `exists …, …` of module Logic)`.

Notation a library uses only in its own implementation is `local` (13m), so importers
neither see it nor print with it (List.cons as `∷` in HoareTactics, Feral's `+++`, `⊕`,
`▸`). A library's public operator stays public: `Hdl.Core`'s `<+>` (`String.append`) is
used by `Hdl.Prim`, `Hdl.Xdc`, `Hdl.Xilinx7`, `Hdl.Sim` and the HDL examples.

## Printing

Terms print in the notation they were written with (11r): `#check`, `#eval`, messages,
hovers, the infoview's goals, and (24e) `trace_state` and tactic messages, so an x-tactic
that gets stuck shows `⊢ (l ↦ 1 ⊢ l ↦ 2)` (a target that shows a `⊢` of its own is put in
parentheses, so it isn't read as the goal's) and a
specification reads `⦃p ↦ a ⋆ q ↦ b⦄ Prog.swap p q ⦃_, p ↦ b ⋆ q ↦ a⦄`. Infix and `notation` rules whose template is a constant
applied to the rule's variables print automatically; binder notation (`∃ x, P`) and
macros declare an `app_unexpander`. When a constant has several notations, the one
declared last prints, so ASCII spellings are declared first. `set_option pp.notation
false` (or `--pp-all`) turns it off.

Feral prints as the Wiz it lowers to: goals about a Feral function are goals about its
lowering (`#lower feral … end` shows it).

## Errors

Errors point at the DSL source: a macro's template splices the user's own syntax, so a
type error inside `if c then a else b` or `[1, "y"]` is at the offending piece, and a
command macro reports at the node it names (`Syntax.errorAt path`, 22j). Messages say
what the DSL expects: `if n then …` at `n : Nat` is
`the value matched has type Nat, which has no constructor .true (…); the condition of
`if`, `&&` and `||` is a Bool`; Feral's front end reports in Feral's terms (`type
mismatch: expected Bool, found Word.U64`, E0499 …); an x-tactic's failure starts with its name
(`xsimpl: …`).

## Writing a DSL: the conventions

1. **A module** `lib/<Dsl>.wiz` whose header comment says how to enter it, lists its
   notation (symbol, meaning, precedence, ASCII spelling) and gives an example.
2. **Entering**: notation by import; a language with its own grammar by one block
   command, with every category in one keyword scope:
   `declare_syntax_cat mydsl_expr (keywords := mydsl_kw)`.
   Categories are independent grammars: a DSL that wants function application writes the
   juxtaposition rule itself, exactly as Feral does —
   `syntax:lead (name := app) mydsl_expr:max (colGt mydsl_expr:max)+ : mydsl_expr`.
   The same notation (even the same explicit kind name) may be declared in several
   categories; the enclosing syntax selects the category, so there is no global conflict.
   `colGt`/precedence are what bound the arguments.
3. **Scoping**: what users write is exported, helpers are `local`. A new symbol must not
   already mean something else in lib/ (the table above) or something well known
   elsewhere. Export one spelling per constant (plus an ASCII one, declared first).
4. **Precedence** from the table above.
5. **Printing**: every exported notation prints as itself; add an `app_unexpander` where
   it isn't automatic, and a test with `#check`.
6. **Errors** at the DSL source and in DSL terms: splice the user's syntax rather than
   rebuild it, use `Syntax.errorAt` in command macros, prefix a DSL's own errors with the
   construct (`xsimpl:`).
7. **Docs**: the module header, a row here, the stage section.
8. **Tests** in the DSL's test group: a use, its printing, an error at a DSL position, and
   (block DSLs) that its words stay identifiers outside.

There is no `dsl` declaration command: each part above is already one command, and the
grammar tools (go to definition, hovers, the printer) read those commands directly.
The rules came from an audit of the DSLs in `lib/` in November 2026.
