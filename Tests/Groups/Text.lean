import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- `lib/Text.wiz` (stage 9j): pure, so `#eval` runs it; and the same compiled. -/
def textGroup : Group where
  name := "text"
  exercise := "Stage 9j"
  parallel := true
  cases := [
    -- two modules that declare one name are an error at import: the libraries that had
    -- copies of Text's functions use Text's
    { name := "Text imports together with Json, Deriving, Hoare, Hdl.Core and Functor", run := fun _ => do
        for m in ["Json", "Deriving", "Hoare", "Hdl.Core", "Functor"] do
          okLibs s!"import Text\nimport {m}\n#term Text.Nat.repr 120" ["\"120\""]
          okLibs s!"import {m}\nimport Text\n#term Text.String.eq \"ab\" \"ab\"" [".true"]
        okLibs ("import Json\nimport Deriving\nimport Hoare\nimport Hdl.Core\nimport Functor\nimport Text\n" ++
          "#eval Text.List.reverse (.cons 1 (.cons 2 .nil))\n#term Text.String.beq \"a\" \"b\"")
          ["[2, 1]", ".false"] },
    { name := "split, join, trim, replace, prefixes, numbers (#eval)", run := fun _ =>
        okLibs ("import Text\n#term Text.String.splitOn \"a,b,,c\" \",\"\n#term Text.String.splitOn \"a::b::\" \"::\"\n" ++
          "#term Text.String.splitOn \"abc\" \"\"\n#term Text.String.intercalate \", \" (.cons \"a\" (.cons \"b\" .nil))\n" ++
          "#term Text.String.trim \"  hi there \\n\"\n#term Text.String.replace \"it's\" \"'\" \"'\\\\''\"\n" ++
          "#term Text.String.stripPrefix \"refs/tags/v1\" \"refs/tags/\"\n#term Text.String.stripSuffix \"v1^{}\" \"^{}\"\n" ++
          "#term Text.String.endsWith \"abc\" \"bc\"\n#term Text.String.contains \"hello world\" \"o w\"\n" ++
          "#term Text.String.parseNat \"1203\"\n#term Text.String.parseNat \"12a\"\n#term Text.Nat.repr 1234567890123\n" ++
          "#term Text.String.lt \"abc\" \"abd\"\n#term Text.String.dropEnd 3 \"abcdef\"\n" ++
          "#term Text.String.lookup \"b\" (.cons (\"a\", 1) (.cons (\"b\", 2) .nil))\n")
          [".cons \"a\" (.cons \"b\" (.cons \"\" (.cons \"c\" .nil)))", ".cons \"a\" (.cons \"b\" (.cons \"\" .nil))",
           ".cons \"abc\" .nil", "\"a, b\"", "\"hi there\"", "\"it'\\\\''s\"", ".some \"v1\"", ".some \"v1\"",
           ".true", ".true", ".some 1203", ".none", "\"1234567890123\"", ".true", "\"abc\"", ".some 2"] },
    { name := "compiled: long strings stay linear", run := fun _ =>
        -- 200000 characters split, joined and trimmed: quadratic code would not finish
        ioRun ("import IO\nimport Text\ndef build : Nat → List Char → List Char\n  | .zero, acc => acc\n" ++
          "  | .succ n, acc => build n (.cons (Char.mk 97) (.cons (Char.mk 44) acc))\n" ++
          "def main : IO Unit := do\n  let s := Text.String.ofChars (build 100000 .nil);\n" ++
          "  let parts := Text.String.splitOn s \",\";\n  IO.println (IO.Nat.toString (List.length parts));\n" ++
          "  IO.println (IO.Nat.toString (Text.String.length (Text.String.intercalate \";\" parts)));\n" ++
          "  IO.println (IO.Nat.toString (Text.String.length (Text.String.trim (Text.String.replace s \",\" \"  \"))))")
          "100001\n200000\n299998\n" }
  ]

builtin_initialize registerGroup textGroup

end Tests.Elab
