# touched-plan.nix: one attribute per derivation CI actually evaluates or builds, so
# that a changed `drvPath` is a changed derivation (`scripts/touched-derivations.sh`).
#
# The point is the *shape*, not the packages.  CI does not evaluate `.#selfhost-compiler`;
# it evaluates `(lib.selfhostWith { wiz = …; tests = …; }).compiler`, and
# `lib.towerWith (builtins.storePath …)`.  Those go through `flake.lib`, which a
# `.#X` evaluation never touches: a `lib.*With` call that reads an attribute `packages`
# does not export fails to evaluate here, in seconds, which is what the night's
# `flake.nix:1484`/`:1504` breaks needed (`.#selfhost-compiler` was fine).
#
# Inputs are the *pure* packages, not the lean job's store paths: `drvPath` is what
# this file is for, and a pure derivation evaluates with nothing built or substituted.
# The cached variations (`wizCacheDir`, `withLakeDir`) are named separately so their
# shape is compared too.
#
# `flake` is the checkout the packages come from (`builtins.getFlake "<commit>"`), and
# `epoch` is the commit time every package is built with: the flake's own by default
# (so this file names exactly the drvPaths `nix build .#X` resolves), another commit's
# time when a comparison pins both sides.  The packages are therefore the `outputs` of
# THIS checkout's flake.nix, re-evaluated with that epoch -- not a second set.
#
# Evaluation only.  The selector evaluates it three ways:
#   names:    nix eval --impure --json --expr 'builtins.attrNames (import …)' --apply …
#   drvPaths: … --apply 'set: builtins.mapAttrs (n: v: v.drvPath) set'
#   build:    nix build --impure --expr '(import …)."ATTR"' --no-link
# `scripts/ci.py check-ci-shaped` keeps the `lib-*` rows in step with the `lib.` calls
# in .github/workflows/ci.yml, so a new call site cannot go unselected.
{ flake, system ? builtins.currentSystem
, epoch ? toString flake.lastModified
, ...
}:
let
  # `flake.nix` is an attribute set whose `outputs` is the function.  The epoch is
  # always passed: this branch's `flake.nix` reads it from `args`, and a checkout that
  # predates the argument (`--keep-flake`) throws on it -- caught below, and reported as
  # `__epoch = false`, which the selector treats as "cannot be pinned, so this is not a
  # selection", never as a comparison of two clocks.
  #
  # (`builtins.functionArgs` cannot be asked: on `{ … }@args` it lists only the closed
  # names, so it says `epoch` is absent even where the flake reads it.)
  flakeOutputs = import (flake + "/flake.nix");
  attempt = builtins.tryEval
    (flakeOutputs.outputs { self = flake; nixpkgs = flake.inputs.nixpkgs; inherit epoch; });
  pinned = if attempt.success then attempt.value else { };
  pinned_ok = attempt.success;
  # A side that could not be pinned still needs a package set to be evaluated against
  # (its drvPaths are reported, they are just not comparable).  That is the flake's own
  # outputs, read the ordinary way.
  fallback = if pinned_ok then pinned else flake;
  pkgs = fallback.packages.${system};
  lib = fallback.lib.${system};

  # The derivations of a package set, without nixpkgs: `builtins` has no filterAttrs,
  # and the flake's own nixpkgs is not an output.  `packages` also holds functions
  # (`selfhostProgramWith`), which have no drvPath.
  derivations = attrs:
    builtins.listToAttrs (builtins.concatMap
      (n:
        let v = attrs.${n}; in
        if (v.type or "") == "derivation" then [{ name = "pkg-${n}"; value = v; }] else [ ])
      (builtins.attrNames attrs));

  # The one place CI writes the `lib.*With` calls (ci.yml: `lean`, `wiz`, `packages`).
  seeded = { wiz = pkgs.wiz; tests = pkgs.tests; };
  # A fixed path only names the cached derivation shape; nothing is built here.
  wizCache = "/tmp/wiz-cache";
in
  # `__epoch`: the commit time the packages above were *really* built with -- `false`
  # when this checkout's flake.nix takes no `epoch`, because then the pin above could
  # not arrive and the packages were built at the flake's own clock.  A string is not a
  # derivation, so the selector's filter and its `build` both skip it; the selector
  # compares it to the epoch it asked for and refuses to call the result a selection
  # when they differ (fail closed).
  { __epoch = if pinned_ok then epoch else false; } // derivations pkgs // {
    # `nix build (…lib."$sys".selfhostWith { wiz = …; tests = …; }).compiler`
    "lib-selfhostWith-compiler" = (lib.selfhostWith seeded).compiler;
    # the cached variant: `wizCacheDir` changes the derivation's build phase
    "lib-selfhostWith-cache" =
      (lib.selfhostWith (seeded // { wizCacheDir = wizCache; })).compiler;
    # `nix build (…lib."$sys".towerWith (builtins.storePath <wiz>))`
    "lib-towerWith-wiz" = lib.towerWith pkgs.wiz;
    # `lib.webWithCache`: the four web packages the `wiz` job builds.
    "lib-webWithCache-wiz-web" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = wizCache; }).wiz-web;
    "lib-webWithCache-wiz-playground" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = wizCache; }).wiz-playground;
    "lib-webWithCache-wiz-playground-ui" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = wizCache; }).wiz-playground-ui;
    "lib-webWithCache-wiz-source-ui" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = wizCache; }).wiz-source-ui;
    # scripts/cache-build.sh: the packages built against a read-write `.lake` directory
    "lib-withLakeDir-wiz" = (lib.withLakeDir "/tmp/wiz-lake-cache").wiz;
    "lib-withLakeDir-tests" = (lib.withLakeDir "/tmp/wiz-lake-cache").tests;
  }
