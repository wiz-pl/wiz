# ci-shaped.nix: one attribute per derivation CI actually evaluates or builds, so
# that a changed `drvPath` is a changed derivation (`scripts/touched-derivations.sh`).
#
# The point is the *shape*, not the packages.  CI does not evaluate `.#selfhost-compiler`;
# it evaluates `(lib.selfhostWith { wiz = …; tests = …; }).compiler`, and
# `lib.towerWith (builtins.storePath …)`.  Those go through `flake.lib`, which a
# `.#X` evaluation never touches: a `lib.*With` call that reads an attribute `packages`
# does not export fails to evaluate here, in seconds, which is what the night's
# `flake.nix:1484`/`:1504` breaks needed (`.#selfhost-compiler` was fine).
#
# Inputs are the *pure* packages, not the lean job's store paths: `drvPath` is what this
# file is for, and a pure derivation evaluates with nothing built or substituted. The
# cached variations (`wizCacheDir`) are named separately so a change to the wrapper is
# visible too.
#
# Evaluation only.  The selector evaluates it three ways:
#   names:    nix eval --impure --json --expr 'builtins.attrNames (import …)' --apply …
#   drvPaths: … --apply 'set: builtins.mapAttrs (n: v: v.drvPath) set'
#   build:    nix build --impure --expr '(import …)."ATTR"' --no-link
# `scripts/ci.py check-ci-shaped` keeps the `lib-*` rows in step with the `lib.` calls
# in .github/workflows/ci.yml, so a new call site cannot go unselected.
{ flake, system ? builtins.currentSystem, ... }:
let
  pkgs = flake.packages.${system};
  lib = flake.lib.${system};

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
in
  derivations pkgs // {
    # `nix build (…lib."$sys".selfhostWith { wiz = …; tests = …; }).compiler`
    "lib-selfhostWith-compiler" = (lib.selfhostWith seeded).compiler;
    # the cached variant: `wizCacheDir` changes the derivation's build phase
    "lib-selfhostWith-cache" =
      (lib.selfhostWith (seeded // { wizCacheDir = "/tmp/wiz-cache"; })).compiler;
    # `nix build (…lib."$sys".towerWith (builtins.storePath <wiz>))`
    "lib-towerWith-wiz" = lib.towerWith pkgs.wiz;
    # `nix build --expr (…lib."$sys".pagesWith (builtins.storePath <wiz>)).<attr>` -- the
    # `docs` job's seeded chain (ci.yml, the pull_request branch of "The site and the
    # source reader"): the API pages, the site chrome over them, the reader bundle and
    # the CLI it links. `docs-site`'s closure carries the web bundle and the landing
    # module the wasm job publishes; `docs-lib` carries the manual.
    "lib-pagesWith-docs-lib" = (lib.pagesWith pkgs.wiz).docs-lib;
    "lib-pagesWith-docs-site" = (lib.pagesWith pkgs.wiz).docs-site;
    "lib-pagesWith-pages" = (lib.pagesWith pkgs.wiz).pages;
    "lib-pagesWith-scry" = (lib.pagesWith pkgs.wiz).scry;
    # `nix eval --expr (…lib."$sys".webWith (builtins.storePath <wiz>)).<attr>.drvPath`
    # -- the `wiz` job's seeded-wiz guard inspects this pure shape: with `wizCacheDir`
    # the compiler sits inside a generated `exec` wrapper and is not a direct input.
    "lib-webWith-wiz-web" = (lib.webWith pkgs.wiz).wiz-web;
    "lib-webWith-wiz-playground" = (lib.webWith pkgs.wiz).wiz-playground;
    "lib-webWith-wiz-playground-ui" = (lib.webWith pkgs.wiz).wiz-playground-ui;
    "lib-webWith-wiz-source-ui" = (lib.webWith pkgs.wiz).wiz-source-ui;
    "lib-webWith-wiz-landing-ui" = (lib.webWith pkgs.wiz).wiz-landing-ui;
    # `nix build --expr (…lib."$sys".webWithCache { wizPkg; wizCacheDir; }).<attr>` - the
    # four web packages the `wiz` job builds. Without these rows the touched-derivations
    # selector never inspects them, so a change that would rebuild a web package could be
    # skipped.
    # the cached variants (the `wiz` job's PR path)
    "lib-webWithCache-wiz-web" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = "/tmp/wiz-cache"; }).wiz-web;
    "lib-webWithCache-wiz-playground" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = "/tmp/wiz-cache"; }).wiz-playground;
    "lib-webWithCache-wiz-playground-ui" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = "/tmp/wiz-cache"; }).wiz-playground-ui;
    "lib-webWithCache-wiz-source-ui" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = "/tmp/wiz-cache"; }).wiz-source-ui;
    "lib-webWithCache-wiz-landing-ui" =
      (lib.webWithCache { wizPkg = pkgs.wiz; wizCacheDir = "/tmp/wiz-cache"; }).wiz-landing-ui;
    # scripts/cache-build.sh: the packages built against a read-write `.lake` directory
    "lib-withLakeDir-wiz" = (lib.withLakeDir "/tmp/wiz-lake-cache").wiz;
    "lib-withLakeDir-tests" = (lib.withLakeDir "/tmp/wiz-lake-cache").tests;
  }
