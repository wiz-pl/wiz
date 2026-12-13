# Installing Wiz

Wiz runs on **x86_64 Linux** (glibc 2.27 or later). A toolchain is `wiz` (the checker,
compiler and language server), `grail` (the build tool), the standard library, the
editor plugin and, in a release, a C compiler with GMP and the Boehm collector, so
`wiz build` needs nothing else from the system.

There are three ways to get one:

* **tower**, the toolchain manager (like elan or rustup), from a release tarball. You
  don't need Nix or Lean for this, and it is the way to go if you just want to write Wiz.
* **Nix**: `nix run` the flake, or install tower from it.
* **From source**: a checkout and `lake build` ([building.md](building.md)).

Once you have one: [your first project](#a-first-project-with-grail),
[editor setup](#editors), then [the language tour](tour.md).

## tower

### Install it

```sh
curl -sSfL -o tower-init.sh https://raw.githubusercontent.com/badly-drawn-wizards/wiz/master/scripts/tower-init.sh
echo 'ad9c3a25a846f0316947e1529799dce9c6eccd4bd57fc8c7440a9e3ec371133c  tower-init.sh' | sha256sum -c -
sh tower-init.sh
export PATH="$HOME/.tower/bin:$PATH"      # put this in your shell's profile
```

The hash pins the installer itself: a download that does not match it is not run (when
the script changes, this documentation changes with it). The script needs `curl`, `tar`,
`sha256sum` and `git`. It downloads the release tarball of the `nightly` channel and
refuses to unpack it unless its `.sha256` is present and matches, then copies `tower` to
`~/.tower/bin`, writes the **shims** `wiz` and `grail` next to it, and makes `nightly`
your default toolchain. For a release instead, `sh tower-init.sh v0.1.0` (the release
notes carry the same command with that tag's hash).

You can do the same by hand:

```sh
curl -sSfLO https://github.com/wiz-pl/wiz/releases/download/nightly/wiz-x86_64-linux.tar.gz
tar -xzf wiz-x86_64-linux.tar.gz
wiz-x86_64-linux/bin/tower self install   # tower and the shims in ~/.tower/bin
tower default nightly
```

The unpacked `wiz-x86_64-linux/bin/` works by itself too, without tower.

**With Nix**, tower and the shims come as one package:

```sh
nix profile install github:wiz-pl/wiz#tower
tower set source release                  # see "Where toolchains come from" below
tower default nightly
```

Check what you have:

```sh
tower show            # the toolchain for this directory, and why
tower toolchain list  # what is installed
tower which wiz       # the real binary behind the shim
```

### Toolchains: channels and pins

A **spec** names a toolchain:

| spec | is |
|---|---|
| `nightly` | the newest master commit whose CI passed (the tag `nightly`) |
| `stable` | the highest release tag `vX.Y.Z` (once there is one) |
| `v0.1.0` | that release |
| `master@<sha>` | that master commit: a **pinned snapshot** |
| `keep/<name>` | a commit someone kept on purpose (below) |

`nightly` moves: `tower update` installs its new commit when there is one. A pin never
moves, so a project that has to build the same way next month should pin. Every push to
master publishes a release tarball of that commit (a *snapshot*). The newest 20 are
kept, plus those of every `v*`, `keep/…` and `nightly` tag, so a pin to an arbitrary
old commit eventually stops being installable from a release. To keep one, push a tag
`keep/<name>` at it (see [stages/26-tower.md](stages/26-tower.md), 26g).

**Per project**, a file named `wiz-toolchain` at the project's root holds one spec:

```sh
echo 'master@6ec079f7f40b83119f0368ae8965678b7afe0eac' > wiz-toolchain
wiz check Main.wiz        # installs that toolchain the first time, then uses it
tower show                # master@6ec0…  from /path/to/project/wiz-toolchain
```

The shims look for the file walking up from the current directory, so `wiz`, `grail`
and the editor's language server all use the project's toolchain. Which toolchain runs,
first match wins:

1. a `+SPEC` first argument: `wiz +v0.1.0 check Main.wiz`;
2. walking up from the current directory, an override (`tower override set SPEC [DIR]`)
   or a `wiz-toolchain` file;
3. the default (`tower default SPEC`).

### Where toolchains come from

`tower set source auto|nix|release|source` picks where a toolchain is installed from:
**release** downloads the tarball (and verifies its checksum), **nix** builds the flake
at that commit, **source** clones and runs `lake build` (it needs elan). The default,
`auto`, tries nix when `nix` is on `PATH`, then the release, then the source.

With Nix on your `PATH` that means `auto` asks Nix first. Nix builds a channel at the tip
of its branch (`nightly` is then master's newest commit, not the tag), and unless your
Nix user is trusted and the cache `badlydrawnwizards` is configured (below), that build
runs on your machine and takes a while. If you just want the binaries, run
`tower set source release` once.

### No system compiler needed

A release toolchain ships its own C toolchain in `share/wiz/cc/`: Lean's clang and
`ld.lld`, a glibc 2.27 sysroot, and static GMP and Boehm GC. `wiz build`, `wiz run` and
`grail build` use it by default, so you don't need `gcc`, `libgmp-dev` or anything else
installed. Programs you build need only glibc 2.27 or later to run. To use another
compiler, pass the flags (`wiz build --cc gcc …`) or set them for every toolchain
(`tower set cc gcc`).

## Nix

```sh
nix run github:wiz-pl/wiz -- check hello.wiz      # wiz
nix run github:wiz-pl/wiz#grail -- build          # grail
nix run github:wiz-pl/wiz#nvim-wiz -- hello.wiz   # Neovim with wiz.nvim
```

Pin a revision the usual way (`github:wiz-pl/wiz/v0.1.0`, or a commit). The
packages are `wiz` (the default, with `grail`), `tower`, `wiz-nvim` (the plugin as a
Neovim plugin derivation) and `nvim-wiz` (a Neovim with only the plugin, to try it).
Nix's packages pass the C compiler, GMP and the collector from nixpkgs as flags, so
they have no bundled compiler and need none.

**The binary cache.** CI pushes every build to the Cachix cache `badlydrawnwizards`.
Without it, Nix builds Wiz from source. As a trusted Nix user, `cachix use
badlydrawnwizards`. Otherwise, add it to `/etc/nix/nix.conf` (or your NixOS
configuration), because an untrusted user's `--option extra-substituters` is ignored:

```
extra-substituters = https://badlydrawnwizards.cachix.org
extra-trusted-public-keys = badlydrawnwizards.cachix.org-1:TxG+RHY8RMC/AXc0LJbYtYm9LW/XRjfQwgz+EEaAjBI=
```

## A first project with grail

A single file needs no project:

```sh
mkdir hello && cd hello
cat > Main.wiz <<'EOF'
import IO
def main : IO Unit := IO.println "hello from Wiz"
EOF
wiz check Main.wiz        # type check (no output: no errors)
wiz run Main.wiz          # hello from Wiz
wiz build Main.wiz -o hello && ./hello
```

A **grail package** is a directory with a `grail.wiz`, which is itself a Wiz program:
`package` lists the targets. `grail new NAME [--dir DIR]` writes the smallest package
(`grail.wiz`, `src/Main.wiz`, `tests/hello.wiz`, `README.md`, `.gitignore`) into
`./NAME`, or `DIR/NAME` with `--dir`:

```sh
grail new hello
cd hello
grail build               # the library, the executable and the test's program
grail run hello           # hello from hello
grail test                # 1 passed, 0 failed
```

`grail build` again runs nothing: every job is keyed by its inputs. `grail targets`
lists the targets, and `grail config` prints the C toolchain grail uses. `grail new`
already puts `.grail/` in the package's `.gitignore`.

### Dependencies

A package can depend on another package from git with `Grail.Package.dep NAME URL REV`, or on
a **registry** package by name and version range with `Grail.Package.require NAME REQ`:

```wiz
import Grail
def package : Grail.Package := Grail.Package.new "app"
  |> Grail.Package.set "index" "https://github.com/wiz-pl/fate-index"  -- or --index URL
  |> Grail.Package.require "std" "^0.1"
  |> Grail.Package.dep "helper" "https://example.org/helper.git" "v1"
```

`grail update` resolves the requirements through the index and writes `grail.lock`;
commit it. Builds, tests, the language server and `grail doc` use the lock only, so they
need the index only after a dependency changes. To restore a checkout on another
machine, run `grail fetch --locked` (or `grail fetch --locked --offline` when the
archives are already cached); CI should run
`grail update --locked --require-signature` to catch a forgotten lock **and** a lock
that records no verified index snapshot. The first update against an index needs its
trust root: `grail update --require-signature --allowed-signers FILE` verifies the
index's signed snapshot and pins its key, sequence and digest in the lock. `--locked`
reads no index, so it checks that entry's shape; add `grail index verify --locked` to
re-verify the signature offline and to check the lock's registry entries against the
signed snapshot (a hand-edited archive or tree hash is refused there, because the lock
itself is not signed). Update a dependency with `grail update`, never by
editing the lock.

A publisher writes the index the same way:

```sh
grail publish greet-1.2.0.tar.gz --source URL --index ../fate-index \
  --key ~/.ssh/grail-index --identity wiz-pl --expires 2027-11-22T00:00:00Z
```

This checks the archive (the entry's `size`, `tree` and `commands` are recomputed from
the archive, never taken from the manifest in your working directory), appends the
immutable `name@version` entry to `INDEX/index/name.sexpr`, regenerates
`INDEX/index/snapshot.sexpr` at the next `(seq)`, signs it, and writes or updates
`INDEX/allowed_signers` with the signing key under `--identity`. Commit all three; the
`allowed_signers` file is what a fresh consumer passes to `--allowed-signers`. An
unsigned publish is the exception and needs `--allow-unsigned`: it writes the entry but
no snapshot, so nothing covers it. `--entry FILE` checks an entry you already wrote
against the archive before writing anything (every mismatch names the field and both
values).

**The escape.** An index without a signed snapshot (the `examples/fate-index` fixture
is one, and so is any registry that predates signing) is accepted only if you say so:
pass `--allow-unsigned` to `update`/`fetch`/`build`, or simply omit
`--require-signature` where nothing passes it. Prefer a signed registry; if you use the
escape, the lock's SHA-256s still give integrity, but naming rests on the index's git
history and review, not on a signature. Do not put the escape in CI.

For a machine with no network at all, `grail vendor` copies the lock's registry archives
into `vendor/` (content-addressed, with `vendor/index.sexpr`) without changing the lock;
commit `vendor/` and use `grail fetch --locked --offline --vendor vendor` (or
`Grail.Package.set "vendor" "vendor"`) and `grail build`. `grail cache path|list|verify`
inspects the shared archive and package store. `grail cache verify` is an integrity
scan of the download and package stores (it re-hashes every archive and checks every
unpacked tree's stamp); it is not the elaboration cache's `wiz cache verify`, which is
a separate store, not the same entries under another name. `wiz cache verify` is the
one that asks which toolchain, rig and target wrote a manifest and refuses a foreign one
([building.md](building.md)); `grail cache verify` has no toolchain of its own to ask
about, it checks the archives and the unpacked trees.

`Grail.Package.require` and `Grail.Package.dep` are deliberately different: `require` names a
version range that the index resolves, `dep` names a git source (URL and revision) that
`grail update` pins to a commit. A package may use both. The index itself is a static
git repository (any URL; a directory also works), so there is no package server. See
[stages/23-grail.md](stages/23-grail.md), 23m, for the index format, resolution rules,
lock v2 and publishing (a reviewed pull request; `grail publish ARCHIVE --source URL`
prints the entry).

**Fetching is not building.** `grail fetch` downloads and checks archives; `grail build`
evaluates each dependency's `grail.wiz` (a Wiz program), compiles its C and runs its
commands. The registry, index and lock give integrity and naming (SHA-256, pinned
versions, a lock that notices changes); they do not sandbox a package. Building a
package you do not trust runs its author's code.

## Editors

### Neovim: wiz.nvim

wiz.nvim (Neovim 0.10 or later) starts the language server for `*.wiz` files and gives
you diagnostics, hover, go to definition, completion and code actions. It also has
Lean-style unicode input (`\lam` gives `λ`, `\r` gives `→`) and an **infoview**, a split
that follows the cursor and shows the goals of a tactic proof and the expected type of
the term there. Its full documentation is
[editors/nvim/README.md](../editors/nvim/README.md).

Every toolchain carries the plugin that matches it, in `share/wiz/editors/nvim`. With
tower, put this in your `init.lua`:

```lua
local tc = vim.fn.trim(vim.fn.system 'tower which wiz'):gsub('/bin/wiz$', '')
vim.opt.rtp:append(tc .. '/share/wiz/editors/nvim')
require('wiz').setup {}
```

With a plugin manager, point it at the repository's `editors/nvim` (lazy.nvim:
`vim.opt.rtp:append(plugin.dir .. '/editors/nvim')` in `config`; packer:
`rtp = 'editors/nvim'`); with Nix, add `packages.<system>.wiz-nvim` to your Neovim's
plugins. To try it without touching your configuration:
`nix run github:wiz-pl/wiz#nvim-wiz -- hello.wiz`.

**Which server runs.** The plugin finds the project root (the nearest `grail.wiz`,
`wiz-toolchain`, `lakefile.toml` or `.git`) and starts the server there, through the
shims, so the server is the project's toolchain:

* in a grail package it runs `grail lsp`, which knows the package's module roots
  (`import Greet` from `src/`) and its dependencies;
* elsewhere it runs `wiz lsp`;
* in a file of an installed toolchain's standard library (where go to definition into
  `Prelude` takes you) it runs *that toolchain's* `wiz lsp`, one server per toolchain, so
  the library is checked by the version it belongs to.

`:WizInfoviewToggle` (or `<LocalLeader>i`) opens and closes the infoview,
`:WizLspRestart` restarts the server, and `:WizAbbrev λ` tells you how to type `λ`.

### The infoview outside Neovim

The server can serve infoviews that run beside any editor. Start it with
`wiz lsp --infoview SOCK` (a Unix socket) or `wiz lsp --ws PORT` (a WebSocket on
127.0.0.1), and connect one of the two clients, which are Wiz programs in the
repository and are not in the release tarball:

* **in a terminal**: `infoview/build.sh`, then `wiz-infoview SOCK` in a split next to
  the editor (or `wiz-infoview --file F.wiz --at LINE:COL` on its own);
* **in a browser**: `web/build.sh` (needs Emscripten, which the dev shell does not
  include; without `emcc` on `PATH` the script runs itself again under
  `nix shell --inputs-from . nixpkgs#emscripten`), then `web/bridge.sh`, which starts
  `wiz lsp --ws`
  and serves the page; open the address it prints (it carries the server's token:
  `wiz lsp --ws` refuses a client without it). The page's language client is
  JavaScript (`web/playground-lsp.js`, shared with the playground); the module
  `web/build.sh` writes is the documentation's renderer, and the build also fills the
  directory `wiz lsp --ws` serves. The page edits its own documents, and when your
  editor's server runs with `--ws` it also follows that editor's cursor.

Details: [stages/11-tooling.md](stages/11-tooling.md), 11l–11o.

### Other editors

`wiz lsp` is a standard language server on stdin/stdout. Any LSP client can use it: run
`wiz lsp` (or `grail lsp` in a grail package) with the project root as the working
directory. The infoview is extra protocol (`wiz/interactiveGoals` and friends,
[the infoview protocol](design/infoview-protocol.md)), so other clients get diagnostics, hover and the rest,
but not the infoview, unless they run one of the clients above.

## Troubleshooting

**`version 'GLIBC_2.xx' not found`.** `wiz`, `grail` and `tower` need glibc 2.27 or
later (Ubuntu 18.04, Debian 10, RHEL 8). The bundled C compiler needs glibc **2.30**
(Ubuntu 20.04, Debian 11, RHEL 9): on an older system `wiz check` works, but `wiz build`
needs the system compiler: `--cc gcc` and `libgmp-dev` installed. `ldd --version` tells
you what you have.

**The wrong toolchain runs.** Run `tower show` in that directory: it prints the
toolchain and why (a `+SPEC`, an override, which `wiz-toolchain` file, or the default).
`tower override list` shows the overrides. A `wiz-toolchain` file in a parent directory
counts. The editor's server runs in the project root, which may not be the directory of
the file you opened: the root is the nearest `grail.wiz`, `wiz-toolchain`,
`lakefile.toml` or `.git`.

**`no toolchain here`.** There is no `wiz-toolchain` file, override or default:
`tower default nightly`.

**`no release snapshot of commit …`.** A pinned commit's snapshot was never published
or has been pruned. The message lists what is kept. Pin a `nightly`, `v*` or `keep/`
commit, or install from another source: `tower toolchain install SPEC --source source`
(builds with elan) or `--source nix`.

**Go to definition into the library opens a file, and the editor checks it with the
wrong version.** wiz.nvim recognises a toolchain by its layout: the marker file
`share/wiz/TOOLCHAIN` (older toolchains have `share/wiz/REVISION` instead),
`share/wiz/lib/Prelude.wiz` and `share/wiz/.lake/build/bin/wiz`. A library file under a
directory that has these gets that toolchain's own server. If yours lacks the marker
(a hand-copied or very old toolchain), reinstall it with
`tower toolchain install SPEC --force`. To serve such files like any other, set
`lsp = { toolchains = false }`.

**`wiz build` cannot find `gmp.h`.** You are not using a release toolchain (a checkout,
or the Nix package's unwrapped binary) and have no GMP headers. Use a release toolchain,
the Nix package (whose wrapper passes them) or pass `--cflags`/`--ldflags` where GMP
lives.

**Something else.** Bugs and questions: the repository's issues,
<https://github.com/wiz-pl/wiz/issues>. For a soundness bug (a proof of
`False`), see [Status.md](Status.md), "How to report a soundness bug".
