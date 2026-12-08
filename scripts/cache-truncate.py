#!/usr/bin/env python3
"""Cap a directory used as a read-write build cache, and record cache hits.

The CI restores the Lean `.lake` tree (`.cache/lean`) and the Wiz build caches
(`~/.cache/wiz`, `.grail`, `/tmp/wiz-selfhost-*`) for a pull request, builds in them,
and saves them again after the build (success or failure). Without a cap a long-lived
branch grows an entry without bound, so before saving we delete the oldest files until
both the byte budget and the entry count fit. Directories left empty are removed;
everything else is content-keyed by Lake/Wiz, so deleting a file is only a future cache
miss.

Eviction is by **last use**, not by write time. A read-write cache records its hits:

* `--hit-log FILE` is the recency stamp the cache reader writes: one path per line for
  every entry it served (`wiz`/`grail` append to `$WIZ_CACHE_HIT_LOG`). `--built-log
  FILE` is the Lean equivalent: the derivation writes the modules Lake rebuilt, and every
  module it did not rebuild was served. Those files' mtimes move to now, so a served
  entry cannot be the first evicted.
* `--reset-atimes DIR` is the fallback for readers that do not write a hit log: after a
  restore every atime is set to the epoch; a read then updates it (Linux `relatime`
  updates an atime older than the mtime, which the reset guarantees), and
  `--bump-hits` copies a newer atime onto the mtime before truncating.
* `truncate` deletes the oldest mtimes first. A file written by the build already has
  a current mtime and is kept; a file neither read nor written keeps its old mtime and
  is evicted first.

Both stamps are best-effort: a filesystem mounted `noatime` never updates atime, so
readers that cannot write a hit log fall back to the write mtimes (safe, just less
precise). Deleting a file that was in fact used is only a future cache miss.

    scripts/cache-truncate.py --hit-log HITS DIR --max-bytes 4G --max-entries 200000
    scripts/cache-truncate.py --reset-atimes DIR
    scripts/cache-truncate.py DIR --bump-hits --max-bytes 4G --max-entries 200000
    scripts/cache-truncate.py DIR --max-bytes 4G --max-entries 200000
    scripts/cache-truncate.py --self-test
"""
import argparse
import os
import sys
import tempfile
import time


def parse_bytes(s):
    units = {"k": 1024, "m": 1024**2, "g": 1024**3, "t": 1024**4}
    s = s.strip().lower()
    if s and s[-1] in units:
        return int(float(s[:-1]) * units[s[-1]])
    return int(s)


def files_under(root, exclude=()):
    excluded = {os.path.realpath(p) for p in exclude}
    out = []
    for dirpath, _, filenames in os.walk(root):
        for name in filenames:
            p = os.path.join(dirpath, name)
            if os.path.realpath(p) in excluded:
                continue
            try:
                st = os.stat(p, follow_symlinks=False)
            except OSError:
                continue
            out.append((st.st_mtime, st.st_atime, st.st_size, p))
    return out


def reset_atimes(root):
    """Make every file look unread: atime = the epoch, mtime unchanged."""
    reset = 0
    for _, atime, _, path in files_under(root):
        if atime == 0:
            continue
        try:
            os.utime(path, (0, os.stat(path, follow_symlinks=False).st_mtime),
                     follow_symlinks=False)
            reset += 1
        except OSError:
            pass
    return reset


def bump_hits(root):
    """Record the files served since `--reset-atimes` by moving atime to mtime.

    A file with atime > mtime was read after the reset (or after its last write), so its
    last use is the atime. Files written by the build have mtime == atime (or mtime
    newer) and are left alone; files never read keep atime 0 and their old mtime.
    """
    hits = 0
    for _, _, _, path in files_under(root):
        try:
            st = os.stat(path, follow_symlinks=False)
            if st.st_atime > st.st_mtime:
                os.utime(path, (st.st_atime, st.st_atime), follow_symlinks=False)
                hits += 1
        except OSError:
            pass
    return hits


def bump_built_log(root, log):
    """Record the modules a Lake build did **not** rebuild as served.

    The derivation writes one rebuilt module per line (Lake's `Built A.B.C`). Every
    module under `.lake/build/lib/lean` or `.lake/build/ir` that is not in that list was
    checked and reused, so its files' mtimes move to now. A missing log means the build
    did not run (a store/cache hit), and nothing is bumped; an empty log means Lake
    rebuilt nothing, so every cached module was served.
    """
    try:
        with open(log, encoding="utf-8") as f:
            built = {line.strip() for line in f if line.strip()}
    except OSError:
        return 0
    now = time.time()
    hits = 0
    for _, _, _, path in files_under(root):
        module = lean_module_of(path)
        if module is None or module in built:
            continue
        try:
            os.utime(path, (now, now), follow_symlinks=False)
            hits += 1
        except OSError:
            pass
    return hits


_LEAN_MARKERS = (os.sep + "build" + os.sep + "lib" + os.sep + "lean" + os.sep,
                 os.sep + "build" + os.sep + "ir" + os.sep)
_LEAN_SUFFIXES = {".olean", ".ilean", ".trace", ".c", ".o", ".hash", ".export"}


def lean_module_of(path):
    """`…/Wiz/Core/Term.olean(.hash)` (or a `.c`/`.o` in `build/ir`) -> `Wiz.Core.Term`."""
    for marker in _LEAN_MARKERS:
        i = path.find(marker)
        if i >= 0:
            rel = path[i + len(marker):]
            break
    else:
        return None
    # strip the cache's chained extensions (`Term.c.o.export.trace`, `Term.olean.hash`)
    while True:
        base, ext = os.path.splitext(rel)
        if ext in _LEAN_SUFFIXES:
            rel = base
        else:
            break
    if not rel or rel.startswith("."):
        return None
    return rel.replace(os.sep, ".")


def bump_hit_log(root, log):
    """Bump every path named in `log` to now (the reader's recency stamp).

    Paths are used as written; a relative path is tried relative to `root` as well, so
    a reader that logs cache-relative names still works. Only paths inside `root` are
    bumped (a log may also contain read-only cache layers), and duplicate hits are
    collapsed. The log itself is never bumped (the caller excludes it from truncation).
    """
    try:
        with open(log, encoding="utf-8") as f:
            names = [line.strip() for line in f if line.strip()]
    except OSError:
        return 0
    now = time.time()
    root_real = os.path.realpath(root)
    hits = 0
    for name in dict.fromkeys(names):
        for path in (name, os.path.join(root, name)):
            real = os.path.realpath(path)
            if real != root_real and not real.startswith(root_real + os.sep):
                continue
            if os.path.isfile(path):
                try:
                    os.utime(path, (now, now), follow_symlinks=False)
                    hits += 1
                except OSError:
                    pass
                break
    return hits


def truncate(root, max_bytes, max_entries, dry_run=False, exclude=()):
    files = files_under(root, exclude)
    total = sum(size for _, _, size, _ in files)
    removed = 0
    removed_bytes = 0
    # oldest last-use first (mtime after `--hit-log`/`--bump-hits`)
    for mtime, _, size, path in sorted(files):
        if len(files) - removed <= max_entries and total - removed_bytes <= max_bytes:
            break
        if dry_run:
            removed += 1
            removed_bytes += size
            continue
        try:
            os.unlink(path)
            removed += 1
            removed_bytes += size
        except OSError:
            pass
    if not dry_run:
        # remove directories the deletions left empty (deepest first)
        for dirpath, _, _ in sorted(os.walk(root), key=lambda t: -len(t[0])):
            if dirpath == root:
                continue
            try:
                if not os.listdir(dirpath):
                    os.rmdir(dirpath)
            except OSError:
                pass
    kept = len(files) - removed
    return kept, total - removed_bytes, removed, removed_bytes


def _write(path, data, atime, mtime):
    with open(path, "wb") as f:
        f.write(data)
    os.utime(path, (atime, mtime))


def self_test():
    with tempfile.TemporaryDirectory(prefix="cache-truncate-") as d:
        for i in range(5):
            _write(os.path.join(d, f"f{i}"), b"x" * 100, 100 + i, 100 + i)
        # keep 2 entries and 200 bytes: the three oldest go
        kept, kept_bytes, gone, gone_bytes = truncate(d, 200, 2)
        assert kept == 2, kept
        assert kept_bytes == 200, kept_bytes
        assert gone == 3 and gone_bytes == 300, (gone, gone_bytes)
        left = sorted(os.listdir(d))
        assert left == ["f3", "f4"], left
        # a second run with the same budget removes nothing
        kept, kept_bytes, gone, gone_bytes = truncate(d, 200, 2)
        assert (kept, gone) == (2, 0), (kept, gone)

    with tempfile.TemporaryDirectory(prefix="cache-truncate-hit-") as d:
        # f1 was read (atime 200), f4 was read later than it was written (150), the
        # others were only written. A reset makes every file look unread first.
        atimes = {0: 0, 1: 200, 2: 0, 3: 0, 4: 150}
        for i in range(5):
            _write(os.path.join(d, f"f{i}"), b"x" * 100, atimes[i], 100 + i)
        assert reset_atimes(d) == 2  # f1 and f4 had a nonzero atime
        for i in range(5):
            assert os.stat(os.path.join(d, f"f{i}")).st_atime == 0, i
        # simulate the reads: f1 and f4 were served after the reset
        os.utime(os.path.join(d, "f1"), (200, 100 + 1))
        os.utime(os.path.join(d, "f4"), (150, 100 + 4))
        hits = bump_hits(d)
        assert hits == 2, hits
        assert os.stat(os.path.join(d, "f1")).st_mtime == 200
        assert os.stat(os.path.join(d, "f4")).st_mtime == 150
        # last-use order is now f0 (100), f2 (102), f3 (103), f4 (150), f1 (200):
        # keeping 2 entries must keep the two that were read, not the two newest writes
        kept, _, gone, _ = truncate(d, 200, 2)
        assert kept == 2 and gone == 3, (kept, gone)
        left = sorted(os.listdir(d))
        assert left == ["f1", "f4"], left
        # a file written by the build (mtime newer than atime) is not a hit
        _write(os.path.join(d, "f1"), b"x" * 100, 300, 400)
        assert bump_hits(d) == 0

    with tempfile.TemporaryDirectory(prefix="cache-truncate-log-") as d:
        for i in range(5):
            _write(os.path.join(d, f"f{i}"), b"x" * 100, 0, 100 + i)
        # the reader served f0 and f2 (a relative name and an absolute one)
        log = os.path.join(d, "hits.log")
        with open(log, "w", encoding="utf-8") as f:
            f.write("f0\n")
            f.write(os.path.join(d, "f2") + "\n")
            f.write("f0\n")  # a duplicate hit is one bump
        hits = bump_hit_log(d, log)
        assert hits == 2, hits
        now = time.time()
        assert now - os.stat(os.path.join(d, "f0")).st_mtime < 60
        assert now - os.stat(os.path.join(d, "f2")).st_mtime < 60
        # keep 2: the two served entries, not the two newest writes (f3 and f4)
        kept, _, gone, _ = truncate(d, 200, 2, exclude=(log,))
        assert kept == 2 and gone == 3, (kept, gone)
        left = sorted(os.listdir(d))
        assert left == ["f0", "f2", "hits.log"], left
        # the log itself is excluded, even though it is older than the kept entries
        assert os.path.exists(log)

    with tempfile.TemporaryDirectory(prefix="cache-truncate-built-") as d:
        lib = os.path.join(d, ".lake", "build", "lib", "lean", "A")
        ir = os.path.join(d, ".lake", "build", "ir", "A")
        os.makedirs(lib)
        os.makedirs(ir)
        for p in (os.path.join(lib, "B.olean"), os.path.join(lib, "B.olean.hash"),
                  os.path.join(lib, "C.olean"), os.path.join(ir, "B.c"),
                  os.path.join(ir, "C.c.o.export.trace")):
            _write(p, b"x" * 10, 100, 100)
        assert lean_module_of(os.path.join(lib, "B.olean.hash")) == "A.B"
        assert lean_module_of(os.path.join(ir, "C.c.o.export.trace")) == "A.C"
        log = os.path.join(d, "built")
        with open(log, "w", encoding="utf-8") as f:
            f.write("A.B\n")
        hits = bump_built_log(d, log)
        assert hits == 2, hits  # C's two files; B was rebuilt
        assert os.stat(os.path.join(lib, "C.olean")).st_mtime > 100
        assert os.stat(os.path.join(lib, "B.olean")).st_mtime == 100
        # a missing log bumps nothing (the build was a store/cache hit)
        assert bump_built_log(d, os.path.join(d, "missing")) == 0
    print("cache-truncate: self-test ok")


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", nargs="?")
    ap.add_argument("--max-bytes", default="4G")
    ap.add_argument("--max-entries", type=int, default=200000)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--hit-log", metavar="FILE",
                    help="a reader-written list of served paths (the last-hit stamp)")
    ap.add_argument("--built-log", metavar="FILE",
                    help="a Lake build's rebuilt modules; the others were served")
    ap.add_argument("--reset-atimes", action="store_true",
                    help="set every atime to the epoch (after a cache restore)")
    ap.add_argument("--bump-hits", action="store_true",
                    help="copy a newer atime onto the mtime before truncating")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if not args.dir:
        ap.error("DIR or --self-test")
    if not os.path.isdir(args.dir):
        print(f"cache-truncate: no directory {args.dir}", file=sys.stderr)
        return 2
    if args.reset_atimes:
        n = reset_atimes(args.dir)
        print(f"cache-truncate: reset the hit clock of {n} files in {args.dir}")
        return 0
    if args.hit_log:
        n = bump_hit_log(args.dir, args.hit_log)
        print(f"cache-truncate: recorded {n} cache hit(s) from {args.hit_log} in {args.dir}")
    if args.built_log:
        n = bump_built_log(args.dir, args.built_log)
        print(f"cache-truncate: recorded {n} served module(s) from {args.built_log} in {args.dir}")
    if args.bump_hits:
        n = bump_hits(args.dir)
        print(f"cache-truncate: recorded {n} atime cache hit(s) in {args.dir}")
    exclude = tuple(x for x in (args.hit_log, args.built_log) if x)
    kept, kept_bytes, removed, removed_bytes = truncate(
        args.dir, parse_bytes(args.max_bytes), args.max_entries, args.dry_run, exclude)
    verb = "would remove" if args.dry_run else "removed"
    print(f"cache-truncate: kept {kept} files ({kept_bytes / 1024**2:.1f} MiB); "
          f"{verb} {removed} files ({removed_bytes / 1024**2:.1f} MiB)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
