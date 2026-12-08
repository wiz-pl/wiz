#!/usr/bin/env python3
"""Cap a directory used as a read-write build cache.

The CI restores the Lean `.lake` and the Wiz cache from a previous run and saves them
again after the build (success or failure). Without a cap a long-lived branch grows the
entry without bound, so before saving we delete the oldest files (by mtime) until both
the byte budget and the entry count fit. Directories left empty are removed; everything
else is content-keyed by Lake/Wiz, so deleting a file is only a future cache miss.

    scripts/cache-truncate.py DIR --max-bytes 4G --max-entries 200000
    scripts/cache-truncate.py --self-test
"""
import argparse
import os
import shutil
import sys
import tempfile
import time


def parse_bytes(s):
    units = {"k": 1024, "m": 1024**2, "g": 1024**3, "t": 1024**4}
    s = s.strip().lower()
    if s and s[-1] in units:
        return int(float(s[:-1]) * units[s[-1]])
    return int(s)


def files_under(root):
    out = []
    for dirpath, dirnames, filenames in os.walk(root):
        for name in filenames:
            p = os.path.join(dirpath, name)
            try:
                st = os.stat(p, follow_symlinks=False)
            except OSError:
                continue
            out.append((st.st_mtime, st.st_size, p))
    return out


def truncate(root, max_bytes, max_entries, dry_run=False):
    files = files_under(root)
    total = sum(size for _, size, _ in files)
    removed = 0
    removed_bytes = 0
    # oldest first; a cache hit is a function of content, never of mtime
    for mtime, size, path in sorted(files):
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


def self_test():
    with tempfile.TemporaryDirectory(prefix="cache-truncate-") as d:
        for i in range(5):
            p = os.path.join(d, f"f{i}")
            with open(p, "wb") as f:
                f.write(b"x" * 100)
            os.utime(p, (100 + i, 100 + i))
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
    print("cache-truncate: self-test ok")


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", nargs="?")
    ap.add_argument("--max-bytes", default="4G")
    ap.add_argument("--max-entries", type=int, default=200000)
    ap.add_argument("--dry-run", action="store_true")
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
    kept, kept_bytes, removed, removed_bytes = truncate(
        args.dir, parse_bytes(args.max_bytes), args.max_entries, args.dry_run)
    verb = "would remove" if args.dry_run else "removed"
    print(f"cache-truncate: kept {kept} files ({kept_bytes / 1024**2:.1f} MiB); "
          f"{verb} {removed} files ({removed_bytes / 1024**2:.1f} MiB)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
