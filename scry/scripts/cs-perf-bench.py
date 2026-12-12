#!/usr/bin/env python3
"""cs-perf bench: time `scry cs` on generated N-file corpora and attribute a run's wall
time to its phases, from ONE heavy job.

    cs-perf-bench.py --worktree DIR --bin BIN --sizes 1,2,4,... [--corpus DIR]
                     [--big] [--label NAME] [--keep]

Every run is `BIN cs --bundle OUT/bundle.cs N/` (the bundle is the heaviest mode: it keeps
the CST and writes the reader's `ast` rows), timed with the wall clock, with a hard
`timeout` so a hang is a data point and not a dead job. The table is TSV on stdout:
size, seconds, status, the report's own first line.

The corpora are GENERATED C# (`cs-perf-corpus.py`), not private source: the shape is
constant, so the only variable across a row is N.

`--phases` additionally builds a phase-instrumented copy of the tree's `scry/` in scratch
(OUTSIDE the worktree, so the worktree stays clean) and runs the largest size once with
`PHASE <name> <ms>` lines on stderr. That is the evidence for where the time goes; it is
off by default because it needs a second build.
"""
import argparse
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def run(cmd, log, timeout, env=None):
    # `timeout` wraps the run as well as subprocess's own: a hung child that ignores the
    # parent is what this script measures, and Popen's timeout kills only the parent.
    t0 = time.monotonic()
    with open(log, "w") as f:
        try:
            # stdin from /dev/null: a child that reads stdin behind sshfs sits in an
            # uninterruptible wait (a timeout then measures the mount, not `scry`).
            p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=f,
                                 stderr=subprocess.STDOUT, env=env, start_new_session=True)
        except OSError as e:
            f.write(f"exec failed: {e}\n")
            return time.monotonic() - t0, 127
        try:
            p.wait(timeout=timeout)
            st = p.returncode
        except subprocess.TimeoutExpired:
            st = 124
            try:
                os.killpg(p.pid, 9)
            except OSError:
                p.kill()
            p.wait()
    return time.monotonic() - t0, st


def first_line(path):
    try:
        with open(path) as f:
            for line in f:
                line = line.strip()
                if line:
                    return line[:110]
    except OSError:
        pass
    return ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--worktree", default=None, help="kept for older callers; unused")
    ap.add_argument("--bin", required=True)
    ap.add_argument("--corpus", default=None)
    ap.add_argument("--sizes", default="1,2,4,8,16,32")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--label", default="run")
    ap.add_argument("--big", action="store_true")
    ap.add_argument("--no-bundle", action="store_true")
    a = ap.parse_args()
    sizes = [int(s) for s in a.sizes.split(",") if s]
    out = os.path.join(os.environ.get("TMPDIR", "/tmp"), "csperf")
    corpus = a.corpus or os.path.join(out, "corpus")
    sizes_all = sorted(set(sizes) | set(range(0, max(sizes) + 1)))
    subprocess.check_call([sys.executable, os.path.join(HERE, "cs-perf-corpus.py"),
                           corpus, *[str(n) for n in sizes_all]]
                          + (["--big"] if a.big else []))
    print(f"# label {a.label} bin {a.bin}")
    print("size\tseconds\tstatus\tfiles\tfirst-line")
    for n in sizes:
        d = os.path.join(corpus, str(n))
        b = os.path.join(out, "bundle", str(n))
        shutil.rmtree(b, ignore_errors=True)
        log = os.path.join(out, f"{a.label}-{n}.log")
        cmd = [a.bin, "cs"]
        if not a.no_bundle:
            cmd += ["--bundle", b + ".bundle"]
        cmd += [d]
        secs, st = run(cmd, log, a.timeout)
        files = sum(1 for f in os.listdir(d) if f.endswith(".cs"))
        print(f"{n}\t{secs:.1f}\t{st}\t{files}\t{first_line(log)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
