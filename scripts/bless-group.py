#!/usr/bin/env python3
"""Regenerate a group driver's expected outputs from a group log's expected/got pairs.

The pinned literals predate 21u's `Repr` output (or a rename's qualified names); a token
that differs is replaced in its case's block, or file-wide when the case delegates to a
helper and the literal is unique.

    scripts/bless-group.py /tmp/group.log --source Tests/Groups/Hdl.lean          # dry run
    scripts/bless-group.py /tmp/group.log --source Tests/Groups/Hdl.lean --apply
"""
import argparse
import re
import sys


def parse_list(s, i):
    """Parse a Lean list literal of strings starting at s[i] == '['; return tokens."""
    if s[i] != '[':
        raise ValueError(f"expected '[' at {i}: {s[i:i+20]!r}")
    i += 1
    out = []
    while True:
        while i < len(s) and s[i] in ' \t\r\n':
            i += 1
        if s[i] == ']':
            return out, i + 1
        if s[i] != '"':
            raise ValueError(f"expected string at {i}: {s[i:i+30]!r}")
        j = i + 1
        while True:
            if j >= len(s):
                raise ValueError("unterminated string")
            if s[j] == '\\':
                j += 2
            elif s[j] == '"':
                break
            else:
                j += 1
        out.append(s[i:j + 1])
        i = j + 1
        while i < len(s) and s[i] in ' \t\r\n':
            i += 1
        if i < len(s) and s[i] == ',':
            i += 1


def split_cases(log):
    """Yield (name, body) for each ✗ block."""
    lines = log.split('\n')
    idx = []
    for k, line in enumerate(lines):
        m = re.match(r'^\[\d+/\d+/\d+\]\s+[✓✗]\s+(.*?)\s+\(([\d.]+) s / limit', line)
        if m:
            idx.append((k, line, m))
    for n, (k, line, m) in enumerate(idx):
        end = idx[n + 1][0] if n + 1 < len(idx) else len(lines)
        if '✗' in line:
            yield m.group(1), '\n'.join(lines[k + 1:end])


def mismatches(body):
    """Return list of (index, expected_literal, got_literal) for one failure body."""
    starts = [m.start() for m in re.finditer(r'expected\s+\[', body)]
    if not starts:
        return []
    out = []
    for st in starts:
        i = body.index('[', st)
        try:
            exp, j = parse_list(body, i)
        except ValueError:
            continue
        # `run-cases.sh` also prints a `cut -c1-150` summary before the raw log; a
        # truncated string there can swallow the next line up to the following `"` and
        # "parse" as one token. A real Lean string literal never contains a literal
        # newline, so a token that does is that summary — skip it and use the raw log.
        if any('\n' in t for t in exp):
            continue
        m = re.compile(r'\s*got\s+\[').search(body, j)
        if not m:
            continue
        try:
            got, _ = parse_list(body, body.index('[', m.start()))
        except ValueError:
            continue
        if any('\n' in t for t in got):
            continue
        if len(exp) != len(got):
            print(f"  !! list lengths differ: {len(exp)} vs {len(got)}", file=sys.stderr)
            continue
        for k, (e, g) in enumerate(zip(exp, got)):
            if e != g:
                out.append((k, e, g))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("log", help="the group log with `expected`/`got` failures")
    ap.add_argument("--source", required=True, help="the driver holding the expected lists")
    ap.add_argument("--apply", action="store_true")
    args = ap.parse_args()

    src = open(args.source, encoding='utf-8').read()
    log = open(args.log, encoding='utf-8', errors='replace').read()
    total = 0
    for name, body in split_cases(log):
        diffs = mismatches(body)
        if not diffs:
            print(f"=== {name}: no expected/got diff (errors only?)")
            continue
        print(f"=== {name}: {len(diffs)} differing entr(ies)")
        marker = f'{{ name := "{name}"'
        pos = src.find(marker)
        if pos < 0:
            print(f"  !! case block not found: {marker[:80]!r}", file=sys.stderr)
            continue
        m = re.search(r'\n\s*\{ name := ', src[pos + 1:])
        nxt = pos + 1 + m.start() if m else len(src)
        block = src[pos:nxt]
        newblock = block
        deferred = []
        for k, e, g in diffs:
            print(f"  #{k}: {e[:70]}  ->  {g[:70]}")
            if newblock.count(e):
                newblock = newblock.replace(e, g, 1)
                total += 1
            elif newblock.count(g):
                print("  (already blessed)")
            else:
                deferred.append((k, e, g))
        src = src[:pos] + newblock + src[nxt:]
        # A case that delegates to a helper (`run := fun _ => hdlArtyXdc`) keeps its
        # expected list outside the block; a full literal is specific enough to replace
        # file-wide, but only when it is unique.
        for k, e, g in deferred:
            if src.count(e) == 1:
                src = src.replace(e, g, 1)
                total += 1
                print(f"  #{k}: (helper) replaced file-wide")
            elif src.count(g):
                print(f"  #{k}: (already blessed)")
            else:
                print(f"  !! literal not unique/found ({src.count(e)}): {e[:70]!r}", file=sys.stderr)
    print(f"would replace {total} literal(s)")
    if args.apply:
        open(args.source, 'w', encoding='utf-8').write(src)
        print("written")


if __name__ == '__main__':
    main()
