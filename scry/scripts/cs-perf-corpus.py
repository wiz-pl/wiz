#!/usr/bin/env python3
"""cs-perf corpus: a controlled N-file C# corpus built from GENERATED files, so the
numbers can be committed to a public repo (no private source, no domain vocabulary).

    cs-perf-corpus.py OUT_DIR SIZES... [--big]

Each file is one namespace holding a class and a static helper class: auto-properties,
a chain of methods that call the helper and then the next method (so the summary fixpoint
has a chain to stitch), a loop and a branch (so the per-function evaluation has work),
and one method that lets a parameter reach `Process.Start` (so the taint pass has a sink).
The sizes are prefixes of one generated list, so the curve is monotone in the same files
and the per-file shape is constant: doubling N doubles the program and leaves every
file's size alone. `--big` makes each file ~1.8x larger, to separate "more files" from
"bigger files".
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def gen(i, big=False):
    n_fields = 30 if big else 14
    n_methods = 30 if big else 14
    fields = "\n".join(
        f"        public string F{j} {{ get; set; }} = \"v{j}\";" for j in range(n_fields))
    body = []
    for m in range(n_methods):
        nxt = f".M{m + 1}(s)" if m + 1 < n_methods else ""
        body.append(f"""        public string M{m}(string s)
        {{
            string t = s + F{m % n_fields};
            if (t.Length > {m}) {{ t = t.Substring(1); }}
            for (int k = 0; k < {m % 5}; k++) {{ t = t + F{(m + 1) % n_fields}; }}
            return Helper.H{m}(t){nxt};
        }}""")
    helpers = "\n".join(f"""        public static string H{m}(string s)
        {{
            string u = s + "-{m}";
            return u;
        }}""" for m in range(n_methods))
    sink = """
        public void Run(string cmd)
        {
            System.Diagnostics.Process.Start(cmd);
        }

        public string Chain(string s)
        {
            return M0(s);
        }"""
    return f"""using System;
using System.Diagnostics;

namespace Gen{i}
{{
    public class C{i}
    {{
{fields}
{chr(10).join(body)}
{sink}
    }}

    public static class Helper
    {{
{helpers}
    }}
}}
"""


def main(argv):
    if len(argv) < 3:
        sys.exit("usage: cs-perf-corpus.py OUT_DIR SIZES... [--big]")
    out = argv[1]
    big = "--big" in argv
    sizes = [int(a) for a in argv[2:] if not a.startswith("--")]
    os.makedirs(out, exist_ok=True)
    for n in sizes:
        d = os.path.join(out, str(n))
        os.makedirs(d, exist_ok=True)
        for i in range(n):
            with open(os.path.join(d, f"f{i:04d}.cs"), "w") as f:
                f.write(gen(i, big))
    print(f"wrote {out}: sizes {sizes}")


if __name__ == "__main__":
    main(sys.argv)
