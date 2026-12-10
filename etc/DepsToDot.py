#!/usr/bin/env python3
"""Convert coqdep output into a Graphviz dot file of .vo dependencies.

Reads Makefile-style dependency lines ("targets: prerequisites") as
produced by coqdep, keeps only the .vo files, removes edges implied by
transitivity, and writes a digraph with one labelled, coloured node per
file.  Render the result with, e.g., dot -Tsvg deps.dot -o deps.svg.
"""

import argparse
import graphlib
import sys

# Node fill colours by path prefix; the first match wins.  The colours
# are indices into Graphviz's ColorBrewer "set312" scheme, a qualitative
# palette of 12 light colours; 9 (grey) is used for everything else.
COLORS = [
    ("theories/Categories", 8),  # pink
    ("theories/Basics", 6),      # orange
    ("theories/Types", 10),      # purple
    ("theories/WildCat", 4),     # salmon
    ("theories/Classes", 5),     # blue
    ("theories/Algebra", 1),     # teal
    ("theories/Modalities", 3),  # lavender
    ("theories/HIT", 2),         # pale yellow
    ("theories/Homotopy", 12),   # yellow
    ("theories/Spaces", 7),      # green
    ("contrib/", 11),            # pale green
]
DEFAULT_COLOR = 9  # grey


def read_deps(lines):
    """Return the list of nodes, in order of first appearance among the
    targets and then among the prerequisites, and the list of edges
    (target, prerequisite)."""
    edges = []
    for line in lines:
        if ":" not in line:
            continue
        left, right = line.split(":", 1)
        edges.extend((t, p) for t in left.split() for p in right.split())
    nodes = list(dict.fromkeys([t for t, _ in edges] + [p for _, p in edges]))
    return nodes, edges


def transitive_reduction(succ):
    """Given a DAG as a dict mapping each node to its set of successors,
    return the edges (u, v) such that v is not reachable from u by any
    other path."""
    # reach[n] is a bitmask of the nodes reachable from n, n included.
    order = list(graphlib.TopologicalSorter(succ).static_order())
    bit = {n: 1 << i for i, n in enumerate(order)}
    reach = {}
    for n in order:  # successors come first in static_order
        r = bit[n]
        for s in succ[n]:
            r |= reach[s]
        reach[n] = r
    return [(u, v) for u in succ for v in succ[u]
            if not any(reach[w] & bit[v] for w in succ[u] if w != v)]


def strip_prefix(s, prefix):
    return s[len(prefix):] if s.startswith(prefix) else None


def label(p):
    if (rest := strip_prefix(p, "theories/")) is not None:
        return rest
    if (rest := strip_prefix(p, "coq/theories/")) is not None:
        return "coq/" + rest
    return p


def coqdoc_url(base, p):
    for prefix, module in (("theories/", "HoTT."), ("coq/theories/", "Coq."), ("contrib/", "")):
        if (rest := strip_prefix(p, prefix)) is not None:
            p = module + rest
            break
    return base + p.replace("/", ".") + ".html"


def color(p):
    return next((c for prefix, c in COLORS if p.startswith(prefix)), DEFAULT_COLOR)


def quote(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def make_graph(lines, title, coqdocbase):
    nodes, edges = read_deps(lines)
    index = {n: i for i, n in enumerate(nodes)}
    vo = [n for n in nodes if n.endswith(".vo")]
    succ = {n: set() for n in vo}
    for t, p in edges:
        if t in succ and p in succ and t != p:
            succ[t].add(p)
    out = [f"digraph {quote(title)} {{",
           '    node [style=filled, colorscheme=set312, color="/x11/gray40"];']
    for n in vo:
        p = n.removeprefix("./").removesuffix(".vo")
        attrs = [f"label={quote(label(p))}", f"fillcolor={color(p)}"]
        if coqdocbase is not None:
            attrs.append(f"URL={quote(coqdoc_url(coqdocbase, p))}")
        out.append(f"    {index[n]} [{', '.join(attrs)}];")
    for u, v in sorted(transitive_reduction(succ), key=lambda e: (index[e[0]], index[e[1]])):
        out.append(f"    {index[u]} -> {index[v]};")
    out.append("}")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--coqdocbase", metavar="URL",
                        help="coqdoc base path (include trailing slash)")
    parser.add_argument("-i", "--input", metavar="FILE",
                        help="input file, stdin if omitted")
    parser.add_argument("-o", "--output", metavar="FILE",
                        help="output file, stdout if omitted")
    parser.add_argument("-t", "--title", default="", help="title of the graph")
    args = parser.parse_args()

    if args.input:
        with open(args.input) as f:
            lines = f.readlines()
    else:
        lines = sys.stdin.readlines()
    result = make_graph(lines, args.title, args.coqdocbase)
    if args.output:
        with open(args.output, "w") as f:
            f.write(result)
    else:
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
