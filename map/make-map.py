#!/usr/bin/env python3
"""Generate map/theorem-map.tsv from the spec's claim index and the rows: name, tier, axioms, module, spec_section.
spec_section = the heading of the first [kernel...] block that cites the name (else the first block that cites it)."""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import importlib.util
spec_ = importlib.util.spec_from_file_location("cm", Path(__file__).parent / "check-map.py")
cm = importlib.util.module_from_spec(spec_); spec_.loader.exec_module(cm)
args = sys.argv[1:]
if args[0] == "--part":
    import tempfile
    tf = tempfile.NamedTemporaryFile("w", suffix=".md", delete=False)
    tf.write(cm.part_text(args[2], int(args[1]))); tf.close()
    args = [tf.name] + args[3:]
spec, rowsd, out = args
rows, where = cm.read_rows(rowsd)
idx, body = cm.split_spec(Path(spec).read_text())
blks = list(cm.blocks(body))
def section(n):
    short = n.split(".")[-1]
    for want_kernel in (True, False):
        for h, b in blks:
            if want_kernel and "[kernel" not in b:
                continue
            if n in cm.cited_names(cm.tokens(b), idx):
                return h
    return "-"
lines = ["name\ttier\taxioms\taxioms_module\tspec_section"]
for n in idx:
    ax = ", ".join(sorted(rows.get(n, []))) if n in rows else "MISSING"
    mod = sorted(where.get(n, {"MISSING"}))[0]
    lines.append(f"{n}\tkernel\t{ax}\t{mod}\t{section(n)}")
Path(out).write_text("\n".join(lines) + "\n")
print(len(idx), "rows written")
