#!/usr/bin/env python3
"""Turn the output of `lake env lean <Axioms module>.lean` (stdin) into row lines (stdout), one per `#print axioms`:
   'Name' depends on axioms: [a, b]      or      'Name' does not depend on any axioms
A leading `info: ` and `file:line:col: ` are dropped, and a row that Lean wraps over several lines is joined.
Order is kept and nothing is de-duplicated (a name printed twice gives two lines). Other output is ignored."""
import re, sys

START = re.compile(r"^(?:info: )?(?:\S+?:\d+:\d+: )?(?:info: )?('.+' (?:depends on axioms: \[.*|does not depend on any axioms))\s*$")
rows, cur = [], None
for line in sys.stdin.read().split("\n"):
    m = START.match(line)
    if m:
        cur = m.group(1)
        rows.append(cur)
        if "]" in cur or "does not" in cur:
            cur = None
        continue
    if cur is not None and line.startswith(" "):
        rows[-1] += " " + line.strip()
        if "]" in line:
            cur = None
        continue
    cur = None
rows = [re.sub(r",\s+", ", ", r) for r in rows]
sys.stdout.write("".join(r + "\n" for r in rows))
