#!/usr/bin/env python3
"""Scan Lean 4 sources for proof escape hatches (sorry, admit, native_decide,
bv_decide, ofReduceBool, ofReduceNat, implemented_by, trustCompiler, @[extern],
and custom axiom declarations), stripping nested block comments, line comments,
and string literals so zero file exemptions are needed.
"""
import argparse
import re
import sys
from pathlib import Path

PAT = re.compile(
    r"\b(sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|ofReduceNat|implemented_by|trustCompiler)\b"
)
EXTERN_PAT = re.compile(r"@\[[^\]]*\bextern\b")
AXIOM_PAT = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|public)\s+)*axiom\s+",
    re.M,
)


def strip_comments_and_strings(text: str) -> str:
    """Strip nested `/- ... -/` block comments, `-- ...` line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                i += 2
            else:
                if c == '"':
                    in_str = False
                i += 1
        else:
            if c == "/" and nxt == "-":
                depth = 1
                i += 2
            elif c == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif c == '"':
                in_str = True
                out.append('""')
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def scan_text(text: str) -> list[str]:
    code = strip_comments_and_strings(text)
    hits: list[str] = []
    for m in PAT.finditer(code):
        hits.append(m.group(1))
    for _ in EXTERN_PAT.finditer(code):
        hits.append("@[extern]")
    for _ in AXIOM_PAT.finditer(code):
        hits.append("axiom")
    return hits


def scan_tree(root: Path) -> list[tuple[str, str]]:
    hits: list[tuple[str, str]] = []
    for p in sorted(root.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.as_posix()
        for tok in scan_text(p.read_text(encoding="utf-8")):
            hits.append((rel, tok))
    return hits


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("root", nargs="?", default="packages", help="Root directory to scan")
    args = ap.parse_args()
    root = Path(args.root)
    if not root.exists():
        print(f"FAIL: path does not exist: {root}")
        return 1
    lean_files = [p for p in root.rglob("*.lean") if ".lake" not in p.parts]
    if not lean_files:
        print(f"FAIL: no .lean files found under {root}")
        return 1
    hits = scan_tree(root)
    if hits:
        for rel, tok in hits:
            print(f"FAIL: escape hatch {tok!r} in {rel}")
        return 1
    print(f"Escape-hatch scan: OK (0 hits across {len(lean_files)} .lean files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
