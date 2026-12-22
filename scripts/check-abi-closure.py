#!/usr/bin/env python3
"""Static import-closure and export guard for production PQ ABI targets.

Checks the transitive Lean import graph of `Wallet.PQ.ABI.HardenedABI` and
`Wallet.PQ.ABI.SlhKat` without invoking Lean:
  1. Fails if any required root module is missing under `--pkg` (no silent pass).
  2. Fails if `Wallet.PQ.Hash.Tip5Canon` is reachable (its `Fintype CDigest`
     instance OOMs compiled executables at startup).
  3. Fails if any `*Kat` / `Wallet.PQ.Kat*` module is reachable from `HardenedABI`.
  4. With `--strict-no-legacy`, fails if `Wallet.PQ.ABI.ABI` or any legacy C
     export (`wallet_pq_keygen`, `wallet_pq_lms_sign`, `wallet_pq_lms_verify`,
     `wallet_pq_pqk_digests`) is reachable from `HardenedABI`.
  5. Reports transitive external Mathlib/VCVio/HashSig imports and reachable
     `@[export]` symbols so native C ABI coupling remains visible.
"""
import argparse
import os
import re
import sys

IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)(?=\s|$)"
)
EXPORT_RE = re.compile(r"@\[[^\]]*\bexport\s+([A-Za-z0-9_]+)\b[^\]]*\]")
LEGACY_EXPORTS = {
    "wallet_pq_keygen",
    "wallet_pq_lms_sign",
    "wallet_pq_lms_verify",
    "wallet_pq_pqk_digests",
}


def strip_lean_comments(text: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments, preserving strings."""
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


def parse_imports(clean_text: str) -> list[str]:
    """Parse Lean 4 module header imports (stopping after non-import code starts)."""
    imports: list[str] = []
    for line in clean_text.splitlines():
        s = line.strip()
        if not s or s == "module" or s == "prelude":
            continue
        m = IMPORT_RE.match(line)
        if m:
            mod = m.group(1).replace("«", "").replace("»", "")
            imports.append(mod)
        else:
            break
    return imports


def mod_to_path(pkg_root: str, mod: str) -> str:
    return os.path.join(pkg_root, *mod.split(".")) + ".lean"


def walk_closure(
    pkg_root: str, roots: list[str]
) -> tuple[set[str], set[str], dict[str, list[str]], dict[str, list[str]]]:
    local_visited: set[str] = set()
    external: set[str] = set()
    edges: dict[str, list[str]] = {}
    exports_by_mod: dict[str, list[str]] = {}
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in local_visited:
            continue
        path = mod_to_path(pkg_root, mod)
        if not os.path.isfile(path):
            external.add(mod)
            continue
        local_visited.add(mod)
        with open(path, encoding="utf-8") as f:
            clean = strip_lean_comments(f.read())
        imps = parse_imports(clean)
        edges[mod] = imps
        exps = EXPORT_RE.findall(clean)
        if exps:
            exports_by_mod[mod] = exps
        for imp in imps:
            if imp not in local_visited:
                stack.append(imp)
    return local_visited, external, edges, exports_by_mod


def find_path(edges: dict[str, list[str]], start: str, target: str) -> list[str]:
    q = [[start]]
    seen = {start}
    while q:
        path = q.pop(0)
        cur = path[-1]
        if cur == target:
            return path
        for nxt in edges.get(cur, []):
            if nxt not in seen:
                seen.add(nxt)
                q.append(path + [nxt])
    return []


def is_kat_module(mod: str) -> bool:
    return mod == "Wallet.PQ.Kat" or mod.startswith("Wallet.PQ.Kat.") or mod.endswith("Kat")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg", default="packages/pq", help="Path to packages/pq")
    ap.add_argument(
        "--strict-no-legacy",
        action="store_true",
        help="Also fail if HardenedABI transitively imports Wallet.PQ.ABI.ABI or legacy @[export] symbols",
    )
    args = ap.parse_args()

    failed = False
    for root in ("Wallet.PQ.ABI.HardenedABI", "Wallet.PQ.ABI.SlhKat"):
        local_mods, ext_mods, edges, exports_by_mod = walk_closure(args.pkg, [root])
        if root not in local_mods:
            print(f"FAIL: root module {root} not found under --pkg={args.pkg!r}")
            failed = True
            continue

        if "Wallet.PQ.Hash.Tip5Canon" in local_mods:
            chain = " -> ".join(find_path(edges, root, "Wallet.PQ.Hash.Tip5Canon"))
            print(f"FAIL: {root} transitively imports Wallet.PQ.Hash.Tip5Canon (startup OOM): {chain}")
            failed = True

        if root == "Wallet.PQ.ABI.HardenedABI":
            kat_hits = sorted(m for m in local_mods if is_kat_module(m))
            if kat_hits:
                print(f"FAIL: {root} transitively imports Kat modules: {kat_hits}")
                failed = True
            reachable_exports = sorted(sym for syms in exports_by_mod.values() for sym in syms)
            if args.strict_no_legacy:
                if "Wallet.PQ.ABI.ABI" in local_mods:
                    chain = " -> ".join(find_path(edges, root, "Wallet.PQ.ABI.ABI"))
                    print(f"FAIL: {root} transitively imports legacy Wallet.PQ.ABI.ABI: {chain}")
                    failed = True
                legacy_hits = sorted(s for s in reachable_exports if s in LEGACY_EXPORTS)
                if legacy_hits:
                    print(f"FAIL: {root} transitively exports legacy C symbols: {legacy_hits}")
                    failed = True
            print(f"INFO: {root} closure: {len(local_mods)} local modules, {len(ext_mods)} external modules")
            print(f"INFO: reachable @[export] symbols ({len(reachable_exports)}): {', '.join(reachable_exports)}")
            if ext_mods:
                print(f"INFO: external roots: {', '.join(sorted(ext_mods))}")

    if failed:
        return 1
    print("check-abi-closure: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
