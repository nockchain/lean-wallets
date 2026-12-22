#!/usr/bin/env python3
"""Check the theorem map against the spec and a gate log of `#print axioms` rows.

Usage:
  check-map.py [--strict-theorems] SPEC.md MAP.tsv ROWS_DIR [--src LEAN_DIR]   check; exit 1 on any FAIL
  check-map.py [--strict-theorems] --part 1|2 doc/CAMERA-READY.md MAP.tsv ROWS_DIR [--src LEAN_DIR]   the same, on Part I or II of the document
  check-map.py --selftest                    run the mutation fixtures in map/selftest/; each must FAIL its check

ROWS_DIR holds one text file per Axioms module, as printed by `lake env lean <file>`. Every non-empty line must be
  'Name' depends on axioms: [a, b]   or   'Name' does not depend on any axioms
A name may be printed by several modules; it must then carry the same axiom set each time.

MAP.tsv columns: name, tier, axioms, axioms_module, spec_section (header line `name ...` is optional).

Checks (FAIL lines; exit 1 if any):
  R1 rows: every line well-formed; axioms within {propext, Classical.choice, Quot.sound} (so no sorryAx or
     Lean.ofReduceBool); a repeated name has the same axioms every time.
  R2 claim index (spec Appendix A, `- `name`` lines): no duplicates; every name has a row.
  R3 map: exactly the claim-index names (no extra, none missing, no duplicates); tier = kernel; the axioms column
     equals the row's axiom set; axioms_module is a module that prints the name; spec_section is a heading of the
     spec and the name is cited in that section.
  R4 spec body: every block (bullet item or paragraph, with its continuation lines) tagged `[kernel...]`
     (including `[kernel, in the model]`) is scanned; every backticked span is tokenised. A fully qualified name
     (`Wallet.`/`NockchainTx.`/`Nock.`) must be a claim-index name, or (WARN) a definition or module: a row name,
     or with --src a fully qualified declaration / module of the Lean sources, without a theorem-like suffix. Anything else FAILs. An unqualified token that is the last component
     of exactly one claim-index name is accepted; one that names a row but no index entry is a WARN (a definition)
     or a FAIL if it has a theorem-like suffix (_eq, _iff, _le, _lt, _correct, _sound, _nodup, _cma*, _canonical,
     _injective, _length, _valid*, _bad*, _refuse*).
  R5 every claim-index name is cited in the spec outside Appendix A. A cited token counts for a name only if it denotes
     exactly one claim-index name (the full name, or a dotted suffix of it); a short name shared by two index entries
     cites neither. R3's section check uses the same rule.
  --src: qualified names are matched against fully qualified declaration names (namespace blocks tracked).
"""
import re
import sys
from pathlib import Path

STD = {"propext", "Classical.choice", "Quot.sound"}
ROW = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
QUAL = ("Wallet.", "NockchainTx.", "Nock.")
THM_SUFFIX = re.compile(r"(_eq|_iff|_le|_lt|_correct|_sound|_nodup|_cma\w*|_canonical|_injective|_length|_valid\w*|_bad\w*|_refuse\w*)'?$")
BLOCK_START = re.compile(r"^\s*(?:[-*] |\d+\. )")

FAILS = []


def fail(msg):
    FAILS.append(msg)
    print("FAIL", msg)


def read_rows(d):
    rows, where = {}, {}
    files = sorted(Path(d).glob("*.txt"))
    if not files:
        fail(f"R1 no row files in {d}")
    for f in files:
        for n, line in enumerate(f.read_text().splitlines(), 1):
            s = line.strip()
            if not s:
                continue
            m = ROW.match(s)
            if not m:
                fail(f"R1 malformed row line {f.name}:{n}: {s[:120]}")
                continue
            name, ax = m.group(1), m.group(2)
            axs = frozenset(a.strip() for a in ax.split(",")) if ax else frozenset()
            if name in rows and rows[name] != axs:
                fail(f"R1 {name} printed with different axiom sets")
            rows.setdefault(name, axs)
            where.setdefault(name, set()).add(f.stem)
    return rows, where


def split_spec(text):
    m = re.search(r"^#{2,3} Appendix A", text, re.M)
    if not m:
        fail("R2 no 'Appendix A' heading (## or ###) in spec")
        return [], text
    i = m.start()
    n = re.search(r"^#{2,3} ", text[m.end():], re.M)
    j = m.end() + n.start() if n else len(text)
    block = text[i:j]
    rest = text[:i] + text[j:]
    return re.findall(r"^- `([^`]+)`", block, re.M), rest


def part_text(doc, part):
    """Text of Part 1 or 2 of doc/CAMERA-READY.md. Part I has no Appendix A: its section 5 (theorem index, names
    separated by ' . ', a name followed by '(no row)' has no row) is turned into an Appendix A claim index of the
    names that have a row."""
    t = Path(doc).read_text()
    a = t.index("\n## Part I:")
    b = t.index("\n## Part II:")
    c = t.index("\n## Build and verify")
    if part == 2:
        return t[b:c]
    seg = t[a:b]
    k = seg.index("\n### 5. Theorem index")
    names = []
    for line in seg[k:].splitlines():
        if line.startswith("`"):
            names = [n for n, nr in re.findall(r"`([^`]+)`( \(no row\))?", line) if not nr]
    return seg[:k] + "\n### Appendix A. Claim index\n\n" + "\n".join(f"- `{n}`" for n in names) + "\n"


def blocks(body):
    """Yield (heading, block) for bullet items / paragraphs with their continuation lines.
    A bullet more indented than the block's first line stays inside the block."""
    heading, cur = "-", []
    for line in body.splitlines():
        if line.startswith("#"):
            if cur:
                yield heading, "\n".join(cur)
                cur = []
            heading = line.lstrip("#").strip()
            continue
        if not line.strip():
            if cur:
                yield heading, "\n".join(cur)
                cur = []
            continue
        if BLOCK_START.match(line) and cur:
            first_indent = len(cur[0]) - len(cur[0].lstrip())
            indent = len(line) - len(line.lstrip())
            if indent <= first_indent:
                yield heading, "\n".join(cur)
                cur = []
        cur.append(line)
    if cur:
        yield heading, "\n".join(cur)


def headings(body):
    return {l.lstrip("#").strip() for l in body.splitlines() if l.startswith("#")}


FENCE = re.compile(r"^\s*```.*?^\s*```[^\n]*$", re.M | re.S)


def tokens(text):
    """Identifier tokens of every inline code span. Fenced code blocks are removed first: their triple backticks would
    otherwise shift the pairing of every later inline span."""
    out = []
    text = FENCE.sub("", text)
    for span in re.findall(r"`([^`]+)`", text):
        out += re.findall(r"[A-Za-z_][\w.'?!]*", span)
    return out


def lean_decls(src):
    """Fully qualified names of the declarations in the Lean sources (namespace blocks tracked), theorem/lemma names, and every module name."""
    decls, thms, mods = set(), set(), set()
    pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|public)\s+)*"
                     r"(def|theorem|lemma|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[]+)")
    ns_open = re.compile(r"^\s*namespace\s+(\S+)")
    sec_open = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
    end = re.compile(r"^\s*end\b\s*(\S*)")
    for f in Path(src).rglob("*.lean"):
        if ".lake" in f.parts:
            continue
        mods.add(".".join(f.relative_to(src).with_suffix("").parts))
        stack = []  # entries: list of namespace components, or None for a section
        code = re.sub(r"/-.*?-/", "", f.read_text(errors="replace"), flags=re.S)  # comments (incl. doc) dropped
        code = re.sub(r"--.*$", "", code, flags=re.M)
        for line in code.splitlines():
            m = ns_open.match(line)
            if m:
                stack.append(m.group(1).split("."))
                continue
            m = sec_open.match(line)
            if m:
                stack.append(None)
                continue
            m = end.match(line)
            if m and stack:
                stack.pop()
                continue
            m = pat.match(line)
            if m:
                kind, name = m.group(1), m.group(2)
                if name.startswith("_root_."):
                    fq = name[len("_root_."):]
                else:
                    ns = [c for e in stack if e for c in e]
                    fq = ".".join(ns + [name])
                decls.add(fq)
                if kind in ("theorem", "lemma"):
                    thms.add(fq)
    return decls, thms, mods


def resolve(tok, idx):
    """The claim-index names that a cited token can denote: exact, or a dotted suffix."""
    return [n for n in idx if n == tok or n.endswith("." + tok)]


def cited_names(toks, idx):
    """Claim-index names cited by some token that resolves to exactly one of them."""
    out = set()
    for t in set(toks):
        r = resolve(t, idx)
        if len(r) == 1:
            out.add(r[0])
    return out


def check(spec, mapf, rowsd, src=None, strict_theorems=False):
    rows, where = read_rows(rowsd)
    decls, thms, mods = lean_decls(src) if src else (None, set(), None)
    bad = [(n, a) for n, a in rows.items() if not a <= STD]
    for n, a in bad:
        fail(f"R1 non-standard axioms {n}: {sorted(a - STD)}")
    print(f"R1 names={len(rows)} non_std={len(bad)}")

    text = Path(spec).read_text()
    idx, body = split_spec(text)
    seen = set()
    for n in idx:
        if n in seen:
            fail(f"R2 duplicate claim-index entry {n}")
        seen.add(n)
        if n not in rows:
            fail(f"R2 claim-index name has no row: {n}")
    print(f"R2 claim_index={len(idx)}")

    heads = headings(body)
    sect_text = {}
    for h, b in blocks(body):
        sect_text[h] = sect_text.get(h, "") + "\n" + b
    mp = {}
    lines = [l for l in Path(mapf).read_text().splitlines() if l.strip() and not l.startswith("#")]
    if lines and lines[0].split("\t")[0] == "name":
        lines = lines[1:]
    for k, line in enumerate(lines, 1):
        cols = line.split("\t")
        if len(cols) != 5:
            fail(f"R3 map line {k} has {len(cols)} columns, expected 5")
            continue
        name, tier, ax, mod, sec = cols
        if name in mp:
            fail(f"R3 duplicate map row {name}")
        mp[name] = cols
        if name not in seen:
            fail(f"R3 map row not in the claim index: {name}")
            continue
        if tier != "kernel":
            fail(f"R3 tier {tier!r} for claim-index name {name}")
        if name in rows:
            want = frozenset(a.strip() for a in ax.split(",") if a.strip())
            if want != rows[name]:
                fail(f"R3 axioms column for {name} is {sorted(want)}, row says {sorted(rows[name])}")
            if mod not in where.get(name, set()):
                fail(f"R3 module {mod!r} does not print {name} (printed by {sorted(where.get(name, set()))})")
        if sec not in heads:
            fail(f"R3 spec_section {sec!r} of {name} is not a spec heading")
        else:
            st = sect_text.get(sec, "")
            if name not in cited_names(tokens(st), idx):
                fail(f"R3 {name} is not cited in its spec_section {sec!r}")
    for n in idx:
        if n not in mp:
            fail(f"R3 claim-index name not in map: {n}")
    print(f"R3 map_rows={len(mp)}")

    last = {}
    for n in idx:
        last.setdefault(n.split(".")[-1], []).append(n)
    rowlast = {}
    for n in rows:
        rowlast.setdefault(n.split(".")[-1], []).append(n)
    warns = kblocks = 0
    for h, b in blocks(body):
        if "[kernel" not in b:
            continue
        kblocks += 1
        for tok in tokens(b):
            if tok.startswith(QUAL):
                if tok in seen:
                    continue
                known = (tok in rows or (decls is not None and (tok in decls or tok in mods))
                         or any(n.startswith(tok + ".") for n in idx))  # a namespace of claim-index names
                is_thm = bool(THM_SUFFIX.search(tok)) or (strict_theorems and tok in thms)
                if known and not is_thm:
                    warns += 1
                    print(f"WARN R4 qualified definition/module, no claim-index entry: {tok} (in {h!r})")
                else:
                    fail(f"R4 qualified name in a [kernel] block is not a claim-index entry or a known definition: {tok} (in {h!r})")
                continue
            if len(resolve(tok, idx)) == 1:
                continue
            if "." in tok:
                tok = tok.split(".")[-1]
            if tok in rowlast:
                is_thm_unqual = bool(THM_SUFFIX.search(tok)) or (
                    strict_theorems and any(full in thms for full in rowlast[tok])
                )
                if is_thm_unqual:
                    fail(f"R4 theorem-like name with a row but no claim-index entry: {tok} (in {h!r})")
                else:
                    warns += 1
                    print(f"WARN R4 name with a row but no claim-index entry (a definition?): {tok} (in {h!r})")
    print(f"R4 kernel_blocks={kblocks} warn={warns}")

    cn = cited_names(tokens(body), idx)
    unc = [n for n in idx if n not in cn]
    for n in unc:
        fail(f"R5 claim-index name not cited in the spec body: {n}")
    print(f"R5 uncited={len(unc)}")


def selftest():
    base = Path(__file__).parent / "selftest"
    cases = sorted(p for p in base.iterdir() if p.is_dir()) if base.is_dir() else []
    missed = 0
    for c in cases:
        want = (c / "EXPECT").read_text().strip()
        FAILS.clear()
        print(f"== selftest {c.name}: expect {want}")
        check(
            c / "spec.md",
            c / "map.tsv",
            c / "rows",
            src=(c / "src") if (c / "src").is_dir() else None,
            strict_theorems=(c / "STRICT").exists(),
        )
        ok = (not FAILS) if want == "OK" else any(f.startswith(want) for f in FAILS)
        print(f"== {c.name}: {'ok' if ok else 'NOT CAUGHT'}")
        missed += 0 if ok else 1
    print(f"selftest: {len(cases)} cases, {missed} not caught")
    return 1 if missed or not cases else 0


def main():
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    args = sys.argv[1:]
    part = None
    if "--part" in args:
        k = args.index("--part")
        part = int(args[k + 1])
        del args[k:k + 2]
    src = None
    if "--src" in args:
        k = args.index("--src")
        src = args[k + 1]
        del args[k:k + 2]
    strict_theorems = False
    if "--strict-theorems" in args:
        args.remove("--strict-theorems")
        strict_theorems = True
    if strict_theorems and not src:
        sys.exit("error: --strict-theorems requires --src")
    if len(args) != 3:
        sys.exit(__doc__)
    tmp_path = None
    try:
        if part:
            import tempfile
            extracted = part_text(args[0], part)
            with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8") as tf:
                tmp_path = tf.name
                tf.write(extracted)
            args[0] = tmp_path
        check(*args, src=src, strict_theorems=strict_theorems)
        print("check-map: " + ("OK" if not FAILS else f"{len(FAILS)} FAIL"))
        sys.exit(1 if FAILS else 0)
    finally:
        if tmp_path:
            Path(tmp_path).unlink(missing_ok=True)


if __name__ == "__main__":
    main()
