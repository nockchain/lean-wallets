#!/usr/bin/env python3
"""Generate the check-map self-test fixtures: one good baseline (EXPECT OK) and one mutation per check."""
from pathlib import Path

SPEC = """# T

## 1. Claims

- [kernel] `Wallet.PQ.foo_eq`: foo equals bar.
- [kernel, in the model] `Wallet.PQ.baz_sound` holds under the
  hypotheses of the model.

## Appendix A. Claim index

- `Wallet.PQ.foo_eq`
- `Wallet.PQ.baz_sound`
"""
MAP = "name\ttier\taxioms\taxioms_module\tspec_section\n" \
      "Wallet.PQ.foo_eq\tkernel\tpropext\tAxA\t1. Claims\n" \
      "Wallet.PQ.baz_sound\tkernel\tpropext, Quot.sound\tAxA\t1. Claims\n"
ROWS = "'Wallet.PQ.foo_eq' depends on axioms: [propext]\n" \
       "'Wallet.PQ.baz_sound' depends on axioms: [propext, Quot.sound]\n" \
       "'Wallet.PQ.someDef' does not depend on any axioms\n"

def case(name, expect, spec=SPEC, mp=MAP, rows=ROWS, extra_rows=None, src=None):
    d = Path(name)
    (d / "rows").mkdir(parents=True, exist_ok=True)
    for old in (d / "rows").glob("*.txt"):
        old.unlink()  # this script's own fixture files only
    (d / "spec.md").write_text(spec)
    (d / "map.tsv").write_text(mp)
    (d / "rows" / "AxA.txt").write_text(rows)
    if extra_rows:
        (d / "rows" / "AxB.txt").write_text(extra_rows)
    if src:
        (d / "src" / "Wallet").mkdir(parents=True, exist_ok=True)
        (d / "src" / "Wallet" / "M.lean").write_text(src)
    (d / "EXPECT").write_text(expect + "\n")

case("00-baseline", "OK")
case("r1-malformed", "R1 malformed", rows=ROWS + "error: unknown identifier 'x'\n")
case("r1-sorry", "R1 non-standard", rows=ROWS.replace("[propext]", "[propext, sorryAx]"))
case("r1-dup-diff", "R1 Wallet.PQ.foo_eq printed with different", extra_rows="'Wallet.PQ.foo_eq' depends on axioms: [propext, Classical.choice]\n")
case("r2-norow", "R2 claim-index name has no row", rows=ROWS.replace("'Wallet.PQ.baz_sound' depends on axioms: [propext, Quot.sound]\n", ""))
case("r2-dup", "R2 duplicate", spec=SPEC + "- `Wallet.PQ.foo_eq`\n")
case("r3-axioms", "R3 axioms column", mp=MAP.replace("foo_eq\tkernel\tpropext\t", "foo_eq\tkernel\tpropext, Quot.sound\t"))
case("r3-module", "R3 module", mp=MAP.replace("foo_eq\tkernel\tpropext\tAxA", "foo_eq\tkernel\tpropext\tAxZ"))
case("r3-section", "R3 spec_section", mp=MAP.replace("foo_eq\tkernel\tpropext\tAxA\t1. Claims", "foo_eq\tkernel\tpropext\tAxA\t-"))
case("r3-extra", "R3 map row not in the claim index", mp=MAP + "Wallet.PQ.extra\tkernel\tpropext\tAxA\t1. Claims\n")
case("r3-missing", "R3 claim-index name not in map", mp="\n".join(MAP.splitlines()[:2]) + "\n")
case("r4-inmodel", "R4 qualified", spec=SPEC.replace("`Wallet.PQ.baz_sound` holds", "`Wallet.PQ.baz_sound` and `Wallet.PQ.ghost_lemma` hold"))
case("r4-continuation", "R4 qualified", spec=SPEC.replace("  hypotheses of the model.", "  hypotheses of `Wallet.PQ.ghost2_eq`."))
case("r4-thmlike", "R4 theorem-like", spec=SPEC.replace("foo equals bar.", "foo equals bar, via `qux_eq`."),
     rows=ROWS + "'Wallet.PQ.qux_eq' depends on axioms: [propext]\n")
case("r5-uncited", "R5", spec=SPEC.replace("- [kernel] `Wallet.PQ.foo_eq`: foo equals bar.\n", "- Plain text.\n"),
     mp=MAP.replace("Wallet.PQ.foo_eq\tkernel\tpropext\tAxA\t1. Claims", "Wallet.PQ.foo_eq\tkernel\tpropext\tAxA\t1. Claims"))

# (1) With --src, a qualified name must match a fully qualified declaration, not just its last component.
SRC = "namespace Wallet.PQ\ndef realDef : Nat := 0\nend Wallet.PQ\n"
case("r4-src-ok", "OK", spec=SPEC.replace("foo equals bar.", "foo equals `Wallet.PQ.realDef`."), src=SRC)
case("r4-src-wrongns", "R4 qualified", spec=SPEC.replace("foo equals bar.", "foo equals `Wallet.WrongNS.realDef`."), src=SRC)
# (2) Two index names sharing a last component; citing only the short name cites neither.
SPEC2 = SPEC.replace("- `Wallet.PQ.baz_sound`\n", "- `Wallet.PQ.baz_sound`\n- `Wallet.PQ.Or.foo_eq`\n").replace(
    "foo equals bar.", "foo equals bar; `Or.foo_eq` too.")
MAP2 = MAP + "Wallet.PQ.Or.foo_eq\tkernel\tpropext\tAxA\t1. Claims\n"
ROWS2 = ROWS + "'Wallet.PQ.Or.foo_eq' depends on axioms: [propext]\n"
case("r5-shared-ok", "OK", spec=SPEC2, mp=MAP2, rows=ROWS2)
case("r5-shared-short", "R3 Wallet.PQ.foo_eq is not cited", spec=SPEC2.replace("- [kernel] `Wallet.PQ.foo_eq`:", "- [kernel] `foo_eq`:"), mp=MAP2, rows=ROWS2)
# A fenced code block must not shift the pairing of later inline spans.
case("r5-fence-ok", "OK", spec=SPEC.replace("## 1. Claims\n", "## 1. Claims\n\n```\nx = 1\n```\n"))
case("r4-after-fence", "R4 qualified", spec=SPEC.replace("## 1. Claims\n", "## 1. Claims\n\n```\nx = 1\n```\n").replace("foo equals bar.", "foo equals `Wallet.PQ.ghost3_eq`."))
