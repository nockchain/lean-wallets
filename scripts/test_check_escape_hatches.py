#!/usr/bin/env python3
"""Unit tests for scripts/check-escape-hatches.py."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

SCRIPT_PATH = Path(__file__).with_name("check-escape-hatches.py")
spec = importlib.util.spec_from_file_location("check_escape_hatches", SCRIPT_PATH)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


class TestCheckEscapeHatches(unittest.TestCase):
    def test_clean_code_and_comments_and_strings(self):
        src = '''
        -- sorry admit native_decide axiom foo : False
        /- outer /- nested sorry axiom bar : False -/ still comment native_decide -/
        def bip39 : List String := ["sorry", "admit", "axiom", "@[extern \\"x\\"]"]
        theorem ok : True := trivial
        '''
        self.assertEqual(mod.scan_text(src), [])

    def test_line_comment_with_block_open_does_not_swallow_code(self):
        src = '''
        -- /- not a block comment start
        theorem bad : False := by sorry
        -- -/
        '''
        self.assertEqual(mod.scan_text(src), ["sorry"])

    def test_detects_all_escape_hatches(self):
        for kw in (
            "sorry",
            "admit",
            "sorryAx",
            "native_decide",
            "bv_decide",
            "ofReduceBool",
            "ofReduceNat",
            "implemented_by",
            "trustCompiler",
        ):
            with self.subTest(kw=kw):
                self.assertIn(kw, mod.scan_text(f"theorem t : True := {kw}"))

    def test_detects_extern_and_attributed_public_axiom(self):
        self.assertIn("@[extern]", mod.scan_text('@[extern "c_fn"] opaque f : Nat'))
        self.assertIn("axiom", mod.scan_text("@[simp] public axiom cheat : False"))
        self.assertIn("axiom", mod.scan_text("private noncomputable axiom cheat2 : False"))

    def test_scan_tree_ignores_dot_lake(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Good.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            lake_dir = root / ".lake" / "packages"
            lake_dir.mkdir(parents=True)
            (lake_dir / "Dep.lean").write_text("theorem bad : False := sorry\n", encoding="utf-8")
            self.assertEqual(mod.scan_tree(root), [])


if __name__ == "__main__":
    unittest.main()
