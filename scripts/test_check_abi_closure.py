#!/usr/bin/env python3
"""Unit tests for scripts/check-abi-closure.py."""
import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT_PATH = Path(__file__).with_name("check-abi-closure.py")
spec = importlib.util.spec_from_file_location("check_abi_closure", SCRIPT_PATH)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def write_mod(root: Path, dotted: str, content: str) -> None:
    p = root.joinpath(*dotted.split(".")).with_suffix(".lean")
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")


class TestCheckAbiClosure(unittest.TestCase):
    def run_cli(self, pkg: Path, *extra: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT_PATH), "--pkg", str(pkg), *extra],
            capture_output=True,
            text=True,
        )

    def test_missing_root_fails(self):
        with tempfile.TemporaryDirectory() as td:
            res = self.run_cli(Path(td))
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("not found", res.stdout)

    def test_clean_tree_passes_and_ignores_commented_and_string_fakes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_mod(
                root,
                "Wallet.PQ.ABI.HardenedABI",
                '''
                /- outer /- nested
                import Wallet.PQ.Hash.Tip5Canon
                import Wallet.PQ.Kat.Fake
                -/ -/
                -- import Wallet.PQ.Hash.Tip5Canon
                import Wallet.PQ.ABI.Helper
                def fake : String := "@[export wallet_pq_lms_verify]"
                @[export wallet_pq_or_verify]
                def ok : Nat := 0
                ''',
            )
            write_mod(root, "Wallet.PQ.ABI.Helper", "def h : Nat := 1\n")
            write_mod(root, "Wallet.PQ.ABI.SlhKat", "import Wallet.PQ.ABI.HardenedABI\n")
            res = self.run_cli(root, "--strict-no-legacy")
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("check-abi-closure: OK", res.stdout)

    def test_catches_import_all_meta_and_guillemet_tip5canon(self):
        for imp_line in (
            "import all Wallet.PQ.Hash.Tip5Canon",
            "meta import Wallet.PQ.Hash.Tip5Canon",
            "public meta import all Wallet.PQ.Hash.«Tip5Canon»",
            "/- c -/ import Wallet.PQ.Hash.Tip5Canon",
        ):
            with self.subTest(imp_line=imp_line), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                write_mod(root, "Wallet.PQ.ABI.HardenedABI", f"{imp_line}\n")
                write_mod(root, "Wallet.PQ.Hash.Tip5Canon", "def x : Nat := 0\n")
                write_mod(root, "Wallet.PQ.ABI.SlhKat", "def y : Nat := 0\n")
                res = self.run_cli(root)
                self.assertNotEqual(res.returncode, 0, f"should fail for: {imp_line}")
                self.assertIn("Tip5Canon", res.stdout)

    def test_catches_kat_and_legacy_exports_under_strict_no_legacy(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_mod(root, "Wallet.PQ.ABI.HardenedABI", "import Wallet.PQ.ABI.Sneaky\nimport Wallet.PQ.Kat.Foo\n")
            write_mod(root, "Wallet.PQ.ABI.Sneaky", "@[export wallet_pq_lms_verify]\ndef v : Nat := 0\n")
            write_mod(root, "Wallet.PQ.Kat.Foo", "def k : Nat := 0\n")
            write_mod(root, "Wallet.PQ.ABI.SlhKat", "def y : Nat := 0\n")
            res = self.run_cli(root, "--strict-no-legacy")
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("Kat modules", res.stdout)
            self.assertIn("wallet_pq_lms_verify", res.stdout)


if __name__ == "__main__":
    unittest.main()
