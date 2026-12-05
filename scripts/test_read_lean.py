#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Unit tests for `scripts/read_lean.py` (proof-omitted Lean 4 reader + `.ilean` clamping)."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import read_lean as rl  # noqa: E402


def _write_lean_and_ilean(
    root: Path,
    rel_lean: str,
    lean_text: str,
    decls: dict[str, list[int]] | None = None,
    *,
    ilean_mtime_delta: float = 10.0,
) -> tuple[Path, Path | None]:
  lean_path = root / rel_lean
  lean_path.parent.mkdir(parents=True, exist_ok=True)
  lean_path.write_text(lean_text, encoding="utf-8")
  if decls is None:
    return lean_path, None
  rel_ilean = Path(rel_lean).with_suffix(".ilean")
  ilean_path = root / ".lake" / "build" / "lib" / "lean" / rel_ilean
  ilean_path.parent.mkdir(parents=True, exist_ok=True)
  payload = {"version": 4, "module": "TestMod", "decls": decls, "references": {}}
  ilean_path.write_text(json.dumps(payload), encoding="utf-8")
  lean_mtime = lean_path.stat().st_mtime
  os.utime(ilean_path, (lean_mtime + ilean_mtime_delta, lean_mtime + ilean_mtime_delta))
  return lean_path, ilean_path


class ReadLeanElisionTests(unittest.TestCase):
  def test_omits_multiline_theorem_preserves_defs_short_proofs_and_line_numbers(self) -> None:
    src = "\n".join([
        "import Mathlib.Init",
        "",
        "namespace Foo",
        "",
        "/-- A definition whose body MUST stay visible. -/",
        "def myDef (n : Nat) : Nat :=",
        "  let a := n + 1",
        "  a * 2",
        "",
        "structure Carrier where",
        "  x : Nat",
        "  y : Nat",
        "",
        "/-- Single-line proof stays inline by default. -/",
        "theorem short_inline (n : Nat) : n = n := rfl",
        "",
        "/-- 1-line tactic tail stays inline under default min_proof_lines=2. -/",
        "lemma short_tail (n : Nat) : n + 0 = n := by",
        "  simp",
        "",
        "/-- Multi-line theorem proof gets omitted with exact line range. -/",
        "theorem multi_line (n : Nat) : n + 1 = 1 + n := by",
        "  have h1 : n + 1 = Nat.succ n := rfl",
        "  have h2 : 1 + n = Nat.succ n := Nat.one_add n",
        "  rw [h1, h2]",
        "",
        "megatheorem big_stmt (n : Nat) : n = n := by",
        "  have h : n = n := rfl",
        "  exact h",
        "",
        "end Foo",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Test.lean", src)
      res = rl.read_lean_file(p, display_path="Test.lean")
      self.assertEqual(res.omitted_proof_count, 1)
      self.assertEqual(res.omitted_line_count, 3)
      self.assertFalse(res.used_ilean)

      # `def` and `structure` bodies are preserved intact.
      self.assertIn(" 6: def myDef (n : Nat) : Nat :=", res.text)
      self.assertIn(" 7:   let a := n + 1", res.text)
      self.assertIn(" 8:   a * 2", res.text)
      self.assertIn("10: structure Carrier where", res.text)
      self.assertIn("12:   y : Nat", res.text)

      # 1-line inline and 1-line tail stay visible under default threshold=2.
      self.assertIn("15: theorem short_inline (n : Nat) : n = n := rfl", res.text)
      self.assertIn("18: lemma short_tail (n : Nat) : n + 0 = n := by", res.text)
      self.assertIn("19:   simp", res.text)

      # Multi-line theorem omitted with exact L23-L25 marker, preserving line 27 numbering.
      self.assertIn(
          "22: theorem multi_line (n : Nat) : n + 1 = 1 + n := by ... -- [3 lines omitted: L23-L25]",
          res.text,
      )
      self.assertNotIn("Nat.one_add", res.text)
      # `megatheorem` is preserved verbatim (never elided as a theorem).
      self.assertIn("27: megatheorem big_stmt (n : Nat) : n = n := by", res.text)
      self.assertIn("29:   exact h", res.text)
      self.assertIn("31: end Foo", res.text)

      # With `--min-proof-lines 1`, the 1-line tail collapses with singular "1 line".
      res1 = rl.read_lean_file(p, display_path="Test.lean", min_proof_lines=1)
      self.assertEqual(res1.omitted_proof_count, 2)
      self.assertIn(
          "18: lemma short_tail (n : Nat) : n + 0 = n := by ... -- [1 line omitted: L19-L19]",
          res1.text,
      )

      # With `--min-proof-lines 0`, even 1-line inline proofs collapse.
      res0 = rl.read_lean_file(p, display_path="Test.lean", min_proof_lines=0)
      self.assertEqual(res0.omitted_proof_count, 3)
      self.assertIn(
          "15: theorem short_inline (n : Nat) : n = n := ... -- [proof omitted: L15]",
          res0.text,
      )

      # With `--with-proofs`, nothing is omitted.
      res_full = rl.read_lean_file(p, display_path="Test.lean", with_proofs=True)
      self.assertEqual(res_full.omitted_proof_count, 0)
      self.assertIn("24:   have h2 : 1 + n = Nat.succ n := Nat.one_add n", res_full.text)
      self.assertIn("full proofs, full", res_full.text)

  def test_term_proof_where_proof_and_equation_compiler_arms(self) -> None:
    src = "\n".join([
        "theorem term_proof (a b : Nat) :",
        "    a + b = b + a :=",
        "  Nat.add_comm",
        "    a",
        "    b",
        "",
        "theorem eqn_proof : ∀ n : Nat, n = n",
        "  | 0 =>",
        "    rfl",
        "  | n + 1 =>",
        "    congrArg Nat.succ (eqn_proof n)",
        "",
        "theorem where_proof (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q where",
        "  left := hp",
        "  right := hq",
        "",
        "theorem with_where_helper (n : Nat) : n = n := by",
        "  exact helper",
        "where",
        "  helper : n = n := by",
        "    rfl",
        "",
        "def after_all : Nat := 42",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Syntax.lean", src)
      res = rl.read_lean_file(p, display_path="Syntax.lean")
      self.assertEqual(res.omitted_proof_count, 4)
      self.assertIn(" 2:     a + b = b + a := ... -- [3 lines omitted: L3-L5]", res.text)
      self.assertIn(" 7: theorem eqn_proof : ∀ n : Nat, n = n | ... -- [4 lines omitted: L8-L11]", res.text)
      self.assertIn("13: theorem where_proof (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q where ... -- [2 lines omitted: L14-L15]", res.text)
      self.assertIn("17: theorem with_where_helper (n : Nat) : n = n := by ... -- [4 lines omitted: L18-L21]", res.text)
      self.assertNotIn("helper : n = n", res.text)
      self.assertIn("23: def after_all : Nat := 42", res.text)

  def test_let_have_and_match_inside_theorem_type_are_preserved(self) -> None:
    src = "\n".join([
        "theorem tricky_sig (n : Nat) :",
        "    let m := n + 1",
        "    have _ : m > 0 := Nat.succ_pos n",
        "    (match n with",
        "      | 0 => 0",
        "      | k + 1 => k) ≤ n := by",
        "  cases n with",
        "  | zero => exact Nat.le_refl 0",
        "  | succ k => exact Nat.le_succ k",
        "",
        "def sentinel : Nat := 1",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Tricky.lean", src)
      res = rl.read_lean_file(p, display_path="Tricky.lean")
      self.assertEqual(res.omitted_proof_count, 1)
      # Signature lines L1-L6 must ALL remain intact!
      self.assertIn(" 2:     let m := n + 1", res.text)
      self.assertIn(" 3:     have _ : m > 0 := Nat.succ_pos n", res.text)
      self.assertIn(" 5:       | 0 => 0", res.text)
      self.assertIn(" 6:       | k + 1 => k) ≤ n := by ... -- [3 lines omitted: L7-L9]", res.text)
      self.assertIn("11: def sentinel : Nat := 1", res.text)

  def test_custom_mathlib_commands_after_theorem_not_swallowed(self) -> None:
    src = "\n".join([
        "@[to_additive]",
        "theorem foo : True := by",
        "  have h := True.intro",
        "  exact h",
        "",
        "initialize_simps_projections MyStruct (toFun → apply)",
        "recommended_spelling \"foo\" for \"bar\" in [Foo]",
        "assert_not_exists Ring",
        "",
        "def keep_me : Nat := 0",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "CustomCmd.lean", src)
      res = rl.read_lean_file(p, display_path="CustomCmd.lean")
      self.assertEqual(res.omitted_proof_count, 1)
      self.assertIn(" 2: theorem foo : True := by ... -- [2 lines omitted: L3-L4]", res.text)
      self.assertIn(" 6: initialize_simps_projections MyStruct (toFun → apply)", res.text)
      self.assertIn(" 7: recommended_spelling", res.text)
      self.assertIn(" 8: assert_not_exists Ring", res.text)
      self.assertIn("10: def keep_me : Nat := 0", res.text)

  def test_mutual_block_and_guillemet_names(self) -> None:
    src = "\n".join([
        "mutual",
        "  theorem «even-ok» (n : Nat) : True := by",
        "    have h := True.intro",
        "    exact h",
        "",
        "  theorem «odd-ok» (n : Nat) : True := by",
        "    have h := True.intro",
        "    exact h",
        "end",
        "",
        "def post_mutual : Nat := 7",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Mutual.lean", src)
      res = rl.read_lean_file(p, display_path="Mutual.lean")
      self.assertEqual(res.omitted_proof_count, 2)
      self.assertIn(" 2:   theorem «even-ok» (n : Nat) : True := by ... -- [2 lines omitted: L3-L4]", res.text)
      self.assertIn(" 6:   theorem «odd-ok» (n : Nat) : True := by ... -- [2 lines omitted: L7-L8]", res.text)
      self.assertIn(" 9: end", res.text)
      self.assertIn("11: def post_mutual : Nat := 7", res.text)

  def test_no_comments_flag_strips_comments_and_collapses_blanks(self) -> None:
    src = "\n".join([
        "/-!",
        "Module docstring.",
        "-/",
        "",
        "/-- Decl doc -/",
        "theorem t : True := by",
        "  -- inner comment",
        "  have h := True.intro",
        "  exact h",
        "",
        "def d : Nat := 1 -- trailing comment",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Comments.lean", src)
      res = rl.read_lean_file(p, display_path="Comments.lean", include_comments=False)
      self.assertNotIn("Module docstring", res.text)
      self.assertNotIn("Decl doc", res.text)
      self.assertNotIn("trailing comment", res.text)
      self.assertIn(" 6: theorem t : True := by ... -- [3 lines omitted: L7-L9]", res.text)
      self.assertIn("11: def d : Nat := 1", res.text)


class ReadLeanIleanClampingTests(unittest.TestCase):
  def test_fresh_ilean_clamps_unknown_custom_command_after_theorem(self) -> None:
    src = "\n".join([
        "theorem my_thm : True := by",
        "  have h := True.intro",
        "  exact h",
        "totally_custom_user_macro_cmd foo bar",
        "def after_macro : Nat := 1",
    ]) + "\n"
    # 0-indexed lines: theorem my_thm is L0..L2 (1-indexed L1..L3), sel line 0.
    decls = {"MyMod.my_thm": [0, 0, 2, 9, 0, 8, 0, 14]}

    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      p, _ = _write_lean_and_ilean(root, "PaperLib/Demo.lean", src, decls=decls, ilean_mtime_delta=10.0)

      # Without `.ilean`, `totally_custom_user_macro_cmd` is unknown so it gets swallowed.
      res_no = rl.read_lean_file(p, display_path="PaperLib/Demo.lean", use_ilean=False)
      self.assertFalse(res_no.used_ilean)
      self.assertNotIn("totally_custom_user_macro_cmd", res_no.text)

      # With fresh `.ilean`, exact compiler end line L3 preserves L4!
      res_il = rl.read_lean_file(p, display_path="PaperLib/Demo.lean", use_ilean=True)
      self.assertTrue(res_il.used_ilean)
      self.assertIn("1: theorem my_thm : True := by ... -- [2 lines omitted: L2-L3]", res_il.text)
      self.assertIn("4: totally_custom_user_macro_cmd foo bar", res_il.text)
      self.assertIn("5: def after_macro : Nat := 1", res_il.text)

  def test_stale_ilean_is_ignored(self) -> None:
    src = "\n".join([
        "theorem my_thm : True := by",
        "  have h := True.intro",
        "  exact h",
        "totally_custom_user_macro_cmd foo bar",
    ]) + "\n"
    decls = {"MyMod.my_thm": [0, 0, 2, 9, 0, 8, 0, 14]}

    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      # `.ilean` is older than `.lean` -> must be ignored!
      p, _ = _write_lean_and_ilean(root, "PaperLib/Stale.lean", src, decls=decls, ilean_mtime_delta=-10.0)
      res = rl.read_lean_file(p, display_path="PaperLib/Stale.lean", use_ilean=True)
      self.assertFalse(res.used_ilean)
      self.assertIn(", source) ===", res.text)

  def test_mismatched_name_ilean_does_not_corrupt(self) -> None:
    src = "\n".join([
        "theorem actual_name : True := by",
        "  have h1 := True.intro",
        "  have h2 := h1",
        "  exact h2",
    ]) + "\n"
    # Wrong name at line 0 with bogus truncated end line 1.
    decls = {"MyMod.different_name": [0, 0, 1, 5, 0, 8, 0, 22]}

    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      p, _ = _write_lean_and_ilean(root, "PaperLib/Mismatch.lean", src, decls=decls, ilean_mtime_delta=10.0)
      res = rl.read_lean_file(p, display_path="PaperLib/Mismatch.lean", use_ilean=True)
      self.assertFalse(res.used_ilean)
      # Full proof L2-L4 omitted via source fallback, not truncated at L2.
      self.assertIn("1: theorem actual_name : True := by ... -- [3 lines omitted: L2-L4]", res.text)


class ReadLeanScopeSliceAndCliTests(unittest.TestCase):
  def test_active_scope_header_respects_closed_sections_and_open_in(self) -> None:
    src = "\n".join([
        "universe u",
        "namespace Outer",
        "open Nat",
        "section Closed",
        "variable (closedVar : Nat)",
        "end Closed",
        "section Active",
        "variable {X : Type u}",
        "  [Inhabited X]",
        "open Classical in",
        "theorem one_off : True := trivial",
        "open scoped",
        "  Real in",
        "theorem two_off : True := trivial",
        "",
        "/-- Target declaration. -/",
        "@[simp]",
        "theorem target_thm (x : X) : x = x := by",
        "  have h : x = x := rfl",
        "  exact h",
        "end Active",
        "end Outer",
    ]) + "\n"

    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Scope.lean", src)
      res = rl.read_lean_file(p, display_path="Scope.lean", start_line=16, end_line=22)
      self.assertIn("-- [active scope from L1-L15]", res.text)
      self.assertIn(" 1: universe u", res.text)
      self.assertIn(" 2: namespace Outer", res.text)
      self.assertIn(" 3: open Nat", res.text)
      self.assertIn(" 7: section Active", res.text)
      self.assertIn(" 8: variable {X : Type u}", res.text)
      self.assertIn(" 9:   [Inhabited X]", res.text)
      # Closed section & `open ... in` must NOT appear in active scope.
      self.assertNotIn("closedVar", res.text)
      self.assertNotIn("open Classical in", res.text)
      self.assertNotIn("open scoped", res.text)

      # `--decl target_thm` includes docstring, `@[simp]`, active scope, and elided proof.
      res_decl = rl.read_lean_file(p, display_path="Scope.lean", decl_patterns=["target_thm"])
      self.assertIn("-- [active scope before L16]", res_decl.text)
      self.assertIn("16: /-- Target declaration. -/", res_decl.text)
      self.assertIn("17: @[simp]", res_decl.text)
      self.assertIn("18: theorem target_thm (x : X) : x = x := by ... -- [2 lines omitted: L19-L20]", res_decl.text)
      self.assertNotIn("end Outer", res_decl.text)

      # `--no-context` omits scope header.
      res_noc = rl.read_lean_file(p, display_path="Scope.lean", start_line=16, end_line=22, include_context=False)
      self.assertNotIn("active scope", res_noc.text)

  def test_truncation_continuation_hint_and_no_line_numbers(self) -> None:
    lines = [f"def d{i} : Nat := {i}" for i in range(1, 21)]
    with tempfile.TemporaryDirectory() as td:
      p, _ = _write_lean_and_ilean(Path(td), "Many.lean", "\n".join(lines) + "\n")
      res = rl.read_lean_file(p, display_path="Many.lean", max_lines=5)
      self.assertTrue(res.truncated)
      self.assertEqual(res.emitted_lines, 5)
      self.assertEqual(res.next_orig_line, 6)
      self.assertIn("continue with `-L 6` or `--max-lines 0`", res.text)

      res_noln = rl.read_lean_file(p, display_path="Many.lean", start_line=1, end_line=2, show_line_numbers=False)
      self.assertIn("\ndef d1 : Nat := 1\ndef d2 : Nat := 2", res_noln.text)

  def test_module_resolution_inline_range_and_cli_exit_codes(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      _write_lean_and_ilean(
          root,
          ".lake/packages/mathlib/Mathlib/Demo/Mod.lean",
          "def a : Nat := 1\ntheorem b : True := by\n  have h := True.intro\n  exact h\ndef c : Nat := 2\n",
      )
      _write_lean_and_ilean(
          root,
          "PaperLib/Demo/Local.lean",
          "def localDef : Nat := 9\n",
      )

      buf = io.StringIO()
      err = io.StringIO()
      with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
        rc = rl.main(["--repo-root", str(root), "Mathlib.Demo.Mod:1-5", "PaperLib.Demo.Local"])
      self.assertEqual(rc, 0)
      self.assertEqual(err.getvalue(), "")
      out = buf.getvalue()
      self.assertIn("Mathlib/Demo/Mod.lean L1-5", out)
      self.assertIn("2: theorem b : True := by ... -- [2 lines omitted: L3-L4]", out)
      self.assertIn("1: def localDef : Nat := 9", out)

      # Missing target returns exit code 1 with error on stderr.
      buf2 = io.StringIO()
      err2 = io.StringIO()
      with contextlib.redirect_stdout(buf2), contextlib.redirect_stderr(err2):
        rc2 = rl.main(["--repo-root", str(root), "Mathlib.DoesNotExist.Nope"])
      self.assertEqual(rc2, 1)
      self.assertIn("Lean file or module not found", err2.getvalue())

  def test_max_bytes_prevents_head_truncation_and_zero_lifts_both_caps(self) -> None:
    # 500 lines x ~60B = ~30KB, well above DEFAULT_MAX_BYTES (15,000B).
    lines = [f"def item_{i:04d} (x : Nat) : Nat := x + {i} * 12345" for i in range(1, 501)]
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      _write_lean_and_ilean(root, "PaperLib/Big.lean", "\n".join(lines) + "\n")

      # Default CLI invocation stays strictly <= DEFAULT_MAX_BYTES, preserves header + L1,
      # and emits a clean `-L <next>` continuation hint.
      buf = io.StringIO()
      with contextlib.redirect_stdout(buf):
        rc = rl.main(["--repo-root", str(root), "PaperLib/Big.lean"])
      self.assertEqual(rc, 0)
      out = buf.getvalue()
      self.assertLessEqual(len(out.encode("utf-8")), rl.DEFAULT_MAX_BYTES + 2)
      self.assertTrue(out.startswith("=== PaperLib/Big.lean (500L -> 500L,"))
      self.assertIn("  1: def item_0001", out)
      self.assertIn("... [truncated at ", out)
      self.assertIn("continue with `-L ", out)
      self.assertIn("`--max-bytes 0`", out)

      # Explicit `--max-lines 0` (e.g. redirecting to a file) lifts default `--max-bytes` too.
      buf_all = io.StringIO()
      with contextlib.redirect_stdout(buf_all):
        rc_all = rl.main(["--repo-root", str(root), "PaperLib/Big.lean", "--max-lines 0".split()[0], "0"])
      self.assertEqual(rc_all, 0)
      out_all = buf_all.getvalue()
      self.assertIn("500: def item_0500", out_all)
      self.assertNotIn("truncated", out_all)

      # Explicit `--max-bytes 0` also lifts default `--max-lines`.
      buf_all2 = io.StringIO()
      with contextlib.redirect_stdout(buf_all2):
        rc_all2 = rl.main(["--repo-root", str(root), "PaperLib/Big.lean", "--max-bytes", "0"])
      self.assertEqual(rc_all2, 0)
      self.assertIn("500: def item_0500", buf_all2.getvalue())
      self.assertNotIn("truncated", buf_all2.getvalue())

  def test_batch_water_filling_multi_ranges_and_directory_expansion(self) -> None:
    big_a = "\n".join(f"def bigA_{i:03d} (n : Nat) : Nat := n + {i} * 9999" for i in range(1, 351)) + "\n"
    big_b = "\n".join(f"def bigB_{i:03d} (n : Nat) : Nat := n + {i} * 8888" for i in range(1, 351)) + "\n"
    small_c = (
        "namespace Topic\nvariable (k : Nat)\n"
        + "\n".join(f"def smallC_{i} : Nat := {i}" for i in range(3, 21))
        + "\nend Topic\n"
    )
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      _write_lean_and_ilean(root, "PaperLib/Topic/A.lean", big_a)
      _write_lean_and_ilean(root, "PaperLib/Topic/B.lean", big_b)
      _write_lean_and_ilean(root, "PaperLib/Topic/C.lean", small_c)

      # Multi-target batch exceeding 4,000B keeps small C intact and splits remainder across A & B,
      # preserving ALL THREE headers and staying within the total byte budget.
      buf = io.StringIO()
      with contextlib.redirect_stdout(buf):
        rc = rl.main([
            "--repo-root", str(root), "--max-bytes", "4000",
            "PaperLib/Topic/A.lean", "PaperLib/Topic/B.lean", "PaperLib/Topic/C.lean",
        ])
      self.assertEqual(rc, 0)
      out = buf.getvalue()
      self.assertLessEqual(len(out.encode("utf-8")), 4002)
      self.assertIn("=== PaperLib/Topic/A.lean (", out)
      self.assertIn("=== PaperLib/Topic/B.lean (", out)
      self.assertIn("=== PaperLib/Topic/C.lean (", out)
      self.assertIn("21: end Topic", out)  # Small file kept in full!
      self.assertIn("continue with `PaperLib/Topic/A.lean:", out)
      self.assertIn("continue with `PaperLib/Topic/B.lean:", out)

      # Comma-separated multi-range syntax (`File.lean:1-1,10-12,20-`): L1 already emitted in
      # window 1, while unseen `L2: variable (k : Nat)` is injected as active scope before L10!
      buf_mr = io.StringIO()
      with contextlib.redirect_stdout(buf_mr):
        rc_mr = rl.main([
            "--repo-root", str(root),
            "PaperLib/Topic/C.lean:1-1,10-12,20-",
            "PaperLib/Topic/A.lean:1-2,349-350",
        ])
      self.assertEqual(rc_mr, 0)
      out_mr = buf_mr.getvalue()
      self.assertIn("=== PaperLib/Topic/C.lean L1-1,10-12,20-21 (", out_mr)
      self.assertEqual(out_mr.count("1: namespace Topic"), 1)  # Not duplicated!
      self.assertIn("-- [active scope from L1-L9]", out_mr)
      self.assertIn(" 2: variable (k : Nat)", out_mr)
      self.assertIn("10: def smallC_10 : Nat := 10", out_mr)
      self.assertIn("-- [L20-L21]", out_mr)
      self.assertIn("21: end Topic", out_mr)
      self.assertNotIn("def smallC_5", out_mr)
      self.assertIn("350: def bigA_350", out_mr)

      # Directory target expands all direct `*.lean` files in sorted order with shared `-L` or `:RANGE`.
      buf_dir = io.StringIO()
      with contextlib.redirect_stdout(buf_dir):
        rc_dir = rl.main(["--repo-root", str(root), "PaperLib/Topic:1-2"])
      self.assertEqual(rc_dir, 0)
      out_dir = buf_dir.getvalue()
      pos_a = out_dir.index("=== PaperLib/Topic/A.lean L1-2")
      pos_b = out_dir.index("=== PaperLib/Topic/B.lean L1-2")
      pos_c = out_dir.index("=== PaperLib/Topic/C.lean L1-2")
      self.assertTrue(pos_a < pos_b < pos_c)

  def test_stripped_package_ilean_hint_and_module_directory_hint(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      # Simulate stripped upstream package: `.ilean` exists, `.lean` source stripped.
      ilean_p = (
          root
          / ".lake/packages/TauCeti/.lake/build/lib/lean"
          / "TauCeti/LinearAlgebra/RootSystem/DynkinType.ilean"
      )
      ilean_p.parent.mkdir(parents=True, exist_ok=True)
      ilean_p.write_text(
          json.dumps({
              "version": 4,
              "module": "TauCeti.LinearAlgebra.RootSystem.DynkinType",
              "decls": {
                  "TauCeti.DynkinType": [10, 0, 25, 0, 10, 10, 10, 20],
                  "TauCeti.DynkinType.rank": [27, 0, 32, 0, 27, 4, 27, 8],
              },
          }),
          encoding="utf-8",
      )
      # Also create a second sibling `.ilean` to test module-directory hint on stripped packages.
      (ilean_p.parent / "CartanMatrix.ilean").write_text(
          json.dumps({"version": 4, "decls": {}}), encoding="utf-8"
      )

      # 1. Module name hits stripped-package diagnostic with decl count + search_paper_lib hint.
      err1 = io.StringIO()
      with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err1):
        rc1 = rl.main([
            "--repo-root", str(root),
            "TauCeti.LinearAlgebra.RootSystem.DynkinType",
            "--decl", "rank",
        ])
      self.assertEqual(rc1, 1)
      msg1 = err1.getvalue()
      self.assertIn("source `.lean` not present for compiled module `TauCeti.LinearAlgebra.RootSystem.DynkinType`", msg1)
      self.assertIn("2 decls in `.ilean`", msg1)
      self.assertIn("search_paper_lib.py --module TauCeti.LinearAlgebra.RootSystem.DynkinType", msg1)
      self.assertIn("`TauCeti.DynkinType.rank`", msg1)

      # 2. Case-variant explicit `.lake/packages/tauceti/.../DynkinType.lean` path gives same hint.
      err2 = io.StringIO()
      with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err2):
        rc2 = rl.main([
            "--repo-root", str(root),
            ".lake/packages/tauceti/TauCeti/LinearAlgebra/RootSystem/DynkinType.lean",
        ])
      self.assertEqual(rc2, 1)
      self.assertIn("search_paper_lib.py --module TauCeti.LinearAlgebra.RootSystem.DynkinType", err2.getvalue())

      # 3. Module directory (no `RootSystem.lean`) lists child submodules.
      err3 = io.StringIO()
      with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err3):
        rc3 = rl.main(["--repo-root", str(root), "TauCeti.LinearAlgebra.RootSystem"])
      self.assertEqual(rc3, 1)
      msg3 = err3.getvalue()
      self.assertIn("`TauCeti.LinearAlgebra.RootSystem` is a module directory", msg3)
      self.assertIn("`TauCeti.LinearAlgebra.RootSystem.CartanMatrix`", msg3)
      self.assertIn("`TauCeti.LinearAlgebra.RootSystem.DynkinType`", msg3)

  def test_no_push_hides_zero_cap_hints_and_symlinked_pkg_keeps_relative_path(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      base = Path(td)
      donor = base / "donor_mathlib"
      (donor / "Mathlib/Demo").mkdir(parents=True)
      src = "\n".join(f"def d_{i:04d} (x : Nat) : Nat := x + {i} * 12345" for i in range(1, 401))
      (donor / "Mathlib/Demo/Linked.lean").write_text(src + "\n", encoding="utf-8")

      root = base / "wt"
      (root / ".lake/packages").mkdir(parents=True)
      (root / ".lake/packages/mathlib").symlink_to(donor)

      buf = io.StringIO()
      prev = os.environ.get("FORMAL_PAPERS_NO_PUSH")
      os.environ["FORMAL_PAPERS_NO_PUSH"] = "1"
      try:
        with contextlib.redirect_stdout(buf):
          rc = rl.main(["--repo-root", str(root), "Mathlib.Demo.Linked", "--max-bytes", "2000"])
      finally:
        if prev is None:
          os.environ.pop("FORMAL_PAPERS_NO_PUSH", None)
        else:
          os.environ["FORMAL_PAPERS_NO_PUSH"] = prev
      self.assertEqual(rc, 0)
      out = buf.getvalue()
      self.assertTrue(out.startswith("=== .lake/packages/mathlib/Mathlib/Demo/Linked.lean ("), out[:120])
      self.assertNotIn(str(donor), out)
      self.assertIn("continue with `-L ", out)
      self.assertNotIn("--max-bytes 0", out)
      self.assertNotIn("--max-lines 0", out)


if __name__ == "__main__":
  unittest.main()
