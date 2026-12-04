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

"""Unit tests for `scripts/pre_commit.py` and `.githooks/pre-commit`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import pre_commit  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
  return subprocess.run(
      ["git", "-C", str(repo), *args],
      check=True,
      capture_output=True,
      text=True,
  )


PUBLIC_EXPORT_SCRIPTS = (
    "pre_commit.py", "reverse_cone_ci.py", "fix_lean_lint.py", "check_source_options.py",
    "formalization_yaml.py",
    "check_annotations.py", "search_paper_lib.py", "read_lean.py", "lean_source.py",
    "canonical_l2_taxonomy.json", "KernelCheck.lean",
)
INTERNAL_FIXTURE_SCRIPTS: tuple[str, ...] = ()
INTERNAL_ONLY_FILES: tuple[str, ...] = ()


def _init_fixture_repo(tmp: Path, *, public_export: bool = False) -> Path:
  repo = tmp / "repo"
  (repo / "scripts").mkdir(parents=True)
  (repo / ".githooks").mkdir(parents=True)
  shutil.copy2(REPO_ROOT / ".githooks/pre-commit", repo / ".githooks/pre-commit")
  (repo / ".githooks/pre-commit").chmod(0o755)
  names = PUBLIC_EXPORT_SCRIPTS if public_export else (*PUBLIC_EXPORT_SCRIPTS, *INTERNAL_FIXTURE_SCRIPTS)
  for name in names:
    if (src := SCRIPTS_DIR / name).is_file():
      shutil.copy2(src, repo / "scripts" / name)
  for subdir in ("schema", "third_party"):
    if (SCRIPTS_DIR / subdir).is_dir():
      shutil.copytree(SCRIPTS_DIR / subdir, repo / "scripts" / subdir)
  shutil.copy2(REPO_ROOT / "formalization.yaml", repo / "formalization.yaml")
  (repo / "PaperLib.lean").write_text("module\n", encoding="utf-8")
  (repo / "README.md").write_text("# fixture\n", encoding="utf-8")

  _git(repo, "init", "-b", "main")
  _git(repo, "config", "user.email", "test@example.com")
  _git(repo, "config", "user.name", "Test User")
  _git(repo, "add", ".")
  _git(repo, "commit", "-m", "initial")
  return repo


def _write_paperlib_module(
    repo: Path,
    rel_stem: str,
    *,
    decl_name: str,
    imports: str = "public import Mathlib.Init",
    body: str | None = None,
) -> tuple[str, str, str]:
  """Writes a 1-to-1 `(PaperLib/*.lean, source/PaperLib/*.tex, annotations/*.jsonl)` triple."""
  lean_rel = f"{rel_stem}.lean"
  tex_rel = f"source/{rel_stem}.tex"
  ann_rel = f"annotations/{rel_stem}.jsonl"
  for rel in (lean_rel, tex_rel, ann_rel):
    (repo / rel).parent.mkdir(parents=True, exist_ok=True)
  thm_body = body or (
      f"/-- Adding zero on the right preserves a natural number. -/\n"
      f"public theorem {decl_name} (n : Nat) : n + 0 = n :=\n"
      f"  Nat.add_zero n\n"
  )
  (repo / lean_rel).write_text(
      f"module\n\n{imports}\n\n"
      "/-!\n# Monoid Unit Helpers\n\n"
      f"Provides `{decl_name}` in `PaperLib`.\n-/\n\n"
      "public section\n\nnamespace PaperLib\n\n"
      f"{thm_body}\n"
      "end PaperLib\n",
      encoding="utf-8",
  )
  label = f"thm:monoid-{decl_name.replace('_', '-')}"
  (repo / tex_rel).write_text(
      "\\subsection{Monoid Unit Helpers}\n\n"
      f"\\begin{{theorem}}\\label{{{label}}}\n"
      f"\\lean{{PaperLib.{decl_name}}}\n"
      "For every natural number $n$, we have $n + 0 = n$.\n"
      "\\end{theorem}\n"
      "\\begin{proof}\n"
      f"\\leanok{{}} \\lean{{PaperLib.{decl_name}}}\n"
      "Immediate from the recursive definition of natural-number addition.\n"
      "\\end{proof}\n",
      encoding="utf-8",
  )
  mod_name = rel_stem.replace("/", ".")
  record = {
      "subject": [{
          "type": "generic",
          "uri": "urn:isbn:3540642439",
          "role": "exposition",
          "citation": {
              "id": "bourbaki_1998_algebra_i",
              "type": "book",
              "title": "Algebra I. Chapters 1-3",
              "author": [{"family": "Bourbaki", "given": "Nicolas"}],
              "issued": {"date-parts": [[1998]]},
              "ISBN": "3-540-64243-9",
          },
          "identifiers": {"zbmath": "0904.00001"},
      }],
      "object": [{
          "type": "lean",
          "uri": "..",
          "location": {
              "module": mod_name,
              "declaration": f"PaperLib.{decl_name}",
          },
      }],
      "relation": "relatedMatch",
  }
  (repo / ann_rel).write_text(json.dumps(record) + "\n", encoding="utf-8")
  return lean_rel, tex_rel, ann_rel


class PreCommitTests(unittest.TestCase):

  def test_install_hook(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--install-hook"]), 0
      )
      hooks_path = (
          _git(repo, "config", "--local", "--get", "core.hooksPath")
          .stdout.strip()
      )
      self.assertEqual(hooks_path, ".githooks")
      self.assertTrue(os.access(repo / ".githooks/pre-commit", os.X_OK))

      # End-to-end `git commit` invokes `.githooks/pre-commit` and rejects forbidden files.
      (repo / "CATALOG.md").write_text("# bad\n", encoding="utf-8")
      _git(repo, "add", "CATALOG.md")
      bad_commit = subprocess.run(
          ["git", "-C", str(repo), "commit", "-m", "add catalog"],
          capture_output=True,
          text=True,
          check=False,
      )
      self.assertNotEqual(bad_commit.returncode, 0)
      self.assertIn("CATALOG.md", bad_commit.stderr)

      # Replacing with a clean doc edit lets `git commit` succeed through the hook.
      _git(repo, "rm", "-f", "CATALOG.md")
      (repo / "README.md").write_text("# updated\n", encoding="utf-8")
      _git(repo, "add", "README.md")
      ok_commit = subprocess.run(
          ["git", "-C", str(repo), "commit", "-m", "update readme"],
          capture_output=True,
          text=True,
          check=False,
      )
      self.assertEqual(ok_commit.returncode, 0, ok_commit.stderr)

  def test_clean_repo_is_noop(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      self.assertEqual(pre_commit.main(["--repo-root", str(repo)]), 0)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged"]), 0
      )

  def test_forbidden_paths_rejected(self) -> None:
    errs = pre_commit.check_forbidden_paths([
        "PaperLib/CATALOG.md",
        "ERRATA.md",
        "source/PaperLib/Algebra/main.tex",
        "PaperLib/Algebra/GroupTheory/Foo.tex",
        ".beam/daemon.sock",
    ])
    self.assertEqual(len(errs), 5)

  def test_catches_set_option_sorry_bad_yaml_and_layer_violation(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      bad_path = repo / "PaperLib" / "Algebra" / "GroupTheory" / "Bad.lean"
      bad_path.parent.mkdir(parents=True)
      bad_path.write_text(
          "module\n\npublic import Papers.External\n\n"
          "set_option maxHeartbeats 999999\n\npublic section\n\n"
          "namespace PaperLib\n\n"
          "public theorem bad (n : Nat) : n = n := by sorry\n\n"
          "end PaperLib\n",
          encoding="utf-8",
      )
      _git(repo, "add", "PaperLib")
      rc = pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"])
      self.assertEqual(rc, 1)

      # Disallowed `status.axioms` in root `formalization.yaml` is also rejected.
      _git(repo, "rm", "-rf", "PaperLib")
      (repo / "formalization.yaml").write_text(
          (repo / "formalization.yaml").read_text(encoding="utf-8")
          + "\n",
          encoding="utf-8",
      )
      _git(repo, "add", "formalization.yaml")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )
      (repo / "formalization.yaml").write_text(
          (repo / "formalization.yaml")
          .read_text(encoding="utf-8")
          .replace("  sorry_count: 0\n", "  sorry_count: 0\n  axioms:\n    - \"propext\"\n"),
          encoding="utf-8",
      )
      _git(repo, "add", "formalization.yaml")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

  def test_valid_staged_paperlib_module_passes_fast_mode_and_module_target(
      self,
  ) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/MonoidRightZero",
          decl_name="add_zero_right_eq",
      )
      _git(repo, "add", "PaperLib", "source", "annotations")

      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )
      self.assertEqual(
          pre_commit.main([
              "--repo-root",
              str(repo),
              "--fast",
              "PaperLib.Algebra.GroupWithZero.MonoidRightZero",
          ]),
          0,
      )

  def test_auto_mode_checks_commits_ahead_of_origin_main(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      base_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()
      _git(repo, "update-ref", "refs/remotes/origin/main", base_sha)

      (repo / "PaperLib" / "CATALOG.md").parent.mkdir(parents=True, exist_ok=True)
      (repo / "PaperLib" / "CATALOG.md").write_text("# retired\n", encoding="utf-8")
      _git(repo, "add", "PaperLib/CATALOG.md")
      _git(repo, "commit", "-m", "bad commit")

      # Working tree is clean, but HEAD is 1 commit ahead of origin/main.
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--fast"]), 1
      )

  def test_script_edit_triggers_paired_unit_test(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp))
      (repo / "scripts" / "demo_tool.py").write_text("VALUE = 1\n", encoding="utf-8")
      (repo / "scripts" / "test_demo_tool.py").write_text(
          "import demo_tool\nassert demo_tool.VALUE == 1\n",
          encoding="utf-8",
      )
      _git(repo, "add", "scripts/demo_tool.py", "scripts/test_demo_tool.py")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )

      (repo / "scripts" / "demo_tool.py").write_text(
          "VALUE = 100\n", encoding="utf-8"
      )
      _git(repo, "add", "scripts/demo_tool.py")
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )

  def test_full_mode_runs_lake_build_linter_module_system_and_axioms_on_cone(
      self,
  ) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      tmp_path = Path(tmp)
      repo = _init_fixture_repo(tmp_path)
      base_lean, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitBase",
          decl_name="unit_base_add_zero",
      )
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitDerived",
          decl_name="unit_derived_add_zero",
          imports="public import PaperLib.Algebra.GroupWithZero.UnitBase",
          body=(
              "/-- Derived right-identity consequence. -/\n"
              "public theorem unit_derived_add_zero (n : Nat) : n + 0 = n :=\n"
              "  unit_base_add_zero n\n"
          ),
      )
      _git(repo, "add", "PaperLib", "source", "annotations")
      _git(repo, "commit", "-m", "add PaperLib modules")

      # Edit only `UnitBase.lean`; reverse cone must include `UnitDerived`.
      (repo / base_lean).write_text(
          (repo / base_lean).read_text(encoding="utf-8") + "\n",
          encoding="utf-8",
      )
      _git(repo, "add", base_lean)

      log_file = tmp_path / "lake_calls.log"
      fake_bin = tmp_path / "bin"
      fake_bin.mkdir()
      fake_lake = fake_bin / "lake"
      fake_lake.write_text(
          "#!/usr/bin/env bash\n"
          f'printf "%s\\n" "$*" >> "{log_file}"\n'
          "exit 0\n",
          encoding="utf-8",
      )
      fake_lake.chmod(0o755)

      orig_path = os.environ.get("PATH", "")
      os.environ["PATH"] = f"{fake_bin}{os.pathsep}{orig_path}"
      try:
        rc = pre_commit.main(["--repo-root", str(repo), "--staged"])
      finally:
        os.environ["PATH"] = orig_path

      self.assertEqual(rc, 0)
      calls = log_file.read_text(encoding="utf-8").splitlines()
      self.assertEqual(len(calls), 5, calls)
      base_mod = "PaperLib.Algebra.GroupWithZero.UnitBase"
      derived_mod = "PaperLib.Algebra.GroupWithZero.UnitDerived"
      self.assertTrue(calls[0].startswith("build --no-ansi -q "), calls[0])
      self.assertIn(base_mod, calls[0])
      self.assertIn(derived_mod, calls[0])
      self.assertTrue(calls[1].startswith("exe runLinter --no-build "), calls[1])
      self.assertTrue(calls[2].startswith("exe module-system "), calls[2])
      self.assertTrue(calls[3].startswith("exe axioms --module "), calls[3])
      self.assertIn(f"--module {base_mod}", calls[3])
      self.assertIn(f"--module {derived_mod}", calls[3])
      self.assertTrue(calls[4].startswith("env lean --run "), calls[4])
      self.assertIn(f"KernelCheck.lean --module {base_mod}", calls[4])
      self.assertNotIn("--forbid-new-axioms", calls[4])

      # `--lock-existing` passes `--forbid-new-axioms --baseline <base_mod>` and `--module` for new.
      log_file.write_text("", encoding="utf-8")
      _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/UnitAdded",
          decl_name="unit_added_add_zero",
      )
      _git(repo, "add", "PaperLib", "source", "annotations")
      os.environ["PATH"] = f"{fake_bin}{os.pathsep}{orig_path}"
      try:
        rc = pre_commit.main(["--repo-root", str(repo), "--staged", "--lock-existing"])
      finally:
        os.environ["PATH"] = orig_path
      self.assertEqual(rc, 0)
      lock_call = log_file.read_text(encoding="utf-8").splitlines()[-1]
      self.assertIn("--forbid-new-axioms", lock_call)
      self.assertIn(f"--baseline {base_mod} ", lock_call)
      self.assertIn("--module PaperLib.Algebra.GroupWithZero.UnitAdded", lock_call)

      # Deleting an existing Lean module fails closed under `--lock-existing`.
      _git(repo, "rm", "-f", base_lean)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--lock-existing", "--fast"]),
          1,
      )

  def test_public_export_mode_without_internal_scripts(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = _init_fixture_repo(Path(tmp), public_export=True)
      for excluded in INTERNAL_ONLY_FILES:
        self.assertFalse(
            (repo / "scripts" / excluded).exists(),
            f"excluded file unexpectedly present: {excluded}",
        )

      # Clean PaperLib module + companion TeX + annotation + script test pass cleanly.
      lean_rel, _, _ = _write_paperlib_module(
          repo,
          "PaperLib/Algebra/GroupWithZero/PublicExportUnit",
          decl_name="public_export_add_zero",
      )
      (repo / "scripts" / "pub_tool.py").write_text("X = 7\n", encoding="utf-8")
      (repo / "scripts" / "test_pub_tool.py").write_text(
          "import pub_tool\nassert pub_tool.X == 7\n", encoding="utf-8"
      )
      _git(
          repo,
          "add",
          "PaperLib",
          "source",
          "annotations",
          "scripts/pub_tool.py",
          "scripts/test_pub_tool.py",
      )
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 0
      )

      # `sorry` in PaperLib still fails in public-export mode without internal gates.
      (repo / lean_rel).write_text(
          "module\n\npublic section\n\nnamespace PaperLib\n\n"
          "/-- Incomplete theorem. -/\n"
          "public theorem public_export_add_zero (n : Nat) : n + 0 = n := by sorry\n\n"
          "end PaperLib\n",
          encoding="utf-8",
      )
      _git(repo, "add", lean_rel)
      self.assertEqual(
          pre_commit.main(["--repo-root", str(repo), "--staged", "--fast"]), 1
      )


if __name__ == "__main__":
  unittest.main()
