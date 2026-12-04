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

"""Unit tests for `scripts/check_annotations.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import check_annotations as ca  # noqa: E402

SAMPLE_MOD = "PaperLib.Combinatorics.CliqueSpectrum.CliquePolynomial"


def _make_sample_repo(tmp: Path) -> Path:
  """Creates a minimal repo fixture containing `SAMPLE_MOD` for hermetic checks."""
  repo = tmp / "sample_repo"
  lean_path = repo.joinpath(*SAMPLE_MOD.split(".")).with_suffix(".lean")
  lean_path.parent.mkdir(parents=True, exist_ok=True)
  lean_path.write_text(
      "namespace SimpleGraph\n"
      "theorem adjSpectralRadius_pow_succ_le_clique_sum : True := trivial\n"
      "end SimpleGraph\n",
      encoding="utf-8",
  )
  return repo


def _classic_subject(**overrides) -> dict:
  subj = {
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
  }
  for k, v in overrides.items():
    if k == "citation":
      subj["citation"].update(v)
    else:
      subj[k] = v
  return subj


def _make_tree(
    tmp: Path,
    subject: dict,
    *,
    mod: str = SAMPLE_MOD,
    decl: str | None = None,
    lines: list[int] | None = None,
) -> Path:
  ann_dir = tmp / "annotations"
  mod_dir = ann_dir.joinpath(*mod.split(".")[:-1])
  mod_dir.mkdir(parents=True, exist_ok=True)
  (ann_dir / "_defaults.json").write_text(
      json.dumps({"object": {"type": "lean", "uri": ".."}}) + "\n", encoding="utf-8"
  )
  loc = {
      "module": mod,
      **({"declaration": decl} if decl else {}),
      **({"lines": lines} if lines is not None else {}),
  }
  (mod_dir / f"{mod.split('.')[-1]}.jsonl").write_text(
      json.dumps({"subject": [subject], "object": [{"location": loc}], "relation": "relatedMatch"}) + "\n",
      encoding="utf-8",
  )
  return ann_dir


class CheckAnnotationsGateTest(unittest.TestCase):

  def test_openalex_declaration_and_line_bounds(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      errs, stats = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "ok",
              {
                  "type": "generic",
                  "uri": "https://doi.org/10.1016/j.jctb.2006.12.002",
                  "title": "Theorem 1",
                  "role": "states",
                  "citation": {
                      "id": "BollobasNikiforov2007",
                      "type": "article-journal",
                      "title": "Cliques and the spectral radius",
                      "issued": {"date-parts": [[2018]]},
                      "original-date": {"date-parts": [[2007]]},
                      "DOI": "10.1016/j.jctb.2006.12.002",
                  },
                  "identifiers": {"openalex": "W2070821446"},
              },
              decl="SimpleGraph.adjSpectralRadius_pow_succ_le_clique_sum",
          ),
      )
      self.assertEqual(errs, [])
      self.assertEqual((stats["annotations"], stats["decl_links"], stats["openalex_checked"]), (1, 1, 1))

      bad_oa, _ = ca.check_annotations(
          repo, _make_tree(tmp / "oa", _classic_subject(identifiers={"openalex": "OA-123"}))
      )
      self.assertTrue(any(e.gate == "AUTHORITY" and "invalid OpenAlex ID" in e.message for e in bad_oa))

      bad_decl, _ = ca.check_annotations(
          repo,
          _make_tree(tmp / "decl", _classic_subject(), decl="SimpleGraph.nonexistent_hallucinated_theorem"),
      )
      self.assertTrue(any(e.gate == "LEAN_DECL" for e in bad_decl))

      bad_lines, _ = ca.check_annotations(
          repo, _make_tree(tmp / "lines", _classic_subject(), lines=[1, 999999])
      )
      self.assertTrue(any("exceeds" in e.message for e in bad_lines))

  def test_isbn_monograph_and_registry_rules(self) -> None:
    for v in ("3-540-64243-9", "0-387-94657-8", "978-0-387-95385-4", "3-88538-006-4", "0-8044-2957-X"):
      self.assertTrue(ca.isbn_valid(v), v)
    for inv in ("0-8044-2957-9", "3-540-64243-8", "978-0-387-95385-5", "12345", "977-0-387-95385-4"):
      self.assertFalse(ca.isbn_valid(inv), inv)

    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      errs, stats = ca.check_annotations(repo, _make_tree(tmp / "ok", _classic_subject()))
      self.assertEqual((errs, stats["registry_verified"]), ([], 1))

      errs_isbn, _ = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "isbn",
              _classic_subject(uri="urn:isbn:3540642438", citation={"ISBN": "3-540-64243-8"}),
          ),
      )
      self.assertTrue(any(e.gate == "AUTHORITY" and "checksum" in e.message for e in errs_isbn))

      no_isbn = _classic_subject(uri="https://zbmath.org/?q=an%3A0904.00001")
      del no_isbn["citation"]["ISBN"]
      errs_one, _ = ca.check_annotations(repo, _make_tree(tmp / "one", no_isbn))
      self.assertTrue(any("checksum-valid ISBN" in e.message for e in errs_one))

      no_isbn["identifiers"]["mr"] = "MR1727844"
      self.assertEqual(ca.check_annotations(repo, _make_tree(tmp / "two", no_isbn))[0], [])

      bad_reg, _ = ca.check_annotations(
          repo,
          _make_tree(
              tmp / "reg",
              _classic_subject(identifiers={"openalex": "W2070821446", "zbmath": "bogus", "mr": "MR-12"}),
          ),
      )
      self.assertTrue(any("invalid zbMATH" in e.message for e in bad_reg))
      self.assertTrue(any("invalid MR" in e.message for e in bad_reg))

      no_auth, _ = ca.check_annotations(
          repo, _make_tree(tmp / "none", _classic_subject(identifiers={}))
      )
      self.assertTrue(any("must carry verified identifiers.openalex" in e.message for e in no_auth))

  def test_mathlib_bib_parser_and_authority_checks(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = _make_sample_repo(tmp)
      bib = tmp / "references.bib"
      bib.write_text(
          "@Book{bourbaki1998,\n  author = {Bourbaki, Nicolas},\n  title = {Algebra I},\n  year = {1998}\n}\n"
          "@Book{walker1974,\n  title = {The {Stone}-{\\v{C}}ech compactification},\n  year = {1974}\n}\n",
          encoding="utf-8",
      )
      ents = ca.parse_mathlib_bib(bib)
      self.assertTrue(ca._titles_compatible("The Stone-Čech compactification", ents["walker1974"]["title"]))
      self.assertEqual(ents["walker1974"]["year"], 1974)

      good = _classic_subject(
          citation={"issued": {"date-parts": [[2008]]}, "original-date": {"date-parts": [[1998]]}},
          identifiers={"openalex": "W1", "mathlib_bib": "bourbaki1998"},
      )
      errs, stats = ca.check_annotations(repo, _make_tree(tmp / "ok", good), mathlib_bib_path=bib)
      self.assertEqual((errs, stats["mathlib_bib_verified"]), ([], 1))

      for label, subj, needle in (
          ("key", _classic_subject(identifiers={"mathlib_bib": "no_such_key"}), "not found in Mathlib"),
          (
              "title",
              _classic_subject(
                  citation={"title": "Completely unrelated topology treatise"},
                  identifiers={"mathlib_bib": "bourbaki1998"},
              ),
              "title mismatch",
          ),
          (
              "year",
              _classic_subject(
                  citation={"issued": {"date-parts": [[1950]]}},
                  identifiers={"mathlib_bib": "bourbaki1998"},
              ),
              "year mismatch",
          ),
      ):
        case_errs, _ = ca.check_annotations(repo, _make_tree(tmp / label, subj), mathlib_bib_path=bib)
        self.assertTrue(any(needle in e.message for e in case_errs), (label, case_errs))

      missing = tmp / "absent.bib"
      errs_skip, stats_skip = ca.check_annotations(
          repo, _make_tree(tmp / "skip", good), mathlib_bib_path=missing
      )
      self.assertEqual((errs_skip, stats_skip["skipped_authority_checks"]), ([], 1))
      errs_req, _ = ca.check_annotations(
          repo, _make_tree(tmp / "req", good), mathlib_bib_path=missing, require_authorities=True
      )
      self.assertTrue(any("Mathlib references.bib missing" in e.message for e in errs_req))

  def test_on_disk_and_git_blob_fallback_modules(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      tmp = Path(td)
      repo = tmp / "repo"
      lean_path = repo / "PaperLib" / "Fake" / "GitOnly.lean"
      lean_path.parent.mkdir(parents=True)
      lean_path.write_text("namespace PaperLib\ndef gitOnlyDef : Nat := 0\nend PaperLib\n", encoding="utf-8")
      git_env = {
          **os.environ,
          "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@x",
          "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@x",
      }
      for cmd in (("init", "-q"), ("add", "-A"), ("commit", "-q", "-m", "init")):
        subprocess.run(["git", *cmd], cwd=repo, check=True, capture_output=True, env=git_env)

      ann_dir = _make_tree(
          tmp / "ann", _classic_subject(), mod="PaperLib.Fake.GitOnly", decl="PaperLib.gitOnlyDef"
      )
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      lean_path.unlink()
      blobs = ca.git_read_blobs(repo, ["PaperLib/Fake/GitOnly.lean", "PaperLib/Nope.lean"])
      self.assertIn("gitOnlyDef", blobs["PaperLib/Fake/GitOnly.lean"])
      self.assertNotIn("PaperLib/Nope.lean", blobs)
      self.assertEqual(ca.check_annotations(repo, ann_dir)[0], [])

      proc = subprocess.run(
          [
              sys.executable, str(SCRIPT_DIR / "check_annotations.py"),
              "--repo-root", str(repo), "--annotations-dir", str(ann_dir),
          ],
          check=True, capture_output=True, text=True,
      )
      self.assertIn("decl=1", proc.stdout)
      self.assertIn("0 error(s)", proc.stdout)


if __name__ == "__main__":
  unittest.main()
