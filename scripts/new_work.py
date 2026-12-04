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

"""Scaffold a standalone Formal Papers work package in one command.

Usage:
  python3 scripts/new_work.py --arxiv 2407.14091 --out /path/to/formal-papers-2024
  python3 scripts/new_work.py --slug my-paper --year 2025 --category journals \
      --url https://doi.org/10.1234/example --out /path/to/formal-papers-2025
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import formalization_yaml  # noqa: E402

DEFAULT_PAPERLIB_URL = "https://github.com/google-deepmind/formal-papers"
_DEFAULT_BUILDS_ON = (
    {"id": DEFAULT_PAPERLIB_URL, "relationship": "builds-on"},
    {"id": "https://github.com/leanprover-community/mathlib4", "relationship": "builds-on"},
)
_LAKEFILE_TEMPLATE = """\
name = "{pkg_name}"
defaultTargets = ["{lib_name}"]
platformIndependent = true
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
warn.sorry = true
warningAsError = true
weak.linter.flexible = true
weak.linter.mathlibStandardSet = true
weak.linter.sorryStatement = true
weak.linter.structurePropField = true
weak.linter.style.header = false
weak.linter.style.longFile = 1500
weak.linter.style.longFileDefValue = 1500

[[require]]
name = "PaperLib"
git = "{paperlib_url}"
rev = "{rev}"

[[lean_lib]]
name = "{lib_name}"
roots = []
globs = ["Papers.{mod_id}.+"]
"""
_GITIGNORE_TEMPLATE = """\
# Lake build artifacts and dependency checkouts
/.lake/
*.olean
*.olean.server
*.olean.private
*.ilean
*.trace
*.hash
*.tmp

# Never commit raw upstream manuscripts (staged locally only)
/.source/
/source/

# Scratch / disallowed files
PROGRESS.md
Papers/*/PROGRESS.md
ERRATA*.md
Papers/*/ERRATA*.md
__pycache__/
*.pyc
"""


def _git_head() -> str:
  proc = subprocess.run(
      ["git", "--no-optional-locks", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
      text=True, capture_output=True, check=False,
  )
  return proc.stdout.strip() if proc.returncode == 0 else ""


def _parse_arxiv_id(raw: str) -> tuple[str, str, str]:
  """Returns `(canonical_id, version, year_str)` from an arXiv ID or URL."""
  s = re.sub(r"^https?://arxiv\.org/(?:abs|pdf|e-print)/", "", raw.strip())
  s = re.sub(r"^arXiv:", "", s, flags=re.IGNORECASE).removesuffix(".pdf")
  ver = ""
  if m_ver := re.search(r"(v[0-9]+)$", s):
    ver, s = m_ver.group(1), s[: m_ver.start()]
  if re.fullmatch(r"[0-9]{4}\.[0-9]{4,5}", s):
    return s, ver, "20" + s[:2]
  if re.fullmatch(r"[a-z-]+/[0-9]{7}", s):
    yy = int(s.split("/", 1)[1][:2])
    return s, ver, str(1900 + yy if yy >= 91 else 2000 + yy)
  raise ValueError(f"Unrecognized arXiv identifier: {raw!r}")


def _download_arxiv_source(arxiv_id: str, version: str, dest: Path) -> None:
  dest.mkdir(parents=True, exist_ok=True)
  tar_path = dest / "source.tar.gz"
  req = urllib.request.Request(
      f"https://arxiv.org/e-print/{arxiv_id}{version}",
      headers={"User-Agent": "FormalPapersNewWork/1.0"},
  )
  with urllib.request.urlopen(req, timeout=30) as resp:
    tar_path.write_bytes(resp.read())
  try:
    with tarfile.open(tar_path) as tf:
      tf.extractall(dest, filter="data")
    tar_path.unlink()
  except tarfile.TarError:
    pass


def scaffold_work(
    *,
    out_repo: Path,
    arxiv: str | None = None,
    slug: str | None = None,
    year: int | None = None,
    category: str = "journals",
    title: str | None = None,
    authors: Sequence[str] | None = None,
    source_url: str | None = None,
    paperlib_rev: str | None = None,
    fetch_source: bool = True,
) -> Path:
  """Creates a standalone work package under `out_repo` and returns its path."""
  arxiv_id = arxiv_ver = default_url = ""
  if arxiv:
    arxiv_id, arxiv_ver, y_str = _parse_arxiv_id(arxiv)
    work_year, dir_id = int(y_str), arxiv_id.replace("/", "-")
    work_id, eff_cat = f"arxiv-{dir_id}", "arxiv"
    mod_id = "arxiv_" + re.sub(r"[^a-zA-Z0-9]+", "_", arxiv_id)
    default_url = f"https://arxiv.org/abs/{arxiv_id}{arxiv_ver}"
  else:
    if not slug or year is None:
      raise ValueError("Provide --arxiv, or both --slug and --year.")
    if not (work_id := re.sub(r"[^a-zA-Z0-9_-]+", "-", slug.strip()).strip("-")):
      raise ValueError(f"Slug must contain at least one alphanumeric character: {slug!r}")
    work_year, dir_id, eff_cat = year, work_id, category
    mod_id = re.sub(r"[^a-zA-Z0-9]+", "_", work_id)

  work_dir = out_repo / f"{f'{work_year}/' if work_year < 2000 else ''}{eff_cat}/{dir_id}"
  if work_dir.exists():
    raise FileExistsError(f"Work directory already exists: {work_dir}")

  rev = paperlib_rev or _git_head() or "main"
  canonical_url = source_url or default_url or "https://example.org/source"
  (work_dir / "Papers" / mod_id).mkdir(parents=True)
  for fname in ("LICENSE", "lean-toolchain"):
    if (src := REPO_ROOT / fname).is_file():
      shutil.copy2(src, work_dir / fname)

  (work_dir / "lakefile.toml").write_text(
      _LAKEFILE_TEMPLATE.format(
          pkg_name=re.sub(r"[^a-zA-Z0-9_-]+", "-", work_id),
          lib_name=f"Papers_{mod_id}",
          paperlib_url=DEFAULT_PAPERLIB_URL,
          rev=rev,
          mod_id=mod_id,
      ),
      encoding="utf-8",
  )

  manifest_src = REPO_ROOT / "lake-manifest.json"
  manifest = (
      json.loads(manifest_src.read_text(encoding="utf-8"))
      if manifest_src.is_file()
      else {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": []}
  )
  manifest["packages"] = [
      {
          "url": DEFAULT_PAPERLIB_URL, "type": "git", "subDir": None, "scope": "",
          "rev": rev, "name": "PaperLib", "manifestFile": "lake-manifest.json",
          "inputRev": rev, "inherited": False, "configFile": "lakefile.toml",
      },
      *({**pkg, "inherited": True} for pkg in manifest.get("packages", [])),
  ]
  (work_dir / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")

  src_id = f"arxiv:{arxiv_id}" if arxiv_id else work_id
  record = formalization_yaml.build_formalization_record(
      slug=work_id,
      project_name=work_id,
      title=(title or "").strip() or src_id,
      authors=[a.strip() for a in (authors or ()) if a.strip()] or ["Source Author"],
      raw_license="CC-BY-4.0",
      source_category=eff_cat,
      source_id=src_id,
      url=canonical_url,
      year=work_year,
      arxiv_id=arxiv_id,
      arxiv_version=arxiv_ver,
      related_formalizations=_DEFAULT_BUILDS_ON,
  )
  (work_dir / "formalization.yaml").write_text(
      formalization_yaml.dump_formalization_yaml(record), encoding="utf-8"
  )
  (work_dir / "README.md").write_text(
      f"# Formalization of `{src_id}`\n\n## Source & Attribution\n\n"
      f"- **Source:** <{canonical_url}>\n"
      "- **License:** `CC-BY-4.0` (Lean 4 formalization licensed under Apache-2.0)\n\n"
      "## Main Results\n\n| Source Result | Lean Declaration |\n| :--- | :--- |\n"
      f"| Theorem 1 | `Papers.{mod_id}.main_theorem` |\n",
      encoding="utf-8",
  )
  (work_dir / ".gitignore").write_text(_GITIGNORE_TEMPLATE, encoding="utf-8")
  (work_dir / "Papers" / mod_id / "Main.lean").write_text(
      f"module\n\nnamespace Papers.{mod_id}\n\n"
      f"-- Replace with formalized definitions and theorems.\n\nend Papers.{mod_id}\n",
      encoding="utf-8",
  )

  if arxiv_id and fetch_source:
    try:
      _download_arxiv_source(arxiv_id, arxiv_ver, work_dir / ".source")
    except Exception as exc:  # pragma: no cover - network best-effort
      print(
          f"warning: could not fetch arXiv source ({exc}); stage manually into .source/",
          file=sys.stderr,
      )
  return work_dir


def main(argv: list[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description="Scaffold a standalone Formal Papers work package.")
  parser.add_argument("--arxiv", help="arXiv ID or URL")
  parser.add_argument("--slug", help="Work slug for non-arXiv works")
  parser.add_argument("--year", type=int, help="Publication year for non-arXiv works")
  parser.add_argument("--category", default="journals", choices=["journals", "books", "other"])
  parser.add_argument("--title", help="Source title (defaults to canonical source ID)")
  parser.add_argument("--author", action="append", default=[], help="Source author (repeatable)")
  parser.add_argument("--url", help="Canonical public source URL")
  parser.add_argument("--out", required=True, type=Path, help="Path to formal-papers-<period> checkout")
  args = parser.parse_args(argv)

  work_dir = scaffold_work(
      out_repo=args.out, arxiv=args.arxiv, slug=args.slug, year=args.year,
      category=args.category, title=args.title, authors=args.author,
      source_url=args.url,
  )
  print(f"Scaffolded work package: {work_dir}\nNext: cd {work_dir} && lake exe cache get && lake build")
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
