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

"""Unified pre-commit / pre-push verification runner for Formal Papers.

Discovers touched files automatically and runs only the applicable checks:
forbidden/retired paths, syntactic Lean lint, source options, static LQI & hygiene,
statement anti-cheat (when present), root `formalization.yaml` v0.4, `PaperLib` 1-to-1
TeX/`annotations/`/taxonomy, import DAG + scoped reverse-cone Lake checks (skipped with
`--fast`), and paired `scripts/test_*.py` suites.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable, Sequence
import concurrent.futures
import dataclasses
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
from urllib import parse as urllib_parse

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import lean_source  # noqa: E402
import reverse_cone_ci  # noqa: E402

_LAKE_BATCH_SIZE = 16
# Lean does not release compacted `.olean` regions until process exit, so audit
# one module per `kernel-check` process to keep peak RSS bounded on 32 GiB VMs.
_KERNEL_BATCH_SIZE = 1
HOOKS_DIR_REL = ".githooks"
PRE_COMMIT_HOOK_REL = ".githooks/pre-commit"
FORBIDDEN_EXACT_PATHS = frozenset({
    "CATALOG.md", "CONJECTURES.md", "MEGATHEOREMS.md", "ATTRIBUTIONS.md",
    "PaperLib/CATALOG.md", "PaperLib/MEGATHEOREMS.md", "PaperLib/CONJECTURES.md",
    "source/PaperLib/main.tex",
})
ERRATA_MD_RE = re.compile(r"^(?:.+/)?ERRATA[^/]*\.md$", re.IGNORECASE)
PUBLIC_PAPERLIB_MAIN_BLOB_PREFIX = (
    "https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/"
)
_MD_FENCE_RE = re.compile(r"^[ \t]{0,3}(`{3,}|~{3,})")
_MD_REF_DEF_RE = re.compile(
    r"^[ \t]{0,3}\[[^\]]+\]:[ \t]*(<[^>\n]+>|\S+)"
    r"(?:[ \t]+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?[ \t]*$"
)
_URI_SCHEME_RE = re.compile(r"^([A-Za-z][A-Za-z0-9+.-]*):")


def _run_basic_static_checks(
    repo_root: Path,
    files: Sequence[str],
    deleted_lean: Sequence[str],
) -> bool:
  """Lightweight standalone `sorry`/`admit` and orphan-annotation check."""
  errs: list[str] = []
  for rel in files:
    if (
        rel.startswith(("PaperLib/", "Papers/"))
        and rel.endswith(".lean")
        and (repo_root / rel).is_file()
    ):
      txt = (repo_root / rel).read_text(encoding="utf-8", errors="replace")
      if re.search(r"\b(?:sorry|admit)\b", lean_source.strip_comments_and_strings(txt)):
        errs.append(f"{rel}:1: forbidden token `sorry`/`admit` in production module.")
  for rel in deleted_lean:
    ann = f"annotations/{rel[:-5]}.jsonl"
    if rel.startswith(("PaperLib/", "Papers/")) and (repo_root / ann).is_file():
      errs.append(f"{ann}:1: ANNOTATIONS_ORPHAN_JSONL: companion left after deleting `{rel}`.")
  if errs:
    print(f"Static hygiene check failed ({len(errs)} issue(s)):", file=sys.stderr)
    for err in errs:
      print(f"  - {err}", file=sys.stderr)
    return False
  print(f"Static hygiene check passed ({len(files)} path(s), 0 issues).")
  return True




@dataclasses.dataclass(frozen=True)
class ChangeSet:
  """Normalized repository-relative paths selected for verification."""

  present: tuple[str, ...]
  added: frozenset[str]
  deleted: frozenset[str]
  diff_base: str
  partially_staged: tuple[str, ...] = ()
  mode: str = "auto"

  @property
  def all_touched(self) -> tuple[str, ...]:
    return tuple(sorted(set(self.present) | self.deleted))


def _git(repo_root: Path, *args: str) -> subprocess.CompletedProcess[bytes]:
  return subprocess.run(
      ["git", "--no-optional-locks", "-C", str(repo_root), *args],
      capture_output=True,
      check=False,
  )


def _has_commit(repo_root: Path, rev: str) -> bool:
  return _git(repo_root, "rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}").returncode == 0


def _merge_base(repo_root: Path, ref: str) -> str:
  if not (_has_commit(repo_root, "HEAD") and _has_commit(repo_root, ref)):
    return ""
  res = _git(repo_root, "merge-base", ref, "HEAD")
  return res.stdout.decode("utf-8", "replace").strip() if res.returncode == 0 else ""


def _paths_z(raw: bytes) -> set[str]:
  return {t.decode("utf-8", "replace") for t in raw.split(b"\x00") if t}


def _parse_name_status_z(raw: bytes) -> tuple[set[str], set[str], set[str]]:
  """Parses `git diff --name-status -z` into `(present, added, deleted)`."""
  present, added, deleted = set(), set(), set()
  it = iter(t.decode("utf-8", "replace") for t in raw.split(b"\x00") if t)
  for status in it:
    code = status[0]
    if code in ("R", "C"):
      old_p, new_p = next(it, ""), next(it, "")
      if code == "R" and old_p:
        deleted.add(old_p)
      if new_p:
        present.add(new_p)
        added.add(new_p)
    elif path := next(it, ""):
      if code == "D":
        deleted.add(path)
      elif code != "U":
        present.add(path)
        if code == "A":
          added.add(path)
  present -= deleted
  return present, added & present, deleted


def _finalize_changes(
    repo_root: Path,
    present: set[str],
    added: set[str],
    deleted: set[str],
    *,
    diff_base: str,
    mode: str,
    partially_staged: set[str] = frozenset(),
    keep_staged_deletes: bool = False,
) -> ChangeSet:
  live = {p for p in present if (repo_root / p).exists()}
  gone = deleted if keep_staged_deletes else {p for p in deleted if not (repo_root / p).exists()}
  return ChangeSet(
      present=tuple(sorted(live)),
      added=frozenset(added & live),
      deleted=frozenset(gone),
      diff_base=diff_base,
      partially_staged=tuple(sorted(live & partially_staged)),
      mode=mode,
  )


def _collect_staged(repo_root: Path) -> ChangeSet:
  has_head = _has_commit(repo_root, "HEAD")
  if has_head:
    present, added, deleted = _parse_name_status_z(
        _git(repo_root, "diff", "--cached", "--relative", "--name-status", "-z", "HEAD").stdout
    )
  else:
    present = _paths_z(_git(repo_root, "diff", "--cached", "--relative", "--name-only", "-z").stdout)
    added, deleted = set(present), set()
  unstaged = _paths_z(_git(repo_root, "diff", "--relative", "--name-only", "-z").stdout)
  return _finalize_changes(
      repo_root, present, added, deleted,
      diff_base="HEAD" if has_head else "",
      mode="staged",
      partially_staged=unstaged,
      keep_staged_deletes=True,
  )


def _collect_since_base(repo_root: Path, diff_base: str) -> ChangeSet:
  if not _has_commit(repo_root, diff_base):
    raise ValueError(f"unknown git revision for `--diff-base`: `{diff_base}`")
  eff_base = _merge_base(repo_root, diff_base) or diff_base
  present, added, deleted = _parse_name_status_z(
      _git(repo_root, "diff", "--relative", "--name-status", "-z", eff_base).stdout
  )
  return _finalize_changes(
      repo_root, present, added, deleted, diff_base=eff_base, mode=f"diff-base:{diff_base}"
  )


def _collect_auto(repo_root: Path) -> ChangeSet:
  has_head = _has_commit(repo_root, "HEAD")
  present, added, deleted = set(), set(), set()
  if has_head:
    for args in (
        ("diff", "--cached", "--relative", "--name-status", "-z", "HEAD"),
        ("diff", "--relative", "--name-status", "-z"),
    ):
      p, a, d = _parse_name_status_z(_git(repo_root, *args).stdout)
      present |= p
      added |= a
      deleted |= d
  else:
    present = _paths_z(_git(repo_root, "diff", "--cached", "--relative", "--name-only", "-z").stdout)
    added = set(present)

  untracked = _paths_z(_git(repo_root, "ls-files", "--others", "--exclude-standard", "-z").stdout)
  cs = _finalize_changes(
      repo_root, present | untracked, added | untracked, deleted,
      diff_base="HEAD" if has_head else "",
      mode="working-tree",
  )
  if cs.all_touched:
    return cs

  base = _merge_base(repo_root, "origin/main")
  if base and has_head:
    head_sha = _git(repo_root, "rev-parse", "HEAD").stdout.decode("utf-8", "replace").strip()
    if head_sha and head_sha != base:
      return _collect_since_base(repo_root, base)
  return ChangeSet((), frozenset(), frozenset(), base or ("HEAD" if has_head else ""), mode="clean")


def _expand_explicit_targets(
    repo_root: Path, raw_targets: Sequence[str], *, diff_base: str = ""
) -> ChangeSet:
  present: set[str] = set()

  def add_tree(directory: Path) -> None:
    present.update(
        sub.resolve().relative_to(repo_root).as_posix()
        for sub in sorted(directory.rglob("*"))
        if sub.is_file() and "/.git/" not in f"/{sub.as_posix()}/"
    )

  for raw in raw_targets:
    if not (spec := raw.strip()):
      continue
    cand = Path(spec)
    resolved = cand.resolve() if cand.is_absolute() else (repo_root / cand).resolve()
    if not resolved.exists() and not spec.endswith(".lean") and spec.startswith(("PaperLib.", "Papers.")):
      mod_rel = reverse_cone_ci.rel_from_module_name(spec)
      mod_file, mod_dir = (repo_root / mod_rel).resolve(), (repo_root / mod_rel[:-5]).resolve()
      if mod_file.is_file() or mod_dir.is_dir():
        if mod_file.is_file():
          present.add(mod_file.relative_to(repo_root).as_posix())
        if mod_dir.is_dir():
          add_tree(mod_dir)
        continue
    if not resolved.exists():
      raise ValueError(f"target path or module does not exist: `{spec}`")
    try:
      rel = resolved.relative_to(repo_root).as_posix()
    except ValueError as exc:
      raise ValueError(f"target `{spec}` is outside repository root `{repo_root}`") from exc
    if resolved.is_dir():
      add_tree(resolved)
    else:
      present.add(rel)

  if diff_base:
    if not _has_commit(repo_root, diff_base):
      raise ValueError(f"unknown git revision for `--diff-base`: `{diff_base}`")
    eff_base = _merge_base(repo_root, diff_base) or diff_base
  else:
    eff_base = _merge_base(repo_root, "origin/main") or (
        "HEAD" if _has_commit(repo_root, "HEAD") else ""
    )
  added = (
      {r for r in present if _git(repo_root, "cat-file", "-e", f"{eff_base}:{r}").returncode != 0}
      if eff_base
      else set(present)
  )
  return ChangeSet(tuple(sorted(present)), frozenset(added), frozenset(), eff_base, mode="explicit")


def check_forbidden_paths(rel_paths: Sequence[str], *, standalone: bool = False) -> list[str]:
  """Returns policy errors for retired central indices, duplicates, or cache artifacts."""
  errors: list[str] = []
  for rel in sorted(set(rel_paths)):
    if rel in FORBIDDEN_EXACT_PATHS:
      errors.append(f"{rel}: retired shared index file is forbidden.")
    elif rel == "catalog" or rel.startswith("catalog/"):
      errors.append(f"{rel}: repo-wide `catalog/` artifact is forbidden.")
    elif rel == ".beam" or rel.startswith(".beam/") or "/.beam/" in rel:
      errors.append(f"{rel}: local `.beam/` cache artifact must not be committed.")
    elif ERRATA_MD_RE.match(rel):
      errors.append(
          f"{rel}: standalone `ERRATA*.md` is forbidden; fold notes into "
          "`README.md` under `## Formalization Notes`."
      )
    elif standalone and rel.startswith(("source/", ".source/")):
      errors.append(
          f"{rel}: upstream manuscripts must stay unversioned under `.source/`, never committed."
      )
    elif standalone and (rel == "PaperLib.lean" or rel.startswith(("PaperLib/", "scripts/"))):
      errors.append(
          f"{rel}: shared `PaperLib` and `scripts/` files belong in `formal-papers`, not a standalone paper."
      )
    elif rel == "PROGRESS.md" or rel.endswith("/PROGRESS.md"):
      errors.append(f"{rel}: scratch `PROGRESS.md` file must not be committed.")
    elif rel.startswith("source/PaperLib/") and rel.endswith("/main.tex"):
      errors.append(
          f"{rel}: retired `source/PaperLib/<Area>/main.tex` index is forbidden; "
          "use 1-to-1 `source/PaperLib/<Area>/<Path>/<Module>.tex` fragments."
      )
    elif rel.startswith("PaperLib/") and rel.endswith(".tex"):
      errors.append(
          f"{rel}: duplicate `.tex` under `PaperLib/` is forbidden; place "
          "companion TeX under `source/PaperLib/`."
      )
  return errors


def _skip_md_code_span(line: str, start: int) -> int:
  """Advances past a CommonMark inline backtick span starting at `start`."""
  n = len(line)
  end_ticks = start
  while end_ticks < n and line[end_ticks] == "`":
    end_ticks += 1
  tick_len = end_ticks - start
  i = end_ticks
  while i < n:
    if line[i] == "`":
      j = i
      while j < n and line[j] == "`":
        j += 1
      if j - i == tick_len:
        return j
      i = j
    else:
      i += 1
  return end_ticks


def _iter_md_inline_link_dests(line: str) -> list[str]:
  """Extracts inline `[text](dest)` destinations outside inline code spans."""
  dests: list[str] = []
  n = len(line)
  i = 0
  while i < n:
    ch = line[i]
    if ch == "\\":
      i += 2
      continue
    if ch == "`":
      i = _skip_md_code_span(line, i)
      continue
    if ch == "[" and (i == 0 or line[i - 1] != "!"):
      depth = 1
      j = i + 1
      while j < n and depth > 0:
        if line[j] == "\\":
          j += 2
          continue
        if line[j] == "`":
          j = _skip_md_code_span(line, j)
          continue
        if line[j] == "[":
          depth += 1
        elif line[j] == "]":
          depth -= 1
        j += 1
      if depth == 0 and j < n and line[j] == "(":
        k = j + 1
        if k < n and line[k] == "<":
          close_angle = line.find(">", k + 1)
          close_paren = line.find(")", close_angle + 1) if close_angle != -1 else -1
          if close_paren != -1:
            dests.append(line[j + 1 : close_paren])
            i = close_paren + 1
            continue
        else:
          pdepth = 1
          in_quote: str | None = None
          while k < n and pdepth > 0:
            c = line[k]
            if c == "\\":
              k += 2
              continue
            if in_quote is not None:
              if c == in_quote:
                in_quote = None
            elif c in ('"', "'") and k > j + 1 and line[k - 1].isspace():
              in_quote = c
            elif c == "(":
              pdepth += 1
            elif c == ")":
              pdepth -= 1
            k += 1
          if pdepth == 0:
            dests.append(line[j + 1 : k - 1])
            i = k
            continue
    i += 1
  return dests


def _extract_md_link_url(raw_dest: str) -> str:
  """Strips optional `<...>` wrapping and trailing title from a link target."""
  s = raw_dest.strip()
  if s.startswith("<"):
    end = s.find(">")
    if end != -1:
      return s[1:end].strip()
  return s.split(None, 1)[0] if s else ""


def _is_sparse_checkout(git_root: Path) -> bool:
  proc = _git(git_root, "config", "--bool", "core.sparseCheckout")
  return proc.returncode == 0 and proc.stdout.decode("utf-8", "replace").strip() == "true"


def _resolve_paperlib_dir(work_dir: Path, paperlib_root: Path | None) -> Path | None:
  """Returns a non-sparse `PaperLib/` directory if available, else `None`."""
  if paperlib_root is not None:
    pl_dir = paperlib_root / "PaperLib"
    return pl_dir if pl_dir.is_dir() else None
  pkg_root = work_dir / ".lake/packages/PaperLib"
  if (pkg_root / "PaperLib").is_dir() and not _is_sparse_checkout(pkg_root):
    return pkg_root / "PaperLib"
  return None


def check_readme_links(
    work_dir: Path,
    *,
    label: str = "README.md",
    paperlib_root: Path | None = None,
    allow_git_head_fallback: bool = False,
) -> list[str]:
  """Checks `work_dir/README.md` for broken local, `file://`, or `PaperLib` links."""
  readme_path = work_dir / "README.md"
  if not readme_path.is_file():
    return []
  pl_dir = _resolve_paperlib_dir(work_dir, paperlib_root)
  pl_resolved = pl_dir.resolve() if pl_dir is not None else None
  work_root = work_dir.resolve()
  text = readme_path.read_text(encoding="utf-8", errors="replace")

  errors: list[str] = []
  in_fence = False
  fence_char = ""
  fence_len = 0

  for lineno, line in enumerate(text.splitlines(), start=1):
    m_fence = _MD_FENCE_RE.match(line)
    if m_fence:
      marker = m_fence.group(1)
      if not in_fence:
        in_fence, fence_char, fence_len = True, marker[0], len(marker)
      elif marker[0] == fence_char and len(marker) >= fence_len:
        in_fence, fence_char, fence_len = False, "", 0
      continue
    if in_fence:
      continue

    m_ref = _MD_REF_DEF_RE.match(line)
    if m_ref:
      raw_dests = [m_ref.group(1)]
    elif "](" in line:
      raw_dests = _iter_md_inline_link_dests(line)
    else:
      continue

    for raw_dest in raw_dests:
      url = _extract_md_link_url(raw_dest)
      if not url or url.startswith("#"):
        continue
      path_part = url.split("#", 1)[0]
      if not path_part:
        continue

      m_scheme = _URI_SCHEME_RE.match(path_part)
      if m_scheme:
        scheme = m_scheme.group(1).lower()
        if scheme == "file":
          errors.append(f"{label}:{lineno}: local file:// link {url!r} is not allowed.")
          continue
        if (
            scheme in ("http", "https")
            and pl_dir is not None
            and pl_resolved is not None
            and path_part.startswith(PUBLIC_PAPERLIB_MAIN_BLOB_PREFIX)
            and path_part.endswith(".lean")
        ):
          rel_pl = posixpath.normpath(
              urllib_parse.unquote(path_part[len(PUBLIC_PAPERLIB_MAIN_BLOB_PREFIX) :])
          )
          cand = pl_dir / rel_pl
          if (
              rel_pl.startswith(("../", "/"))
              or rel_pl == ".."
              or not cand.is_file()
              or not cand.resolve().is_relative_to(pl_resolved)
          ):
            errors.append(
                f"{label}:{lineno}: broken PaperLib link {url!r}"
                f" ('PaperLib/{rel_pl}' not found)."
            )
        continue

      unquoted = urllib_parse.unquote(path_part.split("?", 1)[0])
      if not unquoted:
        continue
      if unquoted.startswith("/"):
        errors.append(f"{label}:{lineno}: root-relative link {url!r} escapes package root.")
        continue
      is_dir_link = unquoted.endswith("/")
      norm = posixpath.normpath(unquoted)
      if norm == ".." or norm.startswith("../"):
        errors.append(f"{label}:{lineno}: relative link {url!r} escapes package root.")
        continue

      target = work_dir if norm == "." else work_dir / norm
      if is_dir_link:
        exists = target.is_dir()
      elif norm.endswith(".lean"):
        exists = target.is_file()
      else:
        exists = target.exists()
      if not exists and allow_git_head_fallback and norm != ".":
        exists = _git(work_dir, "cat-file", "-e", f"HEAD:{norm}").returncode == 0
      if not exists:
        errors.append(f"{label}:{lineno}: broken link {url!r} (target not found).")
        continue
      if target.exists() and not target.resolve().is_relative_to(work_root):
        errors.append(f"{label}:{lineno}: link {url!r} resolves outside package root.")

  return errors


def _collect_readme_link_dirs(
    repo_root: Path,
    changes: ChangeSet,
    *,
    standalone: bool,
) -> list[tuple[Path, str, bool]]:
  """Returns `(work_dir, label, allow_git_head_fallback)` for READMEs to check."""
  targets: dict[str, tuple[Path, str, bool]] = {}
  present_set = set(changes.present)
  deleted_leans = [p for p in changes.deleted if p.endswith(".lean")]

  if standalone:
    if ("README.md" in present_set or deleted_leans) and (repo_root / "README.md").is_file():
      targets["README.md"] = (repo_root, "README.md", False)
    return list(targets.values())

  if "README.md" in present_set and (repo_root / "README.md").is_file():
    targets["README.md"] = (repo_root, "README.md", _is_sparse_checkout(repo_root))

  # Period-repo checkouts: check nested `<work_dir>/README.md` when touched or when
  # a `.lean` file inside `<work_dir>` is deleted/renamed.
  for rel in changes.present:
    if rel.endswith("/README.md"):
      parent_rel = posixpath.dirname(rel)
      work_dir = repo_root / parent_rel
      if (work_dir / "lakefile.toml").is_file() or (work_dir / "formalization.yaml").is_file():
        targets[rel] = (work_dir, rel, False)
  for rel in deleted_leans:
    cur = posixpath.dirname(rel)
    while cur:
      work_dir = repo_root / cur
      readme_rel = f"{cur}/README.md"
      if (work_dir / "README.md").is_file() and (
          (work_dir / "lakefile.toml").is_file() or (work_dir / "formalization.yaml").is_file()
      ):
        targets.setdefault(readme_rel, (work_dir, readme_rel, False))
        break
      cur = posixpath.dirname(cur)

  return [targets[k] for k in sorted(targets)]


def _is_project_lean(rel: str, *, standalone: bool = False) -> bool:
  return reverse_cone_ci.is_project_lean(rel, standalone=standalone)


def _is_content_lean(rel: str, *, standalone: bool = False) -> bool:
  if standalone:
    return rel.startswith("Papers/") and rel.endswith(".lean") and rel.count("/") >= 2
  return (
      rel.startswith("PaperLib/")
      and rel.endswith(".lean")
      and rel != "PaperLib/Meta.lean"
      and not rel.startswith("PaperLib/Meta/")
  )


def _collect_script_tests(repo_root: Path, touched: Sequence[str]) -> list[str]:
  script_files = sorted(p for p in touched if p.startswith("scripts/"))
  if not script_files:
    return []
  tests: list[str] = []
  for rel in script_files:
    p = Path(rel)
    if p.parent.as_posix() == "scripts" and p.suffix == ".py":
      cand = rel if p.name.startswith("test_") else f"scripts/test_{p.stem}.py"
      if (repo_root / cand).is_file() and cand not in tests:
        tests.append(cand)
  return tests


def _run_cmd(cmd: Sequence[str], *, cwd: Path, env: dict[str, str] | None = None) -> bool:
  return subprocess.run(list(cmd), cwd=cwd, env=env, check=False).returncode == 0


def _run_script(script_path: Path, *, cwd: Path, args: Sequence[str] = ()) -> bool:
  return _run_cmd([sys.executable, str(script_path), *args], cwd=cwd)


def _run_captured(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    stdin_text: str | None = None,
) -> tuple[bool, str, str]:
  res = subprocess.run(
      list(cmd), cwd=cwd, env=env, input=stdin_text, text=True, capture_output=True, check=False
  )
  stderr = res.stderr
  if res.returncode < 0:
    if stderr and not stderr.endswith("\n"):
      stderr += "\n"
    stderr += f"ERROR: `{Path(cmd[0]).name}` terminated by signal {-res.returncode}.\n"
  return res.returncode == 0, res.stdout, stderr


def _run_waves(
    make_cmd: Callable[[list[str]], list[str]],
    waves: Sequence[list[str]],
    *,
    cwd: Path,
    env: dict[str, str],
    bisect_collisions: bool = False,
) -> tuple[bool, str, str]:
  """Runs batched Lake tool waves, splitting on signal kills or FQN collisions."""

  def _one(wave: list[str]) -> tuple[bool, str, str]:
    ok, out, err = _run_captured(make_cmd(wave), cwd=cwd, env=env)
    if ok or len(wave) <= 1:
      return ok, out, err
    killed = "terminated by signal " in err
    collision = bisect_collisions and "environment already contains" in f"{out}\n{err}"
    if not (killed or collision):
      return ok, out, err
    mid = len(wave) // 2
    ok1, out1, err1 = _one(wave[:mid])
    ok2, out2, err2 = _one(wave[mid:])
    return ok1 and ok2, out1 + out2, err1 + err2

  all_ok, outs, errs = True, [], []
  for wave in waves:
    ok, out, err = _one(wave)
    all_ok = all_ok and ok
    if out:
      outs.append(out)
    if err:
      errs.append(err)
  return all_ok, "".join(outs), "".join(errs)


def _default_parallel_workers() -> int:
  """Caps parallel Lean audits at 2 on shared/small hosts, 4 on dedicated VMs."""
  raw = os.environ.get("LEAN_NUM_THREADS", "").strip()
  if raw.isdigit() and int(raw) <= 2:
    return 2
  return 2 if (os.cpu_count() or 2) <= 4 else 4


def _run_parallel_steps(
    specs: Sequence[tuple[str, str, Callable[[], tuple[bool, str, str]]]],
    *,
    max_workers: int | None = None,
) -> list[tuple[str, bool]]:
  """Runs independent `(name, banner, fn)` steps concurrently; prints in declaration order."""
  if not specs:
    return []
  if len(specs) == 1:
    outcomes = [specs[0][2]()]
  else:
    cap = _default_parallel_workers() if max_workers is None else max(1, max_workers)
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(cap, len(specs))) as pool:
      futs = [pool.submit(fn) for _, _, fn in specs]
      outcomes = [f.result() for f in futs]
  out: list[tuple[str, bool]] = []
  for (name, banner, _), (ok, stdout, stderr) in zip(specs, outcomes):
    print(f"\n==> {banner}", flush=True)
    if stdout:
      sys.stdout.write(stdout if stdout.endswith("\n") else f"{stdout}\n")
      sys.stdout.flush()
    if stderr:
      sys.stderr.write(stderr if stderr.endswith("\n") else f"{stderr}\n")
      sys.stderr.flush()
    out.append((name, ok))
  return out


def _annotation_check_targets(
    repo_root: Path,
    present: Sequence[str],
    touched: Sequence[str],
    *,
    paperlib_lean: Sequence[str] = (),
) -> list[str] | None:
  """Scopes `check_annotations.py` to touched annotation files (and 1-to-1 `PaperLib` companions)."""
  if not (repo_root / "annotations").is_dir():
    return None
  companion_annot = [
      rel
      for leaf in paperlib_lean
      if leaf.startswith("PaperLib/")
      and leaf.endswith(".lean")
      and (repo_root / (rel := f"annotations/{leaf[:-5]}.jsonl")).is_file()
  ]
  annot_touched = [p for p in touched if p.startswith("annotations/")]
  if not annot_touched and not companion_annot:
    return None
  dirs: set[str] = set()
  targets: set[str] = set()
  for rel in annot_touched:
    if rel.endswith("/_defaults.json"):
      parent = rel.rsplit("/", 1)[0]
      parent_dir = repo_root / parent
      if not parent_dir.is_dir():
        continue
      has_records = any(
          p.name != "_defaults.json" and p.suffix.lower() in (".jsonl", ".ndjson", ".json")
          for p in parent_dir.rglob("*")
          if p.is_file()
      )
      if has_records:
        dirs.add(parent)
        targets.add(parent)
      elif (repo_root / rel).is_file():
        targets.add(rel)
  present_set = set(present)
  candidates = [
      *(
          rel
          for rel in annot_touched
          if rel in present_set
          and not rel.endswith("/_defaults.json")
          and rel.lower().endswith((".jsonl", ".ndjson", ".json"))
      ),
      *companion_annot,
  ]
  for rel in candidates:
    if not any(rel.startswith(f"{d}/") for d in dirs):
      targets.add(rel)
  return sorted(targets) or None


def _lean_tool_env(repo_root: Path) -> dict[str, str]:
  env = dict(os.environ)
  tc_file = repo_root / "lean-toolchain"
  if tc_file.is_file() and (tc := tc_file.read_text(encoding="utf-8", errors="replace").strip()):
    env.setdefault("ELAN_TOOLCHAIN", tc)
    tc_bin = Path.home() / ".elan/toolchains" / tc.replace("/", "--").replace(":", "---") / "bin"
    parts = [
        *([str(tc_bin)] if tc_bin.is_dir() else []),
        str(Path.home() / ".elan/bin"),
        env.get("PATH", ""),
    ]
    env["PATH"] = os.pathsep.join(p for p in parts if p)
  return env


def _find_prebuilt_bin(repo_root: Path, exe_name: str, *, standalone: bool = False) -> Path | None:
  roots = (
      (repo_root, repo_root / ".lake/packages/PaperLib")
      if standalone
      else (repo_root,)
  )
  for base in roots:
    cand = base / ".lake/build/bin" / exe_name
    if not (cand.is_file() and os.access(cand, os.X_OK)):
      continue
    return cand
  return None


def _standalone_paperlib_pkg(repo_root: Path) -> str:
  """Returns Lake's registered dependency package name for `PaperLib`."""
  manifest = repo_root / "lake-manifest.json"
  if manifest.is_file():
    try:
      data = json.loads(manifest.read_text(encoding="utf-8", errors="replace"))
    except (OSError, ValueError):
      data = None
    if isinstance(data, dict):
      for pkg in data.get("packages") or ():
        if isinstance(pkg, dict):
          name = str(pkg.get("name") or "").strip().strip("«»")
          if name in ("PaperLib", "FormalPapers", "formal-papers"):
            return name
  root_toml = repo_root / "lakefile.toml"
  if root_toml.is_file():
    for block in re.finditer(
        r"(?ms)^\[\[require\]\]\s*\n(.*?)(?=^\[\[|^\[|\Z)",
        root_toml.read_text(encoding="utf-8", errors="replace"),
    ):
      if (m := re.search(r'(?m)^name\s*=\s*"([^"]+)"', block.group(1))) and m.group(1) in (
          "PaperLib",
          "FormalPapers",
          "formal-papers",
      ):
        return m.group(1)
  pl_toml = repo_root / ".lake/packages/PaperLib/lakefile.toml"
  if pl_toml.is_file():
    if m := re.search(
        r'(?m)^name\s*=\s*"([^"]+)"',
        pl_toml.read_text(encoding="utf-8", errors="replace"),
    ):
      return m.group(1)
  return "PaperLib"


def _lake_bin_cmd(
    repo_root: Path, exe_name: str, extra_args: Sequence[str], *, standalone: bool = False
) -> list[str]:
  if prebuilt := _find_prebuilt_bin(repo_root, exe_name, standalone=standalone):
    return ["lake", "env", str(prebuilt), *extra_args]
  target_exe = exe_name
  if standalone and "/" not in exe_name:
    target_exe = f"{_standalone_paperlib_pkg(repo_root)}/{exe_name}"
  return ["lake", "exe", target_exe, *extra_args]


def _compute_dag_and_targets(
    repo_root: Path, changes: ChangeSet, *, standalone: bool = False
) -> tuple[list[str], list[str]]:
  has_build_cfg = any(p in reverse_cone_ci.BUILD_CONFIG_FILES for p in changes.all_touched)
  if not standalone and not has_build_cfg:
    present_lean = [p for p in changes.present if _is_project_lean(p, standalone=False)]
    deleted_lean = [p for p in changes.deleted if _is_project_lean(p, standalone=False)]
    fast = reverse_cone_ci.incremental_hub_dag_and_cone(
        repo_root,
        present_lean=present_lean,
        added_lean=changes.added,
        deleted_lean=deleted_lean,
    )
    if fast is not None:
      dag_errors, cone = fast
      if dag_errors:
        return dag_errors, []
      return [], [reverse_cone_ci.module_name_from_rel(r) for r in cone if r != "PaperLib.lean"]
  file_set, fwd, rev, dag_errors = reverse_cone_ci._scan_project_imports(repo_root)
  dag_errors.extend(reverse_cone_ci._detect_cycles(fwd))
  if dag_errors:
    return dag_errors, []
  if has_build_cfg:
    if standalone:
      return [], [reverse_cone_ci.module_name_from_rel(r) for r in sorted(file_set)]
    return [], (["PaperLib"] if (repo_root / "PaperLib.lean").is_file() else [])
  seeds = {p for p in changes.present if _is_project_lean(p, standalone=standalone)}
  for d in changes.deleted:
    if _is_project_lean(d, standalone=standalone):
      seeds.update(rev.get(d, ()))
  cone = reverse_cone_ci._reverse_cone_from_graph(file_set, rev, sorted(seeds))
  return [], [reverse_cone_ci.module_name_from_rel(r) for r in cone if r != "PaperLib.lean"]


def _run_kernel_audit(
    repo_root: Path,
    scripts_dir: Path,
    env: dict[str, str],
    touched_content: Sequence[str],
    *,
    added: frozenset[str],
    diff_base: str,
    lock_existing: bool,
    standalone: bool = False,
) -> tuple[bool, str, str]:
  """Runs `scripts/KernelCheck.lean` (and baseline lock when `lock_existing`)."""
  script = scripts_dir / "KernelCheck.lean"
  prebuilt = _find_prebuilt_bin(repo_root, "kernel-check", standalone=standalone)
  prefix = (
      ["lake", "env", str(prebuilt)]
      if prebuilt is not None
      else ["lake", "env", "lean", "--run", str(script)]
  )
  if lock_existing and not diff_base:
    return False, "", "ERROR: `--lock-existing` requires a baseline commit.\n"
  outs: list[str] = []
  errs: list[str] = []
  for wave in reverse_cone_ci._chunked(list(touched_content), _KERNEL_BATCH_SIZE):
    with tempfile.TemporaryDirectory(prefix="formal_papers_kernel_") as tmp:
      args = ["--forbid-new-axioms"] if lock_existing else []
      for idx, rel in enumerate(wave):
        mod = reverse_cone_ci.module_name_from_rel(rel)
        if lock_existing and rel not in added:
          base = _git(repo_root, "show", f"{diff_base}:./{rel}")
          if base.returncode != 0:
            err = base.stderr.decode("utf-8", "replace").strip()
            errs.append(f"ERROR: failed to read `{diff_base}:{rel}`: {err}\n")
            return False, "".join(outs), "".join(errs)
          base_path = Path(tmp) / f"{idx}.lean"
          base_path.write_bytes(base.stdout)
          args.extend(("--baseline", mod, str(base_path)))
        else:
          args.extend(("--module", mod))
      ok, out, err = _run_captured([*prefix, *args], cwd=repo_root, env=env)
      if out:
        outs.append(out)
      if err:
        errs.append(err)
      if not ok:
        return False, "".join(outs), "".join(errs)
  return True, "".join(outs), "".join(errs)


def _run_lean_verification(
    repo_root: Path,
    scripts_dir: Path,
    targets: Sequence[str],
    *,
    touched_content: Sequence[str] = (),
    added: frozenset[str] = frozenset(),
    diff_base: str = "",
    lock_existing: bool = False,
    standalone: bool = False,
) -> list[tuple[str, bool]]:
  env = _lean_tool_env(repo_root)
  if shutil.which("lake", path=env.get("PATH")) is None:
    print(
        "ERROR: `lake` not found on PATH. Install `elan` and run "
        "`bash scripts/bootstrap.sh` (or pass `--fast` for static-only checks).",
        file=sys.stderr,
    )
    return [("Lean build, lints, module-system & axioms", False)]
  if not targets:
    return []

  compile_targets = list(targets)
  meta_root = repo_root / ".lake/packages/PaperLib" if standalone else repo_root
  if (
      (meta_root / "PaperLib/Meta/Linters.lean").is_file()
      and not (meta_root / ".lake/build/lib/lean/PaperLib/Meta/Linters.olean").is_file()
      and "PaperLib.Meta.Linters" not in compile_targets
  ):
    compile_targets.insert(0, "PaperLib.Meta.Linters")

  print(f"\n==> Lean build ({len(targets)} affected target(s))", flush=True)
  build_ok = all(
      _run_cmd(["lake", "build", "--no-ansi", "-q", *w], cwd=repo_root, env=env)
      for w in reverse_cone_ci._chunked(compile_targets, _LAKE_BATCH_SIZE)
  )
  results: list[tuple[str, bool]] = [("Lean build", build_ok)]
  audit_targets = [t for t in targets if not t.startswith("PaperLib.Meta") and t != "PaperLib"]
  if not build_ok or not audit_targets:
    return results

  linter_bin = _find_prebuilt_bin(repo_root, "runLinter", standalone=standalone)
  linter_flags = ["--no-build"]
  try:
    if linter_bin is not None and b"--fast-no-workspace" in linter_bin.read_bytes():
      linter_flags.append("--fast-no-workspace")
  except OSError:
    pass
  linter_script = scripts_dir / "runLinter.lean"
  waves = reverse_cone_ci._chunked(audit_targets, _LAKE_BATCH_SIZE)

  def _run_linter_step() -> tuple[bool, str, str]:
    ok, out, err = _run_waves(
        lambda w: _lake_bin_cmd(repo_root, "runLinter", [*linter_flags, *w], standalone=standalone),
        waves,
        cwd=repo_root,
        env=env,
        bisect_collisions=True,
    )
    combined = f"{out}\n{err}"
    # Artifact-only caches omit upstream `.c.o` objects needed to link
    # `runLinter:exe`; fall back to interpreting the exact same `runLinter.lean`
    # against compiled `.olean`s in bounded shards (never weakens any lint).
    if (
        not ok
        and linter_bin is None
        and linter_script.is_file()
        and "runLinter:exe" in combined
        and (
            "undefined symbol:" in combined
            or "linker command failed" in combined
            or "clang' exited with code" in combined
        )
    ):
      interp_waves = reverse_cone_ci._chunked(audit_targets, 2)
      return _run_waves(
          lambda w: [
              "lake",
              "env",
              "lean",
              "--run",
              str(linter_script),
              "--no-build",
              "--fast-no-workspace",
              "--in-shard",
              *w,
          ],
          interp_waves,
          cwd=repo_root,
          env=env,
          bisect_collisions=True,
      )
    return ok, out, err

  audit_specs: list[tuple[str, str, Callable[[], tuple[bool, str, str]]]] = [
      (
          "Lean linters (runLinter)",
          f"Lean linters (runLinter) ({len(audit_targets)} target(s))",
          _run_linter_step,
      ),
  ]
  for step_name, make_cmd, bisect in (
      (
          "Module-system audit",
          lambda w: _lake_bin_cmd(repo_root, "module-system", w, standalone=standalone),
          False,
      ),
      (
          "Axiom audit",
          lambda w: _lake_bin_cmd(
              repo_root, "axioms", [a for t in w for a in ("--module", t)], standalone=standalone
          ),
          True,
      ),
  ):
    audit_specs.append((
        step_name,
        f"{step_name} ({len(audit_targets)} target(s))",
        lambda fn=make_cmd, b=bisect: _run_waves(
            fn, waves, cwd=repo_root, env=env, bisect_collisions=b
        ),
    ))
  # Cap concurrent full-environment Lean audits at 2 and run `Kernel audit`
  # sequentially afterward so multi-module papers do not OOM 32 GiB sandboxes.
  results.extend(_run_parallel_steps(audit_specs, max_workers=2))
  kernel_step_name = "Kernel & declaration-lock audit" if lock_existing else "Kernel audit"
  if touched_content:
    if (scripts_dir / "KernelCheck.lean").is_file():
      results.extend(_run_parallel_steps([(
          kernel_step_name,
          f"{kernel_step_name} ({len(touched_content)} target(s))",
          lambda: _run_kernel_audit(
              repo_root,
              scripts_dir,
              env,
              touched_content,
              added=added,
              diff_base=diff_base,
              lock_existing=lock_existing,
              standalone=standalone,
          ),
      )]))
    elif lock_existing:
      print(f"\n==> {kernel_step_name}\n  - ERROR: missing `scripts/KernelCheck.lean`.", file=sys.stderr)
      results.append((kernel_step_name, False))
  return results


def install_hook(repo_root: Path) -> int:
  """Configures Git to run `.githooks/pre-commit` automatically on `git commit`."""
  hook_path = repo_root / PRE_COMMIT_HOOK_REL
  if not hook_path.is_file():
    print(f"ERROR: missing `{PRE_COMMIT_HOOK_REL}` in `{repo_root}`.", file=sys.stderr)
    return 1
  try:
    hook_path.chmod(hook_path.stat().st_mode | 0o111)
  except OSError:
    pass
  res = _git(repo_root, "config", "--local", "core.hooksPath", HOOKS_DIR_REL)
  if res.returncode != 0:
    print(
        "ERROR: failed to set `git config --local core.hooksPath`: "
        f"{res.stderr.decode('utf-8', 'replace').strip()}",
        file=sys.stderr,
    )
    return 1
  print(
      f"Installed pre-commit hook (`core.hooksPath = {HOOKS_DIR_REL}`).\n"
      "Bypass for WIP commits with `git commit --no-verify`."
  )
  return 0


def run_checks(
    repo_root: Path,
    changes: ChangeSet,
    *,
    fast: bool = False,
    lock_existing: bool = False,
) -> int:
  """Runs all checks applicable to `changes`; returns process exit code."""
  if not (touched := changes.all_touched):
    print("pre-commit: no changed files to check.")
    return 0

  print(
      f"pre-commit: checking {len(touched)} changed path(s) (mode: {changes.mode}"
      f"{', lock-existing' if lock_existing else ''}"
      f"{', fast/no-build' if fast else ''}).",
      flush=True,
  )
  if ps := changes.partially_staged:
    more = f" (+{len(ps) - 5} more)" if len(ps) > 5 else ""
    print(
        f"WARNING: partially staged file(s) have unstaged edits on disk: {', '.join(ps[:5])}{more}.",
        file=sys.stderr,
    )

  standalone = reverse_cone_ci.is_standalone_paper(repo_root)
  scripts_dir = SCRIPTS_DIR if standalone else repo_root / "scripts"
  results: list[tuple[str, bool]] = []
  present = changes.present

  if path_errs := check_forbidden_paths(present, standalone=standalone):
    print("\n==> Forbidden / retired path guard", flush=True)
    for err in path_errs:
      print(f"  - {err}", file=sys.stderr)
  results.append(("Forbidden / retired path guard", not path_errs))

  if readme_targets := _collect_readme_link_dirs(repo_root, changes, standalone=standalone):
    link_errs: list[str] = []
    for work_dir, label, git_fallback in readme_targets:
      link_errs.extend(
          check_readme_links(work_dir, label=label, allow_git_head_fallback=git_fallback)
      )
    if link_errs:
      print("\n==> README link check", flush=True)
      for err in link_errs:
        print(f"  - {err}", file=sys.stderr)
    results.append(("README link check", not link_errs))

  project_lean = [p for p in present if _is_project_lean(p, standalone=standalone)]
  content_lean = [p for p in present if _is_content_lean(p, standalone=standalone)]
  paperlib_leaves = (
      [] if standalone else [p for p in content_lean if p != "PaperLib/SmokeTest.lean"]
  )
  lqi_prefixes = (
      ("Papers/", "annotations/")
      if standalone
      else ("PaperLib/", "source/PaperLib/", "annotations/")
  )
  lqi_exact = frozenset({"formalization.yaml", "README.md"}) if standalone else frozenset()
  lqi_files = [
      p for p in present
      if (
          _is_project_lean(p, standalone=standalone)
          or p in lqi_exact
          or p.startswith(lqi_prefixes)
      )
      and p not in FORBIDDEN_EXACT_PATHS
  ]
  deleted_lean = [p for p in sorted(changes.deleted) if _is_project_lean(p, standalone=standalone)]
  if lock_existing and (project_lean or deleted_lean):
    lock_errs: list[str] = []
    if not changes.diff_base:
      lock_errs.append(
          "`--lock-existing` requires a baseline commit (e.g. `--diff-base <rev>` or `--staged`)."
      )
    lock_errs.extend(
        f"{p}: deleting existing Lean module is forbidden under `--lock-existing`."
        for p in deleted_lean
    )
    lock_errs.extend(
        f"{p}: modifying root or `PaperLib/Meta` module is forbidden under `--lock-existing`."
        for p in project_lean
        if not _is_content_lean(p, standalone=standalone)
    )
    if lock_errs:
      print("\n==> Declaration lock guard", flush=True)
      for err in lock_errs:
        print(f"  - {err}", file=sys.stderr)
    results.append(("Declaration lock guard", not lock_errs))
  changed_paperlib = (
      []
      if standalone
      else [
          *paperlib_leaves,
          *(
              p
              for p in deleted_lean
              if _is_content_lean(p, standalone=False) and p != "PaperLib/SmokeTest.lean"
          ),
      ]
  )
  paperlib_tex = (
      []
      if standalone
      else sorted({
          *(
              p
              for p in present
              if p.startswith("source/PaperLib/")
              and p.endswith(".tex")
              and not p.endswith("/main.tex")
          ),
          *(
              rel
              for leaf in changed_paperlib
              if not (rel := f"source/{leaf[:-5]}.tex").endswith("/main.tex")
              and (repo_root / rel).is_file()
          ),
      })
  )

  static_specs: list[tuple[str, str, Callable[[], tuple[bool, str, str]]]] = []

  def step(name: str, script_name: str, args: Sequence[str], *, count: int | None = None) -> None:
    if (script_path := scripts_dir / script_name).is_file():
      suffix = f" ({count} file(s))" if count is not None else ""
      argv = [sys.executable, str(script_path), *args]
      static_specs.append((
          name,
          f"{name}{suffix}",
          lambda cmd=argv: _run_captured(cmd, cwd=repo_root),
      ))

  if content_lean:
    step("Syntactic Lean lint", "fix_lean_lint.py", ["--check", *content_lean], count=len(content_lean))

  if project_lean:
    step(
        "Source options & metaprogramming check",
        "check_source_options.py",
        ["--repo-root", str(repo_root), *project_lean],
        count=len(project_lean),
    )

  if lqi_files or deleted_lean:
    ran_extended = False
    if not ran_extended:
      deleted_all = sorted(p for p in changes.deleted if p.endswith(".lean"))
      static_specs.append((
          "Static hygiene check",
          f"Static hygiene check ({len(lqi_files)} path(s))",
          lambda d=deleted_all: (
              _run_basic_static_checks(repo_root, lqi_files, d), "", ""
          ),
      ))

  missing_manifest = False
  if "formalization.yaml" in present:
    step(
        "formalization.yaml validation",
        "formalization_yaml.py",
        ["validate", "--repo-root", str(repo_root), "formalization.yaml"],
    )
  elif standalone and project_lean and not (repo_root / "formalization.yaml").is_file():
    missing_manifest = True
  if annot_targets := _annotation_check_targets(
      repo_root, present, touched, paperlib_lean=changed_paperlib
  ):
    req_auth = ["--require-authorities"] if os.environ.get("FORMAL_PAPERS_OPENALEX_DB", "").strip() else []
    step(
        "Literature-links annotations check",
        "check_annotations.py",
        ["--repo-root", str(repo_root), "--annotations-dir", "annotations", *req_auth, *annot_targets],
        count=len(annot_targets),
    )
  if paperlib_leaves:
    chk_args = ["--repo-root", str(repo_root)]
    if changes.diff_base:
      chk_args.extend(("--diff-base", changes.diff_base))
    chk_args.extend(("--check-file", *paperlib_leaves))
    step(
        "PaperLib declaration & taxonomy check",
        "search_paper_lib.py",
        chk_args,
        count=len(paperlib_leaves),
    )

  results.extend(_run_parallel_steps(static_specs))
  if missing_manifest:
    print("\n==> formalization.yaml validation", flush=True)
    print(
        "  - formalization.yaml: missing root manifest in standalone work package.",
        file=sys.stderr,
    )
    results.append(("formalization.yaml validation", False))

  if project_lean or deleted_lean or any(p in reverse_cone_ci.BUILD_CONFIG_FILES for p in touched):
    print("\n==> Import DAG & layer boundaries", flush=True)
    dag_errs, targets = _compute_dag_and_targets(repo_root, changes, standalone=standalone)
    for err in dag_errs:
      print(f"  - {err}", file=sys.stderr)
    results.append(("Import DAG & layer boundaries", not dag_errs))
    if not dag_errs:
      print(f"Import DAG clean (0 cycles, 0 layer violations; {len(targets)} affected module(s)).")
      if not fast and targets and all(ok for _, ok in results):
        results.extend(
            _run_lean_verification(
                repo_root,
                scripts_dir,
                targets,
                touched_content=content_lean,
                added=changes.added,
                diff_base=changes.diff_base,
                lock_existing=lock_existing,
                standalone=standalone,
            )
        )

  if not standalone and (script_tests := _collect_script_tests(repo_root, touched)):
    print(f"\n==> Tooling self-tests ({', '.join(script_tests)})", flush=True)
    results.append((
        "Tooling self-tests",
        all(_run_script(repo_root / t, cwd=repo_root) for t in script_tests),
    ))

  if failed := [name for name, ok in results if not ok]:
    print(
        f"\npre-commit: FAILED ({len(failed)} of {len(results)} check(s) failed):",
        file=sys.stderr,
    )
    for name in failed:
      print(f"  [FAIL] {name}", file=sys.stderr)
    return 1

  print(f"\npre-commit: PASSED ({len(results)} check(s)).")
  return 0


def build_parser() -> argparse.ArgumentParser:
  parser = argparse.ArgumentParser(
      description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
  )
  parser.add_argument(
      "targets",
      nargs="*",
      help="Optional files, directories, or Lean modules (default: auto-detect changes).",
  )
  parser.add_argument("--repo-root", type=Path, default=SCRIPTS_DIR.parent)
  mode = parser.add_mutually_exclusive_group()
  mode.add_argument("--staged", action="store_true", help="Check files staged in the Git index.")
  mode.add_argument("--diff-base", default="", metavar="REV", help="Check files changed since REV.")
  mode.add_argument("--install-hook", action="store_true", help="Install `.githooks/pre-commit`.")
  parser.add_argument(
      "--lock-existing",
      action="store_true",
      help=(
          "Forbid deleting existing PaperLib .lean files, minting new axioms/megatheorems, "
          "or altering pre-existing public declarations relative to the diff base."
      ),
  )
  parser.add_argument(
      "--fast", "--no-build", dest="fast", action="store_true",
      help="Run static, metadata, TeX, annotation, and import-DAG checks only (skip Lake).",
  )
  return parser


def main(argv: Sequence[str] | None = None) -> int:
  args = build_parser().parse_args(argv)
  repo_root = args.repo_root.resolve()
  if args.install_hook:
    return install_hook(repo_root)
  if args.staged and args.targets:
    print("ERROR: cannot combine `--staged` with positional targets.", file=sys.stderr)
    return 2

  try:
    if args.targets:
      changes = _expand_explicit_targets(repo_root, args.targets, diff_base=args.diff_base)
    elif args.staged:
      changes = _collect_staged(repo_root)
    elif args.diff_base:
      changes = _collect_since_base(repo_root, args.diff_base)
    else:
      changes = _collect_auto(repo_root)
  except ValueError as exc:
    print(f"ERROR: {exc}", file=sys.stderr)
    return 2

  return run_checks(repo_root, changes, fast=args.fast, lock_existing=args.lock_existing)


if __name__ == "__main__":
  raise SystemExit(main())
