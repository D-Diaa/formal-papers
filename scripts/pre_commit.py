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
from collections.abc import Sequence
import dataclasses
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import lean_source  # noqa: E402
import reverse_cone_ci  # noqa: E402

_LAKE_BATCH_SIZE = 16
HOOKS_DIR_REL = ".githooks"
PRE_COMMIT_HOOK_REL = ".githooks/pre-commit"
FORBIDDEN_EXACT_PATHS = frozenset({
    "CATALOG.md", "CONJECTURES.md", "MEGATHEOREMS.md", "ATTRIBUTIONS.md",
    "PaperLib/CATALOG.md", "PaperLib/MEGATHEOREMS.md", "PaperLib/CONJECTURES.md",
    "source/PaperLib/main.tex",
})
ERRATA_MD_RE = re.compile(r"^(?:.+/)?ERRATA[^/]*\.md$", re.IGNORECASE)


def _run_basic_static_checks(
    repo_root: Path,
    files: Sequence[str],
    deleted_lean: Sequence[str],
) -> bool:
  """Lightweight standalone `sorry`/`admit` and orphan-annotation check."""
  errs: list[str] = []
  for rel in files:
    if rel.startswith("PaperLib/") and rel.endswith(".lean") and (repo_root / rel).is_file():
      txt = (repo_root / rel).read_text(encoding="utf-8", errors="replace")
      if re.search(r"\b(?:sorry|admit)\b", lean_source.strip_comments_and_strings(txt)):
        errs.append(f"{rel}:1: forbidden token `sorry`/`admit` in production module.")
  for rel in deleted_lean:
    ann = f"annotations/{rel[:-5]}.jsonl"
    if rel.startswith("PaperLib/") and (repo_root / ann).is_file():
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
        _git(repo_root, "diff", "--cached", "--name-status", "-z", "HEAD").stdout
    )
  else:
    present = _paths_z(_git(repo_root, "diff", "--cached", "--name-only", "-z").stdout)
    added, deleted = set(present), set()
  unstaged = _paths_z(_git(repo_root, "diff", "--name-only", "-z").stdout)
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
      _git(repo_root, "diff", "--name-status", "-z", eff_base).stdout
  )
  return _finalize_changes(
      repo_root, present, added, deleted, diff_base=eff_base, mode=f"diff-base:{diff_base}"
  )


def _collect_auto(repo_root: Path) -> ChangeSet:
  has_head = _has_commit(repo_root, "HEAD")
  present, added, deleted = set(), set(), set()
  if has_head:
    for args in (("diff", "--cached", "--name-status", "-z", "HEAD"), ("diff", "--name-status", "-z")):
      p, a, d = _parse_name_status_z(_git(repo_root, *args).stdout)
      present |= p
      added |= a
      deleted |= d
  else:
    present = _paths_z(_git(repo_root, "diff", "--cached", "--name-only", "-z").stdout)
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
    if not resolved.exists() and not spec.endswith(".lean") and spec.startswith("PaperLib."):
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


def check_forbidden_paths(rel_paths: Sequence[str]) -> list[str]:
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


def _is_project_lean(rel: str) -> bool:
  return rel.endswith(".lean") and (rel == "PaperLib.lean" or rel.startswith("PaperLib/"))


def _is_content_lean(rel: str) -> bool:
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


def _run_script(repo_root: Path, script_rel: str, args: Sequence[str] = ()) -> bool:
  return _run_cmd([sys.executable, str(repo_root / script_rel), *args], cwd=repo_root)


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


def _lake_bin_cmd(repo_root: Path, exe_name: str, extra_args: Sequence[str]) -> list[str]:
  prebuilt = repo_root / ".lake/build/bin" / exe_name
  if prebuilt.is_file() and os.access(prebuilt, os.X_OK):
    return ["lake", "env", str(prebuilt), *extra_args]
  return ["lake", "exe", exe_name, *extra_args]


def _compute_dag_and_targets(repo_root: Path, changes: ChangeSet) -> tuple[list[str], list[str]]:
  file_set, fwd, rev, dag_errors = reverse_cone_ci._scan_project_imports(repo_root)
  dag_errors.extend(reverse_cone_ci._detect_cycles(fwd))
  if dag_errors:
    return dag_errors, []
  if any(p in reverse_cone_ci.BUILD_CONFIG_FILES for p in changes.all_touched):
    return [], (["PaperLib"] if (repo_root / "PaperLib.lean").is_file() else [])
  seeds = {p for p in changes.present if _is_project_lean(p)}
  for d in changes.deleted:
    if _is_project_lean(d):
      seeds.update(rev.get(d, ()))
  cone = reverse_cone_ci._reverse_cone_from_graph(file_set, rev, sorted(seeds))
  return [], [reverse_cone_ci.module_name_from_rel(r) for r in cone if r != "PaperLib.lean"]


def _run_kernel_audit(
    repo_root: Path,
    env: dict[str, str],
    touched_content: Sequence[str],
    *,
    added: frozenset[str],
    diff_base: str,
    lock_existing: bool,
) -> bool:
  """Runs `scripts/KernelCheck.lean` (and baseline lock when `lock_existing`)."""
  script = repo_root / "scripts/KernelCheck.lean"
  prebuilt = repo_root / ".lake/build/bin/kernel-check"
  prefix = (
      ["lake", "env", str(prebuilt)]
      if prebuilt.is_file() and os.access(prebuilt, os.X_OK)
      else ["lake", "env", "lean", "--run", str(script)]
  )
  if lock_existing and not diff_base:
    print("ERROR: `--lock-existing` requires a baseline commit.", file=sys.stderr)
    return False
  for wave in reverse_cone_ci._chunked(list(touched_content), _LAKE_BATCH_SIZE):
    with tempfile.TemporaryDirectory(prefix="formal_papers_kernel_") as tmp:
      args = ["--forbid-new-axioms"] if lock_existing else []
      for idx, rel in enumerate(wave):
        mod = reverse_cone_ci.module_name_from_rel(rel)
        if lock_existing and rel not in added:
          base = _git(repo_root, "show", f"{diff_base}:{rel}")
          if base.returncode != 0:
            err = base.stderr.decode("utf-8", "replace").strip()
            print(f"ERROR: failed to read `{diff_base}:{rel}`: {err}", file=sys.stderr)
            return False
          base_path = Path(tmp) / f"{idx}.lean"
          base_path.write_bytes(base.stdout)
          args.extend(("--baseline", mod, str(base_path)))
        else:
          args.extend(("--module", mod))
      if not _run_cmd([*prefix, *args], cwd=repo_root, env=env):
        return False
  return True


def _run_lean_verification(
    repo_root: Path,
    targets: Sequence[str],
    *,
    touched_content: Sequence[str] = (),
    added: frozenset[str] = frozenset(),
    diff_base: str = "",
    lock_existing: bool = False,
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
  if (
      (repo_root / "PaperLib/Meta/Linters.lean").is_file()
      and not (repo_root / ".lake/build/lib/lean/PaperLib/Meta/Linters.olean").is_file()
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

  linter_bin = repo_root / ".lake/build/bin/runLinter"
  linter_flags = ["--no-build"]
  if (
      linter_bin.is_file()
      and os.access(linter_bin, os.X_OK)
      and b"--fast-no-workspace" in linter_bin.read_bytes()
  ):
    linter_flags.append("--fast-no-workspace")

  waves = reverse_cone_ci._chunked(audit_targets, _LAKE_BATCH_SIZE)
  for step_name, make_cmd in (
      ("Lean linters (runLinter)", lambda w: _lake_bin_cmd(repo_root, "runLinter", [*linter_flags, *w])),
      ("Module-system audit", lambda w: _lake_bin_cmd(repo_root, "module-system", w)),
      ("Axiom audit", lambda w: _lake_bin_cmd(repo_root, "axioms", [a for t in w for a in ("--module", t)])),
  ):
    print(f"\n==> {step_name} ({len(audit_targets)} target(s))", flush=True)
    results.append((step_name, all(_run_cmd(make_cmd(w), cwd=repo_root, env=env) for w in waves)))
  if touched_content:
    step_name = "Kernel & declaration-lock audit" if lock_existing else "Kernel audit"
    has_script = (repo_root / "scripts/KernelCheck.lean").is_file()
    if has_script:
      print(f"\n==> {step_name} ({len(touched_content)} target(s))", flush=True)
      results.append((
          step_name,
          _run_kernel_audit(
              repo_root,
              env,
              touched_content,
              added=added,
              diff_base=diff_base,
              lock_existing=lock_existing,
          ),
      ))
    elif lock_existing:
      print(f"\n==> {step_name}\n  - ERROR: missing `scripts/KernelCheck.lean`.", file=sys.stderr)
      results.append((step_name, False))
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

  results: list[tuple[str, bool]] = []
  present = changes.present

  if path_errs := check_forbidden_paths(present):
    print("\n==> Forbidden / retired path guard", flush=True)
    for err in path_errs:
      print(f"  - {err}", file=sys.stderr)
  results.append(("Forbidden / retired path guard", not path_errs))

  project_lean = [p for p in present if _is_project_lean(p)]
  content_lean = [p for p in present if _is_content_lean(p)]
  paperlib_leaves = [p for p in content_lean if p != "PaperLib/SmokeTest.lean"]
  lqi_files = [
      p for p in present
      if (_is_project_lean(p) or p.startswith(("PaperLib/", "source/PaperLib/", "annotations/")))
      and p not in FORBIDDEN_EXACT_PATHS
  ]
  deleted_lean = [p for p in sorted(changes.deleted) if _is_project_lean(p)]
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
        if not _is_content_lean(p)
    )
    if lock_errs:
      print("\n==> Declaration lock guard", flush=True)
      for err in lock_errs:
        print(f"  - {err}", file=sys.stderr)
    results.append(("Declaration lock guard", not lock_errs))
  paperlib_tex = [
      p for p in present
      if p.startswith("source/PaperLib/") and p.endswith(".tex") and not p.endswith("/main.tex")
  ]

  def step(name: str, script_rel: str, args: Sequence[str], *, count: int | None = None) -> None:
    if (repo_root / script_rel).is_file():
      suffix = f" ({count} file(s))" if count is not None else ""
      print(f"\n==> {name}{suffix}", flush=True)
      results.append((name, _run_script(repo_root, script_rel, args)))

  if content_lean:
    step("Syntactic Lean lint", "scripts/fix_lean_lint.py", ["--check", *content_lean], count=len(content_lean))

  if project_lean:
    step(
        "Source options & metaprogramming check",
        "scripts/check_source_options.py",
        ["--repo-root", str(repo_root), *project_lean],
        count=len(project_lean),
    )

  if lqi_files or deleted_lean:
    ran_extended = False
    if not ran_extended:
      print(f"\n==> Static hygiene check ({len(lqi_files)} path(s))", flush=True)
      deleted_all = sorted(p for p in changes.deleted if p.endswith(".lean"))
      results.append((
          "Static hygiene check",
          _run_basic_static_checks(repo_root, lqi_files, deleted_all),
      ))

  if "formalization.yaml" in present:
    step(
        "formalization.yaml validation",
        "scripts/formalization_yaml.py",
        ["validate", "--repo-root", str(repo_root), "formalization.yaml"],
    )
  if any(p.startswith("annotations/") for p in touched) and (repo_root / "annotations").is_dir():
    step(
        "Literature-links annotations check",
        "scripts/check_annotations.py",
        ["--repo-root", str(repo_root), "--annotations-dir", "annotations"],
    )
  if paperlib_leaves:
    step(
        "PaperLib declaration & taxonomy check",
        "scripts/search_paper_lib.py",
        ["--check-file", *paperlib_leaves],
        count=len(paperlib_leaves),
    )

  if project_lean or deleted_lean or any(p in reverse_cone_ci.BUILD_CONFIG_FILES for p in touched):
    print("\n==> Import DAG & layer boundaries", flush=True)
    dag_errs, targets = _compute_dag_and_targets(repo_root, changes)
    for err in dag_errs:
      print(f"  - {err}", file=sys.stderr)
    results.append(("Import DAG & layer boundaries", not dag_errs))
    if not dag_errs:
      print(f"Import DAG clean (0 cycles, 0 layer violations; {len(targets)} affected module(s)).")
      if not fast and targets and all(ok for _, ok in results):
        results.extend(
            _run_lean_verification(
                repo_root,
                targets,
                touched_content=content_lean,
                added=changes.added,
                diff_base=changes.diff_base,
                lock_existing=lock_existing,
            )
        )

  if script_tests := _collect_script_tests(repo_root, touched):
    print(f"\n==> Tooling self-tests ({', '.join(script_tests)})", flush=True)
    results.append(("Tooling self-tests", all(_run_script(repo_root, t) for t in script_tests)))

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
