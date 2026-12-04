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

"""Reverse-cone dependency resolver & scoped verification for PaperLib."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import os
from pathlib import Path
import re
import subprocess
import sys

HEADER_KW_RE = re.compile(r"(?:prelude|module)\b")
IMPORT_HDR_RE = re.compile(r"(?:public\s+)?(?:meta\s+)?import(?:\s+all)?\s+")
HEADER_MOD_RE = re.compile(
    r"(?:«[^»\r\n]+»|[^\W\d][\w']*)(?:\.(?:«[^»\r\n]+»|[^\W\d][\w']*))*"
)
SEGMENT_RE = re.compile(r"«([^»\r\n]+)»|([^\W\d][\w']*)")
IDENT_SEG_RE = re.compile(r"^[^\W\d][\w']*$")
BUILD_CONFIG_FILES = frozenset({"lakefile.toml", "lake-manifest.json", "lean-toolchain"})


def module_name_from_rel(rel_path: str) -> str:
  """Converts a repo-relative `.lean` path into a Lake module target."""
  return ".".join(
      seg if IDENT_SEG_RE.match(seg) else f"«{seg}»"
      for seg in rel_path.removesuffix(".lean").split("/")
  )


def module_segments(mod_name: str) -> list[str]:
  return [m.group(1) or m.group(2) for m in SEGMENT_RE.finditer(mod_name)]


def rel_from_module_name(mod_name: str) -> str:
  return "/".join(module_segments(mod_name)) + ".lean"


def collect_project_lean_files(repo_root: Path) -> list[str]:
  out = ["PaperLib.lean"] if (repo_root / "PaperLib.lean").is_file() else []
  if (base := repo_root / "PaperLib").is_dir():
    out.extend(p.relative_to(repo_root).as_posix() for p in sorted(base.rglob("*.lean")))
  return sorted(set(out))


def extract_header_imports(text: str) -> list[str]:
  """Scans only the Lean 4 module header (skipping comments) for imported modules."""
  i, n, imports = 0, len(text), []
  while i < n:
    while i < n and text[i].isspace():
      i += 1
    if i >= n:
      break
    if text.startswith("--", i):
      nl = text.find("\n", i + 2)
      i = n if nl < 0 else nl + 1
    elif text.startswith("/-", i):
      depth, i = 1, i + 2
      while i < n and depth:
        nxt_open, nxt_close = text.find("/-", i), text.find("-/", i)
        if nxt_close < 0:
          return imports
        depth, i = (depth + 1, nxt_open + 2) if 0 <= nxt_open < nxt_close else (depth - 1, nxt_close + 2)
    elif m_kw := HEADER_KW_RE.match(text, i):
      i = m_kw.end()
    elif m_imp := IMPORT_HDR_RE.match(text, i):
      i = m_imp.end()
      nl = text.find("\n", i)
      end = n if nl < 0 else nl
      raw_line = seg = text[i:end]
      for tok in ("--", "/-"):
        if (pos := seg.find(tok)) >= 0:
          seg = seg[:pos]
      imports.extend(m.group(0) for m in HEADER_MOD_RE.finditer(seg))
      blk, line_c = raw_line.find("/-"), raw_line.find("--")
      i = i + blk if blk >= 0 and (line_c < 0 or blk < line_c) else end + 1
    else:
      break
  return imports


def _sparse_skipped_lean(repo_root: Path) -> set[str]:
  if not (repo_root / ".git").exists():
    return set()
  cfg = subprocess.run(
      ["git", "-C", str(repo_root), "config", "--bool", "core.sparseCheckout"],
      capture_output=True, text=True, check=False,
  )
  if cfg.returncode != 0 or cfg.stdout.strip().lower() != "true":
    return set()
  ls = subprocess.run(
      ["git", "-C", str(repo_root), "ls-files", "-t", "-z", "--", "PaperLib"],
      capture_output=True, text=True, check=False,
  )
  if ls.returncode != 0:
    return set()
  return {e[2:] for e in ls.stdout.split("\0") if e.startswith("S ") and e.endswith(".lean")}


def _scan_project_imports(
    repo_root: Path,
) -> tuple[set[str], dict[str, list[str]], dict[str, set[str]], list[str]]:
  """Single-pass scan returning `(file_set, fwd_deps, rev_importers, layer_errors)`."""
  files = collect_project_lean_files(repo_root)
  file_set, skipped = set(files), _sparse_skipped_lean(repo_root)
  fwd: dict[str, list[str]] = {}
  rev: dict[str, set[str]] = defaultdict(set)
  errors: list[str] = []

  for rel in files:
    try:
      txt = (repo_root / rel).read_text(encoding="utf-8", errors="replace")
    except OSError:
      txt = ""
    deps: set[str] = set()
    for target_mod in extract_header_imports(txt):
      segs = module_segments(target_mod)
      if not segs or segs[0] not in ("PaperLib", "Papers"):
        continue
      if segs[0] == "Papers":
        errors.append(f"{rel}: upward layer violation importing lower-layer module `{target_mod}`")
      elif any(not s or "/" in s or "\\" in s or s in (".", "..") for s in segs):
        errors.append(f"{rel}: invalid module path segment in import `{target_mod}`")
      elif (imp_rel := "/".join(segs) + ".lean") == rel:
        errors.append(f"{rel}: self-import `{target_mod}`")
      elif imp_rel in file_set:
        deps.add(imp_rel)
        rev[imp_rel].add(rel)
      elif imp_rel not in skipped:
        errors.append(f"{rel}: missing imported module `{target_mod}` (`{imp_rel}` not found)")
    fwd[rel] = sorted(deps)
  return file_set, fwd, rev, errors


def _detect_cycles(fwd: dict[str, list[str]]) -> list[str]:
  color = {f: 0 for f in fwd}
  errors: list[str] = []
  for start in sorted(fwd):
    if color[start]:
      continue
    stack, path, color[start] = [(start, 0)], [start], 1
    while stack:
      node, idx = stack[-1]
      nbrs = fwd.get(node, ())
      if idx >= len(nbrs):
        stack.pop()
        path.pop()
        color[node] = 2
        continue
      stack[-1] = (node, idx + 1)
      nxt = nbrs[idx]
      if color.get(nxt, 0) == 1:
        pos = path.index(nxt) if nxt in path else 0
        errors.append("Import cycle detected: " + " -> ".join([*path[pos:], nxt]))
      elif color.get(nxt, 0) == 0:
        color[nxt] = 1
        path.append(nxt)
        stack.append((nxt, 0))
  return errors


def verify_import_dag(repo_root: Path) -> list[str]:
  _, fwd, _, errors = _scan_project_imports(repo_root)
  return [*errors, *_detect_cycles(fwd)]


def _reverse_cone_from_graph(
    file_set: set[str], rev: dict[str, set[str]], seeds: list[str]
) -> list[str]:
  visited = {n for s in seeds if (n := s.replace("\\", "/")) in file_set}
  queue = deque(sorted(visited))
  while queue:
    for dep in sorted(rev.get(queue.popleft(), ())):
      if dep not in visited:
        visited.add(dep)
        queue.append(dep)
  return sorted(visited)


def changed_files_since(repo_root: Path, diff_base: str) -> tuple[list[str], bool, bool]:
  res = subprocess.run(
      ["git", "-C", str(repo_root), "diff", "--name-status", diff_base, "HEAD"],
      capture_output=True, text=True, check=True,
  )
  changed: set[str] = set()
  config_touched = deleted_lean = False
  for raw in res.stdout.splitlines():
    if len(parts := raw.split("\t")) < 2:
      continue
    for rel in parts[1:]:
      config_touched |= rel in BUILD_CONFIG_FILES
      if rel.endswith(".lean") and (rel == "PaperLib.lean" or rel.startswith("PaperLib/")):
        if parts[0].startswith("D"):
          deleted_lean = True
        elif (repo_root / rel).is_file():
          changed.add(rel)
  return sorted(changed), config_touched, deleted_lean


def _chunked(items: list[str], batch_size: int) -> list[list[str]]:
  step = max(1, batch_size)
  return [items[i : i + step] for i in range(0, len(items), step)]


def run_build_and_lint(
    repo_root: Path,
    targets: list[str],
    *,
    dag_already_checked: bool = False,
) -> None:
  if not dag_already_checked and (dag_errors := verify_import_dag(repo_root)):
    raise SystemExit("\n".join(dag_errors))
  if not targets:
    print("reverse_cone_ci: no PaperLib modules require compilation.")
    return

  compile_targets = list(targets)
  if (
      (repo_root / "PaperLib/Meta/Linters.lean").is_file()
      and "PaperLib.Meta.Linters" not in compile_targets
  ):
    compile_targets.insert(0, "PaperLib.Meta.Linters")
  for wave in _chunked(compile_targets, 16):
    subprocess.run(["lake", "build", "--no-ansi", "-q", *wave], cwd=repo_root, check=True)

  if not (lint_targets := [t for t in targets if not t.startswith("PaperLib.Meta") and t != "PaperLib"]):
    return
  linter_bin = repo_root / ".lake/build/bin/runLinter"
  if linter_bin.is_file() and os.access(linter_bin, os.X_OK):
    fast_nw = ["--fast-no-workspace"] if b"--fast-no-workspace" in linter_bin.read_bytes() else []
    base_cmd = ["lake", "env", str(linter_bin), "--no-build", *fast_nw]
  else:
    base_cmd = ["lake", "exe", "runLinter", "--no-build"]
  for wave in _chunked(lint_targets, 16):
    subprocess.run([*base_cmd, *wave], cwd=repo_root, check=True)


def main() -> None:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
  parser.add_argument("--diff-base", default="", help="Git base ref for modified `.lean` files.")
  parser.add_argument("--check-dag-only", action="store_true")
  parser.add_argument("--dry-run", action="store_true")
  parser.add_argument("--execute", action="store_true")
  parser.add_argument("files", nargs="*", help="Explicit `.lean` seed files.")
  args = parser.parse_args()
  repo_root = args.repo_root.resolve()

  file_set, fwd, rev, dag_errors = _scan_project_imports(repo_root)
  if dag_errors := [*dag_errors, *_detect_cycles(fwd)]:
    print("\n".join(dag_errors), file=sys.stderr)
    sys.exit(1)
  if args.check_dag_only:
    print("reverse_cone_ci: import DAG clean (0 cycles, 0 layer violations).")
    return

  seeds = [
      Path(raw).resolve().relative_to(repo_root).as_posix() if Path(raw).is_absolute() else raw
      for raw in args.files
  ]
  config_touched = deleted_lean = False
  if args.diff_base:
    diff_files, config_touched, deleted_lean = changed_files_since(repo_root, args.diff_base)
    seeds.extend(diff_files)

  if config_touched or (deleted_lean and not seeds):
    targets = ["PaperLib"] if (repo_root / "PaperLib.lean").is_file() else []
  else:
    targets = [
        module_name_from_rel(rel)
        for rel in _reverse_cone_from_graph(file_set, rev, seeds)
        if rel != "PaperLib.lean"
    ]
  print(f"Affected modules ({len(targets)}):")
  for t in targets:
    print(f"  {t}")
  if args.execute and not args.dry_run:
    run_build_and_lint(repo_root, targets, dag_already_checked=True)


if __name__ == "__main__":
  main()
