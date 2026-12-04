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

"""Fast syntactic linter & safe autofixer for Lean 4 `--Werror` style/unused diagnostics.

Checks/fixes `linter.style.longLine` (>100 cols), trailing whitespace,
`linter.structurePropField`, and `--audit-imports` module import/exposure
advisories.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
from typing import Sequence

from lean_source import strip_comments_and_strings

MAX_LINE_LENGTH = 100

_IMPORT_LINE_RE = re.compile(r"^[ \t]*(?:public[ \t]+|meta[ \t]+)*import[ \t]+\S")
_LONG_URL_RE = re.compile(r"https?://\S{45,}")
_BREAK_AFTER_TOKENS = (
    " := by", " :=", " →", " ↔", " ∧", " ∨", " =", " ≤", " ≥", " ≠", " +", " -", ",",
)
_CONT4_DECL_RE = re.compile(
    r"^(?:public\s+|private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|instance|example)\b"
)

_SPF_TOP_STRUCT_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]+\][ \t]*)*(?:(?:public|private|protected|noncomputable|unsafe)[ \t]+)*"
    r"(?:structure|class)[ \t]+([A-Za-z_«][A-Za-z0-9_'«»]*)\b"
)
_SPF_FIELD_LINE_RE = re.compile(
    r"^([ \t]+)([A-Za-z_][A-Za-z0-9_']*)(?:[ \t]+(?:\([^()\n]*\)|\{[^{}\n]*\}|\[[^\[\]\n]*\]))*[ \t]*:[ \t]*(.+)$"
)
_SPF_PROP_RE = re.compile(r"^(?:Prop|.+(?:→|->)[ \t]*Prop)$")

_PUBLIC_IMPORT_RE = re.compile(r"^\s*public\s+import\s+([A-Za-z_«]\S*)\s*$")
_SECTION_OPEN_RE = re.compile(
    r"^\s*(?:(@\[[^\]]*\bexpose\b[^\]]*\])\s*)?(public\s+)?(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.'«»]+))?\s*$"
)
_NAMESPACE_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.'«»]+)\s*$")
_END_SCOPE_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.'«»]+))?\s*$")
_DECL_START_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|instance|structure|class|inductive|opaque|axiom|example)\b"
    r"(?:\s+(?P<name>[A-Za-z_«][A-Za-z0-9_.'«»]*))?"
)
_SYNTAX_EXPORT_RE = re.compile(
    r"^\s*(?:public\s+|scoped\s+)?(?:notation|infix[lr]?|prefix|postfix|macro|elab|syntax|export)\b"
)
_IDENT_TOK_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_GENERIC_IMPORT_STEMS = frozenset({
    "Basic", "Defs", "Lemmas", "Init", "Prelude", "Core", "Main", "All", "Default",
    "Notation", "Syntax", "Instances", "Tactic", "Util", "Aux", "Base", "Order",
    "Algebra", "Topology", "Set", "List", "Nat", "Int", "Real", "Complex", "Function",
})
_COMPANION_SUFFIXES = ("_def", "_iff", "_eq", "_apply", "_val", "_mk", "_coe", "_spec")


def _strip_comments_keep_lines(text: str) -> list[str]:
  """Mask Lean comments and string literals while keeping lines and `«...»` idents."""
  masked = strip_comments_and_strings(text)
  if "«" in masked:
    masked = re.sub(r"«[ \n]*»", lambda m: text[m.start() : m.end()], masked)
  return masked.splitlines()


def _detect_structure_prop_fields(lines: Sequence[str]) -> list[tuple[int, str]]:
  """Fast syntactic check mirroring `PaperLib.Meta.Linter.structurePropField`."""
  masked = _strip_comments_keep_lines("\n".join(lines))
  hits: list[tuple[int, str]] = []
  i, n = 0, len(masked)
  while i < n:
    ln = masked[i]
    m = _SPF_TOP_STRUCT_RE.match(ln) if (ln and not ln[0].isspace()) else None
    if m is None or re.search(
        r"@\[[^\]]*\bnolint\b[^\]]*\bstructurePropField\b", "\n".join(masked[max(0, i - 2) : i + 1])
    ):
      i += 1
      continue
    sname, k, found_where = m.group(1).strip("«»"), i, False
    while k < n:
      sk = masked[k].strip()
      if k > i and sk and not masked[k][0].isspace() and not sk.startswith("where"):
        break
      if re.search(r"\bwhere\b", sk):
        found_where, k = True, k + 1
        break
      k += 1
    if not found_where:
      i = max(i + 1, k)
      continue

    field_indent: int | None = None
    while k < n:
      lk = masked[k]
      if not (sk := lk.strip()) or sk.startswith(("|", "deriving ")):
        if sk and not lk[0].isspace():
          break
        k += 1
        continue
      if not lk[0].isspace():
        break
      ind = len(lk) - len(lk.lstrip(" \t"))
      if field_indent is None:
        field_indent = ind
      if ind == field_indent and (mf := _SPF_FIELD_LINE_RE.match(lk)):
        fname, ty_parts, m_end = mf.group(2), [mf.group(3).strip()], k + 1
        while m_end < n:
          lm = masked[m_end]
          if sm := lm.strip():
            if len(lm) - len(lm.lstrip(" \t")) <= field_indent:
              break
            ty_parts.append(sm)
          m_end += 1
        ty_full = " ".join(ty_parts).split(":=", 1)[0].strip()
        if (
            fname not in ("toFun", "invFun", "carrier")
            and ty_full.count("(") == ty_full.count(")")
            and _SPF_PROP_RE.match(ty_full)
        ):
          hits.append((
              k + 1,
              f"structure `{sname}` field `{fname} : {ty_full}` triggers "
              f"`linter.structurePropField` (`--Werror`); represent unary/binary "
              f"predicates as `Set α` / `Set (α × α)` / `α → Bool`, or refactor a "
              f"bundled proposition record into `def {sname} (...) : Prop` / `Subtype`",
          ))
        k = m_end
      else:
        k += 1
    i = k
  return hits


def _git(repo_root: Path, *args: str) -> subprocess.CompletedProcess[str]:
  return subprocess.run(
      ["git", "--no-optional-locks", "-C", str(repo_root), *args],
      capture_output=True, text=True, check=False,
  )


def _discover_git_changed_lean(repo_root: Path) -> list[Path]:
  if _git(repo_root, "rev-parse", "--is-inside-work-tree").returncode != 0:
    return []
  base = ""
  for cand in ("origin/main", "HEAD"):
    if _git(repo_root, "rev-parse", "--verify", "--quiet", cand).returncode == 0:
      mb = _git(repo_root, "merge-base", cand, "HEAD")
      base = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else cand
      break
  tail = ("--", "PaperLib", "Papers")
  cmds = [
      *((("diff", "--name-only", "--diff-filter=ACMR", base, *tail),) if base else ()),
      ("diff", "--name-only", "--diff-filter=ACMR", *tail),
      ("diff", "--name-only", "--diff-filter=ACMR", "--cached", *tail),
      ("ls-files", "--others", "--exclude-standard", *tail),
  ]
  rels = {
      s for sub in cmds if (res := _git(repo_root, *sub)).returncode == 0
      for ln in res.stdout.splitlines() if (s := ln.strip()).endswith(".lean")
  }
  return [p for r in sorted(rels) if (p := repo_root / r).is_file()]


def _wrap_single_long_line(line: str, *, max_len: int, in_block_comment: bool) -> list[str]:
  """Safely wrap a single line > `max_len` cols when an unambiguous break exists."""
  line = line.rstrip(" \t")
  if len(line) <= max_len or _IMPORT_LINE_RE.match(line):
    return [line]
  stripped = line.lstrip(" ")
  indent = line[: len(line) - len(stripped)]
  min_col = len(indent) + 12

  if in_block_comment or stripped.startswith("--"):
    if _LONG_URL_RE.search(line) or (in_block_comment and ("`" in line or stripped.startswith(("|", "-")))):
      return [line]
    cut = line.rfind(" ", min_col, max_len + 1)
    min_cut = len(indent) if in_block_comment else len(indent) + 3
    if cut <= min_cut or (in_block_comment and line[cut:].strip() in ("-/", "")):
      return [line]
    prefix = indent if in_block_comment else f"{indent}-- "
    return [
        line[:cut].rstrip(),
        *_wrap_single_long_line(prefix + line[cut + 1 :].lstrip(), max_len=max_len, in_block_comment=in_block_comment),
    ]

  # `strip_comments_and_strings` blanks strings, char literals, `«...»`, and comments in-place.
  masked = strip_comments_and_strings(line)
  best_split = -1
  for tok in _BREAK_AFTER_TOKENS:
    pos, cand = min_col, -1
    while (idx := masked.find(tok, pos, max_len + 1)) >= 0:
      end = idx + len(tok)
      if (
          end < len(line)
          and line[end] == " "
          and not (tok == " :=" and masked[idx : idx + 6] == " := by")
          and not (tok == " =" and idx > 0 and line[idx - 1] in ":!<>")
      ):
        cand = end
      pos = idx + 1
    if cand > 0:
      best_split = cand
      break

  if best_split < 0:
    depth = 0
    for idx in range(min_col, min(len(line) - 2, max_len)):
      ch = masked[idx]
      if ch in "([{⟨":
        depth += 1
      elif ch in ")]}⟩":
        depth = max(0, depth - 1)
        if depth == 0 and masked[idx + 1] == " " and masked[idx + 2] in "([{:":
          best_split = idx + 1

  if best_split < 0:
    return [line]
  head, rest = line[:best_split].rstrip(), line[best_split:].lstrip()
  if not head or not rest:
    return [line]
  step = "    " if (not head.endswith(":= by") and _CONT4_DECL_RE.match(stripped)) else "  "
  tail = indent + step + rest
  if len(tail) >= len(line):
    return [line]
  return [head, *_wrap_single_long_line(tail, max_len=max_len, in_block_comment=False)]


def _advance_block_depth(line: str, depth: int) -> int:
  i, n, in_str = 0, len(line), False
  while i < n:
    ch = line[i]
    if depth == 0 and in_str:
      if ch == "\\":
        i += 2
        continue
      in_str = ch != '"'
    elif depth == 0 and ch == '"':
      in_str = True
    elif depth == 0 and line.startswith("--", i):
      break
    elif line.startswith("/-", i):
      depth, i = depth + 1, i + 2
      continue
    elif depth > 0 and line.startswith("-/", i):
      depth, i = depth - 1, i + 2
      continue
    i += 1
  return depth


def check_or_fix_lean_text(text: str, *, fix: bool = True) -> tuple[str, int, list[tuple[int, str]]]:
  """Return `(new_text, wrapped_count, remaining_issues)`."""
  had_nl = text.endswith("\n")
  raw_lines = text.splitlines()

  out_lines: list[str] = []
  wrapped_count = block_depth = 0
  for ln in raw_lines:
    end_depth = _advance_block_depth(ln, block_depth)
    if fix:
      cleaned = ln.rstrip(" \t")
      pieces = _wrap_single_long_line(
          cleaned, max_len=MAX_LINE_LENGTH, in_block_comment=(block_depth > 0 and end_depth > 0)
      )
      wrapped_count += len(pieces) > 1
      out_lines.extend(pieces)
    else:
      out_lines.append(ln)
    block_depth = end_depth

  issues: list[tuple[int, str]] = []
  for idx, ln in enumerate(out_lines, 1):
    if len(ln) > MAX_LINE_LENGTH and not _IMPORT_LINE_RE.match(ln):
      issues.append((idx, f"line length {len(ln)} exceeds {MAX_LINE_LENGTH} cols (`linter.style.longLine`)"))
    if ln.endswith((" ", "\t")):
      issues.append((idx, "trailing whitespace"))
  if any("Prop" in ln for ln in out_lines) and any("structure " in ln or "class " in ln for ln in out_lines):
    issues.extend(_detect_structure_prop_fields(out_lines))
  return "\n".join(out_lines) + ("\n" if (had_nl or out_lines) else ""), wrapped_count, issues


def _split_sig_and_body(decl_text: str, kind: str) -> tuple[str, str]:
  """Split a declaration into `(signature_header, proof_or_value_body)`."""
  if kind in ("structure", "class", "inductive", "opaque", "axiom"):
    return decl_text, ""
  deltas = {"(": 1, ")": -1, "[": 1, "]": -1, "{": 1, "}": -1}
  depth, n = 0, len(decl_text)
  for i, ch in enumerate(decl_text):
    if ch in deltas:
      depth = max(0, depth + deltas[ch])
    elif depth == 0:
      if decl_text.startswith(":=", i):
        return decl_text[:i], decl_text[i + 2 :]
      if (
          decl_text.startswith("where", i)
          and (i == 0 or not (decl_text[i - 1].isalnum() or decl_text[i - 1] == "_"))
          and (i + 5 >= n or not (decl_text[i + 5].isalnum() or decl_text[i + 5] == "_"))
      ):
        return decl_text[:i], decl_text[i + 5 :]
      if ch == "\n" and (rest := decl_text[i + 1 :].lstrip(" \t")).startswith("|") and not rest.startswith("||"):
        return decl_text[:i], rest
  return decl_text, ""


def _import_probe_stems(mod: str) -> set[str]:
  segs = [s for raw in mod.split(".") if (s := raw.strip("«»"))]
  for seg in reversed(segs[1:] if len(segs) > 1 else segs):
    if seg not in _GENERIC_IMPORT_STEMS and len(seg) >= 3 and seg[0].isupper():
      return {seg}
  return set()


def audit_module_imports_and_exposure(text: str) -> list[tuple[int, str]]:
  """Fast static Lean 4 `public import` and opaque `public def` auditor."""
  masked = _strip_comments_keep_lines(text)
  is_module = any(re.match(r"^\s*module\b", ln) for ln in masked[:40])
  pub_imports: list[tuple[int, str]] = []
  scopes: list[tuple[str, bool, bool]] = []  # (name, is_public_sec, is_expose_sec)
  pending_expose = False
  pub_chunks, priv_chunks = list[str](), list[str]()
  unexposed_defs: list[tuple[int, str]] = []
  thm_names: set[str] = set()
  cur_decl: tuple[int, str, str, bool, bool] | None = None
  cur_lines: list[str] = []

  def _flush() -> None:
    nonlocal cur_decl, cur_lines
    if cur_decl is None:
      return
    d_lno, d_kind, d_name, d_pub, d_exp = cur_decl
    joined = "\n".join(cur_lines)
    short = d_name.rsplit(".", 1)[-1].strip("«»") if d_name else ""
    if d_kind in ("theorem", "lemma") and short:
      thm_names.add(short)
    if not d_pub:
      priv_chunks.append(joined)
    elif d_exp or d_kind == "abbrev":
      pub_chunks.append(joined)
    else:
      sig_s, body_s = _split_sig_and_body(joined, d_kind)
      pub_chunks.append(sig_s)
      if body_s:
        priv_chunks.append(body_s)
      if is_module and d_kind == "def" and short and not short.startswith("_"):
        unexposed_defs.append((d_lno, short))
    cur_decl, cur_lines = None, []

  for lno, ln in enumerate(masked, 1):
    stripped = ln.strip()
    if not stripped:
      if cur_decl is not None:
        cur_lines.append(ln)
      continue
    in_pub = any(s[1] for s in scopes)
    in_exp = any(s[2] for s in scopes)
    if m_pi := _PUBLIC_IMPORT_RE.match(ln):
      _flush()
      pub_imports.append((lno, m_pi.group(1)))
    elif re.match(r"^\s*(?:import\s+\S+|module\b)", ln):
      _flush()
    elif re.match(r"^\s*@\[[^\]]*\bexpose\b[^\]]*\]\s*$", ln):
      _flush()
      pending_expose = True
    elif m_sec := _SECTION_OPEN_RE.match(ln):
      _flush()
      scopes.append((m_sec.group(3) or "", bool(m_sec.group(2)) or in_pub, bool(m_sec.group(1)) or pending_expose or in_exp))
      pending_expose = False
    elif m_ns := _NAMESPACE_OPEN_RE.match(ln):
      _flush()
      pending_expose = False
      scopes.append((m_ns.group(1), in_pub, in_exp))
    elif m_end := _END_SCOPE_RE.match(ln):
      _flush()
      pending_expose = False
      end_nm = m_end.group(1) or ""
      if scopes and (not end_nm or scopes[-1][0] == end_nm):
        scopes.pop()
      elif end_nm:
        for s_i in range(len(scopes) - 1, -1, -1):
          if scopes[s_i][0] == end_nm:
            del scopes[s_i:]
            break
    elif (m_d := _DECL_START_RE.match(ln)) and len(m_d.group("indent")) <= 2:
      _flush()
      mods, kind = (m_d.group("mods") or "").split(), m_d.group("kind")
      is_pub = "private" not in mods and kind != "example" and ("public" in mods or in_pub or not is_module)
      is_exp = pending_expose or bool(re.search(r"\bexpose\b", m_d.group("attrs") or "")) or (in_exp and is_pub)
      pending_expose = False
      cur_decl, cur_lines = (lno, kind, m_d.group("name") or "", is_pub, is_exp), [ln]
    elif cur_decl is not None:
      cur_lines.append(ln)
    else:
      pending_expose = False
      if _SYNTAX_EXPORT_RE.match(ln) or (re.match(r"^variable\b", stripped) and in_pub):
        pub_chunks.append(ln)
  _flush()

  pub_text, priv_text = "\n".join(pub_chunks), "\n".join(priv_chunks)
  pub_toks, priv_toks = set(_IDENT_TOK_RE.findall(pub_text)), set(_IDENT_TOK_RE.findall(priv_text))
  findings: list[tuple[int, str]] = []
  for lno, mod in pub_imports:
    stems = _import_probe_stems(mod)
    if mod in pub_text or (stems & pub_toks):
      continue
    if mod in priv_text or (stems & priv_toks):
      matched = ", ".join(sorted(stems & priv_toks)[:3]) or mod
      findings.append((
          lno,
          f"[PUBLIC_IMPORT_PROOF_ONLY] `public import {mod}` -> candidate downgrade "
          f"to `import {mod}` (`{matched}` seen only in private proof/def bodies; "
          "verify no public typeclass/notation dependency)",
      ))
    elif stems:
      findings.append((
          lno,
          f"[PUBLIC_IMPORT_UNREFERENCED_STEM] `public import {mod}` -> `{', '.join(sorted(stems)[:2])}` "
          "absent from public signatures (downgrade to `import` or prune if unused "
          "for instances/notation/coercions)",
      ))

  for lno, d_nm in unexposed_defs:
    bases = (d_nm, d_nm[0].lower() + d_nm[1:])
    if not any(
        any(tn == f"{b}{sf}" or tn.startswith(f"{b}{sf}_") for sf in _COMPANION_SUFFIXES)
        or tn.startswith((f"mem_{b}", f"is_{b}", f"{b}_eq_"))
        or tn.endswith(f"_eq_{b}")
        for tn in thm_names for b in bases
    ):
      findings.append((
          lno,
          f"[UNEXPOSED_PUBLIC_DEF] `public def {d_nm}` is body-opaque across "
          f"`module` boundaries and has no `{d_nm}_def`/`_iff`/`_eq`/`_apply` "
          "companion lemma (add unfolding API lemma or `@[expose]` if kernel-reduced)",
      ))
  return sorted(findings, key=lambda x: x[0])


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__)
  ap.add_argument("paths", nargs="*", type=Path, help="Lean files or directories (default: git-changed `.lean` files).")
  ap.add_argument("--check", action="store_true", help="Check only (do not modify files); exit 1 if any issue is found.")
  ap.add_argument("--audit-imports", action="store_true", help="Read-only Lean `module` public-import & public-def exposure audit.")
  args = ap.parse_args(argv)

  targets: list[Path] = []
  if args.paths:
    for p in args.paths:
      if not p.exists():
        ap.error(f"path does not exist: {p}")
      targets.extend(sorted(p.rglob("*.lean")) if p.is_dir() else ([p] if p.suffix == ".lean" else []))
  else:
    targets = _discover_git_changed_lean(Path(__file__).resolve().parent.parent)

  if args.audit_imports:
    total_adv = 0
    for path in targets:
      for lno, msg in audit_module_imports_and_exposure(path.read_text(encoding="utf-8", errors="replace")):
        print(f"{path}:{lno}: {msg}")
        total_adv += 1
    print(f"fix_lean_lint --audit-imports: {len(targets)} file(s), {total_adv} advisory candidate(s)")
    return 0

  do_fix = not args.check
  total_issues = total_wrapped = 0
  for path in targets:
    orig = path.read_text(encoding="utf-8")
    new_txt, w_cnt, issues = check_or_fix_lean_text(orig, fix=do_fix)
    total_wrapped += w_cnt
    if do_fix and new_txt != orig:
      path.write_text(new_txt, encoding="utf-8")
    for lno, msg in issues:
      print(f"{path}:{lno}: {msg}")
      total_issues += 1

  if do_fix and total_wrapped:
    print(f"fix_lean_lint: wrapped {total_wrapped} long line(s) across {len(targets)} file(s).")
  return 1 if (args.check and total_issues > 0) else 0


if __name__ == "__main__":
  raise SystemExit(main())
