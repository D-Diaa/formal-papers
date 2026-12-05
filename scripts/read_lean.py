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

"""Read Lean 4 files with theorem/lemma proof bodies omitted and exact line numbers.

Designed to let agents inspect upstream `Mathlib`, `TauCeti`, `Cslib`,
`CslibFrontier`, `PaperLib`, and `Papers/` files without burning context window
on long tactic proofs or triggering multi-chunk `view_file` pagination loops.

Key properties:
- Preserves 100% of `def`, `abbrev`, `structure`, `class`, `inductive`,
  `coinductive`, `instance`, `opaque`, `axiom`, `megatheorem`, `example`,
  imports, `namespace`/`section`/`open`/`variable` directives, and docstrings/
  comments (pass `--no-comments` to strip comments too).
- Omits multi-line `theorem`/`lemma` proof bodies (`>= --min-proof-lines`,
  default 2) with exact skipped line ranges (`-- [47 lines omitted: L143-L189]`)
  and preserves exact original 1-indexed line numbers on every emitted line.
- Uses compiled `.ilean` JSON declaration boundaries (`mtime`-verified + name-
  matched, ~2 ms) whenever available to clamp declaration end lines with
  compiler precision, falling back seamlessly to source scanning on unbuilt,
  dirty, or broken `.lean` files (~5-17 ms, zero Lake/Lean startup).
- On sliced reads (`-L START-END[,START-END...]` or `File.lean:START-END[,...]`)
  or `--decl <Pattern>`, prepends active enclosing `namespace`/`open`/
  `universe`/`variable` declarations from earlier in the file.
- Caps combined stdout at `--max-bytes 15000` (and `--max-lines 320` per file)
  with exact continuation hints and fair multi-file sharing so agent shell
  runners never head-truncate headers or opening lines (pass `--max-lines 0` or
  `--max-bytes 0` for unlimited output).

Usage:
  python3 scripts/read_lean.py PaperLib/Analysis/Foo.lean
  python3 scripts/read_lean.py Mathlib.Topology.MetricSpace.GromovHausdorff
  python3 scripts/read_lean.py PaperLib/A.lean:1-120 PaperLib/B.lean:1-80,400-520
  python3 scripts/read_lean.py PaperLib/MyTopic/ -L 1-100
  python3 scripts/read_lean.py PaperLib/Foo.lean --decl mainTheorem --with-proofs
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections.abc import Sequence
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

from lean_source import (  # noqa: E402
    MOD_SEGMENT_RE,
    strip_comments_and_strings,
)

_IDENT_SEG = r"(?:«[^»\n]+»|(?:[^\W\d]|_)[\w'!?]*)"
_QUAL_IDENT = rf"{_IDENT_SEG}(?:\.{_IDENT_SEG})*"
_IN_PREFIX_RE = (
    r"(?:(?:open|include|omit|variable|variables|set_option)\b[^\n]*?\bin[ \t]+)*"
)
_INLINE_ATTRS_RE = r"(?:@\[[^\]\n]*\][ \t]*)*"
_MODIFIERS_RE = (
    r"(?P<mods>(?:(?:private|protected|public|noncomputable|"
    r"scoped(?:\[[^\]\n]*\])?|local|partial|unsafe|meta|nonrec)[ \t]+)*)"
)

_THEOREM_DECL_RE = re.compile(
    rf"(?m)^(?P<indent>[ \t]*){_IN_PREFIX_RE}{_INLINE_ATTRS_RE}{_MODIFIERS_RE}"
    rf"(?P<kind>theorem|lemma)\b[ \t\n]+(?P<name>{_QUAL_IDENT})"
    rf"(?:\.\{{[^}}\n]*\}})?(?=$|[\s(\[{{⦃:])"
)

_ANY_DECL_RE = re.compile(
    rf"(?m)^(?P<indent>[ \t]*){_IN_PREFIX_RE}{_INLINE_ATTRS_RE}{_MODIFIERS_RE}"
    rf"(?P<kind>class[ \t]+inductive|class[ \t]+abbrev|"
    rf"megatheorem|theorem|lemma|def|abbrev|structure|class|"
    rf"inductive|coinductive|opaque|axiom|instance)\b(?P<rest>[^\n]*)"
)

_SIG_TOKEN_RE = re.compile(
    r"[\(\[\{⟨⦃\)\]\}⟩⦄]|\blet\b|\bhave\b|\bmatch\b|\bwith\b|\bwhere\b"
    r"|:=|←|<-|\n[ \t]*\|(?![\|=])"
)
_TOP_COLON_RE = re.compile(r"(?<!:):(?!:|=)")
_NON_PATTERN_TOP_RE = re.compile(
    r":=|->|<-|←|→|↔|∀|∃|λ|≤|<=|≥|>=|≠|!=|=(?!>)|<(?!-)|>"
    r"|∈|∉|⊆|⊂|⊇|⊃|∧|∨|/\\|\\/|¬|≈|≡|∣|⊢|⊨"
    r"|(?<![\w'])(?:where|fun|match|with|let|have|by|calc|forall"
    r"|if|then|else|do|show|suffices)\b"
)
_ABS_OPEN_PREV_CHARS = frozenset(" \t\r\n+-*/^,")

_CMD_START_RE = re.compile(
    r"^(?:@\[|#"
    r"|(?:module|import|public|private|protected|noncomputable|scoped|local"
    r"|partial|unsafe|meta|nonrec|megatheorem|theorem|lemma|def|abbrev"
    r"|structure|class|inductive|coinductive|instance|example|opaque|axiom"
    r"|namespace|section|end|mutual|variable|variables|universe|universes"
    r"|open|export|include|omit|attribute|notation|infix|infixl|infixr"
    r"|prefix|postfix|syntax|macro|macro_rules|elab|elab_rules|deriving"
    r"|alias|set_option|seal|unseal|initialize|builtin_initialize|init_quot"
    r"|add_decl_doc|register_option|declare_syntax_cat|recommended_spelling"
    r"|initialize_simps_projections|simps_projections|to_additive|to_dual"
    r"|insert_to_additive_translation|insert_to_dual_translation|grind_pattern"
    r"|register_simp_attr|declare_aesop_rule_sets|add_aesop_rules"
    r"|mk_iff_of_inductive_prop|copy_metadata|run_cmd|run_meta"
    r"|assert_not_exists|assert_not_imported|deprecate|deprecated_module"
    r"|open_locale)\b)"
)

_SCOPE_LINE_RE = re.compile(
    rf"^(?P<indent>[ \t]*)(?:"
    rf"(?P<ns>namespace)[ \t]+(?P<ns_name>{_QUAL_IDENT})(?=[ \t]*$)"
    rf"|(?P<sec>(?:(?:public|private|noncomputable|meta)[ \t]+)*section)"
    rf"(?:[ \t]+(?P<sec_name>{_QUAL_IDENT}))?(?=[ \t]*$)"
    rf"|(?P<end>end)(?:[ \t]+(?P<end_name>{_QUAL_IDENT}))?(?=[ \t]*$)"
    rf"|(?P<ctx>(?:(?:scoped|local)[ \t]+)*"
    rf"(?:open|variable|variables|universe|universes))\b(?P<ctx_rest>.*)"
    rf")"
)

_DECL_NAME_RE = re.compile(
    rf"^[ \t\n]+(?P<name>{_QUAL_IDENT})(?:\.\{{[^}}\n]*\}})?(?=$|[\s(\[{{⦃:])"
)
_INSTANCE_NAME_RE = re.compile(
    rf"^[ \t\n]*(?:\([ \t]*priority[ \t]*:=[^)\n]*\)[ \t\n]*)?"
    rf"(?P<name>{_QUAL_IDENT})(?:\.\{{[^}}\n]*\}})?(?=$|[\s(\[{{⦃:])"
)
_INLINE_RANGE_RE = re.compile(
    r"^(?P<target>.+?):(?P<ranges>\d+(?:[-:]\d*)?(?:,\d+(?:[-:]\d*)?)*)$"
)
_SINGLE_RANGE_RE = re.compile(r"^(?P<start>\d+)(?:[-:](?P<end>\d*))?$")
DEFAULT_MAX_LINES = 320
DEFAULT_MAX_BYTES = 15_000
_TRUNC_FOOTER_RESERVE_BYTES = 140
_MIN_BATCH_TARGET_BYTES = 650
_ATTR_OR_MOD_LINE_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*|"
    r"(?:public|private|protected|noncomputable|scoped(?:\[[^\]]*\])?|local|meta|nonrec)\b[ \t]*)+$"
)
_DOC_END_RE = re.compile(r"-/[ \t]*$")

_UPSTREAM_PKG_DIRS: dict[str, tuple[str, str]] = {
    "mathlib": ("mathlib", "Mathlib"),
    "tauceti": ("TauCeti", "TauCeti"),
    "cslib": ("cslib", "Cslib"),
    "cslibfrontier": ("cslib-frontier", "CslibFrontier"),
    "cslibfrontierresults": ("cslib-frontier", "CslibFrontierResults"),
    "batteries": ("batteries", "Batteries"),
    "aesop": ("aesop", "Aesop"),
    "qq": ("Qq", "Qq"),
    "plausible": ("plausible", "Plausible"),
    "proofwidgets": ("proofwidgets", "ProofWidgets"),
}


def _plural_lines(n: int) -> str:
  return "1 line" if n == 1 else f"{n} lines"


@dataclass(frozen=True)
class IleanDeclRange:
  """One declaration range extracted from a compiled `.ilean` JSON file (1-indexed lines)."""

  fqn: str
  short_name: str
  start_line: int
  end_line: int
  sel_line: int


@dataclass(frozen=True)
class IleanIndex:
  """Fresh `.ilean` declaration ranges indexed for fast boundary clamping."""

  path: Path
  by_sel_line: dict[int, list[IleanDeclRange]]
  all_start_lines: frozenset[int]
  decl_count: int


@dataclass(frozen=True)
class ProofSpan:
  """Exact character & 1-indexed line span of one foldable theorem/lemma proof body."""

  name: str
  decl_line: int
  proof_start_offset: int
  proof_end_offset: int
  proof_start_line: int
  proof_end_line: int
  opener: str
  clamped_by_ilean: bool


@dataclass(frozen=True)
class ReadLeanResult:
  """Rendered proof-omitted view of one Lean file plus summary metadata."""

  display_path: str
  resolved_path: Path
  total_lines: int
  emitted_lines: int
  omitted_proof_count: int
  omitted_line_count: int
  used_ilean: bool
  truncated: bool
  next_orig_line: int | None
  text: str


def _indent_width(s: str) -> int:
  return len(s.expandtabs(2))


def _line_starts(text: str) -> list[int]:
  starts = [0]
  pos = text.find("\n")
  while pos != -1:
    starts.append(pos + 1)
    pos = text.find("\n", pos + 1)
  return starts


def _clean_ident_leaf(raw: str) -> str:
  segs = [s for m in MOD_SEGMENT_RE.finditer(raw.strip()) if (s := m.group(1) or m.group(2))]
  return segs[-1] if segs else raw.strip().strip("«»")


def _find_ilean_for_lean(lean_path: Path, repo_root: Path | None = None) -> Path | None:
  """Locates the compiled `.ilean` file matching `lean_path`, if present."""
  resolved = lean_path.resolve()
  if resolved.suffix != ".lean":
    return None

  # Walk up parent directories looking for `<root>/.lake/build/lib/lean/<rel>.ilean`.
  # This naturally matches package-local `.lake/build/lib/lean/` for Mathlib/TauCeti/
  # Cslib/CslibFrontier as well as standalone paper packages and worktrees.
  candidates: list[Path] = []
  cur = resolved.parent
  for _ in range(12):
    lib_dir = cur / ".lake" / "build" / "lib" / "lean"
    if lib_dir.is_dir():
      try:
        rel = resolved.relative_to(cur).with_suffix(".ilean")
      except ValueError:
        rel = None
      if rel is not None:
        candidates.append(lib_dir / rel)
    if cur.parent == cur:
      break
    cur = cur.parent

  if repo_root is not None:
    rr = repo_root.resolve()
    try:
      rel = resolved.relative_to(rr).with_suffix(".ilean")
      candidates.append(rr / ".lake" / "build" / "lib" / "lean" / rel)
    except ValueError:
      pass

  seen: set[Path] = set()
  for cand in candidates:
    if cand in seen:
      continue
    seen.add(cand)
    if cand.is_file():
      return cand
  return None


def load_fresh_ilean(lean_path: Path, repo_root: Path | None = None) -> IleanIndex | None:
  """Loads `.ilean` declaration ranges iff the `.ilean` exists and is fresh (`mtime >= .lean`)."""
  ilean_path = _find_ilean_for_lean(lean_path, repo_root=repo_root)
  if ilean_path is None:
    return None
  try:
    if ilean_path.stat().st_mtime_ns < lean_path.stat().st_mtime_ns:
      return None
    raw = json.loads(ilean_path.read_text(encoding="utf-8", errors="replace"))
  except (OSError, ValueError):
    return None

  decls = raw.get("decls")
  if not isinstance(decls, dict):
    return None

  by_sel: dict[int, list[IleanDeclRange]] = {}
  all_starts: set[int] = set()
  count = 0
  for fqn, coords in decls.items():
    if not (isinstance(fqn, str) and isinstance(coords, list) and len(coords) >= 6):
      continue
    try:
      # `.ilean` line numbers are 0-indexed; convert to 1-indexed.
      start1 = int(coords[0]) + 1
      end1 = int(coords[2]) + 1
      sel1 = int(coords[4]) + 1
    except (TypeError, ValueError):
      continue
    if start1 < 1 or end1 < start1 or sel1 < 1:
      continue
    entry = IleanDeclRange(
        fqn=fqn,
        short_name=_clean_ident_leaf(fqn),
        start_line=start1,
        end_line=end1,
        sel_line=sel1,
    )
    by_sel.setdefault(sel1, []).append(entry)
    all_starts.add(start1)
    count += 1

  if count == 0:
    return None
  return IleanIndex(
      path=ilean_path,
      by_sel_line=by_sel,
      all_start_lines=frozenset(all_starts),
      decl_count=count,
  )


def _match_ilean_decl(
    ilean: IleanIndex | None,
    *,
    name_line_1idx: int,
    short_name: str,
    total_lines: int,
) -> IleanDeclRange | None:
  """Matches a source declaration to its `.ilean` entry by line + short name."""
  if ilean is None:
    return None
  want = _clean_ident_leaf(short_name)
  best: IleanDeclRange | None = None
  for delta in (0, 1, -1):
    for cand in ilean.by_sel_line.get(name_line_1idx + delta, ()):
      if cand.short_name == want and cand.start_line <= name_line_1idx <= cand.end_line <= total_lines:
        if best is None or cand.end_line > best.end_line:
          best = cand
  return best


def _is_eqn_compiler_arm(chunk: str, bar_idx: int, bar_indent: int) -> bool:
  """Returns True when `chunk[bar_idx]` (`|`) starts an equation-compiler `| pat =>` arm."""
  n = len(chunk)
  after = chunk[bar_idx + 1 :]
  if not after or after[0] in ("|", "="):
    return False
  outer_abs = not after[0].isspace()
  depth = inner_abs = 0
  i = bar_idx + 1
  while i < n:
    ch = chunk[i]
    if ch in "([{⟨⦃":
      depth += 1
    elif ch in ")]}⟩⦄":
      if depth == 0:
        return False
      depth -= 1
    elif depth == 0:
      if ch == "=" and i + 1 < n and chunk[i + 1] == ">":
        return True
      if ch == "|":
        run_end = i + 1
        while run_end < n and chunk[run_end] == "|":
          run_end += 1
        run_len = run_end - i
        next_ch = chunk[run_end] if run_end < n else ""
        if run_len == 1 and next_ch == "=":
          return False
        if chunk[i - 1] not in _ABS_OPEN_PREV_CHARS:
          used = min(inner_abs, run_len)
          inner_abs -= used
          rem = run_len - used
          if (rem == 1 and outer_abs and not (next_ch.isalnum() or next_ch == "_")) or rem >= 2:
            return False
        elif run_len >= 2:
          return False
        elif next_ch and not next_ch.isspace():
          inner_abs += 1
        else:
          ls = chunk.rfind("\n", bar_idx, i)
          if ls != -1 and not chunk[ls + 1 : i].strip(" \t"):
            if _indent_width(chunk[ls + 1 : i]) < bar_indent:
              return False
        i = run_end
        continue
      if _NON_PATTERN_TOP_RE.match(chunk, i):
        return False
    i += 1
  return False


def _find_sig_body_opener(
    chunk: str, *, min_bar_indent: int = -1, require_colon_for_bar: bool = False
) -> tuple[int | None, str]:
  """Finds depth-0 `:=`, `where`, or equation-compiler `| pat =>` ending a signature."""
  depth = pending_binds = pending_match = prev_pos = 0
  awaiting_match_arm = False
  seen_top_colon = not require_colon_for_bar
  match_arm_indents: list[int] = []
  for tok_m in _SIG_TOKEN_RE.finditer(chunk):
    if depth == 0 and not seen_top_colon:
      if _TOP_COLON_RE.search(chunk[prev_pos : tok_m.start()]):
        seen_top_colon = True
    tok = tok_m.group(0)
    prev_pos = tok_m.end()
    if tok in "([{⟨⦃":
      depth += 1
    elif tok in ")]}⟩⦄":
      depth = max(0, depth - 1)
    elif depth == 0:
      if tok in ("let", "have"):
        pending_binds += 1
      elif tok == "match":
        pending_match += 1
      elif tok == "with" and pending_match > 0:
        pending_match -= 1
        awaiting_match_arm = True
      elif tok in (":=", "←", "<-") and pending_binds > 0:
        pending_binds -= 1
      elif tok in (":=", "where"):
        return tok_m.start(), tok
      elif tok.startswith("\n") and seen_top_colon and pending_binds == 0:
        bar_indent = _indent_width(tok[1 : len(tok) - 1])
        if not _is_eqn_compiler_arm(chunk, tok_m.end() - 1, bar_indent):
          continue
        while match_arm_indents and match_arm_indents[-1] > bar_indent:
          match_arm_indents.pop()
        if awaiting_match_arm:
          match_arm_indents.append(bar_indent)
          awaiting_match_arm = False
          continue
        if pending_match > 0 or (match_arm_indents and bar_indent >= match_arm_indents[-1]):
          continue
        if bar_indent > min_bar_indent:
          return tok_m.start(), "|"
  return None, ""


def _find_decl_bound(
    clean_lines: Sequence[str],
    starts: Sequence[int],
    start_line_0idx: int,
    decl_indent: int,
    total_len: int,
    *,
    ilean_barrier_lines: frozenset[int] = frozenset(),
    allow_same_indent_where: bool = True,
) -> int:
  """Finds the byte offset where a declaration ends using indentation + command starts."""
  for i in range(start_line_0idx, len(clean_lines)):
    line_1idx = i + 1
    if line_1idx in ilean_barrier_lines:
      return starts[i]
    ln = clean_lines[i]
    stripped = ln.lstrip(" \t")
    if not stripped:
      continue
    ind = _indent_width(ln[: len(ln) - len(stripped)])
    if ind < decl_indent:
      return starts[i]
    if ind == decl_indent:
      if allow_same_indent_where and re.match(r"^where\b", stripped):
        continue
      if _CMD_START_RE.match(stripped):
        return starts[i]
  return total_len


def find_theorem_proof_spans(
    source: str,
    *,
    ilean: IleanIndex | None = None,
    min_proof_lines: int = 2,
) -> list[ProofSpan]:
  """Finds foldable `theorem`/`lemma` proof spans, clamped by `.ilean` when available."""
  clean_no = strip_comments_and_strings(source, mask_strings=True)
  clean_lines = clean_no.split("\n")
  starts = _line_starts(clean_no)
  total_len = len(clean_no)
  total_lines = len(clean_lines)
  ilean_barriers = ilean.all_start_lines if ilean is not None else frozenset()

  spans: list[ProofSpan] = []
  last_end = 0

  for m in _THEOREM_DECL_RE.finditer(clean_no):
    if m.start() < last_end:
      continue
    decl_indent = _indent_width(m.group("indent"))
    name_str = m.group("name")
    name_line_0idx = bisect_right(starts, m.start("name")) - 1
    name_line_1idx = name_line_0idx + 1
    end_line_0idx = bisect_right(starts, m.end()) - 1

    ilean_match = _match_ilean_decl(
        ilean,
        name_line_1idx=name_line_1idx,
        short_name=name_str,
        total_lines=total_lines,
    )
    if ilean_match is not None:
      # Compiler-authoritative end offset (end of `ilean_match.end_line`, 1-indexed).
      ilean_end_0idx = ilean_match.end_line  # first line *after* declaration (0-indexed)
      decl_hard_limit = starts[ilean_end_0idx] if ilean_end_0idx < total_lines else total_len
      sig_limit = decl_hard_limit
    else:
      decl_hard_limit = None
      sig_limit = _find_decl_bound(
          clean_lines,
          starts,
          end_line_0idx + 1,
          decl_indent,
          total_len,
          ilean_barrier_lines=ilean_barriers,
      )

    rel_open, opener = _find_sig_body_opener(
        clean_no[m.end() : sig_limit],
        min_bar_indent=decl_indent,
        require_colon_for_bar=True,
    )
    if rel_open is None:
      continue

    proof_start = m.end() + rel_open
    proof_line_0idx = bisect_right(starts, proof_start) - 1
    if decl_hard_limit is not None:
      proof_end = decl_hard_limit
      clamped = True
    else:
      proof_end = _find_decl_bound(
          clean_lines,
          starts,
          proof_line_0idx + 1,
          decl_indent,
          total_len,
          ilean_barrier_lines=ilean_barriers,
      )
      clamped = False

    # Trim trailing blank / comment-only lines (preserving docstrings of the next decl).
    while proof_end > proof_start:
      prev_nl = clean_no.rfind("\n", proof_start, proof_end)
      if prev_nl == -1 or clean_no[prev_nl + 1 : proof_end].strip(" \t\r"):
        break
      proof_end = prev_nl

    if proof_end <= proof_start:
      continue

    proof_start_line = proof_line_0idx + 1
    proof_end_line = bisect_right(starts, proof_end - 1)  # 1-indexed line of last proof char
    # Count actually omitted lines:
    # - For equation-compiler arms (`|`), `proof_start` is the `\n` before the first arm, so
    #   omitted lines are `(proof_start_line + 1)..proof_end_line` (`proof_end_line - proof_start_line`).
    # - For `:=` / `where`, `proof_start_line` is kept with the inline marker, so omitted
    #   continuation lines are `(proof_start_line + 1)..proof_end_line` (`proof_end_line - proof_start_line`).
    omitted_start = proof_start_line + 1 if opener == "|" else proof_start_line
    skipped_lines = max(0, proof_end_line - proof_start_line)

    if skipped_lines < min_proof_lines:
      last_end = proof_end
      continue

    spans.append(
        ProofSpan(
            name=name_str,
            decl_line=name_line_1idx,
            proof_start_offset=proof_start,
            proof_end_offset=proof_end,
            proof_start_line=omitted_start,
            proof_end_line=proof_end_line,
            opener=opener,
            clamped_by_ilean=clamped,
        )
    )
    last_end = proof_end

  return spans


def build_elided_lines(
    source: str,
    spans: Sequence[ProofSpan],
    *,
    include_comments: bool = True,
) -> list[tuple[int, str]]:
  """Builds `(orig_line_1idx, text)` pairs with proof spans replaced by inline markers."""
  work_src = source if include_comments else strip_comments_and_strings(source, mask_strings=False)
  orig_lines = work_src.splitlines()
  starts = _line_starts(work_src)

  # Map each proof span into line-level edits while keeping exact original 1-indexed line numbers.
  skip_lines: set[int] = set()  # 1-indexed lines completely omitted
  line_overrides: dict[int, str] = {}  # 1-indexed line -> replacement text

  for sp in spans:
    if sp.opener == "|":
      # `proof_start_offset` is the `\n` at the end of the signature line (`sp.proof_start_line - 1`).
      sig_line_1idx = sp.proof_start_line - 1
      if 1 <= sig_line_1idx <= len(orig_lines):
        omitted_n = sp.proof_end_line - sp.proof_start_line + 1
        base = line_overrides.get(sig_line_1idx, orig_lines[sig_line_1idx - 1]).rstrip()
        line_overrides[sig_line_1idx] = (
            f"{base} | ... -- [{_plural_lines(omitted_n)} omitted: L{sp.proof_start_line}-L{sp.proof_end_line}]"
        )
        for ln in range(sp.proof_start_line, sp.proof_end_line + 1):
          skip_lines.add(ln)
    else:
      # `proof_start_offset` is at `:=` or `where` on line `sp.proof_start_line`.
      p_lno = sp.proof_start_line
      if 1 <= p_lno <= len(orig_lines):
        raw_line = orig_lines[p_lno - 1]
        line_start_off = starts[p_lno - 1]
        col = max(0, sp.proof_start_offset - line_start_off)
        prefix = raw_line[:col].rstrip()
        tail_from_opener = raw_line[col:]
        if sp.opener == "where":
          stub = "where ..."
        elif re.match(r":=[ \t]*by\b", tail_from_opener):
          stub = ":= by ..."
        else:
          stub = ":= ..."
        if sp.proof_end_line > p_lno:
          # Report exact skipped continuation lines so `view_file(StartLine, EndLine)` hits them.
          skipped_tail = sp.proof_end_line - p_lno
          marker = (
              f"{stub} -- [{_plural_lines(skipped_tail)} omitted: L{p_lno + 1}-L{sp.proof_end_line}]"
          )
        else:
          marker = f"{stub} -- [proof omitted: L{p_lno}]"
        if prefix:
          line_overrides[p_lno] = f"{prefix} {marker}"
        else:
          indent = raw_line[: len(raw_line) - len(raw_line.lstrip(" \t"))]
          line_overrides[p_lno] = f"{indent}{marker}"
        for ln in range(p_lno + 1, sp.proof_end_line + 1):
          skip_lines.add(ln)

  emitted: list[tuple[int, str]] = []
  prev_blank = False
  for idx, raw_ln in enumerate(orig_lines, start=1):
    if idx in skip_lines:
      continue
    txt = line_overrides.get(idx, raw_ln).rstrip(" \t\r")
    if not include_comments:
      # Collapse consecutive blank lines left after stripping block comments.
      if not txt:
        if prev_blank:
          continue
        prev_blank = True
      else:
        prev_blank = False
    emitted.append((idx, txt))
  return emitted


def extract_active_scope_lines(source: str, before_line_1idx: int) -> list[tuple[int, str]]:
  """Returns active `namespace`/`section`/`open`/`universe`/`variable` lines before `before_line_1idx`."""
  if before_line_1idx <= 1:
    return []
  orig_lines = source.splitlines()
  clean_lines = strip_comments_and_strings(source, mask_strings=True).split("\n")
  limit = min(before_line_1idx - 1, len(clean_lines))

  # Stack of scope frames: each frame is `(kind, name, header_line, items)`
  # Frame 0 is the root file scope.
  stack: list[tuple[str, str, tuple[int, str] | None, list[tuple[int, str]]]] = [
      ("root", "", None, [])
  ]

  i = 0
  while i < limit:
    cln = clean_lines[i]
    m = _SCOPE_LINE_RE.match(cln)
    if not m:
      i += 1
      continue
    if m.group("ns"):
      ns_name = m.group("ns_name")
      stack.append(("ns", ns_name, (i + 1, orig_lines[i].rstrip()), []))
      i += 1
    elif m.group("sec"):
      sec_name = m.group("sec_name") or ""
      stack.append(("sec", sec_name, (i + 1, orig_lines[i].rstrip()), []))
      i += 1
    elif m.group("end"):
      end_name = m.group("end_name") or ""
      if len(stack) > 1:
        if not end_name:
          stack.pop()
        else:
          # Pop matching named scope (or top frame if unmatched).
          popped = False
          for j in range(len(stack) - 1, 0, -1):
            if stack[j][1] == end_name or stack[j][1].endswith("." + end_name):
              del stack[j:]
              popped = True
              break
          if not popped:
            stack.pop()
      i += 1
    elif m.group("ctx"):
      base_indent = _indent_width(m.group("indent"))
      block: list[tuple[int, str]] = [(i + 1, orig_lines[i].rstrip())]
      clean_block: list[str] = [cln]
      j = i + 1
      while j < limit:
        nxt = clean_lines[j]
        nxt_s = nxt.lstrip(" \t")
        if not nxt_s:
          break
        nxt_ind = _indent_width(nxt[: len(nxt) - len(nxt_s)])
        if nxt_ind <= base_indent or _CMD_START_RE.match(nxt_s):
          break
        block.append((j + 1, orig_lines[j].rstrip()))
        clean_block.append(nxt)
        j += 1
      # Skip single- or multi-line `open ... in` / `variable ... in` prefixes scoped to one decl.
      if not re.search(r"(?<!«)\bin\b(?!»)", "\n".join(clean_block)):
        stack[-1][3].extend(block)
      i = j
    else:
      i += 1

  out: list[tuple[int, str]] = []
  for _, _, hdr, items in stack:
    if hdr is not None:
      out.append(hdr)
    out.extend(items)
  return out


def _find_decl_doc_and_attr_start(orig_lines: Sequence[str], decl_line_1idx: int) -> int:
  """Walks upward from `decl_line_1idx` to include preceding `@[...]` attrs and `/-- ... -/`."""
  cur = decl_line_1idx
  i = decl_line_1idx - 2  # 0-indexed line above declaration
  while i >= 0:
    s = orig_lines[i].strip()
    if not s:
      break
    if _ATTR_OR_MOD_LINE_RE.match(orig_lines[i]):
      cur = i + 1
      i -= 1
      continue
    if _DOC_END_RE.search(s):
      # Walk back to matching `/--` (handling nested `/- ... -/`).
      depth = 0
      j = i
      found_doc = False
      while j >= 0:
        line_txt = orig_lines[j]
        depth += line_txt.count("-/") - line_txt.count("/-")
        if depth <= 0:
          st = line_txt.lstrip()
          if st.startswith("/--") and not st.startswith("/---"):
            cur = j + 1
            found_doc = True
          break
        j -= 1
      if found_doc:
        i = cur - 2
        continue
    break
  return cur


def _find_matching_decl_ranges(
    source: str,
    patterns: Sequence[str],
    *,
    ilean: IleanIndex | None = None,
) -> list[tuple[int, int]]:
  """Returns 1-indexed `(start_line, end_line)` spans for declarations matching `patterns`."""
  orig_lines = source.splitlines()
  clean_no = strip_comments_and_strings(source, mask_strings=True)
  clean_lines = clean_no.split("\n")
  starts = _line_starts(clean_no)
  total_len = len(clean_no)
  total_lines = len(clean_lines)
  ilean_barriers = ilean.all_start_lines if ilean is not None else frozenset()
  pats_low = [p.strip().lower() for p in patterns if p.strip()]
  if not pats_low:
    return []

  ranges: list[tuple[int, int]] = []
  for m in _ANY_DECL_RE.finditer(clean_no):
    kind = m.group("kind")
    after_kind = clean_no[m.end("kind") : m.end("kind") + 256]
    nm_m = _INSTANCE_NAME_RE.match(after_kind) if kind == "instance" else _DECL_NAME_RE.match(after_kind)
    if not nm_m:
      continue
    name = nm_m.group("name")
    name_low = name.lower()
    leaf_low = _clean_ident_leaf(name).lower()
    if not any(p == leaf_low or p == name_low or p in name_low for p in pats_low):
      continue
    decl_line_0idx = bisect_right(starts, m.start()) - 1
    decl_line_1idx = decl_line_0idx + 1
    name_line_1idx = bisect_right(starts, m.end("kind") + nm_m.start("name"))
    decl_indent = _indent_width(m.group("indent"))

    ilean_match = _match_ilean_decl(
        ilean,
        name_line_1idx=name_line_1idx,
        short_name=name,
        total_lines=total_lines,
    )
    if ilean_match is not None:
      end_1idx = ilean_match.end_line
    else:
      end_off = _find_decl_bound(
          clean_lines,
          starts,
          decl_line_0idx + 1,
          decl_indent,
          total_len,
          ilean_barrier_lines=ilean_barriers,
      )
      while end_off > m.start():
        prev_nl = clean_no.rfind("\n", m.start(), end_off)
        if prev_nl == -1 or clean_no[prev_nl + 1 : end_off].strip(" \t\r"):
          break
        end_off = prev_nl
      end_1idx = bisect_right(starts, max(m.start(), end_off - 1))

    start_1idx = _find_decl_doc_and_attr_start(orig_lines, decl_line_1idx)
    ranges.append((start_1idx, max(decl_line_1idx, end_1idx)))

  # Merge overlapping ranges.
  ranges.sort()
  merged: list[tuple[int, int]] = []
  for a, b in ranges:
    if merged and a <= merged[-1][1] + 1:
      merged[-1] = (merged[-1][0], max(merged[-1][1], b))
    else:
      merged.append((a, b))
  return merged


LineRange = tuple[int, int | None]


def _parse_range_list(raw: str) -> list[LineRange]:
  """Parses `START[-END][,START[-END]...]` into 1-indexed `(start, end_or_None)` pairs."""
  s = raw.strip()
  if not s:
    return []
  out: list[LineRange] = []
  for part in s.split(","):
    p = part.strip()
    if not p:
      raise argparse.ArgumentTypeError(f"invalid line range `{raw}`; empty segment")
    m = _SINGLE_RANGE_RE.match(p)
    if not m:
      raise argparse.ArgumentTypeError(
          f"invalid line range `{raw}`; use START, START-END, or START-END,START-END"
      )
    start = int(m.group("start"))
    end_s = m.group("end")
    end = int(end_s) if end_s else None
    if start < 1 or (end is not None and end < start):
      raise argparse.ArgumentTypeError(f"invalid line range `{raw}`")
    out.append((start, end))
  return out


def _normalize_ranges(ranges: Sequence[LineRange], total_lines: int) -> list[tuple[int, int]]:
  """Clamps, sorts, and merges overlapping/adjacent 1-indexed line windows."""
  hi = max(1, total_lines)
  concrete = sorted((max(1, s), e if e is not None else hi) for s, e in ranges)
  merged: list[tuple[int, int]] = []
  for a, b in concrete:
    if merged and a <= merged[-1][1] + 1:
      merged[-1] = (merged[-1][0], max(merged[-1][1], b))
    else:
      merged.append((a, b))
  return merged


def _split_inline_ranges(spec: str) -> tuple[str, list[LineRange], str]:
  """Splits optional `:START[-END][,START[-END]...]` suffix from a path or module specifier."""
  stripped = spec.strip()
  m = _INLINE_RANGE_RE.match(stripped)
  if not m:
    return stripped, [], ""
  try:
    ranges = _parse_range_list(m.group("ranges"))
  except argparse.ArgumentTypeError as exc:
    return m.group("target"), [], str(exc)
  return m.group("target"), ranges, ""


def _find_pkg_dir(base: Path, pkg_dir: str) -> Path | None:
  """Locates `.lake/packages/<pkg_dir>` under `base` (exact first, then case-insensitive)."""
  pkg_root = base / ".lake" / "packages"
  exact = pkg_root / pkg_dir
  if exact.is_dir():
    return exact
  if pkg_root.is_dir():
    want = pkg_dir.lower()
    for child in sorted(pkg_root.iterdir()):
      if child.name.lower() == want and child.is_dir():
        return child
  return None


def _extract_module_segs(target: str) -> list[str]:
  """Extracts Lean module segments from a module name or `.lean` path (incl. `.lake/packages/<pkg>/...`)."""
  cleaned = target.strip().replace("\\", "/").strip("/")
  # Strip leading `<prefix>/.lake/packages/<pkg>/` so stripped-package paths diagnose cleanly.
  pkg_m = re.search(r"(?:^|/)\.lake/packages/[^/]+/(.+)$", cleaned)
  if pkg_m:
    cleaned = pkg_m.group(1)
  cleaned = cleaned.removesuffix(".lean")
  return [
      s for m in MOD_SEGMENT_RE.finditer(cleaned.replace("/", "."))
      if (s := m.group(1) or m.group(2))
  ]


def _candidate_module_roots(
    segs: Sequence[str], bases: Sequence[Path]
) -> tuple[list[str], list[Path]]:
  """Returns `(canonical_segs, roots)` where `<root>/<canonical_segs>.lean` or `.lake/build/lib/lean/...` may live."""
  if not segs:
    return [], []
  first_low = segs[0].lower()
  roots: list[Path] = []
  if first_low in _UPSTREAM_PKG_DIRS:
    pkg_dir, canonical_top = _UPSTREAM_PKG_DIRS[first_low]
    canon = [canonical_top, *segs[1:]]
    for base in bases:
      found_pkg = _find_pkg_dir(base, pkg_dir)
      if found_pkg is not None:
        roots.append(found_pkg)
      roots.append(base)
  else:
    canon = list(segs)
    for base in bases:
      roots.append(base)
      pkg_root = base / ".lake" / "packages"
      if pkg_root.is_dir():
        for pkg in sorted(pkg_root.iterdir()):
          if pkg.is_dir():
            roots.append(pkg)
  dedup: list[Path] = []
  seen: set[Path] = set()
  for r in roots:
    rp = r.resolve()
    if rp not in seen:
      seen.add(rp)
      dedup.append(r)
  return canon, dedup


def _diagnose_missing_target(
    target: str,
    segs: Sequence[str],
    bases: Sequence[Path],
    *,
    decl_patterns: Sequence[str] = (),
) -> str:
  """Builds an actionable error when a module has stripped `.lean` sources or is a directory."""
  canon, roots = _candidate_module_roots(segs, bases)
  if canon:
    mod_name = ".".join(canon)
    rel_stem = Path(*canon)
    # 1. Compiled `.ilean` / `.olean` present without `.lean` source (e.g. stripped sandbox image).
    for root in roots:
      lib_base = root / ".lake" / "build" / "lib" / "lean" / rel_stem
      ilean_p = lib_base.with_suffix(".ilean")
      olean_p = lib_base.with_suffix(".olean")
      if ilean_p.is_file() or olean_p.is_file():
        decl_note = ""
        match_note = ""
        if ilean_p.is_file():
          try:
            raw = json.loads(ilean_p.read_text(encoding="utf-8", errors="replace"))
            decls = raw.get("decls") if isinstance(raw, dict) else None
            if isinstance(decls, dict):
              decl_note = f"; {len(decls)} decls in `.ilean`"
              pats = [p.strip().lower() for p in decl_patterns if p.strip()]
              if pats:
                hits = sorted(
                    fqn for fqn in decls
                    if isinstance(fqn, str) and any(
                        p == _clean_ident_leaf(fqn).lower() or p in fqn.lower() for p in pats
                    )
                )
                if hits:
                  shown = ", ".join(f"`{h}`" for h in hits[:10])
                  extra = f" (+{len(hits) - 10} more)" if len(hits) > 10 else ""
                  match_note = f" Matching `.ilean` decls: {shown}{extra}."
                else:
                  match_note = f" (0 `.ilean` decls matching {', '.join(decl_patterns)!r}.)"
          except (OSError, ValueError):
            pass
        return (
            f"source `.lean` not present for compiled module `{mod_name}` "
            f"(stripped package{decl_note}); inspect signatures with "
            f"`python3 scripts/search_paper_lib.py --module {mod_name}` or "
            f"`lean-probe cmd`.{match_note}"
        )

    # 2. Module prefix is a directory (no `<Mod>.lean` file), either in source or `.lake/build`.
    submods: set[str] = set()
    subdirs: set[str] = set()
    for root in roots:
      for d, exts in (
          (root / rel_stem, (".lean",)),
          (root / ".lake" / "build" / "lib" / "lean" / rel_stem, (".ilean", ".olean")),
      ):
        if not d.is_dir():
          continue
        try:
          for child in d.iterdir():
            if child.name.startswith("."):
              continue
            if child.is_file() and child.suffix in exts:
              submods.add(child.stem)
            elif child.is_dir():
              subdirs.add(child.name)
        except OSError:
          continue
    if submods or subdirs:
      entries = [f"`{mod_name}.{s}`" for s in sorted(submods)]
      if not entries:
        entries = [f"`{mod_name}.{s}.*`" for s in sorted(subdirs)]
      total = len(submods) if submods else len(subdirs)
      shown = ", ".join(entries[:8])
      more = f" ({total} total)" if total > 8 else ""
      kind = "submodules" if submods else "subdirectories"
      return f"`{mod_name}` is a module directory (no `{canon[-1]}.lean`); {kind}: {shown}{more}"

  return f"Lean file or module not found: `{target}`"


def resolve_lean_target(
    spec: str,
    repo_root: Path,
    *,
    decl_patterns: Sequence[str] = (),
    include_cwd: bool = True,
) -> tuple[Path | None, str, int | None, int | None, str]:
  """Resolves a single `.lean` path or module into `(path, display, start, end, err)`."""
  paths, ranges, err = resolve_lean_targets(
      spec, repo_root, decl_patterns=decl_patterns, include_cwd=include_cwd
  )
  s0 = ranges[0][0] if ranges else None
  e0 = ranges[0][1] if ranges else None
  if err or not paths:
    return None, spec.strip(), s0, e0, err or f"Lean file or module not found: `{spec}`"
  return paths[0][0], paths[0][1], s0, e0, ""


def resolve_lean_targets(
    spec: str,
    repo_root: Path,
    *,
    decl_patterns: Sequence[str] = (),
    include_cwd: bool = True,
) -> tuple[list[tuple[Path, str]], list[LineRange], str]:
  """Resolves a `.lean` file, directory, or Lean module (with optional `:RANGES`) into targets."""
  target, inline_ranges, range_err = _split_inline_ranges(spec)
  if range_err:
    return [], [], range_err
  if not target:
    return [], [], "empty path/module specifier"

  cwd = Path.cwd()
  bases: tuple[Path, ...] = (cwd, repo_root) if include_cwd else (repo_root,)
  disp_cwd = cwd if include_cwd else repo_root
  is_path_like = (
      "/" in target
      or "\\" in target
      or target.endswith(".lean")
      or target in (".", "..")
  )
  target_p = Path(target)
  raw_cands = [target_p] if target_p.is_absolute() else [*(b / target for b in bases)]
  file_cands = list(raw_cands)
  if not target.endswith(".lean") and ("/" in target or "\\" in target):
    suffixed = f"{target}.lean"
    file_cands.extend(
        [Path(suffixed)] if target_p.is_absolute() else [*(b / suffixed for b in bases)]
    )

  for cand in file_cands:
    if cand.is_file():
      res = cand.resolve()
      return [(res, _display_rel(res, disp_cwd, repo_root, logical=cand))], inline_ranges, ""

  # Directory path target (e.g. `PaperLib/MyTopic/` or `PaperLib/MyTopic:1-80`): expand direct `*.lean`.
  if is_path_like and not target.endswith(".lean"):
    for cand in raw_cands:
      if cand.is_dir():
        direct = sorted(
            (p for p in cand.iterdir() if p.is_file() and p.suffix == ".lean"),
            key=lambda p: p.name,
        )
        if direct:
          return [
              (p.resolve(), _display_rel(p.resolve(), disp_cwd, repo_root, logical=p))
              for p in direct
          ], inline_ranges, ""
        subdirs = sorted(
            p.name for p in cand.iterdir() if p.is_dir() and not p.name.startswith(".")
        )
        disp_d = _display_rel(cand.resolve(), disp_cwd, repo_root, logical=cand)
        if subdirs:
          shown = ", ".join(f"`{disp_d}/{s}/`" for s in subdirs[:8])
          more = f" ({len(subdirs)} total)" if len(subdirs) > 8 else ""
          return [], inline_ranges, f"directory `{disp_d}` has no direct `.lean` files; subdirectories: {shown}{more}"
        return [], inline_ranges, f"directory `{disp_d}` contains no `.lean` files"

  # Lean module name resolution (e.g. `Mathlib.Topology.MetricSpace.GromovHausdorff`).
  segs = _extract_module_segs(target)
  if segs:
    canon, roots = _candidate_module_roots(segs, bases)
    rel_lean = Path(*canon).with_suffix(".lean")
    for root in roots:
      cand = root / rel_lean
      if cand.is_file():
        res = cand.resolve()
        return [(res, _display_rel(res, disp_cwd, repo_root, logical=cand))], inline_ranges, ""

  err = _diagnose_missing_target(target, segs, bases, decl_patterns=decl_patterns)
  return [], inline_ranges, err


def _display_rel(
    resolved: Path, cwd: Path, repo_root: Path, *, logical: Path | None = None
) -> str:
  if logical is not None:
    norm = Path(os.path.abspath(logical))
    for base in (cwd, repo_root):
      try:
        return norm.relative_to(Path(os.path.abspath(base))).as_posix()
      except ValueError:
        continue
  for base in (cwd.resolve(), repo_root.resolve()):
    try:
      return resolved.relative_to(base).as_posix()
    except ValueError:
      continue
  return str(resolved)


def _hide_unlimited_hint() -> bool:
  return os.environ.get("FORMAL_PAPERS_NO_PUSH", "").strip().lower() in ("1", "true", "yes", "on")


def _format_range_tag(ranges: Sequence[LineRange], total_lines: int) -> str:
  if not ranges:
    return ""
  parts = [f"{s}-{e if e is not None else total_lines}" for s, e in ranges]
  return " L" + ",".join(parts)


def read_lean_file(
    lean_path: Path,
    *,
    display_path: str = "",
    repo_root: Path | None = None,
    start_line: int | None = None,
    end_line: int | None = None,
    line_ranges: Sequence[LineRange] = (),
    decl_patterns: Sequence[str] = (),
    min_proof_lines: int = 2,
    with_proofs: bool = False,
    include_comments: bool = True,
    use_ilean: bool = True,
    show_line_numbers: bool = True,
    include_context: bool = True,
    max_lines: int = DEFAULT_MAX_LINES,
    max_bytes: int = 0,
    batch_mode: bool = False,
) -> ReadLeanResult:
  """Reads `lean_path` and renders a line-numbered proof-omitted view."""
  source = lean_path.read_text(encoding="utf-8", errors="replace")
  total_lines = len(source.splitlines())
  disp = display_path or str(lean_path)

  eff_ranges: list[LineRange] = list(line_ranges)
  if not eff_ranges and (start_line is not None or end_line is not None):
    eff_ranges = [(start_line or 1, end_line)]

  ilean = load_fresh_ilean(lean_path, repo_root=repo_root) if use_ilean else None
  spans = (
      []
      if with_proofs
      else find_theorem_proof_spans(source, ilean=ilean, min_proof_lines=max(0, min_proof_lines))
  )
  elided = build_elided_lines(source, spans, include_comments=include_comments)

  omitted_line_count = sum(
      (sp.proof_end_line - sp.proof_start_line + 1)
      if sp.opener == "|"
      else max(0, sp.proof_end_line - sp.proof_start_line)
      for sp in spans
  )
  used_ilean = ilean is not None and (any(sp.clamped_by_ilean for sp in spans) or len(spans) == 0)

  mode_tag = "full" if with_proofs else ("ilean" if used_ilean else "source")
  range_tag = "" if decl_patterns else _format_range_tag(eff_ranges, total_lines)
  proof_summary = (
      "full proofs"
      if with_proofs
      else f"{len(spans)} proofs omitted, -{omitted_line_count}L"
  )
  header = f"=== {disp}{range_tag} ({total_lines}L -> {len(elided)}L, {proof_summary}, {mode_tag}) ==="

  width = max(1, len(str(max(1, total_lines))))

  def _fmt(lno: int, text: str) -> str:
    if not show_line_numbers:
      return text
    return f"{lno:>{width}d}: {text}" if text else f"{lno:>{width}d}:"

  output_lines: list[str] = []
  emitted_count = 0
  used_bytes = len(header.encode("utf-8"))
  truncated = False
  trunc_reason = ""
  next_orig_line: int | None = None
  footer_reserve = _TRUNC_FOOTER_RESERVE_BYTES + (len(disp.encode("utf-8")) if batch_mode else 0)

  def _append_meta(line: str) -> bool:
    nonlocal used_bytes
    add_b = 1 + len(line.encode("utf-8"))
    if max_bytes > 0 and emitted_count >= 1 and used_bytes + add_b + footer_reserve > max_bytes:
      return False
    output_lines.append(line)
    used_bytes += add_b
    return True

  def _append_content(lno: int, txt: str) -> bool:
    nonlocal emitted_count, used_bytes, truncated, trunc_reason, next_orig_line
    if max_lines > 0 and emitted_count >= max_lines:
      truncated = True
      trunc_reason = "lines"
      next_orig_line = lno
      return False
    line = _fmt(lno, txt)
    add_b = 1 + len(line.encode("utf-8"))
    # Always emit at least 1 content line so tiny budgets still preserve header + progress.
    if max_bytes > 0 and emitted_count >= 1 and used_bytes + add_b + footer_reserve > max_bytes:
      truncated = True
      trunc_reason = "bytes"
      next_orig_line = lno
      return False
    output_lines.append(line)
    used_bytes += add_b
    emitted_count += 1
    return True

  def _emit_scope(scope: Sequence[tuple[int, str]], label_open: str, label_close: str, fallback_lno: int) -> bool:
    nonlocal truncated, trunc_reason, next_orig_line
    # Ensure scope block leaves room when budget is tight after already emitting prior windows.
    scope_lines = [label_open, *(_fmt(slno, stxt) for slno, stxt in scope), label_close]
    block_b = sum(1 + len(s.encode("utf-8")) for s in scope_lines)
    if max_bytes > 0 and emitted_count >= 1 and used_bytes + block_b + footer_reserve > max_bytes:
      truncated = True
      trunc_reason = "bytes"
      next_orig_line = fallback_lno
      return False
    # If this is the very first block and the scope itself exceeds half the byte budget, cap scope lines.
    if max_bytes > 0 and emitted_count == 0 and used_bytes + block_b + footer_reserve > max_bytes:
      half = max(256, (max_bytes - used_bytes - footer_reserve) // 2)
      _append_meta(label_open)
      acc = 0
      kept = 0
      for slno, stxt in scope:
        fl = _fmt(slno, stxt)
        fb = 1 + len(fl.encode("utf-8"))
        if kept >= 1 and acc + fb > half:
          _append_meta(f"-- [{len(scope) - kept} more scope line(s) omitted]")
          break
        _append_meta(fl)
        acc += fb
        kept += 1
      _append_meta(label_close)
      return True
    for s in scope_lines:
      _append_meta(s)
    return True

  if decl_patterns:
    decl_ranges = _find_matching_decl_ranges(source, decl_patterns, ilean=ilean)
    if not decl_ranges:
      hdr = f"=== {disp} ({total_lines}L, 0 declarations matching {', '.join(decl_patterns)!r}, {mode_tag}) ==="
      return ReadLeanResult(
          display_path=disp,
          resolved_path=lean_path,
          total_lines=total_lines,
          emitted_lines=0,
          omitted_proof_count=len(spans),
          omitted_line_count=omitted_line_count,
          used_ilean=used_ilean,
          truncated=False,
          next_orig_line=None,
          text=hdr,
      )
    by_lno = dict(elided)
    last_scope: list[tuple[int, str]] = []
    for idx_r, (a, b) in enumerate(decl_ranges):
      chunk = [(lno, by_lno[lno]) for lno in range(a, b + 1) if lno in by_lno]
      if not chunk:
        continue
      if idx_r > 0 and output_lines and output_lines[-1] != "":
        if not _append_meta(""):
          truncated = True
          trunc_reason = "bytes"
          next_orig_line = chunk[0][0]
          break
      if include_context and a > 1:
        scope = extract_active_scope_lines(source, a)
        if scope and scope != last_scope:
          if not _emit_scope(scope, f"-- [active scope before L{a}]", "-- [declaration]", chunk[0][0]):
            break
          last_scope = scope
      for lno, txt in chunk:
        if not _append_content(lno, txt):
          break
      if truncated:
        break
  else:
    windows = _normalize_ranges(eff_ranges, total_lines) if eff_ranges else [(1, total_lines)]
    multi_win = len(windows) > 1
    seen_lnos: set[int] = set()
    for idx_w, (s_line, e_line) in enumerate(windows):
      selected = [(lno, txt) for lno, txt in elided if s_line <= lno <= e_line]
      first_lno = selected[0][0] if selected else s_line
      clamped_end = min(e_line, total_lines)
      has_scope = False
      if include_context and s_line > 1:
        scope = [
            (slno, stxt)
            for slno, stxt in extract_active_scope_lines(source, s_line)
            if slno not in seen_lnos
        ]
        if scope:
          has_scope = True
          if not _emit_scope(
              scope,
              f"-- [active scope from L1-L{s_line - 1}]",
              f"-- [L{s_line}-L{clamped_end}]",
              first_lno,
          ):
            break
          seen_lnos.update(slno for slno, _ in scope)
      if multi_win and not has_scope and (idx_w > 0 or s_line > 1):
        if not _append_meta(f"-- [L{s_line}-L{clamped_end}]"):
          truncated = True
          trunc_reason = "bytes"
          next_orig_line = first_lno
          break
      for lno, txt in selected:
        if not _append_content(lno, txt):
          break
        seen_lnos.add(lno)
      if truncated:
        break

  while output_lines and output_lines[-1] == "":
    output_lines.pop()

  lines_out = [header, *output_lines]
  if truncated and next_orig_line is not None:
    cont = f"`{disp}:{next_orig_line}`" if batch_mode else f"`-L {next_orig_line}`"
    hide_zero = _hide_unlimited_hint()
    if trunc_reason == "bytes":
      extra = "" if hide_zero else " or `--max-bytes 0`"
      lines_out.append(
          f"... [truncated at {emitted_count} emitted lines / {max_bytes}B; continue with {cont}{extra}]"
      )
    else:
      extra = "" if hide_zero else " or `--max-lines 0`"
      lines_out.append(
          f"... [truncated at {max_lines} emitted lines; continue with {cont}{extra}]"
      )
  return ReadLeanResult(
      display_path=disp,
      resolved_path=lean_path,
      total_lines=total_lines,
      emitted_lines=emitted_count,
      omitted_proof_count=len(spans),
      omitted_line_count=omitted_line_count,
      used_ilean=used_ilean,
      truncated=truncated,
      next_orig_line=next_orig_line,
      text="\n".join(lines_out),
  )


def _compute_batch_byte_caps(sizes: Sequence[int], total_budget: int) -> list[int]:
  """Allocates `total_budget` across `sizes` via fair water-filling (short files keep exact size)."""
  n = len(sizes)
  if n == 0:
    return []
  sep_overhead = 2 * max(0, n - 1)
  avail = max(n, total_budget - sep_overhead)
  if sum(sizes) <= avail:
    return [0] * n
  caps = [0] * n
  remaining_idxs = set(range(n))
  rem_budget = avail
  while remaining_idxs:
    share = max(1, rem_budget // len(remaining_idxs))
    under = [i for i in remaining_idxs if sizes[i] <= share]
    if not under:
      for i in remaining_idxs:
        caps[i] = share
      break
    for i in under:
      caps[i] = 0  # Fits completely within its fair share.
      rem_budget -= sizes[i]
      remaining_idxs.remove(i)
  return caps


def build_parser() -> argparse.ArgumentParser:
  parser = argparse.ArgumentParser(
      description=__doc__,
      formatter_class=argparse.RawDescriptionHelpFormatter,
  )
  parser.add_argument(
      "targets",
      nargs="+",
      help=(
          "One or more `.lean` files, directories (direct `*.lean`), or Lean module names; "
          "each accepts optional `:START[-END][,START[-END]...]` (e.g. `A.lean:1-120 B.lean:1-80,400-520`)."
      ),
  )
  parser.add_argument(
      "-L", "--lines",
      default="",
      metavar="RANGES",
      help="1-indexed line window(s), e.g. `120-350`, `200`, `200-`, or `1-120,400-520`.",
  )
  parser.add_argument(
      "--decl",
      action="append",
      default=[],
      metavar="PATTERN",
      help="Show only declarations whose name matches PATTERN (repeatable).",
  )
  parser.add_argument(
      "--min-proof-lines",
      type=int,
      default=2,
      help="Minimum omitted proof lines before folding (default: 2; 0 folds even 1-line inline proofs).",
  )
  parser.add_argument(
      "--with-proofs", "--full",
      dest="with_proofs",
      action="store_true",
      help="Include full proof bodies (useful with `-L` or `--decl`).",
  )
  parser.add_argument(
      "--no-comments",
      action="store_true",
      help="Also strip `--`, `/- ... -/`, and `/-- ... -/` comments.",
  )
  parser.add_argument(
      "--no-ilean",
      action="store_true",
      help="Ignore compiled `.ilean` files and use source scanning only.",
  )
  parser.add_argument(
      "--no-context",
      action="store_true",
      help="Do not prepend active `namespace`/`open`/`variable` scope lines on sliced reads.",
  )
  parser.add_argument(
      "--no-line-numbers",
      action="store_true",
      help="Omit `123: ` line number prefixes.",
  )
  parser.add_argument(
      "--max-lines",
      type=int,
      default=None,
      help=(
          f"Max emitted lines per target before truncating (0 = unlimited, also lifts default "
          f"--max-bytes; default: {DEFAULT_MAX_LINES})."
      ),
  )
  parser.add_argument(
      "--max-bytes",
      type=int,
      default=None,
      help=(
          f"Max total UTF-8 output bytes per invocation before truncating with a continuation "
          f"hint, shared fairly across batched targets (0 = unlimited; default: {DEFAULT_MAX_BYTES})."
      ),
  )
  parser.add_argument(
      "--repo-root",
      type=Path,
      default=None,
      help="Repository root directory (default: parent of `scripts/`).",
  )
  return parser


def _resolve_output_caps(max_lines_arg: int | None, max_bytes_arg: int | None) -> tuple[int, int]:
  """Resolves effective `(max_lines, max_bytes)` so passing `0` to either lifts both defaults."""
  if max_lines_arg is not None and max_lines_arg <= 0 and max_bytes_arg is None:
    return 0, 0
  if max_bytes_arg is not None and max_bytes_arg <= 0 and max_lines_arg is None:
    return 0, 0
  eff_lines = DEFAULT_MAX_LINES if max_lines_arg is None else max(0, max_lines_arg)
  eff_bytes = DEFAULT_MAX_BYTES if max_bytes_arg is None else max(0, max_bytes_arg)
  return eff_lines, eff_bytes


def main(argv: Sequence[str] | None = None) -> int:
  parser = build_parser()
  args = parser.parse_args(argv)
  try:
    cli_ranges = _parse_range_list(args.lines) if args.lines else []
  except argparse.ArgumentTypeError as exc:
    print(f"ERROR: {exc}", file=sys.stderr)
    return 2

  eff_max_lines, eff_max_bytes = _resolve_output_caps(args.max_lines, args.max_bytes)
  explicit_root = args.repo_root is not None
  repo_root = (args.repo_root if explicit_root else SCRIPT_DIR.parent).resolve()
  had_error = False
  jobs: list[tuple[Path, str, list[LineRange]]] = []

  for spec in args.targets:
    resolved_list, inline_ranges, err = resolve_lean_targets(
        spec, repo_root, decl_patterns=args.decl, include_cwd=not explicit_root
    )
    if err or not resolved_list:
      print(f"ERROR: {err}", file=sys.stderr)
      had_error = True
      continue
    use_ranges = inline_ranges if inline_ranges else cli_ranges
    for lean_path, disp in resolved_list:
      jobs.append((lean_path, disp, use_ranges))

  if not jobs:
    return 1 if had_error else 0

  batch_mode = len(jobs) > 1
  omitted_jobs: list[tuple[Path, str, list[LineRange]]] = []
  batch_footer = ""
  eff_budget = eff_max_bytes
  if batch_mode and eff_max_bytes > 0:
    max_jobs = max(1, (eff_max_bytes - _TRUNC_FOOTER_RESERVE_BYTES) // _MIN_BATCH_TARGET_BYTES)
    if len(jobs) > max_jobs:
      omitted_jobs = jobs[max_jobs:]
      jobs = jobs[:max_jobs]
      shown = ", ".join(d for _, d, _ in omitted_jobs[:5])
      more = f", +{len(omitted_jobs) - 5} more" if len(omitted_jobs) > 5 else ""
      extra = "" if _hide_unlimited_hint() else " or pass `--max-bytes 0`"
      batch_footer = (
          f"... [batch capped at {eff_max_bytes}B; {len(omitted_jobs)} more target(s) not shown: "
          f"{shown}{more} — re-run them{extra}]"
      )
      eff_budget = max(
          _MIN_BATCH_TARGET_BYTES, eff_max_bytes - len(batch_footer.encode("utf-8")) - 2
      )

  def _render(job: tuple[Path, str, list[LineRange]], byte_cap: int) -> ReadLeanResult:
    lean_path, disp, ranges = job
    return read_lean_file(
        lean_path,
        display_path=disp,
        repo_root=repo_root,
        line_ranges=ranges,
        decl_patterns=args.decl,
        min_proof_lines=args.min_proof_lines,
        with_proofs=args.with_proofs,
        include_comments=not args.no_comments,
        use_ilean=not args.no_ilean,
        show_line_numbers=not args.no_line_numbers,
        include_context=not args.no_context,
        max_lines=eff_max_lines,
        max_bytes=byte_cap,
        batch_mode=batch_mode,
    )

  if not batch_mode or eff_budget <= 0:
    outputs = [_render(job, eff_budget).text for job in jobs]
  else:
    # First pass renders each target up to `eff_budget`; if total exceeds `eff_budget`,
    # fair water-filling re-renders only oversized targets while preserving short ones intact.
    first_pass = [_render(job, eff_budget) for job in jobs]
    sizes = [len(r.text.encode("utf-8")) for r in first_pass]
    caps = _compute_batch_byte_caps(sizes, eff_budget)
    outputs = [
        _render(job, cap).text if cap > 0 else res.text
        for job, res, cap in zip(jobs, first_pass, caps)
    ]
    if batch_footer:
      outputs.append(batch_footer)

  if outputs:
    print("\n\n".join(outputs))
  return 1 if had_error else 0


if __name__ == "__main__":
  raise SystemExit(main())
