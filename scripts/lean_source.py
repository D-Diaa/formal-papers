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

"""Shared lightweight Lean 4 lexical and module-path helpers for Formal Papers & PaperLib."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import threading

CANONICAL_CONJECTURE_AXIOM_MODULES: frozenset[str] = frozenset()

RAW_STRING_START = re.compile(r'r(#+)?"')
MOD_SEGMENT_RE = re.compile(r"«([^»]+)»|([^.«»]+)")
SIMPLE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
LEAN_KEYWORDS = frozenset({
    "abbrev", "admit", "axiom", "by", "calc", "class", "coinductive", "def", "deriving",
    "do", "elab", "else", "end", "example", "export", "extends", "for", "fun", "have",
    "if", "import", "in", "include", "inductive", "infix", "infixl", "infixr", "init_quot",
    "instance", "lemma", "let", "local", "macro", "macro_rules", "match", "meta", "module",
    "mutual", "namespace", "noncomputable", "nonrec", "notation", "omit", "opaque", "open",
    "partial", "postfix", "prefix", "private", "protected", "public", "renaming", "return",
    "scoped", "section", "set_option", "show", "sorry", "structure", "syntax", "then",
    "theorem", "universe", "universes", "unsafe", "variable", "variables", "where", "with",
})

_QUAL_NAME = (
    r"(?:«[^»\r\n]+»|[A-Za-z_][A-Za-z0-9_'\u0080-\uffff]*)"
    r"(?:\.(?:«[^»\r\n]+»|[A-Za-z_][A-Za-z0-9_'\u0080-\uffff]*))*"
)
_MEGA_SCOPE_OR_DECL_RE = re.compile(
    r"^[ \t]*(?:"
    rf"namespace[ \t]+(?P<ns>{_QUAL_NAME})"
    rf"|(?P<sec_kw>(?:(?:public|private|noncomputable|meta)[ \t]+)*section)(?:[ \t]+(?P<sec>{_QUAL_NAME}))?(?=[ \t]*$)"
    r"|(?P<mutual>(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual)(?=[ \t]*$)"
    rf"|(?P<end_kw>end)(?:[ \t]+(?P<end>{_QUAL_NAME}))?(?=[ \t]*$)"
    rf"|(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|protected|private|noncomputable)[ \t]+)*megatheorem[ \t]+(?P<mega>{_QUAL_NAME})"
    r")\b",
    re.MULTILINE,
)
_DOC_SKIP_LINE_RE = re.compile(
    r"^(?:|--.*|@\[.*\]|(?:public|protected|private|noncomputable)(?:\s+(?:public|protected|private|noncomputable))*)$"
)


def _literal_can_start_after(char: str) -> bool:
  code = ord(char)
  return not (
      char.isalnum()
      or char in "_'!?.»"
      or 0x2100 <= code <= 0x214F
      or 0x1D49C <= code <= 0x1D59F
      or 0x2090 <= code <= 0x209C
      or 0x1D62 <= code <= 0x1D6A
      or code == 0x2C7C
  )


def _scan_comments_and_strings(text: str, *, mask_strings: bool = True) -> tuple[str, bool]:
  """Mask Lean comments and literals and report whether delimiters balance."""
  chars = list(text)
  i, n = 0, len(chars)
  block_depth = 0
  in_string = unclosed_guillemet = False
  raw_end: str | None = None

  def _blank_span(start: int, stop: int) -> None:
    for j in range(start, stop):
      if chars[j] != "\n":
        chars[j] = " "

  while i < n:
    if block_depth:
      if text.startswith("/-", i) or text.startswith("-/", i):
        block_depth += 1 if chars[i] == "/" else -1
        chars[i] = chars[i + 1] = " "
        i += 2
      else:
        if chars[i] != "\n":
          chars[i] = " "
        i += 1
    elif raw_end is not None:
      if text.startswith(raw_end, i):
        if mask_strings:
          _blank_span(i, i + len(raw_end))
        i, raw_end = i + len(raw_end), None
      else:
        if mask_strings and chars[i] != "\n":
          chars[i] = " "
        i += 1
    elif in_string:
      step = 2 if (chars[i] == "\\" and i + 1 < n) else 1
      if step == 1 and chars[i] == '"':
        in_string = False
      if mask_strings:
        _blank_span(i, i + step)
      i += step
    elif text.startswith("--", i):
      end = text.find("\n", i)
      end = n if end < 0 else end
      _blank_span(i, end)
      i = end
    elif text.startswith("/-", i):
      chars[i] = chars[i + 1] = " "
      block_depth, i = 1, i + 2
    elif chars[i] == "«":
      end = text.find("»", i + 1)
      if end < 0:
        if mask_strings:
          _blank_span(i + 1, n)
        unclosed_guillemet, i = True, n
      else:
        if mask_strings:
          _blank_span(i + 1, end)
        i = end + 1
    elif (
        chars[i] == "r"
        and (i == 0 or _literal_can_start_after(text[i - 1]))
        and (raw_m := RAW_STRING_START.match(text, i))
    ):
      raw_end = '"' + (raw_m.group(1) or "")
      if mask_strings:
        _blank_span(i, raw_m.end())
      i = raw_m.end()
    elif chars[i] == '"':
      if mask_strings:
        chars[i] = " "
      in_string, i = True, i + 1
    elif (
        chars[i] == "'"
        and (i == 0 or _literal_can_start_after(text[i - 1]))
        and i + 2 < n
        and (chars[i + 1] == "\\" or chars[i + 2] == "'")
    ):
      end = i + 1
      while end < n and chars[end] not in "'\n":
        end += 2 if chars[end] == "\\" and end + 1 < n else 1
      if end < n and chars[end] == "'":
        if mask_strings:
          _blank_span(i, end + 1)
        i = end + 1
      else:
        i += 1
    else:
      i += 1
  return "".join(chars), (block_depth == 0 and not in_string and raw_end is None and not unclosed_guillemet)


def strip_comments_and_strings(text: str, *, mask_strings: bool = True) -> str:
  """Mask Lean comments and literals while preserving byte offsets and newlines."""
  return _scan_comments_and_strings(text, mask_strings=mask_strings)[0]


def has_balanced_comments_and_strings(text: str) -> bool:
  """Return True iff block comments (`/- ... -/`), guillemets, and string literals balance."""
  return _scan_comments_and_strings(text, mask_strings=True)[1]


def lean_ident_segment(seg: str) -> str:
  return seg if (SIMPLE_LEAN_IDENT_RE.match(seg) and seg not in LEAN_KEYWORDS) else f"«{seg}»"


def rel_path_to_module_name(rel_path: Path | str) -> str:
  rel_str = (rel_path.as_posix() if isinstance(rel_path, Path) else str(rel_path)).removesuffix(".lean")
  return ".".join(lean_ident_segment(p) for p in rel_str.split("/") if p)


def module_name_to_rel_prefix(module_name: str) -> str:
  return "/".join(s for m in MOD_SEGMENT_RE.finditer(module_name.strip()) if (s := m.group(1) or m.group(2)))


@dataclass(frozen=True)
class MegatheoremDecl:
  """Live `megatheorem` declaration parsed directly from a `PaperLib/` `.lean` file."""

  module: str
  rel_path: str
  theorem: str
  short_name: str
  line: int
  docstring: str
  conjecture_axiom: bool

  @property
  def citation(self) -> str:
    return " ".join(self.docstring.split())


_MEGA_CACHE_LOCK = threading.Lock()
_MEGA_FILE_CACHE: dict[tuple[Path, int, int], tuple[MegatheoremDecl, ...]] = {}


def _split_clean_qual_name(raw: str) -> list[str]:
  return [s for m in MOD_SEGMENT_RE.finditer(raw.strip()) if (s := (m.group(1) or m.group(2)).strip())]


def _extract_preceding_docstring(text: str, decl_start: int) -> str:
  """Extract the `/-- ... -/` docstring immediately preceding `decl_start`."""
  i = decl_start
  while i > 0:
    nl = text.rfind("\n", 0, i)
    line_start = 0 if nl < 0 else nl + 1
    raw_line = text[line_start:i]
    if _DOC_SKIP_LINE_RE.match(raw_line.strip()):
      i = max(nl, 0)
      continue
    rstripped = raw_line.rstrip()
    if not rstripped.endswith("-/"):
      return ""
    close_end = line_start + len(rstripped)
    depth, j = 1, close_end - 2
    while j >= 1 and depth > 0:
      pair = text[j - 1 : j + 1]
      if pair == "-/":
        depth, j = depth + 1, j - 2
      elif pair == "/-":
        depth -= 1
        if depth == 0:
          open_pos = j - 1
          if text.startswith("/--", open_pos) and not text.startswith("/---", open_pos):
            return text[open_pos + 3 : close_end - 2].strip()
          return ""
        j -= 2
      else:
        j -= 1
    return ""
  return ""


def _clean_lean_name(raw: str) -> str:
  return raw.strip().replace("«", "").replace("»", "")


def _is_paperlib_content_module(mod: str) -> bool:
  return mod.startswith("PaperLib.") and mod != "PaperLib.Meta" and not mod.startswith("PaperLib.Meta.")


def make_megatheorem_axiom_name(module_name: str, theorem_fqn: str) -> str:
  """Format the private kernel axiom name `_private.<Mod>.0.<Thm>.megatheoremAx`."""
  return f"_private.{_clean_lean_name(module_name)}.0.{_clean_lean_name(theorem_fqn)}.megatheoremAx"


def is_conjecture_axiom_module(module_name: str) -> bool:
  return _clean_lean_name(module_name) in CANONICAL_CONJECTURE_AXIOM_MODULES


def scan_megatheorems_in_text(
    module_name: str, text: str, *, rel_path: str = ""
) -> list[MegatheoremDecl]:
  """Extract all live `megatheorem` declarations from a Lean module's source."""
  clean_mod = _clean_lean_name(module_name)
  if "megatheorem" not in text or not _is_paperlib_content_module(clean_mod):
    return []
  masked = strip_comments_and_strings(text, mask_strings=False)
  if "megatheorem" not in masked:
    return []

  eff_rel = rel_path or f"{module_name_to_rel_prefix(clean_mod)}.lean"
  is_conj = is_conjecture_axiom_module(clean_mod)
  scope_stack: list[tuple[str, str]] = []
  out: list[MegatheoremDecl] = []
  for m in _MEGA_SCOPE_OR_DECL_RE.finditer(masked):
    if (ns_raw := m.group("ns")) is not None:
      scope_stack.extend(("ns", seg) for seg in _split_clean_qual_name(ns_raw))
    elif m.group("mutual") is not None:
      scope_stack.append(("mutual", ""))
    elif m.group("end_kw") is not None:
      if not (end_raw := m.group("end")):
        if scope_stack:
          scope_stack.pop()
      else:
        for seg in reversed(_split_clean_qual_name(end_raw)):
          for k in range(len(scope_stack) - 1, -1, -1):
            if scope_stack[k][1] == seg:
              del scope_stack[k:]
              break
    elif m.group("sec_kw") is not None:
      segs = _split_clean_qual_name(sec_raw) if (sec_raw := m.group("sec")) else [""]
      scope_stack.extend(("sec", seg) for seg in segs)
    elif (mega_raw := m.group("mega")) is not None:
      id_segs = _split_clean_qual_name(mega_raw)
      fqn_segs = (
          id_segs[1:] if (id_segs and id_segs[0] == "_root_")
          else [seg for kind, seg in scope_stack if kind == "ns" and seg] + id_segs
      )
      if fqn_segs:
        thm_fqn = ".".join(fqn_segs)
        out.append(MegatheoremDecl(
            module=clean_mod,
            rel_path=eff_rel,
            theorem=thm_fqn,
            short_name=fqn_segs[-1],
            line=text.count("\n", 0, m.start()) + 1,
            docstring=_extract_preceding_docstring(text, m.start()),
            conjecture_axiom=is_conj,
        ))
  return out


def scan_megatheorem_file(repo_root: Path, fpath: Path) -> tuple[MegatheoremDecl, ...]:
  """Cached scan of a single `PaperLib/**/*.lean` file for `megatheorem`s."""
  try:
    st = fpath.stat()
  except OSError:
    return ()
  key = (fpath.resolve(), st.st_mtime_ns, st.st_size)
  with _MEGA_CACHE_LOCK:
    if (cached := _MEGA_FILE_CACHE.get(key)) is not None:
      return cached
  try:
    raw = fpath.read_bytes()
  except OSError:
    return ()
  decls: tuple[MegatheoremDecl, ...] = ()
  if b"megatheorem" in raw:
    rp, rr = key[0], repo_root.resolve()
    rel = rp.relative_to(rr).as_posix() if rp.is_relative_to(rr) else fpath.as_posix()
    if not rel.startswith("PaperLib/") or rel.startswith("PaperLib/Meta/"):
      return ()
    mod = _clean_lean_name(rel_path_to_module_name(rel))
    decls = tuple(scan_megatheorems_in_text(mod, raw.decode("utf-8", errors="replace"), rel_path=rel))
  with _MEGA_CACHE_LOCK:
    _MEGA_FILE_CACHE[key] = decls
  return decls


def scan_module_megatheorems(repo_root: Path, module_name: str) -> tuple[MegatheoremDecl, ...]:
  """Scan a single `PaperLib.*` module's `.lean` file for live `megatheorem`s."""
  clean_mod = _clean_lean_name(module_name)
  if not _is_paperlib_content_module(clean_mod):
    return ()
  fpath = repo_root / f"{module_name_to_rel_prefix(clean_mod)}.lean"
  return scan_megatheorem_file(repo_root, fpath) if fpath.is_file() else ()


def scan_repo_megatheorems(repo_root: Path) -> list[MegatheoremDecl]:
  """Scan `PaperLib/**/*.lean` for all live `megatheorem`s."""
  pl_dir = repo_root / "PaperLib"
  if not pl_dir.is_dir():
    return []
  meta_dir = (pl_dir / "Meta").resolve()
  return [
      decl
      for p in sorted(pl_dir.rglob("*.lean"))
      if not p.resolve().is_relative_to(meta_dir)
      for decl in scan_megatheorem_file(repo_root, p)
  ]
