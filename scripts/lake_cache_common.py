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

"""Shared helpers for publishing and fast-fetching Lake v4.36+ artifact caches."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
try:
    import resource
except ImportError:  # pragma: no cover
    resource = None  # type: ignore[assignment]
import shutil
import subprocess

try:
    import tomllib  # Python 3.11+
except ModuleNotFoundError:  # pragma: no cover
    tomllib = None  # type: ignore[assignment]


HASH_RE = re.compile(r"^[0-9a-f]{16,64}$")
LTAR_NAME_RE = re.compile(r"^([0-9a-f]{16,64})\.ltar$")
ARTIFACT_REF_RE = re.compile(r"^([0-9a-f]{16,64})(?:\.([A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*))?$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
REV_RE = re.compile(r"^[0-9a-f]{40}$")
REPO_RE = re.compile(r"^[A-Za-z0-9._-]+/[A-Za-z0-9._-]+$")
ARTIFACT_CONTENT_TYPE = "application/vnd.reservoir.artifact"
REVISION_CONTENT_TYPE = "application/vnd.reservoir.outputs+json-lines"
MODULE_MANIFEST_CONTENT_TYPE = "application/gzip"
MODULE_MANIFEST_SCHEMA = "formal-papers.modules.v1"
SUPPORTED_MODULE_MANIFEST_SCHEMAS = frozenset({
    MODULE_MANIFEST_SCHEMA,
})
GCS_PUBLIC_BASE = "https://storage.googleapis.com"
MAX_JSON_BYTES = 256 * 1024 * 1024


class CacheError(RuntimeError):
    """Raised on invalid configuration, manifest data, or cache I/O failure."""


@dataclass(frozen=True)
class RepoScopeMeta:
    """Lake revision scope flags matching Lake/Config/Cache.lean & Env.lean."""

    platform_independent: bool
    fixed_toolchain: bool
    platform: str | None
    toolchain: str | None


def normalize_bucket_name(raw: str) -> str:
    """Normalize ``formal-papers-cache`` or ``gs://formal-papers-cache/``."""
    bucket = raw.strip()
    if bucket.startswith("gs://"):
        bucket = bucket[len("gs://") :]
    bucket = bucket.strip("/")
    if not bucket or "/" in bucket:
        raise CacheError(f"Invalid GCS bucket name: {raw!r}")
    return bucket


def validate_repo_slug(repo: str) -> str:
    """Validate GitHub-style ``<owner>/<repo>`` slug used in cache URLs."""
    slug = repo.strip().strip("/")
    if not REPO_RE.fullmatch(slug):
        raise CacheError(
            f"Invalid --repo {repo!r}; expected <owner>/<repo> without path traversal."
        )
    return slug


def escape_toolchain_dir(toolchain: str) -> str:
    """Escape toolchain name identically to Lake's ``Env.toolchain2Dir``."""
    return toolchain.strip().replace("/", "--").replace(":", "---")


def sha256_file(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(65536):
            h.update(chunk)
    return h.hexdigest()


def validate_mod_rel(raw: str) -> str:
    """Validate a slash-separated relative module path such as ``Foo/Bar``."""
    if not isinstance(raw, str) or not raw:
        raise CacheError(f"Invalid module path {raw!r}: expected non-empty string.")
    if "\\" in raw or "\x00" in raw:
        raise CacheError(f"Invalid module path {raw!r}: unexpected separator or NUL.")
    if raw.startswith("/") or raw.endswith("/") or "//" in raw:
        raise CacheError(f"Invalid module path {raw!r}: malformed slashes.")
    for part in raw.split("/"):
        if not part or part in {".", ".."}:
            raise CacheError(f"Invalid module path component in {raw!r}.")
    return raw


def _parse_bool_from_toml_text(text: str, key: str) -> bool | None:
    match = re.search(rf"(?m)^\s*{re.escape(key)}\s*=\s*(true|false)\b", text)
    if not match:
        return None
    return match.group(1) == "true"


def read_lakefile_flags(work_dir: Path) -> tuple[bool, bool]:
    """Read ``platformIndependent`` and ``fixedToolchain``/``bootstrap`` from lakefile."""
    toml_path = work_dir / "lakefile.toml"
    if toml_path.is_file():
        raw = toml_path.read_text(encoding="utf-8")
        if tomllib is not None:
            data = tomllib.loads(raw)
            pkg = data.get("package")
            pkg_dict = pkg if isinstance(pkg, dict) else {}
            platform_ind = bool(
                data.get("platformIndependent", pkg_dict.get("platformIndependent", False))
            )
            fixed_tc = bool(
                data.get("fixedToolchain", pkg_dict.get("fixedToolchain", False))
                or data.get("bootstrap", pkg_dict.get("bootstrap", False))
            )
            return platform_ind, fixed_tc
        platform_ind = bool(_parse_bool_from_toml_text(raw, "platformIndependent"))
        fixed_tc = bool(
            _parse_bool_from_toml_text(raw, "fixedToolchain")
            or _parse_bool_from_toml_text(raw, "bootstrap")
        )
        return platform_ind, fixed_tc

    lean_path = work_dir / "lakefile.lean"
    if lean_path.is_file():
        raw = lean_path.read_text(encoding="utf-8")
        platform_ind = bool(re.search(r"\bplatformIndependent\s*:=\s*true\b", raw))
        fixed_tc = bool(
            re.search(r"\bfixedToolchain\s*:=\s*true\b", raw)
            or re.search(r"\bbootstrap\s*:=\s*true\b", raw)
        )
        return platform_ind, fixed_tc

    raise CacheError(
        f"No lakefile.toml or lakefile.lean found in work directory: {work_dir}"
    )


def read_package_name(work_dir: Path) -> str | None:
    """Read Lake package ``name`` (matching ``pkg.cacheScope`` when unscoped)."""
    toml_path = work_dir / "lakefile.toml"
    if toml_path.is_file():
        raw = toml_path.read_text(encoding="utf-8")
        if tomllib is not None:
            data = tomllib.loads(raw)
            pkg = data.get("package")
            pkg_dict = pkg if isinstance(pkg, dict) else {}
            name = data.get("name", pkg_dict.get("name"))
            if isinstance(name, str) and name.strip():
                return name.strip()
        m = re.search(r'(?m)^\s*name\s*=\s*"([^"]+)"', raw)
        if m:
            return m.group(1).strip()

    lean_path = work_dir / "lakefile.lean"
    if lean_path.is_file():
        raw = lean_path.read_text(encoding="utf-8")
        m = re.search(r"(?m)^\s*package\s+(?:«([^»]+)»|([A-Za-z0-9_']+))", raw)
        if m:
            return (m.group(1) or m.group(2)).strip()
    return None


def read_toolchain(work_dir: Path, root: Path) -> str:
    """Resolve active toolchain from ``lean-toolchain`` up to ``root``, or env."""
    cur = work_dir.resolve()
    root_resolved = root.resolve()
    while True:
        tc_file = cur / "lean-toolchain"
        if tc_file.is_file():
            val = tc_file.read_text(encoding="utf-8").strip()
            if val:
                return val
        if cur == root_resolved or cur.parent == cur:
            break
        cur = cur.parent

    if os.environ.get("ELAN_TOOLCHAIN"):
        return os.environ["ELAN_TOOLCHAIN"].strip()

    proc = subprocess.run(
        ["lean", "--version"],
        cwd=str(work_dir),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode == 0:
        m = re.search(r"version\s+([^\s,]+)", proc.stdout)
        if m:
            ver = m.group(1)
            return ver if ver.startswith("leanprover/") else f"leanprover/lean4:v{ver.lstrip('v')}"
    raise CacheError(f"Could not determine Lean toolchain for {work_dir}")


def detect_lean_platform(work_dir: Path) -> str:
    """Query Lean's ``System.Platform.target`` in ``work_dir``."""
    proc = subprocess.run(
        ["lean", "--stdin"],
        cwd=str(work_dir),
        input="#eval IO.println System.Platform.target\n",
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode == 0:
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        if lines:
            return lines[-1]
    raise CacheError(
        f"Could not detect Lean System.Platform.target in {work_dir}: {proc.stderr.strip()}"
    )


def resolve_scope_metadata(
    *,
    work_dir: Path,
    root: Path,
    platform_independent_override: bool | None = None,
    fixed_toolchain_override: bool | None = None,
    explicit_platform: str | None = None,
    explicit_toolchain: str | None = None,
) -> RepoScopeMeta:
    """Resolve Lake revision scope flags matching Lake's cache layout."""
    lakefile_pi, lakefile_ft = read_lakefile_flags(work_dir)
    platform_independent = (
        lakefile_pi if platform_independent_override is None else platform_independent_override
    )
    fixed_toolchain = (
        lakefile_ft if fixed_toolchain_override is None else fixed_toolchain_override
    )
    platform = None if platform_independent else (explicit_platform or detect_lean_platform(work_dir))
    toolchain = (
        None
        if fixed_toolchain
        else (explicit_toolchain or read_toolchain(work_dir, root))
    )
    return RepoScopeMeta(
        platform_independent=platform_independent,
        fixed_toolchain=fixed_toolchain,
        platform=platform,
        toolchain=toolchain,
    )


def build_scoped_object_path(
    *,
    kind: str,
    repo: str,
    rev: str,
    ext: str,
    scope: RepoScopeMeta,
) -> str:
    """Build revision/module object path mirroring Lake's ``platform`` + ``tc`` layout."""
    if not REV_RE.fullmatch(rev):
        raise CacheError(f"Expected 40-char lowercase git SHA, got {rev!r}")
    parts = [kind, repo]
    if not scope.platform_independent:
        if not scope.platform:
            raise CacheError("Platform string is required when platformIndependent is false.")
        parts.extend(["pt", scope.platform])
    if not scope.fixed_toolchain:
        if not scope.toolchain:
            raise CacheError("Toolchain string is required when fixedToolchain is false.")
        parts.extend(["tc", escape_toolchain_dir(scope.toolchain)])
    parts.append(f"{rev}.{ext}")
    return "/".join(parts)


def build_revision_object_path(
    *,
    repo: str,
    rev: str,
    scope: RepoScopeMeta,
) -> str:
    """Mirror Lake's ``CacheService.revisionPath`` object path construction."""
    return build_scoped_object_path(
        kind="revisions",
        repo=repo,
        rev=rev,
        ext="jsonl",
        scope=scope,
    )


def build_module_manifest_object_path(
    *,
    repo: str,
    rev: str,
    scope: RepoScopeMeta,
) -> str:
    """Build gzipped module manifest path mirroring ``build_revision_object_path``."""
    return build_scoped_object_path(
        kind="modules",
        repo=repo,
        rev=rev,
        ext="jsonl.gz",
        scope=scope,
    )


def build_artifacts_prefix(*, repo: str) -> str:
    """Mirror Lake's ``s3ArtifactUrl`` directory prefix."""
    return f"artifacts/{repo}"


def discover_lake_cache_dir(
    *,
    explicit: str | Path | None,
    toolchain: str | None,
    work_dir: Path,
) -> Path:
    """Resolve Lake cache directory identically to Lake v4.36.0 ``Env.addCacheDirs``."""
    if explicit is not None:
        raw = str(explicit).strip()
        if raw:
            return Path(raw).expanduser().resolve()

    env_dir = os.environ.get("LAKE_CACHE_DIR")
    if env_dir is not None:
        if env_dir.strip():
            return Path(env_dir.strip()).expanduser().resolve()
        return (work_dir / ".lake" / "cache").resolve()

    tc = (toolchain or os.environ.get("ELAN_TOOLCHAIN") or "").strip()
    if tc:
        escaped_tc = escape_toolchain_dir(tc)
        elan_env = os.environ.get("ELAN_HOME")
        elan_disabled = os.environ.get("ELAN") is not None and not os.environ["ELAN"].strip()
        if not elan_disabled:
            if elan_env and elan_env.strip():
                return (
                    Path(elan_env.strip()).expanduser() / "toolchains" / escaped_tc / "lake" / "cache"
                ).resolve()
            default_tc_dir = Path.home() / ".elan" / "toolchains" / escaped_tc
            if default_tc_dir.is_dir():
                return (default_tc_dir / "lake" / "cache").resolve()

    xdg = os.environ.get("XDG_CACHE_HOME")
    if xdg and xdg.strip():
        return (Path(xdg.strip()).expanduser() / "lake").resolve()
    return (Path.home() / ".cache" / "lake").resolve()


def raise_stack_limit() -> None:
    """Raise soft stack limit in child process (TauCeti ``leantar`` stack fix)."""
    if resource is None or not hasattr(resource, "RLIMIT_STACK"):
        return
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = resource.RLIM_INFINITY if hard == resource.RLIM_INFINITY else hard
        if soft != target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    except (OSError, ValueError):
        pass


def raise_open_file_limit(desired: int = 65536) -> None:
    """Raise soft RLIMIT_NOFILE up to ``desired`` (bounded by hard limit)."""
    if resource is None or not hasattr(resource, "RLIMIT_NOFILE"):
        return
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        cap = desired if hard == resource.RLIM_INFINITY else min(desired, hard)
        if soft != resource.RLIM_INFINITY and soft < cap:
            resource.setrlimit(resource.RLIMIT_NOFILE, (cap, hard))
    except (OSError, ValueError):
        pass


def link_or_copy(src: Path, dst: Path) -> None:
    """Hardlink ``src`` to ``dst``, falling back to ``shutil.copyfile`` across FS."""
    try:
        os.link(src, dst)
    except OSError:
        shutil.copyfile(src, dst)
