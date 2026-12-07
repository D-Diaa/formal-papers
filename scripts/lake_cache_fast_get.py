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

"""Fast parallel Lake v4.36+ cache fetcher and single-process ``leantar`` unpacker.

Implements two optimizations over sequential ``lake cache get`` + ``lake build``:
  1. 500-way parallel ``curl --parallel`` downloads directly from ``<artifact_endpoint>``,
     followed by parallel pre-filtering and 16-shard ``lake -q cache add``.
  2. When ``<modules_endpoint>/.../<rev>.jsonl.gz`` exists alongside the revision
     manifest, verifies SHA-256 digests and unpacks missing/stale modules in a single
     ``leantar --jobs <N> -f -x -j -`` invocation directly into ``.lake/build/``.

Gracefully falls back to (1) alone whenever a remote endpoint (such as TauCeti R2
or older revisions) returns 403/404 for ``modules/<rev>.jsonl.gz``.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Sequence
import urllib.error
import urllib.request

from lake_cache_common import (
    ARTIFACT_REF_RE,
    HASH_RE,
    LTAR_NAME_RE,
    MAX_JSON_BYTES,
    REV_RE,
    SHA256_RE,
    SUPPORTED_MODULE_MANIFEST_SCHEMAS,
    CacheError,
    RepoScopeMeta,
    build_module_manifest_object_path,
    build_revision_object_path,
    discover_lake_cache_dir,
    raise_open_file_limit,
    raise_stack_limit,
    read_package_name,
    read_toolchain,
    resolve_scope_metadata,
    sha256_file,
    validate_mod_rel,
    validate_repo_slug,
)

USER_AGENT = "formal-papers-lake-cache/1.0"
CACHE_SERVICE_NAME = "formal-papers-fast-cache"
DEFAULT_MAX_REVS = 50
DEFAULT_PARALLEL_DOWNLOADS = 500
DEFAULT_ADD_SHARDS = 16
MIN_ADD_SHARD_SIZE = 100
CURL_ATTEMPTS = 3
HTTP_RETRIES = 3

LIB_HASH_SUFFIXES = ("olean", "olean.server", "olean.private", "ilean", "ir.sig", "ir")
IR_HASH_SUFFIXES = ("c", "bc", "ltar")


class FastCacheError(CacheError):
    """Raised on configuration, download, verification, or unpack failure."""


@dataclass(frozen=True)
class ModuleRecord:
    mod_rel: str
    input_hash: str
    art_name: str
    sha256: str


@dataclass(frozen=True)
class UnpackItem:
    mod_rel: str
    input_hash: str
    art_name: str
    lib_parent: Path
    ir_parent: Path
    mod_leaf: str


def _env_or_arg(arg: str | None, env_names: Sequence[str], name: str) -> str:
    if arg is not None and arg.strip():
        return arg.strip()
    for env_name in env_names:
        val = os.environ.get(env_name, "").strip()
        if val:
            return val
    joined = ", ".join(f"${n}" for n in env_names)
    raise FastCacheError(f"Missing required {name} (flag or {joined}).")


def derive_modules_endpoint(
    revision_endpoint: str, explicit_modules_endpoint: str | None
) -> str | None:
    """Derive ``.../modules`` endpoint sibling from ``.../revisions`` unless overridden."""
    if explicit_modules_endpoint is not None:
        cleaned = explicit_modules_endpoint.strip().rstrip("/")
        return cleaned or None
    rev_ep = revision_endpoint.rstrip("/")
    if rev_ep.endswith("/revisions"):
        return rev_ep[: -len("/revisions")] + "/modules"
    if "/revisions/" in rev_ep:
        head, tail = rev_ep.rsplit("/revisions/", 1)
        return f"{head}/modules/{tail}"
    return None


def _http_get_bytes(url: str, *, accept_missing: bool = True) -> bytes | None:
    """Fetch ``url`` over HTTP/HTTPS with retries; returns ``None`` on 403/404 if allowed."""
    last_exc: Exception | None = None
    for attempt in range(HTTP_RETRIES):
        req = urllib.request.Request(
            url,
            method="GET",
            headers={"User-Agent": USER_AGENT},
        )
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                if resp.status != 200:
                    raise FastCacheError(f"GET {url} returned HTTP {resp.status}")
                data = resp.read(MAX_JSON_BYTES + 1)
                if len(data) > MAX_JSON_BYTES:
                    raise FastCacheError(f"Response from {url} exceeded {MAX_JSON_BYTES} bytes")
                return data
        except urllib.error.HTTPError as exc:
            # Public GCS buckets without bucket-level list permission return 403 on missing keys.
            if accept_missing and exc.code in (403, 404):
                return None
            last_exc = exc
            if exc.code < 500 and exc.code != 429:
                raise FastCacheError(f"HTTP {exc.code} fetching {url}: {exc.reason}") from exc
        except urllib.error.URLError as exc:
            last_exc = exc
        if attempt + 1 < HTTP_RETRIES:
            time.sleep(0.5 * (attempt + 1))
    raise FastCacheError(f"Failed to fetch {url}: {last_exc}")


def list_candidate_revs(target_dir: Path, explicit_rev: str | None, max_revs: int) -> list[str]:
    """Return candidate 40-char git SHAs starting with ``explicit_rev`` or ``HEAD``."""
    if explicit_rev:
        rev = explicit_rev.strip().lower()
        if not REV_RE.fullmatch(rev):
            raise FastCacheError(f"Expected 40-char lowercase git SHA, got {rev!r}")
        return [rev]

    count = max(1, max_revs)
    proc = subprocess.run(
        ["git", "-C", str(target_dir), "rev-list", "--first-parent", "-n", str(count), "HEAD"],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise FastCacheError(
            f"Failed to resolve git history in {target_dir}: {proc.stderr.strip()}"
        )
    revs = [ln.strip().lower() for ln in proc.stdout.splitlines() if ln.strip()]
    valid = [r for r in revs if REV_RE.fullmatch(r)]
    if not valid:
        raise FastCacheError(f"No valid commits found in {target_dir}")
    return valid


def scoped_object_subpath(
    *, kind: str, repo: str, rev: str, scope: RepoScopeMeta
) -> str:
    """Return subpath under ``<kind>_endpoint`` (i.e. without leading ``revisions/`` or ``modules/``)."""
    if kind == "modules":
        full = build_module_manifest_object_path(repo=repo, rev=rev, scope=scope)
        return full[len("modules/") :]
    full = build_revision_object_path(repo=repo, rev=rev, scope=scope)
    return full[len("revisions/") :]


def fetch_revision_and_modules(
    *,
    revs: Sequence[str],
    repo: str,
    scope: RepoScopeMeta,
    revision_endpoint: str,
    modules_endpoint: str | None,
) -> tuple[str, bytes, bytes | None]:
    """Find first cached revision among ``revs`` and fetch optional ``modules.jsonl.gz``."""
    rev_ep = revision_endpoint.rstrip("/")

    def probe_rev(rev: str) -> bytes | None:
        sub = scoped_object_subpath(kind="revisions", repo=repo, rev=rev, scope=scope)
        return _http_get_bytes(f"{rev_ep}/{sub}", accept_missing=True)

    # Probe HEAD sequentially first to avoid redundant requests on the common hit case.
    matched_rev: str | None = None
    matched_bytes: bytes | None = None
    head_bytes = probe_rev(revs[0])
    if head_bytes is not None:
        matched_rev = revs[0]
        matched_bytes = head_bytes
    else:
        tail = revs[1:]
        for start in range(0, len(tail), 8):
            chunk = tail[start : start + 8]
            with ThreadPoolExecutor(max_workers=len(chunk)) as pool:
                results = list(pool.map(probe_rev, chunk))
            for rev, body in zip(chunk, results):
                if body is not None:
                    matched_rev = rev
                    matched_bytes = body
                    break
            if matched_rev is not None:
                break

    if matched_rev is None or matched_bytes is None:
        raise FastCacheError(
            f"No cached revision manifest found for {repo} across {len(revs)} commit(s) at {rev_ep}"
        )

    modules_bytes: bytes | None = None
    if modules_endpoint:
        mod_sub = scoped_object_subpath(
            kind="modules", repo=repo, rev=matched_rev, scope=scope
        )
        mod_url = f"{modules_endpoint.rstrip('/')}/{mod_sub}"
        modules_bytes = _http_get_bytes(mod_url, accept_missing=True)

    return matched_rev, matched_bytes, modules_bytes


def _collect_artifact_refs(obj: object, out: set[str]) -> None:
    if isinstance(obj, str):
        m = ARTIFACT_REF_RE.fullmatch(obj)
        if not m:
            raise FastCacheError(f"Invalid artifact reference {obj!r} in revision manifest")
        content_hash, ext = m.group(1), m.group(2)
        out.add(f"{content_hash}.{ext}" if ext else content_hash)
        return
    if isinstance(obj, list):
        for item in obj:
            _collect_artifact_refs(item, out)
        return
    if isinstance(obj, dict):
        for val in obj.values():
            if val is not None and not isinstance(val, bool):
                _collect_artifact_refs(val, out)
        return
    if obj is None or isinstance(obj, bool):
        return
    raise FastCacheError(f"Unsupported output JSON value {obj!r} in revision manifest")


def parse_revision_manifest(raw: bytes, rev: str) -> tuple[str, list[tuple[str, str]], dict[str, set[str]]]:
    """Parse ``<rev>.jsonl`` lines -> ``(version, raw_lines, local_rel_by_hash)``."""
    lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    if not lines:
        raise FastCacheError(f"Revision manifest for {rev} is empty.")
    version = json.loads(lines[0])
    if not isinstance(version, str) or not version:
        raise FastCacheError(f"Invalid schema header on line 1 for {rev}: {version!r}")

    mappings: list[tuple[str, str]] = []
    local_rels: dict[str, set[str]] = {}
    for idx, line in enumerate(lines[1:], start=2):
        entry = json.loads(line)
        if (
            not isinstance(entry, list)
            or len(entry) != 2
            or not isinstance(entry[0], str)
        ):
            raise FastCacheError(f"{rev}.jsonl:{idx}: expected [inputHash, out], got {entry!r}")
        input_hash = entry[0]
        if not HASH_RE.fullmatch(input_hash):
            raise FastCacheError(f"{rev}.jsonl:{idx}: invalid inputHash {input_hash!r}")
        refs: set[str] = set()
        _collect_artifact_refs(entry[1], refs)
        for rel in refs:
            content_hash = rel.split(".", 1)[0]
            local_rels.setdefault(content_hash, set()).add(rel)
        mappings.append((input_hash, line))

    return version, mappings, local_rels


def parse_module_manifest(
    raw_gz: bytes,
    rev: str,
    expected_outputs_version: str,
    rev_raw_lines: Sequence[tuple[str, str]],
) -> tuple[list[ModuleRecord], dict[str, str]]:
    """Decompress, validate, and cross-check ``modules/<rev>.jsonl.gz``."""
    if raw_gz[:2] == b"\x1f\x8b":
        raw_text = gzip.decompress(raw_gz)
        if len(raw_text) > MAX_JSON_BYTES:
            raise FastCacheError(f"Decompressed {rev}.jsonl.gz exceeds {MAX_JSON_BYTES} bytes")
    else:
        raw_text = raw_gz

    lines = [ln for ln in raw_text.decode("utf-8").splitlines() if ln.strip()]
    if not lines:
        raise FastCacheError(f"Module manifest {rev}.jsonl.gz is empty.")

    header = json.loads(lines[0])
    if not isinstance(header, dict) or header.get("schema") not in SUPPORTED_MODULE_MANIFEST_SCHEMAS:
        raise FastCacheError(f"Unsupported module manifest schema header: {header!r}")
    if header.get("outputsVersion") != expected_outputs_version:
        raise FastCacheError(
            f"Module manifest version mismatch: {header.get('outputsVersion')!r} vs {expected_outputs_version!r}"
        )

    rev_outputs = dict(rev_raw_lines)
    records: list[ModuleRecord] = []
    seen_mods: set[str] = set()
    art_sha: dict[str, str] = {}

    for idx, line in enumerate(lines[1:], start=2):
        row = json.loads(line)
        if not isinstance(row, list) or len(row) != 4 or not all(isinstance(x, str) for x in row):
            raise FastCacheError(f"{rev}.jsonl.gz:{idx}: expected 4 strings, got {row!r}")
        mod_rel, input_hash, art_name, digest = row
        mod_rel = validate_mod_rel(mod_rel)
        if mod_rel in seen_mods:
            raise FastCacheError(f"{rev}.jsonl.gz:{idx}: duplicate module {mod_rel!r}")
        seen_mods.add(mod_rel)
        if not HASH_RE.fullmatch(input_hash):
            raise FastCacheError(f"{rev}.jsonl.gz:{idx}: invalid inputHash {input_hash!r}")
        if not LTAR_NAME_RE.fullmatch(art_name):
            raise FastCacheError(f"{rev}.jsonl.gz:{idx}: invalid artifact {art_name!r}")
        if not SHA256_RE.fullmatch(digest):
            raise FastCacheError(f"{rev}.jsonl.gz:{idx}: invalid sha256 {digest!r}")

        rev_line = rev_outputs.get(input_hash)
        if rev_line is None:
            raise FastCacheError(
                f"{rev}.jsonl.gz:{idx}: inputHash {input_hash} missing from {rev}.jsonl"
            )
        rev_entry = json.loads(rev_line)
        if rev_entry[1] != art_name:
            raise FastCacheError(
                f"{rev}.jsonl.gz:{idx}: artifact mismatch for {input_hash}: {art_name} vs {rev_entry[1]}"
            )

        prev_sha = art_sha.get(art_name)
        if prev_sha is not None and prev_sha != digest:
            raise FastCacheError(
                f"{rev}.jsonl.gz:{idx}: conflicting sha256 digests for {art_name}"
            )
        art_sha[art_name] = digest
        records.append(ModuleRecord(mod_rel, input_hash, art_name, digest))

    return records, art_sha


def _validate_curl_safe(val: str, kind: str) -> str:
    if any(ch in val for ch in ('"', "\n", "\r", "\x00")):
        raise FastCacheError(f"Unsafe character in curl {kind}: {val!r}")
    return val


def _check_existing_artifact(item: tuple[Path, str | None, bool]) -> bool:
    path, expected_sha, verify_sha = item
    if path.is_symlink() or not path.is_file():
        return False
    try:
        if path.stat().st_size <= 0:
            return False
    except OSError:
        return False
    if verify_sha and expected_sha is not None:
        return sha256_file(path) == expected_sha
    return True


def download_missing_artifacts(
    *,
    artifact_endpoint: str,
    repo: str,
    artifacts_dir: Path,
    local_rels_by_hash: dict[str, set[str]],
    expected_sha256: dict[str, str],
    parallel_downloads: int,
    force: bool,
) -> tuple[int, int]:
    """Download missing ``.art`` blobs in parallel via ``curl --parallel``; returns ``(cached, downloaded)``."""
    artifacts_dir.mkdir(parents=True, exist_ok=True)
    ep = _validate_curl_safe(artifact_endpoint.rstrip("/"), "artifact_endpoint")
    repo_safe = _validate_curl_safe(repo.strip("/"), "repo")

    primary_items: list[tuple[str, str, list[str]]] = []
    for content_hash, rels in sorted(local_rels_by_hash.items()):
        sorted_rels = sorted(rels)
        primary_items.append((content_hash, sorted_rels[0], sorted_rels[1:]))

    check_inputs = [
        (artifacts_dir / primary, expected_sha256.get(primary), force)
        for _, primary, _ in primary_items
    ]
    if check_inputs:
        workers = min(32, max(1, os.cpu_count() or 8), len(check_inputs))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            exists_mask = list(pool.map(_check_existing_artifact, check_inputs))
    else:
        exists_mask = []

    pending: list[tuple[str, str]] = []
    already_cached = 0
    extra_copies: list[tuple[str, str]] = []
    for (content_hash, primary, extras), ok in zip(primary_items, exists_mask):
        if ok:
            already_cached += 1
        else:
            pending.append((content_hash, primary))
        for ext_rel in extras:
            extra_copies.append((primary, ext_rel))

    downloaded = 0
    if pending:
        print(
            f"[{repo_safe}] Downloading {len(pending)} artifact(s) ({already_cached} cached)...",
            file=sys.stderr,
        )
        with tempfile.TemporaryDirectory(prefix="lake-fast-dl-", dir=str(artifacts_dir)) as tmp_str:
            tmp_dir = Path(tmp_str)
            remaining = list(pending)
            last_err = ""
            for attempt in range(1, CURL_ATTEMPTS + 1):
                conf_path = tmp_dir / f"curl-{attempt}.conf"
                with conf_path.open("w", encoding="utf-8", newline="\n") as cf:
                    for content_hash, primary in remaining:
                        url = _validate_curl_safe(f"{ep}/{repo_safe}/{content_hash}.art", "url")
                        tmp_out = _validate_curl_safe(str(tmp_dir / primary), "output path")
                        cf.write(f'url = "{url}"\n')
                        cf.write(f'output = "{tmp_out}"\n')

                cmd = [
                    "curl",
                    "--disable",
                    "--fail",
                    "--silent",
                    "--show-error",
                    "--location",
                    "--user-agent",
                    USER_AGENT,
                    "--retry",
                    "5",
                    "--retry-all-errors",
                    "--connect-timeout",
                    "30",
                    "--max-time",
                    "600",
                    "--parallel",
                    "--parallel-max",
                    str(max(1, parallel_downloads)),
                    "--config",
                    str(conf_path),
                ]
                proc = subprocess.run(
                    cmd,
                    text=True,
                    capture_output=True,
                    preexec_fn=raise_open_file_limit,
                    check=False,
                )
                if proc.returncode != 0:
                    last_err = proc.stderr.strip() or f"curl exited with {proc.returncode}"

                still_missing: list[tuple[str, str]] = []
                promoted: list[tuple[Path, Path]] = []
                for content_hash, primary in remaining:
                    tmp_file = tmp_dir / primary
                    if not tmp_file.is_file() or tmp_file.stat().st_size <= 0:
                        still_missing.append((content_hash, primary))
                        continue
                    want_sha = expected_sha256.get(primary)
                    if want_sha is not None and sha256_file(tmp_file) != want_sha:
                        tmp_file.unlink(missing_ok=True)
                        last_err = f"SHA-256 mismatch for downloaded artifact {primary}"
                        still_missing.append((content_hash, primary))
                        continue
                    promoted.append((tmp_file, artifacts_dir / primary))

                for src, dst in promoted:
                    os.chmod(src, 0o444)
                    os.replace(src, dst)
                    downloaded += 1

                remaining = still_missing
                if not remaining:
                    break
                if attempt < CURL_ATTEMPTS:
                    time.sleep(attempt)

            if remaining:
                sample = ", ".join(rel for _, rel in remaining[:5])
                raise FastCacheError(
                    f"Failed to download {len(remaining)} artifact(s) after {CURL_ATTEMPTS} passes "
                    f"(e.g. {sample}): {last_err}"
                )

    for primary, ext_rel in extra_copies:
        dst = artifacts_dir / ext_rel
        if force or not dst.is_file():
            tmp_dst = artifacts_dir / f".tmp-{os.getpid()}-{ext_rel}"
            shutil.copyfile(artifacts_dir / primary, tmp_dst)
            os.chmod(tmp_dst, 0o444)
            os.replace(tmp_dst, dst)

    return already_cached, downloaded


def register_outputs_sharded(
    *,
    target_dir: Path,
    cache_dir: Path,
    repo: str,
    artifact_endpoint: str,
    revision_endpoint: str,
    outputs_version: str,
    rev_raw_lines: Sequence[tuple[str, str]],
    shards: int,
    lake_bin: str,
    force: bool,
) -> tuple[int, int]:
    """Register ``outputs/<pkg>/<inputHash>.json`` files in parallel via ``lake -q cache add``."""
    pkg_name = read_package_name(target_dir)
    if pkg_name and not force:
        outputs_pkg_dir = cache_dir / "outputs" / pkg_name
        existing_outputs: set[str] = set()
        if outputs_pkg_dir.is_dir():
            with os.scandir(outputs_pkg_dir) as it:
                existing_outputs = {entry.name for entry in it if entry.is_file()}
        missing = [
            raw_line
            for input_hash, raw_line in rev_raw_lines
            if f"{input_hash}.json" not in existing_outputs
        ]
    else:
        missing = [raw_line for _, raw_line in rev_raw_lines]

    already = len(rev_raw_lines) - len(missing)
    if not missing:
        return already, 0

    (cache_dir / "outputs" / (pkg_name or "")).mkdir(parents=True, exist_ok=True)
    header_line = json.dumps(outputs_version)

    with tempfile.TemporaryDirectory(prefix="lake-fast-add-") as tmp_str:
        tmp_dir = Path(tmp_str)
        cfg_toml = tmp_dir / "lake-config.toml"
        cfg_toml.write_text(
            f"cache.defaultService = {json.dumps(CACHE_SERVICE_NAME)}\n\n"
            f"[[cache.service]]\n"
            f"name = {json.dumps(CACHE_SERVICE_NAME)}\n"
            f'kind = "s3"\n'
            f"artifactEndpoint = {json.dumps(artifact_endpoint.rstrip('/'))}\n"
            f"revisionEndpoint = {json.dumps(revision_endpoint.rstrip('/'))}\n",
            encoding="utf-8",
        )

        env = os.environ.copy()
        env["LAKE_CONFIG"] = str(cfg_toml)
        env["LAKE_CACHE_DIR"] = str(cache_dir)
        env.pop("LAKE_ARTIFACT_CACHE", None)
        env.pop("LAKE_RESTORE_ARTIFACTS", None)
        cur_stack = int(env.get("RUST_MIN_STACK", "0") or 0)
        if cur_stack < 8 * 1024 * 1024:
            env["RUST_MIN_STACK"] = str(8 * 1024 * 1024)

        def run_shard(idx: int, chunk: Sequence[str]) -> None:
            jsonl_path = tmp_dir / f"shard-{idx}.jsonl"
            with jsonl_path.open("w", encoding="utf-8", newline="\n") as f:
                f.write(header_line + "\n")
                for ln in chunk:
                    f.write(ln + "\n")
            cmd = [
                lake_bin,
                "-q",
                "cache",
                "add",
                "--repo",
                repo,
                "--service",
                CACHE_SERVICE_NAME,
                str(jsonl_path),
            ]
            proc = subprocess.run(
                cmd,
                cwd=str(target_dir),
                env=env,
                text=True,
                capture_output=True,
                preexec_fn=lambda: (raise_stack_limit(), raise_open_file_limit()),
                check=False,
            )
            if proc.returncode != 0:
                detail = (proc.stderr or proc.stdout).strip()
                raise FastCacheError(
                    f"lake cache add shard {idx} failed in {target_dir} (exit {proc.returncode}): {detail}"
                )

        # Warm workspace / compile lakefile.lean (if any) once before parallel shards.
        seed_size = min(MIN_ADD_SHARD_SIZE, len(missing))
        run_shard(0, missing[:seed_size])
        rest = missing[seed_size:]
        if rest:
            shard_count = max(
                1, min(shards, (len(rest) + MIN_ADD_SHARD_SIZE - 1) // MIN_ADD_SHARD_SIZE)
            )
            chunk_size = (len(rest) + shard_count - 1) // shard_count
            chunks = [
                rest[i * chunk_size : (i + 1) * chunk_size]
                for i in range(shard_count)
                if rest[i * chunk_size : (i + 1) * chunk_size]
            ]
            with ThreadPoolExecutor(max_workers=len(chunks)) as pool:
                futures = [pool.submit(run_shard, idx + 1, ch) for idx, ch in enumerate(chunks)]
                for fut in futures:
                    fut.result()

    return already, len(missing)


def find_leantar_bin(target_dir: Path, explicit: str | None) -> str:
    """Locate ``leantar`` from override, ``lean --print-prefix``, or PATH."""
    if explicit:
        if os.path.isfile(explicit) and os.access(explicit, os.X_OK):
            return explicit
        raise FastCacheError(f"leantar executable not found at {explicit}")

    proc = subprocess.run(
        ["lean", "--print-prefix"],
        cwd=str(target_dir),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        sysroot = Path(proc.stdout.strip())
        for name in ("leantar", "leantar.exe"):
            cand = sysroot / "bin" / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)

    on_path = shutil.which("leantar")
    if on_path:
        return on_path
    raise FastCacheError("Could not locate `leantar` executable.")


def _ensure_safe_dir(base: Path, parts: Sequence[str]) -> Path:
    cur = base
    if cur.is_symlink():
        raise FastCacheError(f"Refusing to unpack into symlinked directory: {cur}")
    cur.mkdir(parents=True, exist_ok=True)
    for part in parts:
        cur = cur / part
        if cur.is_symlink():
            raise FastCacheError(f"Refusing to unpack through symlinked path: {cur}")
        cur.mkdir(exist_ok=True)
    return cur


def _is_module_unpacked(item: UnpackItem) -> bool:
    trace_path = item.lib_parent / f"{item.mod_leaf}.trace"
    if trace_path.is_symlink() or not trace_path.is_file():
        return False
    olean_path = item.lib_parent / f"{item.mod_leaf}.olean"
    ilean_path = item.lib_parent / f"{item.mod_leaf}.ilean"
    if not olean_path.is_file() or not ilean_path.is_file():
        return False
    try:
        data = json.loads(trace_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if not isinstance(data, dict) or data.get("depHash") != item.input_hash:
        return False
    outputs = data.get("outputs")
    if isinstance(outputs, dict) and outputs.get("c"):
        if not (item.ir_parent / f"{item.mod_leaf}.c").is_file():
            return False
    return True


def _clear_item_hashes(item: UnpackItem) -> None:
    for suffix in LIB_HASH_SUFFIXES:
        (item.lib_parent / f"{item.mod_leaf}.{suffix}.hash").unlink(missing_ok=True)
    for suffix in IR_HASH_SUFFIXES:
        (item.ir_parent / f"{item.mod_leaf}.{suffix}.hash").unlink(missing_ok=True)


def bulk_unpack_modules(
    *,
    target_dir: Path,
    cache_dir: Path,
    records: Sequence[ModuleRecord],
    jobs: int,
    leantar_bin: str,
    force: bool,
) -> tuple[int, int]:
    """Unpack missing/stale modules in one ``leantar --jobs <N> -f -x -j -`` call."""
    if not records:
        return 0, 0

    build_dir = target_dir / ".lake" / "build"
    lib_lean_dir = build_dir / "lib" / "lean"
    ir_dir = build_dir / "ir"
    _ensure_safe_dir(target_dir / ".lake", ("build", "lib", "lean"))
    _ensure_safe_dir(target_dir / ".lake", ("build", "ir"))

    items: list[UnpackItem] = []
    dir_cache: dict[tuple[str, ...], tuple[Path, Path]] = {(): (lib_lean_dir, ir_dir)}
    for rec in records:
        parts = rec.mod_rel.split("/")
        parent_parts = tuple(parts[:-1])
        parents = dir_cache.get(parent_parts)
        if parents is None:
            parents = (
                _ensure_safe_dir(lib_lean_dir, parent_parts),
                _ensure_safe_dir(ir_dir, parent_parts),
            )
            dir_cache[parent_parts] = parents
        items.append(
            UnpackItem(
                mod_rel=rec.mod_rel,
                input_hash=rec.input_hash,
                art_name=rec.art_name,
                lib_parent=parents[0],
                ir_parent=parents[1],
                mod_leaf=parts[-1],
            )
        )

    if force:
        to_unpack = items
    else:
        workers = min(32, max(1, os.cpu_count() or 8), len(items))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            flags = list(pool.map(_is_module_unpacked, items))
        to_unpack = [item for item, ok in zip(items, flags) if not ok]

    skipped = len(items) - len(to_unpack)
    if not to_unpack:
        return skipped, 0

    artifacts_dir = cache_dir / "artifacts"
    payload = [
        {
            "file": str(artifacts_dir / item.art_name),
            "hash": item.input_hash,
            "base": [str(item.lib_parent), str(item.ir_parent)],
        }
        for item in to_unpack
    ]

    worker_count = max(1, jobs)
    print(
        f"[leantar] Bulk unpacking {len(to_unpack)} module(s) with {worker_count} workers "
        f"({skipped} already up to date)...",
        file=sys.stderr,
    )
    cmd = [leantar_bin, "--jobs", str(worker_count), "-f", "-x", "-j", "-"]
    leantar_env = dict(os.environ)
    leantar_env.setdefault("RUST_MIN_STACK", str(256 * 1024 * 1024))
    proc = subprocess.run(
        cmd,
        cwd=str(target_dir),
        input=json.dumps(payload, separators=(",", ":")),
        text=True,
        capture_output=True,
        env=leantar_env,
        preexec_fn=lambda: (raise_stack_limit(), raise_open_file_limit()),
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise FastCacheError(
            f"leantar bulk unpack failed (exit {proc.returncode}): {detail}"
        )

    workers = min(32, max(1, os.cpu_count() or 8), len(to_unpack))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(_clear_item_hashes, to_unpack))

    return skipped, len(to_unpack)


def _extract_archive_only_pairs(
    rev_raw_lines: Sequence[tuple[str, str]],
    artifacts_dir: Path,
) -> list[tuple[str, str]]:
    """Return unique ``(input_hash, art_name)`` pairs for archive-only ``.ltar`` entries."""
    seen_archives: set[str] = set()
    selected: list[tuple[str, str]] = []
    for input_hash, raw_line in rev_raw_lines:
        try:
            entry = json.loads(raw_line)
        except json.JSONDecodeError:
            continue
        if not isinstance(entry, list) or len(entry) != 2:
            continue
        data = entry[1]
        if not isinstance(data, str) or not LTAR_NAME_RE.fullmatch(data):
            continue
        if data in seen_archives:
            continue
        if not (artifacts_dir / data).is_file():
            continue
        seen_archives.add(data)
        selected.append((input_hash, data))
    return selected


def _module_name_to_parts(module: object) -> list[str] | None:
    if not isinstance(module, str) or not module:
        return None
    parts = module.split(".")
    for part in parts:
        if not part or part in {".", ".."} or "/" in part or "\\" in part or "\x00" in part:
            return None
    return parts


def bulk_unpack_archive_only(
    *,
    target_dir: Path,
    cache_dir: Path,
    rev_raw_lines: Sequence[tuple[str, str]],
    jobs: int,
    leantar_bin: str,
) -> tuple[int, int]:
    """Bulk-unpack archive-only caches (e.g. TauCeti R2) without a ``modules.jsonl.gz`` manifest.

    Extracts all ``.ltar`` archives into a temporary staging directory in a single
    ``leantar --jobs <N> -f -x -j -`` call, discovers each module's path from its
    extracted ``.ilean`` ``"module"`` field, and moves outputs into ``.lake/build``.
    """
    artifacts_dir = cache_dir / "artifacts"
    selected = _extract_archive_only_pairs(rev_raw_lines, artifacts_dir)
    if not selected:
        return 0, 0

    build_dir = target_dir / ".lake" / "build"
    lib_lean_dir = build_dir / "lib" / "lean"
    ir_dir = build_dir / "ir"
    _ensure_safe_dir(target_dir / ".lake", ("build", "lib", "lean"))
    _ensure_safe_dir(target_dir / ".lake", ("build", "ir"))

    worker_count = max(1, jobs)
    with tempfile.TemporaryDirectory(prefix="bulk-unpack-", dir=str(target_dir / ".lake")) as tmp:
        staging = Path(tmp)
        payload = [
            {
                "file": str(artifacts_dir / art_name),
                "hash": input_hash,
                "base": [str(staging / str(idx) / "lib"), str(staging / str(idx) / "ir")],
            }
            for idx, (input_hash, art_name) in enumerate(selected)
        ]

        print(
            f"[leantar] Bulk unpacking {len(selected)} archive(s) (ilean discovery) "
            f"with {worker_count} workers...",
            file=sys.stderr,
        )
        cmd = [leantar_bin, "--jobs", str(worker_count), "-f", "-x", "-j", "-"]
        leantar_env = dict(os.environ)
        leantar_env.setdefault("RUST_MIN_STACK", str(256 * 1024 * 1024))
        proc = subprocess.run(
            cmd,
            cwd=str(target_dir),
            input=json.dumps(payload, separators=(",", ":")),
            text=True,
            capture_output=True,
            env=leantar_env,
            preexec_fn=lambda: (raise_stack_limit(), raise_open_file_limit()),
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout).strip()
            raise FastCacheError(
                f"leantar archive-only bulk unpack failed (exit {proc.returncode}): {detail}"
            )

        discovered: list[tuple[int, str, str, list[str]]] = []
        for idx, (input_hash, art_name) in enumerate(selected):
            lib_stage = staging / str(idx) / "lib"
            if not lib_stage.is_dir() or lib_stage.is_symlink():
                continue
            ileans = [p for p in lib_stage.glob("*.ilean") if p.is_file() and not p.is_symlink()]
            if len(ileans) != 1:
                continue
            try:
                info = json.loads(ileans[0].read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            parts = _module_name_to_parts(info.get("module") if isinstance(info, dict) else None)
            if not parts:
                continue
            discovered.append((idx, input_hash, art_name, parts))

        dir_cache: dict[tuple[str, ...], tuple[Path, Path]] = {(): (lib_lean_dir, ir_dir)}
        move_tasks: list[tuple[Path, Path, Path, Path, UnpackItem]] = []
        for idx, input_hash, art_name, parts in discovered:
            parent_parts = tuple(parts[:-1])
            parents = dir_cache.get(parent_parts)
            if parents is None:
                parents = (
                    _ensure_safe_dir(lib_lean_dir, parent_parts),
                    _ensure_safe_dir(ir_dir, parent_parts),
                )
                dir_cache[parent_parts] = parents
            item = UnpackItem(
                mod_rel="/".join(parts),
                input_hash=input_hash,
                art_name=art_name,
                lib_parent=parents[0],
                ir_parent=parents[1],
                mod_leaf=parts[-1],
            )
            move_tasks.append((staging / str(idx) / "lib", staging / str(idx) / "ir", parents[0], parents[1], item))

        def _install_one(task: tuple[Path, Path, Path, Path, UnpackItem]) -> None:
            lib_stage, ir_stage, lib_parent, ir_parent, item = task
            if lib_stage.is_dir():
                for src in lib_stage.iterdir():
                    if src.is_file() and not src.is_symlink():
                        os.replace(src, lib_parent / src.name)
            if ir_stage.is_dir():
                for src in ir_stage.iterdir():
                    if src.is_file() and not src.is_symlink():
                        os.replace(src, ir_parent / src.name)
            _clear_item_hashes(item)

        if move_tasks:
            move_workers = min(32, max(1, os.cpu_count() or 8), len(move_tasks))
            with ThreadPoolExecutor(max_workers=move_workers) as pool:
                list(pool.map(_install_one, move_tasks))

    return 0, len(move_tasks)


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Fast parallel Lake artifact downloader, sharded registrar, and bulk leantar unpacker."
    )
    parser.add_argument(
        "target_dir",
        nargs="?",
        default=".",
        help="Target Lake package directory (default: current directory).",
    )
    parser.add_argument(
        "--root",
        default=None,
        help="Workspace root for lean-toolchain lookup (default: target_dir).",
    )
    parser.add_argument(
        "--packages-root",
        default=None,
        help="Shared .lake/packages directory to temporarily symlink when fetching a dependency.",
    )
    parser.add_argument(
        "--repo",
        default=None,
        help="Cache repository slug (<owner>/<repo>; default: $FORMAL_PAPERS_CACHE_REPOSITORY).",
    )
    parser.add_argument(
        "--artifact-endpoint",
        default=None,
        help="Artifact HTTP base URL (default: $PUBLIC_ARTIFACT_ENDPOINT).",
    )
    parser.add_argument(
        "--revision-endpoint",
        default=None,
        help="Revision HTTP base URL (default: $PUBLIC_REVISION_ENDPOINT).",
    )
    parser.add_argument(
        "--modules-endpoint",
        default=None,
        help="Modules manifest HTTP base URL (default: derived sibling of --revision-endpoint).",
    )
    parser.add_argument(
        "--rev",
        "--base-rev",
        dest="rev",
        default=None,
        help="Explicit 40-char git revision SHA (default: walk from HEAD).",
    )
    parser.add_argument(
        "--max-revs",
        type=int,
        default=DEFAULT_MAX_REVS,
        help=f"Maximum first-parent commits to probe from HEAD (default: {DEFAULT_MAX_REVS}).",
    )
    parser.add_argument(
        "--cache-dir",
        default=None,
        help="Override Lake cache directory (default: Lake native resolution).",
    )
    parser.add_argument(
        "--toolchain",
        default=None,
        help="Override Lean toolchain string for /tc/<escaped> revision lookup.",
    )
    parser.add_argument(
        "--platform",
        default=None,
        help="Override Lean System.Platform.target for /pt/<platform> revision lookup.",
    )
    pi_group = parser.add_mutually_exclusive_group()
    pi_group.add_argument(
        "--platform-independent",
        dest="platform_independent",
        action="store_const",
        const=True,
        default=None,
    )
    pi_group.add_argument(
        "--no-platform-independent",
        dest="platform_independent",
        action="store_const",
        const=False,
    )
    ft_group = parser.add_mutually_exclusive_group()
    ft_group.add_argument(
        "--fixed-toolchain",
        dest="fixed_toolchain",
        action="store_const",
        const=True,
        default=None,
    )
    ft_group.add_argument(
        "--no-fixed-toolchain",
        dest="fixed_toolchain",
        action="store_const",
        const=False,
    )
    parser.add_argument(
        "--parallel-downloads",
        type=int,
        default=DEFAULT_PARALLEL_DOWNLOADS,
        help=f"Parallel curl transfers (--parallel-max, default: {DEFAULT_PARALLEL_DOWNLOADS}).",
    )
    parser.add_argument(
        "--add-shards",
        type=int,
        default=DEFAULT_ADD_SHARDS,
        help=f"Parallel `lake cache add` shards (default: {DEFAULT_ADD_SHARDS}).",
    )
    parser.add_argument(
        "--unpack-jobs",
        type=int,
        default=min(64, max(4, os.cpu_count() or 8)),
        help="Parallel worker count passed to `leantar --jobs`.",
    )
    parser.add_argument(
        "--no-unpack",
        action="store_true",
        help="Download artifacts and register outputs without unpacking via leantar.",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Verify existing artifact SHA-256s, re-register outputs, and force re-unpack.",
    )
    parser.add_argument(
        "--require-modules",
        action="store_true",
        help="Fail if <rev>.jsonl.gz module manifest is unavailable (HTTP 403/404).",
    )
    parser.add_argument(
        "--lake-bin",
        default="lake",
        help="Path to lake executable (default: lake).",
    )
    parser.add_argument(
        "--leantar-bin",
        default=None,
        help="Path to leantar executable (default: <lean --print-prefix>/bin/leantar).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print machine-readable JSON summary to stdout.",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    raise_open_file_limit()
    args = parse_args(argv)
    target_dir = Path(args.target_dir).resolve()
    root_dir = Path(args.root).resolve() if args.root else target_dir
    if not target_dir.is_dir():
        raise FastCacheError(f"Target directory does not exist: {target_dir}")

    repo = validate_repo_slug(
        _env_or_arg(
            args.repo,
            ("FORMAL_PAPERS_CACHE_REPOSITORY", "TAUCETI_CACHE_REPOSITORY"),
            "--repo",
        )
    )
    artifact_ep = _env_or_arg(
        args.artifact_endpoint, ("PUBLIC_ARTIFACT_ENDPOINT",), "--artifact-endpoint"
    ).rstrip("/")
    revision_ep = _env_or_arg(
        args.revision_endpoint, ("PUBLIC_REVISION_ENDPOINT",), "--revision-endpoint"
    ).rstrip("/")
    modules_ep = derive_modules_endpoint(revision_ep, args.modules_endpoint)

    explicit_rev = (
        args.rev if args.rev is not None else (os.environ.get("LAKE_CACHE_BASE_REV") or None)
    )
    if explicit_rev is not None and not explicit_rev.strip():
        explicit_rev = None

    scope = resolve_scope_metadata(
        work_dir=target_dir,
        root=root_dir,
        platform_independent_override=args.platform_independent,
        fixed_toolchain_override=args.fixed_toolchain,
        explicit_platform=args.platform,
        explicit_toolchain=args.toolchain,
    )
    toolchain = scope.toolchain
    if toolchain is None:
        try:
            toolchain = read_toolchain(target_dir, root_dir)
        except CacheError:
            toolchain = None

    cache_dir = discover_lake_cache_dir(
        explicit=args.cache_dir, toolchain=toolchain, work_dir=target_dir
    )
    if cache_dir == (target_dir / ".lake" / "cache").resolve() and args.cache_dir:
        raise FastCacheError(
            f"Refusing cache directory identical to target .lake/cache: {cache_dir}"
        )

    temp_pkg_link: Path | None = None
    created_lake_dir = False
    if args.packages_root:
        pkg_root = Path(args.packages_root).resolve()
        target_pkg_link = target_dir / ".lake" / "packages"
        if (
            pkg_root.is_dir()
            and target_dir != root_dir
            and not target_pkg_link.exists()
            and not target_pkg_link.is_symlink()
        ):
            created_lake_dir = not (target_dir / ".lake").exists()
            (target_dir / ".lake").mkdir(parents=True, exist_ok=True)
            target_pkg_link.symlink_to(pkg_root)
            temp_pkg_link = target_pkg_link

    try:
        revs = list_candidate_revs(target_dir, explicit_rev, args.max_revs)
        matched_rev, rev_bytes, mod_bytes = fetch_revision_and_modules(
            revs=revs,
            repo=repo,
            scope=scope,
            revision_endpoint=revision_ep,
            modules_endpoint=modules_ep,
        )
        version, rev_raw_lines, local_rels_by_hash = parse_revision_manifest(
            rev_bytes, matched_rev
        )

        if mod_bytes is None and args.require_modules:
            raise FastCacheError(
                f"Module manifest {matched_rev}.jsonl.gz not found and --require-modules was set."
            )

        mod_records: list[ModuleRecord] = []
        expected_sha256: dict[str, str] = {}
        if mod_bytes is not None:
            mod_records, expected_sha256 = parse_module_manifest(
                mod_bytes, matched_rev, version, rev_raw_lines
            )

        cached_arts, downloaded_arts = download_missing_artifacts(
            artifact_endpoint=artifact_ep,
            repo=repo,
            artifacts_dir=cache_dir / "artifacts",
            local_rels_by_hash=local_rels_by_hash,
            expected_sha256=expected_sha256,
            parallel_downloads=args.parallel_downloads,
            force=args.force,
        )

        registered_cached, registered_added = register_outputs_sharded(
            target_dir=target_dir,
            cache_dir=cache_dir,
            repo=repo,
            artifact_endpoint=artifact_ep,
            revision_endpoint=revision_ep,
            outputs_version=version,
            rev_raw_lines=rev_raw_lines,
            shards=args.add_shards,
            lake_bin=args.lake_bin,
            force=args.force,
        )

        unpacked_skipped = 0
        unpacked_count = 0
        used_bulk_unpack = False
        if not args.no_unpack:
            if mod_records:
                leantar_bin = find_leantar_bin(target_dir, args.leantar_bin)
                unpacked_skipped, unpacked_count = bulk_unpack_modules(
                    target_dir=target_dir,
                    cache_dir=cache_dir,
                    records=mod_records,
                    jobs=args.unpack_jobs,
                    leantar_bin=leantar_bin,
                    force=args.force,
                )
                used_bulk_unpack = True
            elif rev_raw_lines:
                leantar_bin = find_leantar_bin(target_dir, args.leantar_bin)
                unpacked_skipped, unpacked_count = bulk_unpack_archive_only(
                    target_dir=target_dir,
                    cache_dir=cache_dir,
                    rev_raw_lines=rev_raw_lines,
                    jobs=args.unpack_jobs,
                    leantar_bin=leantar_bin,
                )
                used_bulk_unpack = unpacked_count > 0
    finally:
        if temp_pkg_link is not None and temp_pkg_link.is_symlink():
            temp_pkg_link.unlink(missing_ok=True)
            if created_lake_dir:
                try:
                    (target_dir / ".lake").rmdir()
                except OSError:
                    pass

    summary = {
        "target_dir": str(target_dir),
        "repo": repo,
        "rev": matched_rev,
        "cache_dir": str(cache_dir),
        "mapping_count": len(rev_raw_lines),
        "artifacts_cached": cached_arts,
        "artifacts_downloaded": downloaded_arts,
        "outputs_cached": registered_cached,
        "outputs_registered": registered_added,
        "module_manifest_found": mod_bytes is not None,
        "bulk_unpack_used": used_bulk_unpack,
        "modules_total": len(mod_records),
        "modules_skipped": unpacked_skipped,
        "modules_unpacked": unpacked_count,
    }
    unpack_note = (
        f", unpacked {unpacked_count} modules ({unpacked_skipped} up to date)"
        if used_bulk_unpack
        else " (no modules manifest; skipped bulk unpack)"
    )
    print(
        f"[{repo} @ {matched_rev[:12]}] artifacts: {downloaded_arts} downloaded / "
        f"{cached_arts} cached; outputs: {registered_added} added / "
        f"{registered_cached} cached{unpack_note}",
        file=sys.stderr,
    )
    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CacheError as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(1)
