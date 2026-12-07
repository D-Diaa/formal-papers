#!/usr/bin/env bash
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

# Fetch Lake artifact caches for Mathlib, TauCeti, and PaperLib / FormalPapers.
#
# Uses:
#   - `lake exe mathlib/cache get` (Mathlib4 olean cache)
#   - `scripts/lake_cache_fast_get.py` (500-way parallel curl + 16-shard `lake cache add`
#     + single-process `leantar` bulk unpack when `modules/<rev>.jsonl.gz` exists)
set -euo pipefail

export PATH="${HOME}/.elan/bin:${HOME}/.local/bin:${PATH}"

# Parallel curl/leantar cache operations can exceed default 1024-fd soft limits.
FD_HARD="$(ulimit -Hn 2>/dev/null || echo 1024)"
FD_WANT=65536
if [[ "$FD_HARD" != "unlimited" && "$FD_HARD" -lt "$FD_WANT" ]]; then
  FD_WANT="$FD_HARD"
fi
ulimit -Sn "$FD_WANT" 2>/dev/null || true

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DEFAULT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
ROOT_DIR="$DEFAULT_ROOT"
CACHE_DIR="${LAKE_CACHE_DIR:-}"
CUSTOM_CACHE_DIR=0
GCS_BUCKET="${FORMAL_PAPERS_CACHE_BUCKET:-formal-papers-cache}"
ROOT_REPO="${FORMAL_PAPERS_CACHE_REPOSITORY:-google-deepmind/formal-papers}"
EXPLICIT_REPO=0
if [[ -n "${FORMAL_PAPERS_CACHE_REPOSITORY:-}" ]]; then
  EXPLICIT_REPO=1
fi
TAUCETI_REPO="TauCetiProject/TauCeti"
ENV_FILE=""
SKIP_MATHLIB=0
FORCE_MATHLIB=0
FORCE_FAST=0
NO_UNPACK=0
UNPACK_DEPS=0
REQUIRE_MODULES=0
PARALLEL_DOWNLOADS="${FORMAL_PAPERS_CACHE_PARALLEL_DOWNLOADS:-500}"
ADD_SHARDS="${FORMAL_PAPERS_CACHE_ADD_SHARDS:-16}"
UNPACK_JOBS="${FORMAL_PAPERS_CACHE_UNPACK_JOBS:-}"
SKIP_TAUCETI="${FORMAL_PAPERS_SKIP_TAUCETI_R2:-0}"
SKIP_FORMAL_PAPERS="${FORMAL_PAPERS_SKIP_CACHE:-0}"
STRICT=0

usage() {
  cat <<'EOF'
Usage: fetch_lake_cache.sh [options]

Options:
  --root DIR              Package root (default: parent of scripts/)
  --cache-dir DIR         Override LAKE_CACHE_DIR (default: Lake's native cache dir)
  --bucket NAME           GCS bucket name or gs:// URI (default: formal-papers-cache)
  --repo OWNER/REPO       Cache repo slug (default: google-deepmind/formal-papers)
  --env-file PATH         Write `export LAKE_*=...` lines when any cache fetches cleanly
  --skip-mathlib          Skip `lake exe mathlib/cache get`
  --force-mathlib         Force re-download via `lake exe mathlib/cache get!`
  --force                 Force re-verification and bulk re-unpack across all layers
  --lazy                  Lazy mode: skip bulk unpack; Lake unpacks required oleans at build time
  --strict                Strict mode: bulk-unpack all layers (Mathlib, TauCeti, PaperLib) and fail on cache miss
  --no-unpack             Alias for --lazy
  --unpack-deps           Also bulk-unpack PaperLib when fetched as a dependency (implied by --strict)
  --require-modules       Fail if a GCS layer is missing modules/<rev>.jsonl.gz
  --parallel-downloads N  Parallel curl transfers (default: 500)
  --add-shards N          Parallel `lake cache add` shards (default: 16)
  --unpack-jobs N         Worker count passed to `leantar --jobs`
  --skip-tauceti          Skip TauCeti R2 cache download
  --skip-formal-papers    Skip PaperLib / Formal Papers GCS cache download
  -h, --help              Show this help
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root) ROOT_DIR="$2"; shift 2 ;;
    --cache-dir) CACHE_DIR="$2"; CUSTOM_CACHE_DIR=1; shift 2 ;;
    --bucket) GCS_BUCKET="$2"; shift 2 ;;
    --repo) ROOT_REPO="$2"; EXPLICIT_REPO=1; shift 2 ;;
    --env-file) ENV_FILE="$2"; shift 2 ;;
    --skip-mathlib) SKIP_MATHLIB=1; shift ;;
    --force-mathlib) FORCE_MATHLIB=1; shift ;;
    --force) FORCE_MATHLIB=1; FORCE_FAST=1; shift ;;
    --lazy|--no-unpack) NO_UNPACK=1; shift ;;
    --unpack-deps) UNPACK_DEPS=1; shift ;;
    --require-modules) REQUIRE_MODULES=1; shift ;;
    --parallel-downloads) PARALLEL_DOWNLOADS="$2"; shift 2 ;;
    --add-shards) ADD_SHARDS="$2"; shift 2 ;;
    --unpack-jobs) UNPACK_JOBS="$2"; shift 2 ;;
    --skip-tauceti) SKIP_TAUCETI=1; shift ;;
    --skip-formal-papers) SKIP_FORMAL_PAPERS=1; shift ;;
    --strict) STRICT=1; NO_UNPACK=0; UNPACK_DEPS=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "error: unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

ROOT_DIR="$(cd "$ROOT_DIR" && pwd)"
if [[ ! -f "$ROOT_DIR/lakefile.toml" && ! -f "$ROOT_DIR/lakefile.lean" ]]; then
  echo "error: no lakefile.toml or lakefile.lean found in $ROOT_DIR." >&2
  exit 1
fi
if [[ -n "$CACHE_DIR" ]]; then
  mkdir -p "$CACHE_DIR"
  CACHE_DIR="$(cd "$CACHE_DIR" && pwd)"
fi

GCS_BUCKET="${GCS_BUCKET#gs://}"; GCS_BUCKET="${GCS_BUCKET%/}"
GCS_BASE="https://storage.googleapis.com/$GCS_BUCKET"
TAUCETI_BASE="https://cache.taucetiproject.org"

warn_or_fail() {
  local msg="$1"
  if [[ "$STRICT" -eq 1 ]]; then
    echo "error: $msg" >&2
    exit 1
  fi
  echo "warning: $msg" >&2
}

CACHE_HIT_ANY=0
UNPACKED_ANY=0

run_layer_fetch() {
  local target_dir="$1" repo_slug="$2" base_url="$3" base_rev="$4" allow_require_modules="$5" layer_no_unpack="${6:-0}"
  [[ -d "$target_dir" ]] || return 1

  # Avoid target_dir/.lake/cache as external store dir.
  local eff_cache="$CACHE_DIR"
  if [[ -n "$eff_cache" && "$eff_cache" == "$target_dir/.lake/cache" ]]; then
    eff_cache="$ROOT_DIR/.lake/cache-store"
    mkdir -p "$eff_cache"
  fi

  local step_json rc=0
  step_json="$(mktemp "${TMPDIR:-/tmp}/fetch-lake-fast.XXXXXX")"
  local cmd=(
    python3 "$SCRIPT_DIR/lake_cache_fast_get.py"
    "$target_dir"
    --root "$ROOT_DIR"
    --repo "$repo_slug"
    --artifact-endpoint "$base_url/artifacts"
    --revision-endpoint "$base_url/revisions"
    --modules-endpoint "$base_url/modules"
    --parallel-downloads "$PARALLEL_DOWNLOADS"
    --add-shards "$ADD_SHARDS"
    --json
  )
  if [[ -d "$PACKAGES_DIR" ]]; then
    cmd+=(--packages-root "$PACKAGES_DIR")
  fi
  if [[ -n "$eff_cache" ]]; then
    cmd+=(--cache-dir "$eff_cache")
  fi
  if [[ -n "$base_rev" ]]; then
    cmd+=(--rev "$base_rev")
  fi
  if [[ -n "$UNPACK_JOBS" ]]; then
    cmd+=(--unpack-jobs "$UNPACK_JOBS")
  fi
  if [[ "$FORCE_FAST" -eq 1 ]]; then
    cmd+=(--force)
  fi
  if [[ "$NO_UNPACK" -eq 1 || "$layer_no_unpack" -eq 1 ]]; then
    cmd+=(--no-unpack)
  fi
  if [[ "$REQUIRE_MODULES" -eq 1 && "$allow_require_modules" -eq 1 ]]; then
    cmd+=(--require-modules)
  fi

  (
    if [[ -n "$eff_cache" ]]; then
      export LAKE_CACHE_DIR="$eff_cache"
    else
      unset LAKE_CACHE_DIR || true
    fi
    "${cmd[@]}" > "$step_json"
  ) || rc=$?

  if [[ "$rc" -ne 0 ]]; then
    rm -f "$step_json"
    return 1
  fi

  CACHE_HIT_ANY=1
  if python3 - "$step_json" <<'PY' 2>/dev/null
import json, sys
data = json.load(open(sys.argv[1], encoding="utf-8"))
sys.exit(0 if data.get("bulk_unpack_used") else 1)
PY
  then
    UNPACKED_ANY=1
  fi
  rm -f "$step_json"
  return 0
}

if [[ "$SKIP_MATHLIB" != "1" ]] \
   && { [[ ! -f "$ROOT_DIR/lake-manifest.json" ]] || grep -q '"mathlib"' "$ROOT_DIR/lake-manifest.json" 2>/dev/null; }; then
  echo "Fetching Mathlib cache in $ROOT_DIR..."
  if ! (
    cd "$ROOT_DIR"
    export MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}"
    if [[ "$FORCE_MATHLIB" -eq 1 ]]; then
      lake exe mathlib/cache get!
    else
      lake exe mathlib/cache get || lake exe mathlib/cache get!
    fi
  ); then
    warn_or_fail "Mathlib cache fetch failed in $ROOT_DIR"
  fi
fi

PACKAGES_DIR="$ROOT_DIR/.lake/packages"
if [[ ! -d "$PACKAGES_DIR/TauCeti" ]] && command -v lake >/dev/null 2>&1; then
  (cd "$ROOT_DIR" && lake resolve-deps) || true
fi

if [[ "$SKIP_TAUCETI" != "1" && -d "$PACKAGES_DIR/TauCeti" ]]; then
  rev="$(git -C "$PACKAGES_DIR/TauCeti" rev-parse HEAD 2>/dev/null || true)"
  echo "Fetching TauCeti cache ($TAUCETI_REPO ${rev:0:12})..."
  run_layer_fetch "$PACKAGES_DIR/TauCeti" "$TAUCETI_REPO" "$TAUCETI_BASE" "$rev" 0 \
    || warn_or_fail "TauCeti cache miss ($TAUCETI_REPO); falling back to source build."
fi

if [[ "$SKIP_FORMAL_PAPERS" != "1" ]]; then
  found_paperlib_dep=0
  for cand in "$PACKAGES_DIR/PaperLib" "$PACKAGES_DIR/FormalPapers" "$PACKAGES_DIR/formal-papers"; do
    if [[ -d "$cand" && "$cand" != "$ROOT_DIR" ]]; then
      found_paperlib_dep=1
      rev="$(git -C "$cand" rev-parse HEAD 2>/dev/null || true)"
      echo "Fetching PaperLib dependency cache ($ROOT_REPO ${rev:0:12})..."
      dep_no_unpack=1
      if [[ "$UNPACK_DEPS" -eq 1 ]]; then
        dep_no_unpack=0
      fi
      run_layer_fetch "$cand" "$ROOT_REPO" "$GCS_BASE" "$rev" 1 "$dep_no_unpack" \
        || warn_or_fail "PaperLib dependency cache miss for $cand ($ROOT_REPO)."
      break
    fi
  done

  fetch_root_gcs=0
  if [[ "$found_paperlib_dep" -eq 0 || "$EXPLICIT_REPO" -eq 1 || "$ROOT_DIR" == "$DEFAULT_ROOT" ]]; then
    fetch_root_gcs=1
  elif grep -Eq '^[[:space:]]*name[[:space:]]*=[[:space:]]*"FormalPapers"' "$ROOT_DIR/lakefile.toml" 2>/dev/null; then
    fetch_root_gcs=1
  fi

  if [[ "$fetch_root_gcs" -eq 1 ]]; then
    echo "Fetching $ROOT_DIR cache ($ROOT_REPO) from $GCS_BASE/revisions..."
    run_layer_fetch "$ROOT_DIR" "$ROOT_REPO" "$GCS_BASE" "" 1 \
      || warn_or_fail "GCS cache miss for $ROOT_DIR ($ROOT_REPO); falling back to source build."
  fi
fi

if [[ "$CACHE_HIT_ANY" -eq 1 ]]; then
  # Only enable LAKE_ARTIFACT_CACHE=true when bulk leantar unpack did not populate
  # .lake/build directly; otherwise Lake re-unpacks/copies artifacts during builds.
  if [[ -n "$ENV_FILE" ]]; then
    {
      [[ -n "$CACHE_DIR" ]] && echo "export LAKE_CACHE_DIR=$(printf '%q' "$CACHE_DIR")"
      [[ "$UNPACKED_ANY" -eq 0 ]] && echo "export LAKE_ARTIFACT_CACHE=true"
      echo "export LAKE_RESTORE_ARTIFACTS=true"
    } > "$ENV_FILE"
  fi
  if [[ -n "${GITHUB_ENV:-}" ]]; then
    {
      [[ -n "$CACHE_DIR" ]] && echo "LAKE_CACHE_DIR=$CACHE_DIR"
      [[ "$UNPACKED_ANY" -eq 0 ]] && echo "LAKE_ARTIFACT_CACHE=true"
      echo "LAKE_RESTORE_ARTIFACTS=true"
    } >> "$GITHUB_ENV"
  elif [[ "$CUSTOM_CACHE_DIR" -eq 1 && -n "$CACHE_DIR" && -z "$ENV_FILE" && "$UNPACKED_ANY" -eq 0 && "${LAKE_ARTIFACT_CACHE:-}" != "true" ]]; then
    echo "Note: custom --cache-dir used; build with LAKE_CACHE_DIR=$CACHE_DIR lake build"
  fi
fi
