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

"""Unit and local-HTTP end-to-end tests for Lake GCS cache publishing and fast fetch."""

from __future__ import annotations

import gzip
import http.server
import json
import os
from pathlib import Path
import shutil
import socketserver
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import lake_cache_common as common  # noqa: E402
import lake_cache_fast_get as fast_get  # noqa: E402


def _make_executable(path: Path, content: str) -> None:
    path.write_text(content, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


class _FakeGcsHttpHandler(http.server.BaseHTTPRequestHandler):
    """Serve files under ``server.root_dir`` and return 403 on missing keys like GCS."""

    def do_GET(self) -> None:  # noqa: N802
        root_dir: Path = self.server.root_dir  # type: ignore[attr-defined]
        rel = self.path.split("?", 1)[0].lstrip("/")
        if rel.startswith("formal-papers-cache/"):
            rel = rel[len("formal-papers-cache/") :]
        target = (root_dir / rel).resolve()
        try:
            target.relative_to(root_dir.resolve())
        except ValueError:
            self.send_response(403)
            self.end_headers()
            return
        if not target.is_file():
            self.send_response(403)
            self.end_headers()
            return
        data = target.read_bytes()
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, format: str, *args: object) -> None:
        return


class _ThreadingHttpServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True




class FastCacheUnitTests(unittest.TestCase):
    def test_parse_module_manifest_validation(self) -> None:
        h_in = "aaaa1111aaaa1111"
        art = "1111111111111111.ltar"
        digest = "0" * 64
        rev_raw = [(h_in, json.dumps([h_in, art]))]

        ok_payload = gzip.compress(
            (
                json.dumps({"schema": "formal-papers.modules.v1", "outputsVersion": "2026-03-17"})
                + "\n"
                + json.dumps(["PaperLib/Basic", h_in, art, digest])
                + "\n"
            ).encode("utf-8")
        )
        records, art_sha = fast_get.parse_module_manifest(ok_payload, "d" * 40, "2026-03-17", rev_raw)
        self.assertEqual(len(records), 1)
        self.assertEqual(art_sha, {art: digest})

        bad_art_payload = gzip.compress(
            (
                json.dumps({"schema": "formal-papers.modules.v1", "outputsVersion": "2026-03-17"})
                + "\n"
                + json.dumps(["PaperLib/Basic", h_in, "2222222222222222.ltar", digest])
                + "\n"
            ).encode("utf-8")
        )
        with self.assertRaisesRegex(fast_get.FastCacheError, "artifact mismatch"):
            fast_get.parse_module_manifest(bad_art_payload, "d" * 40, "2026-03-17", rev_raw)

    def test_bulk_unpack_rejects_symlinked_build_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            outside = root / "outside"
            outside.mkdir()
            lib_lean = root / "pkg" / ".lake" / "build" / "lib"
            lib_lean.mkdir(parents=True)
            (lib_lean / "lean").symlink_to(outside)
            rec = fast_get.ModuleRecord("PaperLib/Basic", "a" * 16, "1" * 16 + ".ltar", "0" * 64)
            with self.assertRaisesRegex(fast_get.FastCacheError, "symlinked"):
                fast_get.bulk_unpack_modules(
                    target_dir=root / "pkg",
                    cache_dir=root / "cache",
                    records=[rec],
                    jobs=1,
                    leantar_bin="/bin/true",
                    force=False,
                )


class FetchLakeCacheScriptTests(unittest.TestCase):
    def _make_python_interceptor(
        self, bin_dir: Path, calls_log: Path, *, bulk_unpack_used: bool
    ) -> None:
        _make_executable(
            bin_dir / "python3",
            f"#!{sys.executable}\n"
            "import json, os, sys\n"
            "if len(sys.argv) > 1 and sys.argv[1].endswith('lake_cache_fast_get.py'):\n"
            "    args = sys.argv[2:]\n"
            "    def opt(flag):\n"
            "        return args[args.index(flag) + 1] if flag in args else None\n"
            "    rec = {\n"
            "        'target': os.path.abspath(args[0]),\n"
            "        'repo': opt('--repo'),\n"
            "        'artifact_ep': opt('--artifact-endpoint'),\n"
            "        'revision_ep': opt('--revision-endpoint'),\n"
            "        'modules_ep': opt('--modules-endpoint'),\n"
            "        'cache_dir': opt('--cache-dir'),\n"
            "        'packages_root': opt('--packages-root'),\n"
            "        'no_unpack': '--no-unpack' in args,\n"
            "    }\n"
            f"    with open({str(calls_log)!r}, 'a', encoding='utf-8') as f:\n"
            "        f.write(json.dumps(rec) + '\\n')\n"
            f"    print(json.dumps({{'bulk_unpack_used': {bulk_unpack_used!r}}}))\n"
            "    raise SystemExit(0)\n"
            f"os.execv({sys.executable!r}, [{sys.executable!r}, *sys.argv[1:]])\n",
        )

    def test_fetch_routes_to_fast_get_and_skips_bogus_root_in_downstream_work(self) -> None:
        fetch_sh = REPO_ROOT / "scripts" / "fetch_lake_cache.sh"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "work-pkg"
            tauceti_dir = work / ".lake" / "packages" / "TauCeti"
            paperlib_dir = work / ".lake" / "packages" / "PaperLib"
            tauceti_dir.mkdir(parents=True)
            paperlib_dir.mkdir(parents=True)
            (work / ".lake" / "packages" / "mathlib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "arxiv-2501-00102"\n', encoding="utf-8")

            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            calls_log = Path(tmp) / "fast_calls.jsonl"
            self._make_python_interceptor(bin_dir, calls_log, bulk_unpack_used=True)
            _make_executable(bin_dir / "lake", "#!/usr/bin/env bash\nexit 0\n")

            cache_dir = Path(tmp) / "lake_store"
            env_file = Path(tmp) / "env.sh"
            gh_env = Path(tmp) / "gh_env"
            gh_env.write_text("", encoding="utf-8")
            env = {**os.environ, "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}", "GITHUB_ENV": str(gh_env)}
            proc = subprocess.run(
                [
                    "bash", str(fetch_sh), "--root", str(work), "--cache-dir", str(cache_dir),
                    "--skip-mathlib", "--env-file", str(env_file),
                ],
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

            calls = [json.loads(ln) for ln in calls_log.read_text(encoding="utf-8").splitlines()]
            # Downstream work pkg has PaperLib dep -> fetches TauCeti and PaperLib, skips work root.
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[0]["repo"], "TauCetiProject/TauCeti")
            self.assertEqual(calls[0]["artifact_ep"], "https://cache.taucetiproject.org/artifacts")
            self.assertEqual(calls[0]["modules_ep"], "https://cache.taucetiproject.org/modules")
            self.assertEqual(calls[1]["target"], str(paperlib_dir.resolve()))
            self.assertEqual(calls[1]["repo"], "google-deepmind/formal-papers")
            self.assertTrue(calls[1]["no_unpack"])
            self.assertEqual(
                calls[1]["revision_ep"], "https://storage.googleapis.com/formal-papers-cache/revisions"
            )
            # When bulk leantar unpack ran, LAKE_ARTIFACT_CACHE=true must be omitted.
            gh_text = gh_env.read_text(encoding="utf-8")
            env_text = env_file.read_text(encoding="utf-8")
            self.assertNotIn("LAKE_ARTIFACT_CACHE=true", gh_text)
            self.assertNotIn("LAKE_ARTIFACT_CACHE=true", env_text)
            self.assertIn("LAKE_RESTORE_ARTIFACTS=true", gh_text)
            self.assertIn("LAKE_RESTORE_ARTIFACTS=true", env_text)

            # Without bulk unpack (modules unavailable), LAKE_ARTIFACT_CACHE=true is emitted.
            calls_log.unlink()
            gh_env.write_text("", encoding="utf-8")
            self._make_python_interceptor(bin_dir, calls_log, bulk_unpack_used=False)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")
            clean_env = {k: v for k, v in env.items() if k != "LAKE_CACHE_DIR"}
            proc_nounpack = subprocess.run(
                ["bash", str(fetch_sh), "--root", str(work), "--skip-mathlib", "--env-file", str(env_file)],
                env=clean_env,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc_nounpack.returncode, 0, proc_nounpack.stderr + proc_nounpack.stdout)
            nounpack_calls = [json.loads(ln) for ln in calls_log.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(nounpack_calls), 3)
            self.assertTrue(nounpack_calls[1]["no_unpack"])
            self.assertFalse(nounpack_calls[2]["no_unpack"])
            self.assertTrue(all(c["cache_dir"] is None for c in nounpack_calls))
            self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))
            self.assertIn("LAKE_ARTIFACT_CACHE=true", env_file.read_text(encoding="utf-8"))

    def test_fetch_calls_qualified_mathlib_cache_and_force_flag(self) -> None:
        fetch_sh = REPO_ROOT / "scripts" / "fetch_lake_cache.sh"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "workspace"
            (root / ".lake" / "packages" / "mathlib").mkdir(parents=True)
            (root / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (root / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")

            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            lake_log = Path(tmp) / "lake_calls.log"
            _make_executable(
                bin_dir / "lake",
                f'#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> {str(lake_log)!r}\nexit 0\n',
            )
            env = {"PATH": f"{bin_dir}:/usr/bin:/bin", "HOME": str(tmp)}
            for extra in ([], ["--force-mathlib"]):
                proc = subprocess.run(
                    [
                        "bash", str(fetch_sh), "--root", str(root),
                        "--skip-tauceti", "--skip-formal-papers", *extra,
                    ],
                    env=env,
                    text=True,
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

            self.assertEqual(
                lake_log.read_text(encoding="utf-8").splitlines(),
                ["exe mathlib/cache get", "exe mathlib/cache get!"],
            )

    def test_fetch_lazy_and_strict_modes(self) -> None:
        fetch_sh = REPO_ROOT / "scripts" / "fetch_lake_cache.sh"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "workspace"
            (work / ".lake" / "packages" / "TauCeti").mkdir(parents=True)
            (work / ".lake" / "packages" / "PaperLib").mkdir(parents=True)
            (work / "lakefile.toml").write_text('name = "FormalPapers"\n', encoding="utf-8")

            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            calls_log = Path(tmp) / "fast_calls.jsonl"
            _make_executable(bin_dir / "lake", "#!/usr/bin/env bash\nexit 0\n")
            gh_env = Path(tmp) / "gh_env"
            env = {
                "PATH": f"{bin_dir}:/usr/bin:/bin",
                "HOME": str(tmp),
                "GITHUB_ENV": str(gh_env),
            }

            # --lazy: passes --no-unpack to every layer and enables LAKE_ARTIFACT_CACHE=true.
            self._make_python_interceptor(bin_dir, calls_log, bulk_unpack_used=False)
            gh_env.write_text("", encoding="utf-8")
            proc_lazy = subprocess.run(
                ["bash", str(fetch_sh), "--root", str(work), "--skip-mathlib", "--lazy"],
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc_lazy.returncode, 0, proc_lazy.stderr + proc_lazy.stdout)
            lazy_calls = [json.loads(ln) for ln in calls_log.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(lazy_calls), 3)
            self.assertTrue(all(c["no_unpack"] for c in lazy_calls))
            self.assertIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

            # --strict: bulk-unpacks all layers (no --no-unpack on any layer, including deps).
            calls_log.unlink()
            gh_env.write_text("", encoding="utf-8")
            self._make_python_interceptor(bin_dir, calls_log, bulk_unpack_used=True)
            proc_strict = subprocess.run(
                ["bash", str(fetch_sh), "--root", str(work), "--skip-mathlib", "--strict"],
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc_strict.returncode, 0, proc_strict.stderr + proc_strict.stdout)
            strict_calls = [json.loads(ln) for ln in calls_log.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(strict_calls), 3)
            self.assertTrue(all(not c["no_unpack"] for c in strict_calls))
            self.assertNotIn("LAKE_ARTIFACT_CACHE=true", gh_env.read_text(encoding="utf-8"))

    def test_bulk_unpack_archive_only_discovers_module_from_ilean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "TauCeti"
            cache_dir = Path(tmp) / "cache"
            (target / ".lake").mkdir(parents=True)
            (cache_dir / "artifacts").mkdir(parents=True)
            art_name = "0123456789abcdef.ltar"
            (cache_dir / "artifacts" / art_name).write_bytes(b"fake-ltar")

            fake_leantar = Path(tmp) / "fake_leantar.py"
            _make_executable(
                fake_leantar,
                f"#!{sys.executable}\n"
                "import json, pathlib, sys\n"
                "items = json.loads(sys.stdin.read())\n"
                "for item in items:\n"
                "    lib_dir = pathlib.Path(item['base'][0])\n"
                "    ir_dir = pathlib.Path(item['base'][1])\n"
                "    lib_dir.mkdir(parents=True, exist_ok=True)\n"
                "    ir_dir.mkdir(parents=True, exist_ok=True)\n"
                "    (lib_dir / 'Foo.ilean').write_text(json.dumps({'version': 5, 'module': 'TauCeti.Algebra.Foo'}))\n"
                "    (lib_dir / 'Foo.olean').write_bytes(b'olean')\n"
                "    (lib_dir / 'Foo.trace').write_text(json.dumps({'depHash': item['hash']}))\n"
                "    (ir_dir / 'Foo.c').write_text('/* c */')\n",
            )

            input_hash = "fedcba9876543210"
            rev_raw_lines = [(input_hash, json.dumps([input_hash, art_name]))]
            skipped, unpacked = fast_get.bulk_unpack_archive_only(
                target_dir=target,
                cache_dir=cache_dir,
                rev_raw_lines=rev_raw_lines,
                jobs=2,
                leantar_bin=str(fake_leantar),
            )
            self.assertEqual((skipped, unpacked), (0, 1))
            self.assertTrue((target / ".lake/build/lib/lean/TauCeti/Algebra/Foo.olean").is_file())
            self.assertTrue((target / ".lake/build/lib/lean/TauCeti/Algebra/Foo.ilean").is_file())
            self.assertTrue((target / ".lake/build/ir/TauCeti/Algebra/Foo.c").is_file())


if __name__ == "__main__":
    unittest.main()
