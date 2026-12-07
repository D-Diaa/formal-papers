/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Init.System.IO

/-!
# `cache`: unified FormalPapers cache fetcher (`lake exe cache get`)

Updates `Mathlib` (`lake exe mathlib/cache get`), `TauCeti` (public R2), and FormalPapers /
`PaperLib` (`formal-papers-cache` on GCS) via `scripts/fetch_lake_cache.sh` and
`scripts/lake_cache_fast_get.py`.
-/

/-- Walk upward from `dir` looking for `(rootDir, fetch_lake_cache.sh)` in the workspace
or its `PaperLib` / `FormalPapers` dependency package. -/
private partial def findRootAndFetchScript? (dir : System.FilePath) :
    IO (Option (System.FilePath × System.FilePath)) := do
  let localScript := dir / "scripts" / "fetch_lake_cache.sh"
  if ← localScript.pathExists then
    return some (dir, localScript)
  for pkgName in ["PaperLib", "FormalPapers", "formal-papers"] do
    let depScript := dir / ".lake" / "packages" / pkgName / "scripts" / "fetch_lake_cache.sh"
    if ← depScript.pathExists then
      return some (dir, depScript)
  match dir.parent with
  | some parent =>
    if parent == dir then return none else findRootAndFetchScript? parent
  | none => return none

private def usage : String :=
  "Usage: lake exe cache <get|get!> [--lazy | --strict] [fetch_lake_cache.sh options...]\n\n" ++
  "Fetches prebuilt Lake caches for Mathlib, TauCeti, and FormalPapers / PaperLib.\n" ++
  "  --lazy    Skip bulk unpack; Lake unpacks only the .olean files required at build time.\n" ++
  "  --strict  Bulk-unpack all cache layers (Mathlib, TauCeti, PaperLib) upfront and fail on miss.\n" ++
  "Use `lake exe mathlib/cache <cmd>` for Mathlib-specific cache subcommands."

private def runFetch (extraArgs : List String) : IO UInt32 := do
  let cwd ← IO.currentDir
  let some (rootDir, scriptPath) ← findRootAndFetchScript? cwd
    | IO.eprintln "cache: could not locate `scripts/fetch_lake_cache.sh` from current directory."
      return 1
  let child ← IO.Process.spawn {
    cmd := "bash"
    args := #[scriptPath.toString, "--root", rootDir.toString] ++ extraArgs.toArray
  }
  child.wait

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] | ["help"] =>
    IO.println usage
    return 0
  | "get" :: rest =>
    runFetch rest
  | "get!" :: rest =>
    runFetch ("--force" :: rest)
  | cmd :: _ =>
    IO.eprintln s!"cache: unknown subcommand `{cmd}`"
    IO.eprintln usage
    return 2
