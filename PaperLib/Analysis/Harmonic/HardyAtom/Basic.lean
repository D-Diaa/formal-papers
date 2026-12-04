/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardyAtom.Basic

/-!
# Compatibility Forwarding Shim: Real-Variable Hardy Atoms

Legacy import path forwarding to `PaperLib.Analysis.HarmonicAnalysis.HardyAtom.Basic`.
New code should import `PaperLib.Analysis.HarmonicAnalysis.HardyAtom.Basic` directly.
-/

public section

namespace MeasureTheory

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility forwarding witness re-exporting
`PaperLib.Analysis.HarmonicAnalysis.HardyAtom.Basic`. -/
abbrev hardyAtomBasicCompatShim := @MeasureTheory.IsHardyAtomOn

end MeasureTheory
