/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardyPotential

/-!
# Compatibility Forwarding Shim: Hardy–Leray Inverse-Square Potential

Legacy import path forwarding to `PaperLib.Analysis.HarmonicAnalysis.HardyPotential`.
New code should import `PaperLib.Analysis.HarmonicAnalysis.HardyPotential` directly.
-/

public section

namespace InnerProductSpace

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility forwarding witness re-exporting
`PaperLib.Analysis.HarmonicAnalysis.HardyPotential`. -/
noncomputable abbrev hardyPotentialCompatShim := @InnerProductSpace.hardyCriticalConstant

end InnerProductSpace
