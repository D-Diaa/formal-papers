/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PoissonGradient

/-!
# Compatibility Forwarding Shim: Interior Poisson Gradient Estimates

Backward-compatible forwarding shim (since 2026-11-23; retain until RUNNING+QUEUED papers < 2,000)
re-exporting `PaperLib.Analysis.HarmonicAnalysis.PoissonGradient`. New code should import the
canonical module under `PaperLib.Analysis.HarmonicAnalysis` directly.
-/

public section

namespace InnerProductSpace

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility forwarding witness for `PaperLib.Analysis.Harmonic.PoissonGradient`. -/
abbrev poissonGradientCompatShim :=
  @InnerProductSpace.exists_norm_fderiv_le_of_laplacian_bound_ball_osc

end InnerProductSpace
