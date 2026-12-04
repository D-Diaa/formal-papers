/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesStokes

/-!
# Backward-Compatibility Forwarding Shim for `SemmesStokes`

This module re-exports `PaperLib.Analysis.Complex.SemmesStokes` unchanged for in-flight
callers while `Analysis/CoronaCauchyBeltrami` is consolidated into `Analysis/Complex`.
-/

namespace Complex

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility forwarding anchor for `PaperLib.Analysis.Complex.SemmesStokes`. -/
public abbrev semmesStokesCompatShim := @Complex.avg_pullback_eq_outer_of_beltrami

end Complex
