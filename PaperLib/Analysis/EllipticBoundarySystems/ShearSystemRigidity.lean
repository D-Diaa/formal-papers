/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ShearSystemRigidity

/-!
# Backward-Compatible Forwarding Shim for `PaperLib.Analysis.PDE.ShearSystemRigidity`

Relocated from `Analysis/EllipticBoundarySystems` to the canonical `Analysis/PDE` hub
(`PaperLib.Analysis.PDE.ShearSystemRigidity`). All public declarations are re-exported unchanged
via `public import`.
-/

public section

namespace ParametricSurface

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `ParametricSurface.firstOrderSystemWithShear_eq_zero_of_w1p0`
(relocated to `PaperLib.Analysis.PDE.ShearSystemRigidity`; retain until active callers
migrate). -/
abbrev compatForwardFirstOrderSystemWithShear :=
  @ParametricSurface.firstOrderSystemWithShear_eq_zero_of_w1p0

end ParametricSurface
