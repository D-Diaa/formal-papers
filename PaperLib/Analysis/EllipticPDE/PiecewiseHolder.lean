/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PiecewiseHolder

/-!
# Backward-Compatibility Forwarding Shim for Piecewise Hölder Spaces

Forwards `PaperLib.Analysis.EllipticPDE.PiecewiseHolder` to the canonical module
`PaperLib.Analysis.PDE.PiecewiseHolder`, re-exporting all `EllipticPDE.*` declarations
unchanged.

## Main declarations

* Re-exports all declarations from `PaperLib.Analysis.PDE.PiecewiseHolder`.
-/

public section

namespace EllipticPDE

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility forwarding witness re-exporting `EllipticPDE.supNormOn_empty` from
`PaperLib.Analysis.PDE.PiecewiseHolder`. -/
theorem piecewiseHolder_compatForwardShim :
    ∀ (X E : Type*) [SeminormedAddCommGroup E] (f : X → E), supNormOn f (∅ : Set X) = 0 :=
  fun _ _ _ f ↦ supNormOn_empty f

end EllipticPDE
