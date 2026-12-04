/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StokesPressureCommutator

/-!
# Backward-Compatible Forwarding Shim for `PaperLib.Analysis.PDE.StokesPressureCommutator`

Relocated from `Analysis/EllipticBoundarySystems` to the canonical `Analysis/PDE` hub
(`PaperLib.Analysis.PDE.StokesPressureCommutator`). All public declarations are re-exported
unchanged via `public import`.
-/

public section

namespace TauCeti.PDE

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `TauCeti.PDE.stokes_pressure_commutator_estimate`
(relocated to `PaperLib.Analysis.PDE.StokesPressureCommutator`; retain until active callers
migrate). -/
abbrev compatForwardStokesPressureCommutatorEstimate :=
  @TauCeti.PDE.stokes_pressure_commutator_estimate

end TauCeti.PDE
