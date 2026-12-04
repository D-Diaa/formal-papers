/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StokesPressurePatch

/-!
# Backward-Compatible Forwarding Shim for `PaperLib.Analysis.PDE.StokesPressurePatch`

Relocated from `Analysis/EllipticBoundarySystems` to the canonical `Analysis/PDE` hub
(`PaperLib.Analysis.PDE.StokesPressurePatch`). All public declarations are re-exported unchanged
via `public import`.
-/

public section

namespace TauCeti.PDE

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `TauCeti.PDE.single_patch_commutator_bound`
(relocated to `PaperLib.Analysis.PDE.StokesPressurePatch`; retain until active callers
migrate). -/
abbrev compatForwardSinglePatchCommutatorBound :=
  @TauCeti.PDE.single_patch_commutator_bound

end TauCeti.PDE
