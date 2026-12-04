/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LameShear

/-!
# Backward-Compatible Forwarding Shim for `PaperLib.Analysis.PDE.LameShear`

Relocated from `Analysis/EllipticBoundarySystems` to the canonical `Analysis/PDE` hub
(`PaperLib.Analysis.PDE.LameShear`) under `namespace PaperLib.Analysis.PDE`. All public
declarations are re-exported unchanged via `public import`.
-/

public section

namespace PaperLib.Analysis.PDE

-- Compat shim (since := "2026-12-03"); retain until active callers migrate
/-- Backward-compatible alias for `PaperLib.Analysis.PDE.lameShearCoeff`
(relocated to `PaperLib.Analysis.PDE.LameShear`; retain until active callers migrate). -/
noncomputable abbrev compatForwardLameShearCoeff :=
  @PaperLib.Analysis.PDE.lameShearCoeff

end PaperLib.Analysis.PDE
