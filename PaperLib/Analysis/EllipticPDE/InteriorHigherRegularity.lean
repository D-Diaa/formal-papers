/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.InteriorHigherRegularity

/-!
# Backward-Compatibility Forwarding Shim for `InteriorHigherRegularity`

Forwards `PaperLib.Analysis.EllipticPDE.InteriorHigherRegularity` to its canonical location
`PaperLib.Analysis.PDE.InteriorHigherRegularity`, re-exporting all public declarations unchanged
for in-flight callers.
-/

public section

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace EllipticPDE.CompatShim

/-- Compatibility forwarding anchor for `PaperLib.Analysis.PDE.InteriorHigherRegularity`. -/
noncomputable abbrev interiorHigherRegularityForwardShim :=
  @EllipticPDE.higher_interior_regularity_estimate

end EllipticPDE.CompatShim
