/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.GidasSpruck

/-!
# Backward-Compatibility Forwarding Shim for `GidasSpruck`

Forwards `PaperLib.Analysis.EllipticPDE.GidasSpruck` to its canonical location
`PaperLib.Analysis.PDE.GidasSpruck`, re-exporting all public declarations unchanged
for in-flight callers.
-/

public section

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace EllipticPDE.CompatShim

/-- Compatibility forwarding anchor for `PaperLib.Analysis.PDE.GidasSpruck`. -/
noncomputable abbrev gidasSpruckForwardShim := @TauCeti.PDE.kelvinAt

end EllipticPDE.CompatShim
