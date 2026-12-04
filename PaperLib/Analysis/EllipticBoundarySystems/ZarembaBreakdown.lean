/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ZarembaBreakdown

/-!
# Backward-Compatible Forwarding Shim for `PaperLib.Analysis.PDE.ZarembaBreakdown`

Relocated from `Analysis/EllipticBoundarySystems` to the canonical `Analysis/PDE` hub
(`PaperLib.Analysis.PDE.ZarembaBreakdown`), migrating from the legacy `TauCeti.PDE` namespace to
`PaperLib.Analysis.PDE` and replacing the right half unit disk with the upper half unit disk so
that the Dirichlet and Neumann rays genuinely collide on the flat boundary. All public declarations
are re-exported via `public import`.
-/

public section

namespace PaperLib.Analysis.EllipticBoundarySystems

/-- Backward-compatible alias for
`PaperLib.Analysis.PDE.exists_harmonic_w1p_not_w2p_upperHalfUnitDisk`
(relocated to `PaperLib.Analysis.PDE.ZarembaBreakdown`). -/
abbrev compatForwardExistsHarmonicW1pNotW2pUpperHalfUnitDisk :=
  @PaperLib.Analysis.PDE.exists_harmonic_w1p_not_w2p_upperHalfUnitDisk

end PaperLib.Analysis.EllipticBoundarySystems
