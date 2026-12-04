/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.KasparovBimodule.Defs

/-!
# Backward-Compatibility Forwarding Shim for `KasparovBimodule.Defs`

Re-exports `PaperLib.Analysis.CStarAlgebra.KasparovAssembly.KasparovBimodule.Defs`.
-/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public section

namespace CStarModule.KasparovBimodule

/-- Backward-compatibility forwarding anchor for `KasparovBimodule.Defs`. -/
abbrev compatForwardShimDefs := @CStarModule.KasparovBimodule

end CStarModule.KasparovBimodule

