/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HalfLineSlab

/-!
# Half-Space Radiative Transport and Infinite-Thickness Slab Limit (Compatibility Shim)

Backward-compatibility forwarding module re-exporting
`PaperLib.Analysis.PDE.HalfLineSlab`.
-/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
noncomputable example := @KineticTransport.halfLineMildSol
