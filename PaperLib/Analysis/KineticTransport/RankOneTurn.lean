/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.RankOneTurn

/-!
# Rank-One Turning Operators, Formal Adjoints, and Weighted Pseudo-Inverses (Compatibility Shim)

Backward-compatibility forwarding module re-exporting
`PaperLib.Analysis.PDE.RankOneTurn`.
-/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
example := @KineticTransport.integral_haarAddCircle_cos_two_smul_eq_zero
