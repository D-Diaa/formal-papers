/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.IllnerReinVirial

/-!
# Compatibility Shim for `IllnerReinVirial`

Backward-compatible forwarding module re-exporting all public declarations from
`PaperLib.Analysis.PDE.IllnerReinVirial`.
-/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
example :=
  @PaperLib.Analysis.KineticTransport.IsClassicalVlasovPoissonOn.hasDerivWithinAt_illnerRein
