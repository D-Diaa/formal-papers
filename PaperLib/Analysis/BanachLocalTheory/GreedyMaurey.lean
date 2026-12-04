module

public import PaperLib.Analysis.Normed.GreedyMaurey

/-!
# Compatibility Forwarding Shim: `PaperLib.Analysis.BanachLocalTheory.GreedyMaurey`

Backward-compatible forwarding shim re-exporting all public declarations from the canonical
module `PaperLib.Analysis.Normed.GreedyMaurey`.
-/

namespace PiLp

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias re-exporting `PiLp.norm_add_sq_le_sqNormGrad` from
`PaperLib.Analysis.Normed.GreedyMaurey`. -/
public abbrev greedyMaureyCompat := @PiLp.norm_add_sq_le_sqNormGrad

end PiLp
