module

public import PaperLib.Analysis.Normed.BleiFractional

/-!
# Compatibility Forwarding Shim: `PaperLib.Analysis.BanachLocalTheory.BleiFractional`

Backward-compatible forwarding shim re-exporting all public declarations from the canonical
module `PaperLib.Analysis.Normed.BleiFractional`.
-/

namespace Real

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias re-exporting `Real.blei_l1_l2_rpow_le` from
`PaperLib.Analysis.Normed.BleiFractional`. -/
public abbrev bleiFractionalCompat := @Real.blei_l1_l2_rpow_le

end Real
