module

public import PaperLib.Analysis.Normed.DorDisjoint

/-!
# Compatibility Forwarding Shim: `PaperLib.Analysis.BanachLocalTheory.DorDisjoint`

Backward-compatible forwarding shim re-exporting all public declarations from the canonical
module `PaperLib.Analysis.Normed.DorDisjoint`.
-/

namespace MeasureTheory

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias re-exporting `MeasureTheory.dor_disjoint_sets` from
`PaperLib.Analysis.Normed.DorDisjoint`. -/
public abbrev dorDisjointCompat := @MeasureTheory.dor_disjoint_sets

end MeasureTheory
