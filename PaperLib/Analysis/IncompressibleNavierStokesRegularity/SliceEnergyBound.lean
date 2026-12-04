module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.SliceEnergyBound

/-!
# Compatibility Forwarding Shim: Slice Energy Bound

Forwards `PaperLib.Analysis.IncompressibleNavierStokesRegularity.SliceEnergyBound` to its
canonical location `PaperLib.Analysis.PDE.NavierStokesRegularity.SliceEnergyBound`.
-/

namespace IncompressibleNavierStokes

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public abbrev _compatForwardSliceEnergyBound :=
  @IncompressibleNavierStokes.sliceEnergyBound_of_zero_comp

end IncompressibleNavierStokes
