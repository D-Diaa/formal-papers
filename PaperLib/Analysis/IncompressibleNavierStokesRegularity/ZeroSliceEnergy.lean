module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceEnergy

/-!
# Compatibility Forwarding Shim: Zero Slice Energy

Forwards `PaperLib.Analysis.IncompressibleNavierStokesRegularity.ZeroSliceEnergy` to its
canonical location `PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceEnergy`.
-/

namespace IncompressibleNavierStokes

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public abbrev _compatForwardZeroSliceEnergy :=
  @IncompressibleNavierStokes.energy_eq_sliceConv

end IncompressibleNavierStokes
