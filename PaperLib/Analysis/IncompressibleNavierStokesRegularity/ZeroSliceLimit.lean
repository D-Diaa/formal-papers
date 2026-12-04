module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceLimit

/-!
# Compatibility Forwarding Shim: Zero Slice Limit

Forwards `PaperLib.Analysis.IncompressibleNavierStokesRegularity.ZeroSliceLimit` to its
canonical location `PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceLimit`.
-/

namespace IncompressibleNavierStokes

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public abbrev _compatForwardZeroSliceLimit :=
  @IncompressibleNavierStokes.zeroSlice_vorticity_fixed_r_K

end IncompressibleNavierStokes
