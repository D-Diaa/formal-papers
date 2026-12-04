module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.SobolevCommutator

/-!
# Compatibility Forwarding Shim: Sobolev Commutator

Forwards `PaperLib.Analysis.IncompressibleNavierStokesRegularity.SobolevCommutator` to its
canonical location `PaperLib.Analysis.PDE.NavierStokesRegularity.SobolevCommutator`.
-/

namespace IncompressibleNavierStokes

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public abbrev _compatForwardSobolevCommutator :=
  @IncompressibleNavierStokes.tendsto_setIntegral_prod_abs_sum_spatialComm_zero

end IncompressibleNavierStokes
