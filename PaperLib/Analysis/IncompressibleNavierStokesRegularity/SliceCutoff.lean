module

public import PaperLib.Analysis.PDE.NavierStokesRegularity.SliceCutoff

/-!
# Compatibility Forwarding Shim: Slice Cutoff

Forwards `PaperLib.Analysis.IncompressibleNavierStokesRegularity.SliceCutoff` to its
canonical location `PaperLib.Analysis.PDE.NavierStokesRegularity.SliceCutoff`.
-/

namespace IncompressibleNavierStokes

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
public abbrev _compatForwardSliceCutoff :=
  @IncompressibleNavierStokes.tendsto_sq_fderiv_stMollify_sub_sliceConvDeriv_on

end IncompressibleNavierStokes
