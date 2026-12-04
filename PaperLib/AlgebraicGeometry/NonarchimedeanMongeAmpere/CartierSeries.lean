module

public import PaperLib.AlgebraicGeometry.Berkovich.CartierSeries

/-!
# Compatibility Forwarding Shim for `AlgebraicGeometry.Berkovich.CartierSeries`

Forwards all public declarations of `PaperLib.AlgebraicGeometry.Berkovich.CartierSeries`
from the legacy `PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CartierSeries`
module path.
-/

public section

namespace AlgebraicGeometry.CutkoskyProof

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias forwarding
`AlgebraicGeometry.CutkoskyProof.exists_cartierDivisor_affineCover` from
`PaperLib.AlgebraicGeometry.Berkovich.CartierSeries`. -/
abbrev cartierSeriesCompatForward :=
  @exists_cartierDivisor_affineCover

end AlgebraicGeometry.CutkoskyProof
