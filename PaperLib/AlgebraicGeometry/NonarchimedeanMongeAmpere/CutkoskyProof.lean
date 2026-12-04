module

public import PaperLib.AlgebraicGeometry.Berkovich.CutkoskyProof

/-!
# Compatibility Forwarding Shim for `AlgebraicGeometry.Berkovich.CutkoskyProof`

Forwards all public declarations of `PaperLib.AlgebraicGeometry.Berkovich.CutkoskyProof`
from the legacy `PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CutkoskyProof`
module path.
-/

public section

namespace AlgebraicGeometry.CutkoskyProof

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias forwarding
`AlgebraicGeometry.CutkoskyProof.cutkosky_volume_limit_proof` from
`PaperLib.AlgebraicGeometry.Berkovich.CutkoskyProof`. -/
abbrev cutkoskyProofCompatForward :=
  @cutkosky_volume_limit_proof

end AlgebraicGeometry.CutkoskyProof
