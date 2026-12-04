module

public import PaperLib.Analysis.PDE.ShakhovMaxwellian

/-!
# Gaussian Maxwellian Moments and the Shakhov Relaxation Target

Backward-compatibility forwarding module re-exporting
`PaperLib.Analysis.PDE.ShakhovMaxwellian`.
-/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
noncomputable example := @KineticTransport.shakhovTarget
