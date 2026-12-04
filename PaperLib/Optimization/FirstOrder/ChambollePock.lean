module

public import PaperLib.Optimization.PrimalDual.ChambollePock

/-!
# Compatibility Forward Shim (`PaperLib.Optimization.FirstOrder.ChambollePock`)

Re-exports `PaperLib.Optimization.PrimalDual.ChambollePock` for backward compatibility.
-/

public section

/-- Compatibility witness for `PaperLib.Optimization.PrimalDual.ChambollePock`. -/
theorem Optimization.FirstOrder.chambollePock_compatShim_ready : True := trivial

end
