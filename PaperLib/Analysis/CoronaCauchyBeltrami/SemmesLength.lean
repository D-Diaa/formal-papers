/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesLength

/-!
# Backward-Compatibility Forwarding Shim for `SemmesLength`

This module re-exports `PaperLib.Analysis.Complex.SemmesLength` unchanged for in-flight
callers while `Analysis/CoronaCauchyBeltrami` is consolidated into `Analysis/Complex`.
-/

namespace Complex

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility forwarding anchor for `PaperLib.Analysis.Complex.SemmesLength`. -/
public abbrev semmesLengthCompatShim := @Complex.deriv_ofReal_bounds

end Complex
