/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlocalTransport.Defs

/-!
# Compatibility Forwarding Shim: Nonlocal Transport Definitions

Backward-compatible forwarding module re-exporting
`PaperLib.Analysis.PDE.NonlocalTransport.Defs`.
-/

public section

namespace KineticTransport

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible forwarding alias for
`PaperLib.Analysis.PDE.NonlocalTransport.Defs`. -/
abbrev nonlocalTransportDefsCompatShim := @IsClassicalNonlocalTransportOn

end KineticTransport
