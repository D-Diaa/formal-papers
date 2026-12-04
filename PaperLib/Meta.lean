module

public import PaperLib.Meta.Attributes
public import PaperLib.Meta.Megatheorem
public import PaperLib.Meta.Linters

/-!
# `PaperLib.Meta`

Lightweight metaprogramming and linter prelude for `PaperLib`.
Re-exports domain-scoped `simp` attributes (`PaperLib.Meta.Attributes`),
the `megatheorem` declaration command and `@[megatheorem_corollary]` tag
(`PaperLib.Meta.Megatheorem`), and repository linters
(`PaperLib.Meta.Linters`: compile-time `SorryStatement`, `SetOption`, and
`StructurePropField` checks plus `@[env_linter]` registrations `ForbidAxioms`
and `UnusedPropHyp`).

Interactive command auditors (`PaperLib.Meta.Audit`,
`PaperLib.Meta.VacuityAudit`, `PaperLib.Meta.StyleAudit`, and
`PaperLib.Meta.Compat`) are standalone opt-in imports.
-/

@[expose] public section
