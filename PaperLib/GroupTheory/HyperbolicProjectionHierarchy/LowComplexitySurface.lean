module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.VirtualFreeness

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy

/-!
# Unified Boundaryless Orientable Surface Mapping Class Group Corollaries

Re-exporting `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.VirtualFreeness`
(which proves virtual freeness and rank-$1$ metric-tree embeddings for all low-complexity
boundaryless surfaces under standard Lean axioms), this module combines the low-complexity regime
($\xi(g, 0, n) \le 1$) and the high-complexity regime ($\xi(g, 0, n) \ge 2$ from
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy`) to establish
unified finite generation and countability across all connected orientable boundaryless surfaces
of finite topological type `(g, 0, n)`:

- `Group.fg_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary`
- `Group.countable_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary`

## Main declarations

- `Group.fg_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary`
- `Group.countable_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary`
-/

@[expose] public section

namespace Group

/-- Unified finite generation of `Homeomorph.RelMappingClassGroup X (manifoldBoundary2 X)` for
every connected orientable boundaryless surface `X : Type u` of arbitrary type `(g, 0, n)`,
combining the low-complexity ($\xi \le 1$) and high-complexity ($\xi \ge 2$) regimes. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary.{u}
    {g n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) := by
  rcases le_or_gt (TopologicalSpace.surfaceComplexity g 0 n) 1 with hξ | hξ
  · exact fg_relMappingClassGroup_of_lowComplexity.{u} hξ hX
  · exact fg_relMappingClassGroup_of_isOrientableSurfaceOfType.{u} (by omega) hX

/-- Unified countability of `Homeomorph.RelMappingClassGroup X (manifoldBoundary2 X)` for every
connected orientable boundaryless surface `X : Type u` of arbitrary type `(g, 0, n)`. -/
@[megatheorem_corollary]
theorem countable_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary.{u}
    {g n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Countable (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  have := fg_relMappingClassGroup_of_isOrientableSurfaceOfType_zero_boundary.{u} hX
  countable_of_fg

end Group
