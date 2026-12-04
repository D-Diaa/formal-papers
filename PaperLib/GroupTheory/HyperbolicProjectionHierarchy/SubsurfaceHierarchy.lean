module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBridge
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.StrongSubsurfaceHierarchy

/-!
# Bestvina–Bromberg–Fujiwara Subsurface Blowups and Mapping Class Group Hierarchy

Re-exporting `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup`
(which develops `Group.IsBBFSubsurfaceBlowup`, `Group.AdmitsBBFSubsurfaceBlowup`, invariance, and
unconditional base-case and sharpness results under standard Lean axioms), this module derives the
raw Bestvina–Bromberg–Fujiwara (`[BBF15]`) mapping class group subsurface blowup theorem from
`Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary` via
`Group.AdmitsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup`, together with its mapping class
group corollaries:

- `Group.fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup`: for every connected
  orientable surface `X : Type u` of type `(g, b, n)` with complexity
  `2 ≤ TopologicalSpace.surfaceComplexity g b n`, `Homeomorph.RelMappingClassGroup X
  (TopologicalSpace.manifoldBoundary2 X)` is finitely generated and admits a raw BBF subsurface
  blowup.
- `Group.fg_relMappingClassGroup_of_isOrientableSurfaceOfType`,
  `Group.exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup`,
  `Group.admitsBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen`,
  `Group.exists_simultaneous_treeProduct_relMappingClassGroup`.

## Main declarations

- `Group.fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup`
- `Group.fg_relMappingClassGroup_of_isOrientableSurfaceOfType`
- `Group.exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup`
- `Group.admitsBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen`
- `Group.exists_simultaneous_treeProduct_relMappingClassGroup`
-/

@[expose] public section

namespace Group

/-- **Bestvina–Bromberg–Fujiwara mapping class group blowup theorem**: for every connected
orientable surface `X : Type u` of topological type `(g, b, n)` with complexity `ξ(g, b, n) ≥ 2`,
its relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` is finitely generated
and admits a Bestvina–Bromberg–Fujiwara subsurface blowup (`AdmitsBBFSubsurfaceBlowup`), derived
from the strong BBF subsurface blowup
`Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary` via
`Group.AdmitsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup`. -/
@[megatheorem_corollary]
theorem fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
        AdmitsBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨hfg, S, hS⟩ :=
    fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u} (Or.inl hξ) hX
  exact ⟨hfg, S, hS.admitsBBFSubsurfaceBlowup⟩

/-- Finite generation of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable surface `X : Type u` of type `(g, b, n)` with complexity `ξ(g, b, n) ≥ 2`. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup_of_isOrientableSurfaceOfType.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  (fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u} hξ hX).1

/-- Existence of a finite generating set admitting a Bestvina–Bromberg–Fujiwara subsurface
blowup for `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` when
`ξ(g, b, n) ≥ 2`. -/
@[megatheorem_corollary]
theorem exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
      AdmitsBBFSubsurfaceBlowup.{u} S :=
  (fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u} hξ hX).2

/-- Generator-independent Bestvina–Bromberg–Fujiwara subsurface blowup: for every connected
orientable surface `X : Type u` of type `(g, b, n)` with `ξ(g, b, n) ≥ 2` and any finite
generating set `S` of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)`,
`(Mod(X, ∂X), S)` admits a Bestvina–Bromberg–Fujiwara subsurface blowup. -/
@[megatheorem_corollary]
theorem admitsBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    AdmitsBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨P, hP⟩ := exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u} hξ hX
  exact (admitsBBFSubsurfaceBlowup_congr hP.finite_gen hP.closure_eq_top hS_fin hS).mp hP

/-- Combining `Group.fg_and_exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup` and
`SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding` on any connected orientable
surface `X : Type u` of type `(g, b, n)` with `ξ(g, b, n) ≥ 2` yields a finite generating set `S`
for its relative mapping class group together with a BBF subsurface blowup whose model curve graphs
and piece spaces simultaneously `(L', C')`-embed into rank-`ℓ` metric-tree products. -/
@[megatheorem_corollary]
theorem exists_simultaneous_treeProduct_relMappingClassGroup.{u}
    {g b n : ℕ} (hξ : 2 ≤ TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    ∃ (S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)))
      (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
      (hBlowup : @IsBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) := by
  obtain ⟨S, hS⟩ := exists_admitsBBFSubsurfaceBlowup_relMappingClassGroup.{u} hξ hX
  exact ⟨S, hS.exists_simultaneous_treeProduct⟩

end Group
