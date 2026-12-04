module

public import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy.Defs

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.FourPuncturedSphere
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.ModularFree
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PunctureExtend
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.SphereIsotopy
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusIsotopy
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.RelativelyHyperbolicCorollaries
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeRealization
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.VirtuallyFreeTree
import PaperLib.Topology.SurfaceMappingClass.DehnTwist


/-!
# Low-Complexity Orientable Surface Mapping Class Groups and Virtually Free Tree Embeddings

This module treats low-complexity closed and punctured orientable surfaces
($\xi(g, 0, n) = 3g - 3 + n \le 1$) under standard Lean axioms:

1. **Virtually free metric-tree embeddings and base-case witnesses**:
   `Group.admitsTreeProductEmbeddingWith_one_freeGroup`,
   `Group.IsVirtuallyFree.admitsTreeProductEmbedding_one`,
   `Group.isRelativelyHyperbolic_freeGroup_fin_empty`,
   `Group.fg_and_isVirtuallyFree_relMappingClassGroup_univ`,
   `Group.fg_and_isVirtuallyFree_relMappingClassGroup_fin`,
   `Group.fg_and_isVirtuallyFree_annulusTwistRange`, and
   `Group.admitsTreeProductEmbeddingWith_one_annulusTwistRange`.
2. **Low-complexity virtual-freeness theorem**:
   `Group.fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity` for every connected
   orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with `3 * g + n ≤ 4`,
   along with generator-independent tree-product and quasi-isometry corollaries and
   concrete `oncePuncturedTorus` and `frontier (TauCeti.handlebody g)` specializations.
3. **Hypothesis-sharpness counterexamples**:
   `Group.not_isVirtuallyFree_relMappingClassGroup_nat` and
   `Group.not_isVirtuallyFree_relMappingClassGroup_compactAnnulus_sum`.

## Main declarations

- `Group.admitsTreeProductEmbeddingWith_one_freeGroup`,
  `Group.IsVirtuallyFree.admitsTreeProductEmbedding_one`,
  `Group.isRelativelyHyperbolic_freeGroup_fin_empty`,
  `Group.fg_and_isVirtuallyFree_relMappingClassGroup_univ`,
  `Group.fg_and_isVirtuallyFree_relMappingClassGroup_fin`,
  `Group.fg_and_isVirtuallyFree_annulusTwistRange`,
  `Group.admitsTreeProductEmbeddingWith_one_annulusTwistRange`
- `Group.fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity`,
  `Group.fg_relMappingClassGroup_of_lowComplexity`,
  `Group.isVirtuallyFree_relMappingClassGroup_of_lowComplexity`,
  `Group.countable_relMappingClassGroup_of_lowComplexity`,
  `Group.exists_finiteIndex_mulEquiv_freeGroupFin_relMappingClassGroup_of_lowComplexity`,
  `Group.admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity`,
  `Group.exists_admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity`,
  `Group.exists_isQuasiIsometricEmbedding_isTree_relMappingClassGroup_of_lowComplexity`,
  `Group.exists_isQuasiIsometry_isTree_relMappingClassGroup_of_lowComplexity`,
  `Group.fg_and_isVirtuallyFree_relMappingClassGroup_oncePuncturedTorus`,
  `Group.admitsTreeProductEmbedding_one_relMappingClassGroup_oncePuncturedTorus`,
  `Group.fg_and_isVirtuallyFree_relMappingClassGroup_frontier_handlebody_le_one`
- `Group.not_isVirtuallyFree_relMappingClassGroup_nat`,
  `Group.not_isVirtuallyFree_relMappingClassGroup_compactAnnulus_sum`
-/

@[expose] public section

open scoped unitInterval

namespace Group

/-! ### 1. Virtually Free Tree Embeddings and Base-Case Witnesses (under standard Lean axioms) -/

section StandardAxiomsBaseCases

/-- Under standard Lean axioms, every free group `FreeGroup α` equipped with the word metric on
its canonical generating set `Set.range FreeGroup.of` admits a rank-$1$ $(1, 0)$
metric-tree-product embedding via the metric tree realization of its Cayley tree. -/
theorem admitsTreeProductEmbeddingWith_one_freeGroup.{u} (α : Type u) :
    @Metric.AdmitsTreeProductEmbeddingWith.{u} 1 1 0 (FreeGroup α)
      (wordMetricSpace (FreeGroup.closure_range_of α)).toPseudoMetricSpace := by
  have hT := SimpleGraph.isTree_mulCayley_freeGroup_of α
  have hEq : hT.connected.metricSpace = wordMetricSpace (FreeGroup.closure_range_of α) :=
    mulCayley_metricSpace_eq_wordMetricSpace (FreeGroup.closure_range_of α)
  rw [← hEq]
  exact hT.admitsTreeProductEmbeddingWith_one

/-- Under standard Lean axioms, every finitely generated virtually free group `(G, d_S)` admits
a rank-$1$ metric-tree-product embedding. -/
theorem IsVirtuallyFree.admitsTreeProductEmbedding_one.{u} {G : Type u} [Group G]
    (hVF : IsVirtuallyFree G) {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    @Metric.AdmitsTreeProductEmbedding.{u} 1 G (wordMetricSpace hS).toPseudoMetricSpace := by
  obtain ⟨V, _, T, hT, L, C, f, hf⟩ := hVF.exists_isQuasiIsometricEmbedding_isTree hS_fin hS
  let _ : PseudoMetricSpace G := (wordMetricSpace hS).toPseudoMetricSpace
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  have hV : Metric.AdmitsTreeProductEmbedding.{u} 1 V :=
    hT.admitsTreeProductEmbeddingWith_one.admitsTreeProductEmbedding
  exact hV.comp_isQuasiIsometricEmbedding hf

/-- Under standard Lean axioms, every finite-rank free group `FreeGroup (Fin n)` is relatively
hyperbolic relative to the empty peripheral family `Fin.elim0`. -/
theorem isRelativelyHyperbolic_freeGroup_fin_empty (n : ℕ) :
    IsRelativelyHyperbolic (FreeGroup (Fin n))
      (Fin.elim0 : Fin 0 → Subgroup (FreeGroup (Fin n))) :=
  isRelativelyHyperbolic_iff_of_isEmpty.mpr
    ⟨Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n)), Set.finite_range _,
      FreeGroup.closure_range_of (Fin n),
      (SimpleGraph.isTree_mulCayley_freeGroup_of (Fin n)).hasTightGeodesics.isRipsHyperbolic⟩

/-- Under standard Lean axioms, for every topological space `X`, the trivial relative mapping
class group `Homeomorph.RelMappingClassGroup X Set.univ` is finitely generated and virtually
free. -/
theorem fg_and_isVirtuallyFree_relMappingClassGroup_univ (X : Type*) [TopologicalSpace X] :
    Group.FG (Homeomorph.RelMappingClassGroup X Set.univ) ∧
      IsVirtuallyFree (Homeomorph.RelMappingClassGroup X Set.univ) :=
  ⟨Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩, inferInstance⟩

/-- Under standard Lean axioms, for every `k : ℕ`, the finite discrete space `Fin k` has finite
homeomorphism group and hence finitely generated, virtually free relative mapping class group. -/
theorem fg_and_isVirtuallyFree_relMappingClassGroup_fin (k : ℕ) :
    Group.FG (Homeomorph.RelMappingClassGroup (Fin k)
        (TopologicalSpace.manifoldBoundary2 (Fin k))) ∧
      IsVirtuallyFree (Homeomorph.RelMappingClassGroup (Fin k)
        (TopologicalSpace.manifoldBoundary2 (Fin k))) := by
  have hfin_homeo : Finite (Fin k ≃ₜ Fin k) :=
    Finite.of_injective (fun e : Fin k ≃ₜ Fin k ↦ e.toEquiv) fun _ _ h ↦
      Homeomorph.ext (Equiv.congr_fun h)
  have hfin_fix : Finite (fixingSubgroup (Fin k ≃ₜ Fin k)
      (TopologicalSpace.manifoldBoundary2 (Fin k))) := Subtype.finite
  have hfin_mcg : Finite (Homeomorph.RelMappingClassGroup (Fin k)
      (TopologicalSpace.manifoldBoundary2 (Fin k))) :=
    Finite.of_surjective _ (Homeomorph.RelMappingClassGroup.mk_surjective _)
  exact ⟨Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩,
    isVirtuallyFree_of_finite _⟩

/-- Under standard Lean axioms, infinite base-case witness: the annular Dehn-twist subgroup
`TopologicalSpace.annulusTwistHom.range` inside
`Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary` is isomorphic to
`Multiplicative ℤ` and therefore finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_annulusTwistRange :
    Group.FG TopologicalSpace.annulusTwistHom.range ∧
      IsVirtuallyFree TopologicalSpace.annulusTwistHom.range := by
  let e : Multiplicative ℤ ≃* TopologicalSpace.annulusTwistHom.range :=
    MonoidHom.ofInjective TopologicalSpace.annulusTwistHom_injective
  exact ⟨Group.fg_iff.mpr
      ⟨{TopologicalSpace.annulusTwistGen}, TopologicalSpace.closure_annulusTwistGen,
        Set.finite_singleton _⟩,
    isVirtuallyFree_multiplicative_int.of_mulEquiv e⟩

/-- Under standard Lean axioms, the infinite cyclic annular Dehn-twist subgroup
`(TopologicalSpace.annulusTwistHom.range, d_{{annulusTwistGen}})` admits a rank-$1$ $(1, 0)$
metric-tree-product embedding into `ℝ`. -/
theorem admitsTreeProductEmbeddingWith_one_annulusTwistRange :
    @Metric.AdmitsTreeProductEmbeddingWith.{0} 1 1 0
      TopologicalSpace.annulusTwistHom.range
      (wordMetricSpace TopologicalSpace.closure_annulusTwistGen).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace TopologicalSpace.annulusTwistHom.range :=
    (wordMetricSpace TopologicalSpace.closure_annulusTwistGen).toPseudoMetricSpace
  let f : TopologicalSpace.annulusTwistHom.range → Fin 1 → ℝ :=
    fun x _ ↦ (TopologicalSpace.annulusTwistRangeEquivInt x : ℝ)
  refine Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 1 ↦ ℝ) (f := f)
    (Isometry.of_dist_eq (f := f) fun x y ↦ ?_).isQuasiIsometricEmbedding
  have hpi : dist (f x) (f y) = dist (f x 0) (f y 0) :=
    le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ by rw [Fin.eq_zero j])
      (dist_le_pi_dist (f x) (f y) 0)
  rw [hpi]
  exact TopologicalSpace.isometry_annulusTwistRange_real.dist_eq x y

end StandardAxiomsBaseCases

/-! ### 2. Low-Complexity Mapping Class Group Virtual Freeness (under standard Lean axioms) -/

private theorem fg_and_isVirtuallyFree_of_homeomorph_planeCharts.{u}
    {X : Type u} [TopologicalSpace X] {M : Type} [TopologicalSpace M]
    (he : Nonempty (X ≃ₜ M))
    (hplane : ∀ y : M, ∃ ψ : OpenPartialHomeomorph M (ℝ × ℝ), y ∈ ψ.source)
    (hM : Group.FG (Homeomorph.MappingClassGroup M) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup M)) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      Group.IsVirtuallyFree
        (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) := by
  obtain ⟨e⟩ := he
  have hplaneX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ ψ.source := fun x => by
    obtain ⟨ψ, hψ⟩ := hplane (e x)
    exact ⟨e.toOpenPartialHomeomorph.trans ψ, ⟨trivial, hψ⟩⟩
  exact fg_and_isVirtuallyFree_of_mulEquiv
    ((Homeomorph.relMappingClassGroupMulEquivOfPlaneCharts hplaneX).trans
      (Homeomorph.MappingClassGroup.congr e)).symm hM

/-- **Low-complexity orientable surface mapping class group virtual-freeness theorem**: for every
connected orientable surface `X : Type u` without boundary (`b = 0`) of topological type `(g, 0, n)`
with complexity `ξ(g, 0, n) ≤ 1` (equivalently `3g + n ≤ 4`, covering the seven closed or punctured
types `(0,0,0)` through `(0,0,4)`, `(1,0,0)`, and `(1,0,1)`), the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` is finitely generated
and virtually free (Alexander 1923, Kneser 1926, Dehn 1938, Birman 1969, Farb–Margalit 2012). -/
theorem fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      Group.IsVirtuallyFree
        (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) := by
  have hcases : (g = 0 ∧ n = 0) ∨ (g = 0 ∧ n = 1) ∨ (g = 0 ∧ n = 2) ∨ (g = 0 ∧ n = 3) ∨
      (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 0) ∨ (g = 1 ∧ n = 1) := by
    rw [TopologicalSpace.surfaceComplexity_def] at hξ
    omega
  have hC_chart : ∀ z : ℂ, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source :=
    fun _ => ⟨OpenPartialHomeomorph.refl ℂ, trivial⟩
  have hplane_of_complex : ∀ {M : Type} [TopologicalSpace M],
      (∀ y : M, ∃ e : OpenPartialHomeomorph M ℂ, y ∈ e.source) →
      ∀ y : M, ∃ ψ : OpenPartialHomeomorph M (ℝ × ℝ), y ∈ ψ.source := fun hc y => by
    obtain ⟨e, he⟩ := hc y
    exact ⟨e.trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph, ⟨he, trivial⟩⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_onePoint_zero hX)
      (hplane_of_complex TopologicalSpace.forall_complexChart_onePointComplex)
      fg_and_isVirtuallyFree_mappingClassGroup_onePointComplex
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_onePoint_one hX)
      (hplane_of_complex hC_chart)
      fg_and_isVirtuallyFree_mappingClassGroup_complex
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_onePoint_two hX)
      (TopologicalSpace.forall_planeChart_subtype_of_isOpen hC_chart
        isClosed_singleton.isOpen_compl)
      fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_onePoint_three hX)
      (TopologicalSpace.forall_planeChart_subtype_of_isOpen hC_chart
        (Set.Finite.isClosed (by simp : ({(0 : ℂ), 1} : Set ℂ).Finite)).isOpen_compl)
      fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_zero_one
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_onePoint_four hX)
      (TopologicalSpace.forall_planeChart_subtype_of_isOpen hC_chart
        (Set.Finite.isClosed (by simp : ({(0 : ℂ), 1, 2} : Set ℂ).Finite)).isOpen_compl)
      fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_three
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_torus_zero hX)
      (hplane_of_complex TopologicalSpace.forall_complexChart_torus)
      fg_and_isVirtuallyFree_mappingClassGroup_torus
  · exact fg_and_isVirtuallyFree_of_homeomorph_planeCharts
      (TopologicalSpace.nonempty_standardModel_torus_one hX)
      (TopologicalSpace.forall_planeChart_subtype_of_isOpen
        TopologicalSpace.forall_complexChart_torus isClosed_singleton.isOpen_compl)
      fg_and_isVirtuallyFree_mappingClassGroup_torus_compl_one

/-! ### 3. Low-Complexity and Unified Mapping Class Group Corollaries -/

section LowComplexityCorollaries

/-- Finite generation of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem fg_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  (fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX).1

/-- Virtual freeness of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    IsVirtuallyFree (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  (fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX).2

/-- Countability of the relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem countable_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Countable (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  have := fg_relMappingClassGroup_of_lowComplexity.{u} hξ hX
  countable_of_fg

/-- Finite-index finite-rank free subgroup structure for the relative mapping class group of every
connected orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with
`ξ(g, 0, n) ≤ 1`. -/
theorem exists_finiteIndex_mulEquiv_freeGroupFin_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    ∃ (H : Subgroup (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)))
      (k : ℕ), H.FiniteIndex ∧ Nonempty (FreeGroup (Fin k) ≃* H) :=
  (fg_and_isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin _).mp
    (fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX)

/-- Generator-independent rank-$1$ metric-tree-product embedding for the relative mapping class
group of every connected orientable boundaryless surface `X : Type u` of type `(g, 0, n)` with
`ξ(g, 0, n) ≤ 1`. -/
theorem admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    @Metric.AdmitsTreeProductEmbedding.{u} 1
      (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))
      (wordMetricSpace hS).toPseudoMetricSpace :=
  (isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX
    ).admitsTreeProductEmbedding_one hS_fin hS

/-- Existence of a finite generating set realizing a rank-$1$ metric-tree-product embedding for
the relative mapping class group of every connected orientable boundaryless surface `X : Type u`
of type `(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem exists_admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    ∃ (S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)))
      (hS : Subgroup.closure S = ⊤), S.Finite ∧
        @Metric.AdmitsTreeProductEmbedding.{u} 1
          (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))
          (wordMetricSpace hS).toPseudoMetricSpace := by
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp (fg_relMappingClassGroup_of_lowComplexity.{u} hξ hX)
  exact ⟨S, hS, hS_fin,
    admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity.{u} hξ hX hS_fin hS⟩

/-- Generator-independent quasi-isometric embedding into a countable combinatorial tree for the
relative mapping class group of every connected orientable boundaryless surface `X : Type u` of
type `(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem exists_isQuasiIsometricEmbedding_isTree_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : Countable V) (T : SimpleGraph V) (hT : T.IsTree) (L C : ℝ)
      (f : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) → V),
      @Metric.IsQuasiIsometricEmbedding _ V (wordMetricSpace hS).toPseudoMetricSpace
        hT.connected.metricSpace.toPseudoMetricSpace L C f :=
  (isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX
    ).exists_isQuasiIsometricEmbedding_isTree hS_fin hS

/-- Generator-independent quasi-isometry onto a countable combinatorial tree for the relative
mapping class group of every connected orientable boundaryless surface `X : Type u` of type
`(g, 0, n)` with `ξ(g, 0, n) ≤ 1`. -/
theorem exists_isQuasiIsometry_isTree_relMappingClassGroup_of_lowComplexity.{u}
    {g n : ℕ} (hξ : TopologicalSpace.surfaceComplexity g 0 n ≤ 1)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : Countable V) (T : SimpleGraph V) (hT : T.IsTree) (L C : ℝ)
      (f : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) → V),
      @Metric.IsQuasiIsometry _ V (wordMetricSpace hS).toPseudoMetricSpace
        hT.connected.metricSpace.toPseudoMetricSpace L C f :=
  (isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u} hξ hX
    ).exists_isQuasiIsometry_isTree hS_fin hS


/-- Concrete punctured-surface specialization: the relative mapping class group of
`TopologicalSpace.oncePuncturedTorus` ($\Sigma_{1, 0, 1}$, $\xi = 1$) is finitely generated and
virtually free. -/
theorem fg_and_isVirtuallyFree_relMappingClassGroup_oncePuncturedTorus :
    Group.FG (Homeomorph.RelMappingClassGroup TopologicalSpace.oncePuncturedTorus
        (TopologicalSpace.manifoldBoundary2 TopologicalSpace.oncePuncturedTorus)) ∧
      IsVirtuallyFree (Homeomorph.RelMappingClassGroup TopologicalSpace.oncePuncturedTorus
        (TopologicalSpace.manifoldBoundary2 TopologicalSpace.oncePuncturedTorus)) :=
  fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{0}
    (by rw [TopologicalSpace.surfaceComplexity_oncePuncturedTorus])
    TopologicalSpace.isOrientableSurfaceOfType_oncePuncturedTorus

/-- Concrete punctured-surface specialization: for any finite generating set `S` of
`RelMappingClassGroup oncePuncturedTorus (manifoldBoundary2 oncePuncturedTorus)`, the word metric
admits a rank-$1$ metric-tree-product embedding. -/
theorem admitsTreeProductEmbedding_one_relMappingClassGroup_oncePuncturedTorus
    {S : Set (Homeomorph.RelMappingClassGroup TopologicalSpace.oncePuncturedTorus
      (TopologicalSpace.manifoldBoundary2 TopologicalSpace.oncePuncturedTorus))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    @Metric.AdmitsTreeProductEmbedding.{0} 1
      (Homeomorph.RelMappingClassGroup TopologicalSpace.oncePuncturedTorus
        (TopologicalSpace.manifoldBoundary2 TopologicalSpace.oncePuncturedTorus))
      (wordMetricSpace hS).toPseudoMetricSpace :=
  admitsTreeProductEmbedding_one_relMappingClassGroup_of_lowComplexity.{0}
    (by rw [TopologicalSpace.surfaceComplexity_oncePuncturedTorus])
    TopologicalSpace.isOrientableSurfaceOfType_oncePuncturedTorus hS_fin hS

/-- Concrete closed-surface specialization: for `g ≤ 1` (the $2$-sphere and $2$-torus), the
relative mapping class group of the standard genus-`g` handlebody boundary
`frontier (TauCeti.handlebody g)` is finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_relMappingClassGroup_frontier_handlebody_le_one
    {g : ℕ} (hg : g ≤ 1) :
    Group.FG (Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
        (TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))) ∧
      IsVirtuallyFree (Homeomorph.RelMappingClassGroup (frontier (TauCeti.handlebody g))
        (TopologicalSpace.manifoldBoundary2 (frontier (TauCeti.handlebody g)))) :=
  fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{0}
    (by rw [TopologicalSpace.surfaceComplexity_def]; omega)
    (TopologicalSpace.isOrientableSurfaceOfType_frontier_handlebody g)

end LowComplexityCorollaries

/-! ### 4. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private def intEquivNatAux : ℤ ≃ ℕ where
  toFun
    | Int.ofNat n => 2 * n
    | Int.negSucc n => 2 * n + 1
  invFun n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv z := by
    cases z with
    | ofNat n =>
      have hdiv : (2 * n) / 2 = n := by omega
      simp [hdiv]
    | negSucc n =>
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [hdiv]
  right_inv n := by
    by_cases h : n % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

private def intSumIntEquivNat : ℤ ⊕ ℤ ≃ ℕ where
  toFun
    | .inl a => 2 * intEquivNatAux a
    | .inr b => 2 * intEquivNatAux b + 1
  invFun n := if n % 2 = 0 then .inl (intEquivNatAux.symm (n / 2))
    else .inr (intEquivNatAux.symm (n / 2))
  left_inv x := by
    cases x with
    | inl a =>
      have hdiv : (2 * intEquivNatAux a) / 2 = intEquivNatAux a := by omega
      simp [hdiv]
    | inr b =>
      have hdiv : (2 * intEquivNatAux b + 1) / 2 = intEquivNatAux b := by omega
      simp [hdiv]
  right_inv n := by
    by_cases h : n % 2 = 0 <;> simp only [h, ↓reduceIte, Equiv.apply_symm_apply] <;> omega

/-- Surface-type sharpness counterexample: dropping `IsOrientableSurfaceOfType` on the discrete
space `ℕ` yields `Mod(ℕ, ∂ℕ) ≅ Sym(ℕ)`, which contains an embedded copy of `Multiplicative (ℤ × ℤ)`
and is therefore not virtually free. -/
theorem not_isVirtuallyFree_relMappingClassGroup_nat :
    ¬ IsVirtuallyFree
      (Homeomorph.RelMappingClassGroup ℕ (TopologicalSpace.manifoldBoundary2 ℕ)) := by
  intro hVF
  let φ₀ : Multiplicative (ℤ × ℤ) →* Equiv.Perm (ℤ ⊕ ℤ) :=
    { toFun := fun g ↦
        Equiv.sumCongr (Equiv.addRight (Multiplicative.toAdd g).1)
          (Equiv.addRight (Multiplicative.toAdd g).2)
      map_one' := by
        ext x
        cases x with
        | inl a => simp [toAdd_one]
        | inr b => simp [toAdd_one]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        cases x with
        | inl a =>
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.coe_addRight, toAdd_mul, Prod.fst_add, Sum.inl.injEq]
          omega
        | inr b =>
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.sumCongr_apply,
            Sum.map_inr, Equiv.coe_addRight, toAdd_mul, Prod.snd_add, Sum.inr.injEq]
          omega }
  have hφ₀_inj : Function.Injective φ₀ := by
    refine (injective_iff_map_eq_one φ₀).mpr fun g hg ↦ ?_
    have hL : (Multiplicative.toAdd g).1 = 0 := by
      have h := Equiv.congr_fun hg (Sum.inl 0)
      simpa [φ₀] using h
    have hR : (Multiplicative.toAdd g).2 = 0 := by
      have h := Equiv.congr_fun hg (Sum.inr 0)
      simpa [φ₀] using h
    exact Multiplicative.toAdd.injective (Prod.ext hL hR)
  let conjPerm : Equiv.Perm (ℤ ⊕ ℤ) →* Equiv.Perm ℕ :=
    { toFun := Equiv.permCongr intSumIntEquivNat
      map_one' := by ext n; simp
      map_mul' := fun s t ↦ by ext n; simp }
  let φ : Multiplicative (ℤ × ℤ) →*
      Homeomorph.RelMappingClassGroup ℕ (TopologicalSpace.manifoldBoundary2 ℕ) :=
    TopologicalSpace.relMappingClassGroupNatMulEquiv.symm.toMonoidHom.comp (conjPerm.comp φ₀)
  have hφ_inj : Function.Injective φ :=
    TopologicalSpace.relMappingClassGroupNatMulEquiv.symm.injective.comp
      ((Equiv.permCongr intSumIntEquivNat).injective.comp hφ₀_inj)
  have hVF_sub : IsVirtuallyFree φ.range := hVF.subgroup φ.range
  exact not_isVirtuallyFree_multiplicative_prod_int
    ((MonoidHom.ofInjective hφ_inj).isVirtuallyFree_iff.mpr hVF_sub)

private lemma manifoldBoundary2_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace.manifoldBoundary2 (X ⊕ Y) =
      Sum.inl '' TopologicalSpace.manifoldBoundary2 X ∪
        Sum.inr '' TopologicalSpace.manifoldBoundary2 Y := by
  ext p
  cases p with
  | inl x =>
    let eL : OpenPartialHomeomorph X (X ⊕ Y) :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun _ ↦ x)
        source := Set.univ
        target := Set.range Sum.inl
        map_source' := fun a _ ↦ ⟨a, rfl⟩
        map_target' := fun _ _ ↦ trivial
        left_inv' := fun _ _ ↦ rfl
        right_inv' := by rintro _ ⟨a, rfl⟩; rfl
        open_source := isOpen_univ
        open_target := Topology.IsOpenEmbedding.inl.isOpen_range
        continuousOn_toFun := continuous_inl.continuousOn
        continuousOn_invFun := (continuous_id.sumElim continuous_const).continuousOn }
    simp only [TopologicalSpace.mem_manifoldBoundary2_iff, Set.mem_union, Set.mem_image,
      Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
    exact ⟨fun ⟨φ, hx, h0⟩ ↦ ⟨eL.trans φ, ⟨trivial, hx⟩, h0⟩,
      fun ⟨φ, hx, h0⟩ ↦ ⟨eL.symm.trans φ, ⟨⟨x, rfl⟩, hx⟩, h0⟩⟩
  | inr y =>
    let eR : OpenPartialHomeomorph Y (X ⊕ Y) :=
      { toFun := Sum.inr
        invFun := Sum.elim (fun _ ↦ y) id
        source := Set.univ
        target := Set.range Sum.inr
        map_source' := fun b _ ↦ ⟨b, rfl⟩
        map_target' := fun _ _ ↦ trivial
        left_inv' := fun _ _ ↦ rfl
        right_inv' := by rintro _ ⟨b, rfl⟩; rfl
        open_source := isOpen_univ
        open_target := Topology.IsOpenEmbedding.inr.isOpen_range
        continuousOn_toFun := continuous_inr.continuousOn
        continuousOn_invFun := (continuous_const.sumElim continuous_id).continuousOn }
    simp only [TopologicalSpace.mem_manifoldBoundary2_iff, Set.mem_union, Set.mem_image,
      Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or]
    exact ⟨fun ⟨φ, hy, h0⟩ ↦ ⟨eR.trans φ, ⟨trivial, hy⟩, h0⟩,
      fun ⟨φ, hy, h0⟩ ↦ ⟨eR.symm.trans φ, ⟨⟨y, rfl⟩, hy⟩, h0⟩⟩

private lemma isRelIsotopic_of_clopen_retract {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] {e : A → X} {r : X → A} (he : Continuous e) (hr : Continuous r)
    (hre : ∀ p : A, r (e p) = p) (hopen : IsOpen (Set.range e)) (hclosed : IsClosed (Set.range e))
    {B₀ : Set A} {B : Set X} (heB : e '' B₀ ⊆ B) {f : A ≃ₜ A} {F : X ≃ₜ X}
    (hF_e : ∀ p : A, F (e p) = e (f p)) (hiso : Homeomorph.IsRelIsotopic B 1 F) :
    Homeomorph.IsRelIsotopic B₀ 1 f := by
  obtain ⟨Φ, hfst, hfix, h0, h1⟩ := hiso
  have hsymm_fst : ∀ (t : I) (x : X), (Φ.symm (t, x)).1 = t := fun t x ↦ by
    have h := congrArg Prod.fst (Φ.apply_symm_apply (t, x))
    rwa [← Prod.eta (Φ.symm (t, x)), hfst] at h
  have hstay : ∀ (t : I) (p : A), (Φ (t, e p)).2 ∈ Set.range e := fun t p ↦ by
    let γ : I → X := fun s ↦ (Φ (s, e p)).2
    have hγ : Continuous γ :=
      continuous_snd.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))
    have hclopen : IsClopen (γ ⁻¹' Set.range e) :=
      ⟨hclosed.preimage hγ, hopen.preimage hγ⟩
    have hne : (γ ⁻¹' Set.range e).Nonempty := ⟨0, ⟨p, (h0 (e p)).symm⟩⟩
    have huniv : γ ⁻¹' Set.range e = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    have ht : t ∈ γ ⁻¹' Set.range e := by rw [huniv]; trivial
    exact ht
  have hstay_symm : ∀ (t : I) (q : A), (Φ.symm (t, e q)).2 ∈ Set.range e := fun t q ↦ by
    let γ : I → X := fun s ↦ (Φ.symm (s, e q)).2
    have hγ : Continuous γ :=
      continuous_snd.comp (Φ.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have hclopen : IsClopen (γ ⁻¹' Set.range e) :=
      ⟨hclosed.preimage hγ, hopen.preimage hγ⟩
    have h0q : Φ (0, e q) = (0, e q) := Prod.ext (hfst 0 (e q)) (h0 (e q))
    have hsymm0 : (Φ.symm (0, e q)).2 = e q :=
      congrArg Prod.snd (Φ.symm_apply_eq.mpr h0q.symm)
    have hne : (γ ⁻¹' Set.range e).Nonempty := ⟨0, ⟨q, hsymm0.symm⟩⟩
    have huniv : γ ⁻¹' Set.range e = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    have ht : t ∈ γ ⁻¹' Set.range e := by rw [huniv]; trivial
    exact ht
  have her : ∀ {x : X}, x ∈ Set.range e → e (r x) = x := by
    rintro _ ⟨p, rfl⟩
    rw [hre p]
  let Φ₀ : (I × A) ≃ₜ (I × A) :=
    { toFun := fun ⟨t, p⟩ ↦ (t, r (Φ (t, e p)).2)
      invFun := fun ⟨t, q⟩ ↦ (t, r (Φ.symm (t, e q)).2)
      left_inv := fun ⟨t, p⟩ ↦ by
        dsimp only
        have hpair : (t, e (r (Φ (t, e p)).2)) = Φ (t, e p) :=
          Prod.ext (hfst t (e p)).symm (her (hstay t p))
        rw [hpair, Φ.symm_apply_apply, hre p]
      right_inv := fun ⟨t, q⟩ ↦ by
        dsimp only
        have hpair : (t, e (r (Φ.symm (t, e q)).2)) = Φ.symm (t, e q) :=
          Prod.ext (hsymm_fst t (e q)).symm (her (hstay_symm t q))
        rw [hpair, Φ.apply_symm_apply, hre q]
      continuous_toFun := continuous_fst.prodMk
        (hr.comp (continuous_snd.comp
          (Φ.continuous.comp (continuous_fst.prodMk (he.comp continuous_snd)))))
      continuous_invFun := continuous_fst.prodMk
        (hr.comp (continuous_snd.comp
          (Φ.symm.continuous.comp (continuous_fst.prodMk (he.comp continuous_snd))))) }
  refine ⟨Φ₀, fun _ _ ↦ rfl, fun t a ha ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · change r (Φ (t, e a)).2 = a
    rw [hfix t (e a) (heB ⟨a, ha, rfl⟩), hre a]
  · change r (Φ (0, e p)).2 = p
    rw [h0 (e p), Homeomorph.one_apply, hre p]
  · change r (Φ (1, e p)).2 = f p
    rw [h1 (e p), hF_e p, hre (f p)]

/-- Boundary/connectedness sharpness counterexample: on the compact orientable $2$-manifold with
boundary `CompactAnnulus ⊕ CompactAnnulus`, independent boundary-fixing Dehn twists on the two
annular components embed `Multiplicative (ℤ × ℤ)` into
`RelMappingClassGroup (CompactAnnulus ⊕ CompactAnnulus) (manifoldBoundary2 _)`, which is therefore
not virtually free. -/
theorem not_isVirtuallyFree_relMappingClassGroup_compactAnnulus_sum :
    ¬ IsVirtuallyFree
      (Homeomorph.RelMappingClassGroup
        (TopologicalSpace.CompactAnnulus ⊕ TopologicalSpace.CompactAnnulus)
        (TopologicalSpace.manifoldBoundary2
          (TopologicalSpace.CompactAnnulus ⊕ TopologicalSpace.CompactAnnulus))) := by
  have hbd :
      TopologicalSpace.manifoldBoundary2
          (TopologicalSpace.CompactAnnulus ⊕ TopologicalSpace.CompactAnnulus) =
        Sum.inl '' TopologicalSpace.annulusBoundary ∪
          Sum.inr '' TopologicalSpace.annulusBoundary := by
    rw [manifoldBoundary2_sum, TopologicalSpace.manifoldBoundary2_compactAnnulus]
  rw [hbd]
  intro hVF
  let B : Set (TopologicalSpace.CompactAnnulus ⊕ TopologicalSpace.CompactAnnulus) :=
    Sum.inl '' TopologicalSpace.annulusBoundary ∪ Sum.inr '' TopologicalSpace.annulusBoundary
  let ψ : Multiplicative (ℤ × ℤ) →*
      Homeomorph.RelMappingClassGroup
        (TopologicalSpace.CompactAnnulus ⊕ TopologicalSpace.CompactAnnulus) B :=
    { toFun := fun g ↦
        TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g).1 *
          TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g).2
      map_one' := by simp [toAdd_one]
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
          TopologicalSpace.IsAnnularCollar.dehnTwistClass_add]
        have hcomm := TopologicalSpace.commute_dehnTwistClass_inl_inr
          (Multiplicative.toAdd g₂).1 (Multiplicative.toAdd g₁).2
        calc
          (TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₁).1 *
              TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₂).1) *
            (TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₁).2 *
              TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₂).2)
            = TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₁).1 *
              (TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₂).1 *
                TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₁).2) *
              TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₂).2 := by
              group
          _ = TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₁).1 *
              (TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₁).2 *
                TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₂).1) *
              TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₂).2 := by
              rw [hcomm.eq]
          _ = (TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₁).1 *
              TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₁).2) *
            (TopologicalSpace.isAnnularCollar_inl.dehnTwistClass (Multiplicative.toAdd g₂).1 *
              TopologicalSpace.isAnnularCollar_inr.dehnTwistClass (Multiplicative.toAdd g₂).2) := by
              group }
  have hψ_inj : Function.Injective ψ := by
    refine (injective_iff_map_eq_one ψ).mpr fun g hg ↦ ?_
    set k : ℤ := (Multiplicative.toAdd g).1
    set m : ℤ := (Multiplicative.toAdd g).2
    have hmk : Homeomorph.RelMappingClassGroup.mk
        (TopologicalSpace.isAnnularCollar_inl.relTwist k *
          TopologicalSpace.isAnnularCollar_inr.relTwist m) = 1 := by
      simpa only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul,
        TopologicalSpace.IsAnnularCollar.dehnTwistClass_def] using hg
    have hiso : Homeomorph.IsRelIsotopic B 1
        (TopologicalSpace.isAnnularCollar_inl.twistHomeomorph k *
          TopologicalSpace.isAnnularCollar_inr.twistHomeomorph m) := by
      simpa only [Subgroup.coe_mul, TopologicalSpace.IsAnnularCollar.coe_relTwist] using
        Homeomorph.RelMappingClassGroup.mk_eq_one_iff.mp hmk
    let p₀ : TopologicalSpace.CompactAnnulus := (0, ⟨0, le_rfl, zero_le_one⟩)
    have hFL : ∀ p : TopologicalSpace.CompactAnnulus,
        (TopologicalSpace.isAnnularCollar_inl.twistHomeomorph k *
          TopologicalSpace.isAnnularCollar_inr.twistHomeomorph m) (Sum.inl p) =
          Sum.inl (TopologicalSpace.annulusTwistHomeo k p) := fun p ↦ by
      rw [Homeomorph.mul_apply,
        TopologicalSpace.isAnnularCollar_inr.twistHomeomorph_apply_of_notMem_range m
          (by rintro ⟨q, hq⟩; simp at hq)]
      simpa using TopologicalSpace.isAnnularCollar_inl.twistHomeomorph_apply_collar k p
    have hFR : ∀ p : TopologicalSpace.CompactAnnulus,
        (TopologicalSpace.isAnnularCollar_inl.twistHomeomorph k *
          TopologicalSpace.isAnnularCollar_inr.twistHomeomorph m) (Sum.inr p) =
          Sum.inr (TopologicalSpace.annulusTwistHomeo m p) := fun p ↦ by
      rw [Homeomorph.mul_apply]
      have h1 : TopologicalSpace.isAnnularCollar_inr.twistHomeomorph m (Sum.inr p) =
          Sum.inr (TopologicalSpace.annulusTwistHomeo m p) := by
        simpa using TopologicalSpace.isAnnularCollar_inr.twistHomeomorph_apply_collar m p
      rw [h1]
      exact TopologicalSpace.isAnnularCollar_inl.twistHomeomorph_apply_of_notMem_range k
        (by rintro ⟨q, hq⟩; simp at hq)
    have hisoL : Homeomorph.IsRelIsotopic TopologicalSpace.annulusBoundary 1
        (TopologicalSpace.annulusTwistHomeo k) :=
      isRelIsotopic_of_clopen_retract continuous_inl
        (continuous_id.sumElim (continuous_const (y := p₀)))
        (fun _ ↦ rfl) Topology.IsOpenEmbedding.inl.isOpen_range
        Topology.IsClosedEmbedding.inl.isClosed_range Set.subset_union_left hFL hiso
    have hisoR : Homeomorph.IsRelIsotopic TopologicalSpace.annulusBoundary 1
        (TopologicalSpace.annulusTwistHomeo m) :=
      isRelIsotopic_of_clopen_retract continuous_inr
        ((continuous_const (y := p₀)).sumElim continuous_id)
        (fun _ ↦ rfl) Topology.IsOpenEmbedding.inr.isOpen_range
        Topology.IsClosedEmbedding.inr.isClosed_range Set.subset_union_right hFR hiso
    have hk : k = 0 := by
      have h1 : TopologicalSpace.annulusTwistHom (Multiplicative.ofAdd k) =
          TopologicalSpace.annulusTwistHom (Multiplicative.ofAdd 0) := by
        rw [TopologicalSpace.annulusTwistHom_ofAdd,
          Homeomorph.RelMappingClassGroup.mk_eq_one_iff.mpr hisoL,
          TopologicalSpace.annulusTwistHom_ofAdd, TopologicalSpace.annulusTwist_zero, map_one]
      exact Multiplicative.ofAdd.injective (TopologicalSpace.annulusTwistHom_injective h1)
    have hm : m = 0 := by
      have h1 : TopologicalSpace.annulusTwistHom (Multiplicative.ofAdd m) =
          TopologicalSpace.annulusTwistHom (Multiplicative.ofAdd 0) := by
        rw [TopologicalSpace.annulusTwistHom_ofAdd,
          Homeomorph.RelMappingClassGroup.mk_eq_one_iff.mpr hisoR,
          TopologicalSpace.annulusTwistHom_ofAdd, TopologicalSpace.annulusTwist_zero, map_one]
      exact Multiplicative.ofAdd.injective (TopologicalSpace.annulusTwistHom_injective h1)
    exact Multiplicative.toAdd.injective (Prod.ext hk hm)
  have hVF_sub : IsVirtuallyFree ψ.range := hVF.subgroup ψ.range
  exact not_isVirtuallyFree_multiplicative_prod_int
    ((MonoidHom.ofInjective hψ_inj).isVirtuallyFree_iff.mpr hVF_sub)

end SharpnessCounterexamples

end Group
