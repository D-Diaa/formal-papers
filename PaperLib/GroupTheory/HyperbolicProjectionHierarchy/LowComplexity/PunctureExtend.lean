module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceHierarchy.Defs
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import PaperLib.Topology.SurfaceMappingClass.Defs
public import TauCeti.LowDimTopology.Handlebody.Basic
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

import PaperLib.Topology.Homeomorph.Homogeneous
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Low-Genus Handlebody Frontiers, Boundarylessness, and Puncture Extension

This module bridges the handlebody-based definition `TopologicalSpace.IsOrientableSurfaceOfType`
for `g ≤ 1` and `b = 0` to standard punctured models on `OnePoint ℂ` and `Circle × Circle`, and
develops unique extension of homeomorphisms and ambient isotopies across finite puncture sets:

1. **Handlebody boundary homeomorphisms**: `frontier (TauCeti.handlebody 0) ≃ₜ OnePoint ℂ` and
   `frontier (TauCeti.handlebody 1) ≃ₜ Circle × Circle`.
2. **Plane charts, punctured-connected basis, and empty manifold boundary**: every open subset of
   `OnePoint ℂ` or `Circle × Circle` admits plane charts into `ℝ × ℝ`, has empty
   `manifoldBoundary2`, and satisfies `RelMappingClassGroup X (manifoldBoundary2 X) ≃*
   MappingClassGroup X`.
3. **Puncture extension and pure mapping class subgroup**: on any compact Hausdorff space `M`
   with a neighborhood basis of punctured-connected sets, every `f : ↥Sᶜ ≃ₜ ↥Sᶜ` (for finite
   `S ⊆ M`) extends uniquely to `M ≃ₜ M` preserving `S`, and every ambient isotopy of `↥Sᶜ`
   extends uniquely to an ambient isotopy of `M` fixing `S` pointwise. Consequently, the pure
   mapping class subgroup has finite index in `MappingClassGroup ↥Sᶜ`.
4. **Standard puncture normalization**: every `(g, 0, n)` orientable surface with `3g + n ≤ 4`
   is homeomorphic to one of the seven standard spaces (`OnePoint ℂ`, `ℂ`, `ℂ \ {0}`,
   `ℂ \ {0, 1}`, `ℂ \ {0, 1, 2}`, `Circle × Circle`, `Circle × Circle \ {(1, 1)}`).

## Main declarations

- `TopologicalSpace.nonempty_frontierHandlebodyZero_homeomorph_onePoint`
- `TopologicalSpace.nonempty_frontierHandlebodyOne_homeomorph_torus`
- `TopologicalSpace.HasPuncturedConnectedBasis`
- `TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex`
- `TopologicalSpace.hasPuncturedConnectedBasis_torus`
- `Homeomorph.relMappingClassGroupMulEquivOfPlaneCharts`
- `Homeomorph.punctureExtend`, `Homeomorph.punctureExtendHom`, `Homeomorph.punctureExtendIsotopy`
- `Homeomorph.MappingClassGroup.pureSubgroup`,
  `Homeomorph.MappingClassGroup.finiteIndex_pureSubgroup`
- `TopologicalSpace.nonempty_standardModel_onePoint_zero` through
  `TopologicalSpace.nonempty_standardModel_torus_one`
-/

public section

noncomputable section

open Metric Set Filter Topology Complex
open scoped unitInterval MatrixGroups

/-! ### 1. Handlebody Frontier Homeomorphisms (`g = 0` and `g = 1`) -/

namespace TopologicalSpace

private lemma frontier_closedBall_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    frontier (closedBall (0 : E) 1) = sphere (0 : E) 1 := by
  rw [frontier, isClosed_closedBall.closure_eq, interior_closedBall 0 one_ne_zero,
    closedBall_sdiff_ball]

private lemma isOpenEmbedding_image_interior {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (s : Set X) :
    f '' interior s = interior (f '' s) := by
  apply subset_antisymm
  · exact interior_maximal (Set.image_mono interior_subset) (hf.isOpenMap _ isOpen_interior)
  · intro y hy
    have hy_mem : y ∈ f '' s := interior_subset hy
    rcases hy_mem with ⟨x, -, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hpre_open : IsOpen (f ⁻¹' interior (f '' s)) := isOpen_interior.preimage hf.continuous
    have hpre_sub : f ⁻¹' interior (f '' s) ⊆ s := by
      intro z hz
      have hfz : f z ∈ f '' s := interior_subset hz
      rcases hfz with ⟨w, hw, hEq⟩
      exact hf.injective hEq ▸ hw
    exact interior_maximal hpre_sub hpre_open hy

/-- The frontier of `TauCeti.handlebody 0` is homeomorphic to the Riemann sphere `OnePoint ℂ`. -/
theorem nonempty_frontierHandlebodyZero_homeomorph_onePoint :
    Nonempty (frontier (TauCeti.handlebody 0) ≃ₜ OnePoint ℂ) := by
  have hfr : frontier (TauCeti.handlebody 0) = sphere (0 : ℂ × ℝ) 1 := by
    rw [TauCeti.handlebody_zero]
    exact frontier_closedBall_normed
  have hfin : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let e1 : frontier (TauCeti.handlebody 0) ≃ₜ sphere (0 : ℂ × ℝ) 1 := Homeomorph.setCongr hfr
  let e2 : sphere (0 : ℂ × ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq hfin
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := e2 ⟨(1, 0), by simp⟩
  let e3 : OnePoint (Fin 2 → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    TauCeti.onePointHomeomorphSphere 2 s₀
  let e4 : (Fin 2 → ℝ) ≃ₜ ℂ :=
    (Homeomorph.finTwoArrow (X := ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph
  exact ⟨(e1.trans e2).trans (e3.symm.trans e4.onePointCongr)⟩

private def polarAnnulusOpenEmb :
    (Ioi (0 : ℝ) × ℝ) × Circle → ℂ × ℝ :=
  fun p => ((p.1.1 : ℝ) • (p.2 : ℂ), p.1.2)

private lemma isOpenEmbedding_polarAnnulusOpenEmb :
    IsOpenEmbedding polarAnnulusOpenEmb := by
  let e1 : (Ioi (0 : ℝ) × ℝ) × Circle ≃ₜ (Circle × Ioi (0 : ℝ)) × ℝ :=
    { toFun := fun p => ((p.2, p.1.1), p.1.2)
      invFun := fun q => ((q.1.2, q.2), q.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e2 : Circle × Ioi (0 : ℝ) ≃ₜ ({(0 : ℂ)}ᶜ : Set ℂ) :=
    (Circle.homeomorphSphere.prodCongr (Homeomorph.refl _)).trans
      (homeomorphUnitSphereProd ℂ).symm
  let e3 : (Ioi (0 : ℝ) × ℝ) × Circle ≃ₜ ({(0 : ℂ)}ᶜ : Set ℂ) × ℝ :=
    e1.trans (e2.prodCongr (Homeomorph.refl ℝ))
  have hcomp :
      polarAnnulusOpenEmb = (fun q : ({(0 : ℂ)}ᶜ : Set ℂ) × ℝ => ((q.1 : ℂ), q.2)) ∘ e3 := by
    ext ⟨⟨r, t⟩, u⟩ <;> simp [polarAnnulusOpenEmb, e3, e2, e1, homeomorphUnitSphereProd,
      Circle.coe_homeomorphSphere_apply]
  rw [hcomp]
  have hj : IsOpenEmbedding (fun q : ({(0 : ℂ)}ᶜ : Set ℂ) × ℝ => ((q.1 : ℂ), q.2)) :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  exact hj.comp e3.isOpenEmbedding

/-- The frontier of `TauCeti.handlebody 1` is homeomorphic to the two-torus `Circle × Circle`. -/
theorem nonempty_frontierHandlebodyOne_homeomorph_torus :
    Nonempty (frontier (TauCeti.handlebody 1) ≃ₜ Circle × Circle) := by
  let rectIoi : Set (Ioi (0 : ℝ) × ℝ) :=
    {p | (p.1 : ℝ) ∈ Icc (2⁻¹ : ℝ) 2 ∧ p.2 ∈ Icc (-1 : ℝ) 1}
  let rectProd : Set ((Ioi (0 : ℝ) × ℝ) × Circle) := rectIoi ×ˢ univ
  have himg : polarAnnulusOpenEmb '' rectProd = TauCeti.handlebody 1 := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨⟨r, t'⟩, u⟩, ⟨⟨hr, ht'⟩, -⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hz, rfl⟩
      rw [TauCeti.mem_handlebody, TauCeti.planarSurface_one]
      have hnorm : ‖z‖ = r := by
        rw [← hz, norm_smul, Real.norm_of_nonneg r.2.le, Circle.norm_coe, mul_one]
      exact ⟨by simpa [hnorm] using hr, ht'⟩
    · intro hmem
      rw [TauCeti.mem_handlebody, TauCeti.planarSurface_one] at hmem
      rcases hmem with ⟨⟨h1, h2⟩, ht⟩
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h1)
      have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u : Circle := ⟨(‖z‖⁻¹ : ℝ) • z, by
        change dist ((‖z‖⁻¹ : ℝ) • z) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le),
          inv_mul_cancel₀ hrpos.ne']⟩
      refine ⟨((⟨‖z‖, hrpos⟩, t), u), ⟨⟨⟨h1, h2⟩, ht⟩, trivial⟩, ?_⟩
      ext
      · change ‖z‖ • ((‖z‖⁻¹ : ℝ) • z) = z
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      · rfl
  have hj := isOpenEmbedding_polarAnnulusOpenEmb
  have hfr_eq : polarAnnulusOpenEmb '' frontier rectProd = frontier (TauCeti.handlebody 1) := by
    rw [← himg]
    have hcl : IsClosed (polarAnnulusOpenEmb '' rectProd) := himg ▸ TauCeti.isClosed_handlebody 1
    have hcl_pre : IsClosed rectProd := by
      rw [← hj.injective.preimage_image rectProd]
      exact hcl.preimage hj.continuous
    rw [frontier, frontier, hcl.closure_eq, hcl_pre.closure_eq,
      ← isOpenEmbedding_image_interior hj rectProd, Set.image_sdiff hj.injective]
  have hfr_prod : frontier rectProd = frontier rectIoi ×ˢ (univ : Set Circle) :=
    frontier_prod_univ_eq rectIoi
  let jIoi : Ioi (0 : ℝ) × ℝ → ℝ × ℝ := fun p => (p.1, p.2)
  have hjIoi : IsOpenEmbedding jIoi :=
    (isOpen_Ioi.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  let rectR : Set (ℝ × ℝ) := Icc (2⁻¹ : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1
  have himgR : jIoi '' rectIoi = rectR := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨⟨r, hr⟩, y'⟩, ⟨h1, h2⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨⟨h1, h2⟩, hy⟩
      exact ⟨(⟨x, lt_of_lt_of_le (by norm_num) h1⟩, y), ⟨⟨h1, h2⟩, hy⟩, rfl⟩
  have hfrR : jIoi '' frontier rectIoi = frontier rectR := by
    rw [← himgR]
    have hclR : IsClosed (jIoi '' rectIoi) := himgR.symm ▸ (isClosed_Icc.prod isClosed_Icc)
    have hcl_pre : IsClosed rectIoi := by
      rw [← hjIoi.injective.preimage_image rectIoi]
      exact hclR.preimage hjIoi.continuous
    rw [frontier, frontier, hclR.closure_eq, hcl_pre.closure_eq,
      ← isOpenEmbedding_image_interior hjIoi rectIoi, Set.image_sdiff hjIoi.injective]
  let aff : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (5 / 4 + 3 / 4 * p.1, p.2)
      invFun := fun q => (4 / 3 * (q.1 - 5 / 4), q.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp; ring) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have haff_img : aff '' closedBall (0 : ℝ × ℝ) 1 = rectR := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, abs_le, rectR, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hv1, hv2⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine ⟨(4 / 3 * (x - 5 / 4), y), ⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, ?_⟩
      exact Prod.ext (by dsimp [aff]; ring) rfl
  have hfr_aff : aff '' sphere (0 : ℝ × ℝ) 1 = frontier rectR := by
    rw [← frontier_closedBall_normed, aff.image_frontier, haff_img]
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let eRectFr : frontier rectR ≃ₜ Circle :=
    ((aff.image (sphere (0 : ℝ × ℝ) 1)).trans (Homeomorph.setCongr hfr_aff)).symm.trans
      ((TauCeti.sphereHomeomorphOfFinrankEq hfin2).trans Circle.homeomorphSphere.symm)
  let eIoiFr : frontier rectIoi ≃ₜ frontier rectR :=
    (hjIoi.homeomorphImage (frontier rectIoi)).trans (Homeomorph.setCongr hfrR)
  let e1 : frontier (TauCeti.handlebody 1) ≃ₜ frontier rectProd :=
    ((hj.homeomorphImage (frontier rectProd)).trans (Homeomorph.setCongr hfr_eq)).symm
  let e2 : frontier rectProd ≃ₜ frontier rectIoi × Circle :=
    (Homeomorph.setCongr hfr_prod).trans
      ((Homeomorph.Set.prod (frontier rectIoi) (univ : Set Circle)).trans
        ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Circle)))
  exact ⟨e1.trans (e2.trans ((eIoiFr.trans eRectFr).prodCongr (Homeomorph.refl Circle)))⟩

/-! ### 2. Plane Charts, Punctured-Connected Basis, and Empty Manifold Boundary -/

/-- A topological space has a *punctured-connected neighborhood basis* if every point admits
arbitrarily small neighborhoods `V` such that `V \ {x}` is connected (and hence nonempty). -/
def HasPuncturedConnectedBasis (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})

private lemma one_lt_rank_real_complex : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

/-- Every space covered by open partial homeomorphisms into `ℂ` has a punctured-connected
neighborhood basis. -/
theorem hasPuncturedConnectedBasis_of_complexCharts {M : Type*} [TopologicalSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M ℂ, x ∈ e.source) :
    HasPuncturedConnectedBasis M := by
  intro x U hU
  obtain ⟨e, hxe⟩ := hchart x
  exact TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source
    one_lt_rank_real_complex e hxe hU

/-- Every point of `OnePoint ℂ` has a complex chart. -/
theorem forall_complexChart_onePointComplex (x : OnePoint ℂ) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, x ∈ e.source := by
  induction x using OnePoint.rec with
  | infty => exact ⟨OnePoint.invChart, by simp⟩
  | coe z => exact ⟨OnePoint.affineChart, by simp⟩

/-- Every point of `Circle × Circle` has a complex chart. -/
theorem forall_complexChart_torus (p : Circle × Circle) :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ, p ∈ e.source := by
  let c : OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)) :=
    @chartAt _ _ _ _ TauCeti.torusChartedSpace p
  let toComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
      ((Homeomorph.finTwoArrow (X := ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph)
  refine ⟨c.trans toComplex.toOpenPartialHomeomorph, ?_⟩
  exact ⟨@mem_chart_source _ _ _ _ TauCeti.torusChartedSpace p, trivial⟩

/-- `OnePoint ℂ` has a punctured-connected neighborhood basis. -/
theorem hasPuncturedConnectedBasis_onePointComplex :
    HasPuncturedConnectedBasis (OnePoint ℂ) :=
  hasPuncturedConnectedBasis_of_complexCharts forall_complexChart_onePointComplex

/-- `Circle × Circle` has a punctured-connected neighborhood basis. -/
theorem hasPuncturedConnectedBasis_torus :
    HasPuncturedConnectedBasis (Circle × Circle) :=
  hasPuncturedConnectedBasis_of_complexCharts forall_complexChart_torus

/-- Every open subset of a space with complex charts admits plane charts into `ℝ × ℝ`. -/
theorem forall_planeChart_subtype_of_isOpen {M : Type*} [TopologicalSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M ℂ, x ∈ e.source)
    {U : Set M} (hU : IsOpen U) (x : U) :
    ∃ ψ : OpenPartialHomeomorph U (ℝ × ℝ), x ∈ ψ.source := by
  have _ : Nonempty U := ⟨x⟩
  obtain ⟨e, hxe⟩ := hchart x.1
  let emb : OpenPartialHomeomorph U M := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  refine ⟨(emb.trans e).trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · simp [emb]
  · simpa [emb] using hxe

/-- Every space admitting plane charts at all points has empty `manifoldBoundary2`. -/
theorem manifoldBoundary2_eq_empty_of_planeCharts {X : Type*} [TopologicalSpace X]
    (hplane : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ ψ.source) :
    manifoldBoundary2 X = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  obtain ⟨ψ, hxψ⟩ := hplane x
  exact notMem_manifoldBoundary2_of_exists_planeChart ψ hxψ

end TopologicalSpace

namespace Homeomorph

/-- For any space admitting plane charts at all points, its relative mapping class group modulo
`manifoldBoundary2 X` is canonically isomorphic to `MappingClassGroup X`. -/
def relMappingClassGroupMulEquivOfPlaneCharts {X : Type*} [TopologicalSpace X]
    (hplane : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ ψ.source) :
    RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) ≃* MappingClassGroup X :=
  (RelMappingClassGroup.setCongr
    (TopologicalSpace.manifoldBoundary2_eq_empty_of_planeCharts hplane)).trans
    (relMappingClassGroupEmptyMulEquiv X)

/-! ### 3. Puncture Extension for Homeomorphisms and Ambient Isotopies -/

section PunctureExtension

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
private lemma connected_subset_open_of_disjoint_frontier {W A : Set M}
    (hW : IsConnected W) (hA : IsOpen A) (hmeet : (W ∩ A).Nonempty)
    (hdisj : Disjoint W (frontier A)) : W ⊆ A := by
  have hsub : W ⊆ A ∪ (closure A)ᶜ := by
    intro w hw
    by_cases hcl : w ∈ closure A
    · left
      have hnf : w ∉ frontier A := Set.disjoint_left.mp hdisj hw
      rw [frontier, hA.interior_eq, Set.mem_sdiff] at hnf
      by_contra hna
      exact hnf ⟨hcl, hna⟩
    · exact Or.inr hcl
  have hdisj_sides : Disjoint A (closure A)ᶜ :=
    Set.disjoint_left.mpr fun _ hwA hwcl => hwcl (subset_closure hwA)
  exact hW.isPreconnected.subset_left_of_subset_union hA isClosed_closure.isOpen_compl
    hdisj_sides hsub hmeet

private lemma exists_open_closure_subset_sdiff {S : Set M} (hS : S.Finite) {y : M}
    {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ A : Set M, IsOpen A ∧ y ∈ A ∧ closure A ⊆ U ∧ frontier A ⊆ Sᶜ := by
  have hSdiff_closed : IsClosed (S \ {y}) := (hS.subset Set.sdiff_subset).isClosed
  have hC_open : IsOpen (interior U ∩ (S \ {y})ᶜ) :=
    isOpen_interior.inter hSdiff_closed.isOpen_compl
  have hyC : y ∈ interior U ∩ (S \ {y})ᶜ :=
    ⟨mem_interior_iff_mem_nhds.mpr hU, fun hy => hy.2 rfl⟩
  obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hC_open.mem_nhds hyC)
  refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK_nhds, ?_, ?_⟩
  · exact (closure_minimal interior_subset hK_closed).trans
      (hK_sub.trans (inter_subset_left.trans interior_subset))
  · intro x hx
    rw [frontier, isOpen_interior.interior_eq] at hx
    have hxC : x ∈ interior U ∩ (S \ {y})ᶜ :=
      hK_sub (closure_minimal interior_subset hK_closed hx.1)
    intro hxS
    have hxy : x ≠ y := fun hEq => hx.2 (hEq ▸ mem_interior_iff_mem_nhds.mpr hK_nhds)
    exact hxC.2 ⟨hxS, hxy⟩

omit [CompactSpace M] in
private lemma isConnected_preimage_subtypeVal {S : Set M} (hS : S.Finite)
    {T : Set M} (hT_sub : T ⊆ Sᶜ) (hT_conn : IsConnected T) :
    IsConnected ((Subtype.val : ↥Sᶜ → M) ⁻¹' T) := by
  have hj_open : IsOpenEmbedding (Subtype.val : ↥Sᶜ → M) :=
    hS.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hT_conn.nonempty
    exact ⟨⟨x, hT_sub hx⟩, hx⟩
  · intro U₁ U₂ hU₁ hU₂ hsub h1 h2
    obtain ⟨w, hwT, hw1, hw2⟩ :=
      hT_conn.isPreconnected (Subtype.val '' U₁) (Subtype.val '' U₂)
        (hj_open.isOpenMap _ hU₁) (hj_open.isOpenMap _ hU₂)
        (by
          intro x hx
          have hxS : x ∈ Sᶜ := hT_sub hx
          rcases hsub (show (⟨x, hxS⟩ : ↥Sᶜ) ∈ Subtype.val ⁻¹' T from hx) with h | h
          · exact Or.inl ⟨⟨x, hxS⟩, h, rfl⟩
          · exact Or.inr ⟨⟨x, hxS⟩, h, rfl⟩)
        (by
          obtain ⟨z, hzT, hz1⟩ := h1
          exact ⟨z.1, hzT, ⟨z, hz1, rfl⟩⟩)
        (by
          obtain ⟨z, hzT, hz2⟩ := h2
          exact ⟨z.1, hzT, ⟨z, hz2, rfl⟩⟩)
    rcases hw1 with ⟨z₁, hz₁U₁, hz₁eq⟩
    rcases hw2 with ⟨z₂, hz₂U₂, hz₂eq⟩
    have hz_eq : z₁ = z₂ := Subtype.ext (hz₁eq.trans hz₂eq.symm)
    exact ⟨z₁, by simpa [hz₁eq] using hwT, hz₁U₁, hz_eq ▸ hz₂U₂⟩

omit [CompactSpace M] in
private lemma neBot_comap_val_nhds (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (s : M) :
    (Filter.comap (Subtype.val : ↥Sᶜ → M) (𝓝 s)).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro U hU
  have hSdiff_nhds : (S \ {s})ᶜ ∈ 𝓝 s :=
    ((hS.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  obtain ⟨V, hV_nhds, hV_sub, hV_conn⟩ := hB s (U ∩ (S \ {s})ᶜ) (Filter.inter_mem hU hSdiff_nhds)
  obtain ⟨x, hxV, hxs⟩ := hV_conn.nonempty
  have hxS : x ∈ Sᶜ := fun hx => (hV_sub hxV).2 ⟨hx, hxs⟩
  exact ⟨⟨x, hxS⟩, (hV_sub hxV).1⟩

omit [CompactSpace M] in
private lemma dense_compl_of_finite (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : Dense (Sᶜ : Set M) := by
  intro s
  rw [mem_closure_iff_nhds]
  intro U hU
  have hnb := neBot_comap_val_nhds hB hS s
  obtain ⟨x, hxU⟩ := (Filter.comap_neBot_iff.mp hnb) U hU
  exact ⟨x.1, hxU, x.2⟩

private lemma exists_tendsto_at_puncture (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) {s : M} (hs : s ∈ S) :
    ∃ y ∈ S, Tendsto (fun z : ↥Sᶜ => (f z : M)) (Filter.comap Subtype.val (𝓝 s)) (𝓝 y) := by
  have hnb : (Filter.comap (Subtype.val : ↥Sᶜ → M) (𝓝 s)).NeBot := neBot_comap_val_nhds hB hS s
  let ℱ : Filter M := Filter.map (fun z : ↥Sᶜ => (f z : M)) (Filter.comap Subtype.val (𝓝 s))
  have hℱ_nb : ℱ.NeBot := hnb.map _
  obtain ⟨y, -, hy_cl⟩ := isCompact_univ.exists_clusterPt (f := ℱ) (by simp)
  have hyS : y ∈ S := by
    by_contra hy_notS
    let y' : ↥Sᶜ := ⟨y, hy_notS⟩
    let x' : ↥Sᶜ := f.symm y'
    have hxs_ne : (x' : M) ≠ s := fun hEq => x'.2 (hEq ▸ hs)
    obtain ⟨W₁, W₂, hW₁, hW₂, hx'W₁, hsW₂, hdisj⟩ := t2_separation hxs_ne
    have hU'_nhds : f.symm ⁻¹' (Subtype.val ⁻¹' W₁) ∈ 𝓝 y' :=
      (f.symm.continuous.continuousAt.preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hW₁.mem_nhds hx'W₁)))
    have hj_open : IsOpenEmbedding (Subtype.val : ↥Sᶜ → M) :=
      hS.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    have hW₃_nhds : Subtype.val '' (f.symm ⁻¹' (Subtype.val ⁻¹' W₁)) ∈ 𝓝 y := by
      have hmap := hj_open.isOpenMap.image_mem_nhds hU'_nhds
      simpa [y'] using hmap
    have hW₂_mem : (fun z : ↥Sᶜ => (f z : M)) '' (Subtype.val ⁻¹' W₂) ∈ ℱ :=
      Filter.image_mem_map (Filter.preimage_mem_comap (hW₂.mem_nhds hsW₂))
    have hInter_nb : (𝓝 y ⊓ ℱ).NeBot := hy_cl
    obtain ⟨w, hwW₃, hwImg⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem_inf hW₃_nhds hW₂_mem)
    rcases hwW₃ with ⟨u, hu, rfl⟩
    rcases hwImg with ⟨z, hzW₂, hfz_eq⟩
    have hfz : f z = u := Subtype.ext hfz_eq
    have hzW₁ : (z : M) ∈ W₁ := by
      have hmem : f.symm (f z) ∈ Subtype.val ⁻¹' W₁ := hfz ▸ hu
      simpa using hmem
    exact Set.disjoint_left.mp hdisj hzW₁ hzW₂
  refine ⟨y, hyS, ?_⟩
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨A, hA_open, hyA, hA_cl_sub, hA_fr_sub⟩ := exists_open_closure_subset_sdiff hS hU
  have hfr_comp : IsCompact (frontier A) := isClosed_frontier.isCompact
  let K₁ : Set ↥Sᶜ := Subtype.val ⁻¹' frontier A
  have hK₁_comp : IsCompact K₁ := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' K₁ = frontier A :=
      Set.image_preimage_eq_iff.mpr fun x hx => ⟨⟨x, hA_fr_sub hx⟩, rfl⟩
    simpa [himg] using hfr_comp
  let K₂ : Set M := Subtype.val '' (f.symm '' K₁)
  have hK₂_closed : IsClosed K₂ :=
    ((hK₁_comp.image f.symm.continuous).image continuous_subtype_val).isClosed
  have hs_notK₂ : s ∉ K₂ := by
    rintro ⟨z, -, rfl⟩
    exact z.2 hs
  have hSdiff_nhds : (S \ {s})ᶜ ∈ 𝓝 s :=
    ((hS.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  obtain ⟨V, hV_nhds, hV_sub, hV_conn⟩ := hB s (K₂ᶜ ∩ (S \ {s})ᶜ)
    (Filter.inter_mem (hK₂_closed.isOpen_compl.mem_nhds hs_notK₂) hSdiff_nhds)
  have hVs_sub : V \ {s} ⊆ Sᶜ := fun x hx hxS => (hV_sub hx.1).2 ⟨hxS, hx.2⟩
  let V' : Set ↥Sᶜ := Subtype.val ⁻¹' (V \ {s})
  have hV'_eq : V' = Subtype.val ⁻¹' V := by
    ext z
    simp only [V', mem_preimage, Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
    intro _ hzs
    exact z.2 (hzs ▸ hs)
  have hV'_conn : IsConnected V' := isConnected_preimage_subtypeVal hS hVs_sub hV_conn
  let W : Set M := (fun z : ↥Sᶜ => (f z : M)) '' V'
  have hW_conn : IsConnected W :=
    hV'_conn.image _ (continuous_subtype_val.comp f.continuous).continuousOn
  have hW_meet : (W ∩ A).Nonempty := by
    have hW_mem : W ∈ ℱ := Filter.image_mem_map (hV'_eq ▸ Filter.preimage_mem_comap hV_nhds)
    have hInter_nb : (𝓝 y ⊓ ℱ).NeBot := hy_cl
    obtain ⟨w, hwA, hwW⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem_inf (hA_open.mem_nhds hyA) hW_mem)
    exact ⟨w, hwW, hwA⟩
  have hW_disj : Disjoint W (frontier A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hzV', rfl⟩ hfr
    have hzK₂ : (z : M) ∈ K₂ := ⟨z, ⟨f z, hfr, f.symm_apply_apply z⟩, rfl⟩
    exact (hV_sub hzV'.1).1 hzK₂
  have hW_sub : W ⊆ U :=
    (connected_subset_open_of_disjoint_frontier hW_conn hA_open hW_meet hW_disj).trans
      (subset_closure.trans hA_cl_sub)
  refine Filter.mem_of_superset (Filter.preimage_mem_comap hV_nhds) ?_
  intro z hzV
  have hzV' : z ∈ V' := hV'_eq.symm ▸ hzV
  exact hW_sub ⟨z, hzV', rfl⟩

private def punctureExtendFun (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) (x : M) : M :=
  @dite _ (x ∈ S) (Classical.propDecidable _)
    (fun hx => Classical.choose (exists_tendsto_at_puncture hB hS f hx))
    (fun hx => (f ⟨x, hx⟩ : M))

private lemma punctureExtendFun_of_mem (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) {x : M} (hx : x ∈ S) :
    punctureExtendFun hB hS f x = Classical.choose (exists_tendsto_at_puncture hB hS f hx) :=
  dite_eq_left hx

private lemma punctureExtendFun_of_notMem (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) {x : M} (hx : x ∉ S) :
    punctureExtendFun hB hS f x = (f ⟨x, hx⟩ : M) :=
  dite_eq_right hx

private lemma continuous_punctureExtendFun (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    Continuous (punctureExtendFun hB hS f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ S
  · rw [← continuousWithinAt_compl_self]
    have hSdiff_nhds : (S \ {x})ᶜ ∈ 𝓝 x :=
      ((hS.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    have hnhds_eq : 𝓝[{x}ᶜ] x = 𝓝[Sᶜ] x := by
      apply le_antisymm
      · rw [nhdsWithin_le_iff]
        filter_upwards [nhdsWithin_le_nhds hSdiff_nhds, self_mem_nhdsWithin] with y hy hyx hyS
        exact hy ⟨hyS, hyx⟩
      · rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin] with y hyS hyx
        exact hyS (hyx ▸ hx)
    rw [ContinuousWithinAt, hnhds_eq]
    have htend : Tendsto (fun z : ↥Sᶜ => (f z : M)) (Filter.comap Subtype.val (𝓝 x))
        (𝓝 (punctureExtendFun hB hS f x)) := by
      rw [punctureExtendFun_of_mem hB hS f hx]
      exact (Classical.choose_spec (exists_tendsto_at_puncture hB hS f hx)).2
    have hmap : Filter.map (Subtype.val : ↥Sᶜ → M) (Filter.comap Subtype.val (𝓝 x)) = 𝓝[Sᶜ] x := by
      rw [Filter.map_comap, Subtype.range_coe, nhdsWithin]
    rw [← hmap, Filter.tendsto_map'_iff]
    refine htend.congr fun z => ?_
    exact (punctureExtendFun_of_notMem hB hS f z.2).symm
  · have hopen : IsOpen (Sᶜ : Set M) := hS.isClosed.isOpen_compl
    have hj_open : IsOpenEmbedding (Subtype.val : ↥Sᶜ → M) := hopen.isOpenEmbedding_subtypeVal
    let x' : ↥Sᶜ := ⟨x, hx⟩
    have hcont : ContinuousAt (fun z : ↥Sᶜ => (f z : M)) x' :=
      (continuous_subtype_val.comp f.continuous).continuousAt
    have htend : Tendsto (punctureExtendFun hB hS f ∘ Subtype.val) (𝓝 x')
        (𝓝 (punctureExtendFun hB hS f x)) := by
      have hEq : (fun z : ↥Sᶜ => (f z : M)) = punctureExtendFun hB hS f ∘ Subtype.val :=
        funext fun z => (punctureExtendFun_of_notMem hB hS f z.2).symm
      rw [← hEq, punctureExtendFun_of_notMem hB hS f hx]
      exact hcont
    have hmap : Filter.map (Subtype.val : ↥Sᶜ → M) (𝓝 x') = 𝓝 x :=
      hj_open.map_nhds_eq x'
    rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
    exact htend

/-- Unique extension of `f : ↥Sᶜ ≃ₜ ↥Sᶜ` to a self-homeomorphism of `M`, when `M` is compact
Hausdorff with a punctured-connected neighborhood basis and `S ⊆ M` is finite. -/
def punctureExtend (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) : M ≃ₜ M where
  toFun := punctureExtendFun hB hS f
  invFun := punctureExtendFun hB hS f.symm
  left_inv := by
    have hcomp : Continuous (punctureExtendFun hB hS f.symm ∘ punctureExtendFun hB hS f) :=
      (continuous_punctureExtendFun hB hS f.symm).comp (continuous_punctureExtendFun hB hS f)
    have hEq := Continuous.ext_on (dense_compl_of_finite hB hS) hcomp continuous_id (by
      intro x hx
      have h1 : punctureExtendFun hB hS f x = (f ⟨x, hx⟩ : M) :=
        punctureExtendFun_of_notMem hB hS f hx
      have h2 : punctureExtendFun hB hS f.symm (f ⟨x, hx⟩ : M) = (f.symm (f ⟨x, hx⟩) : M) :=
        punctureExtendFun_of_notMem hB hS f.symm (f ⟨x, hx⟩).2
      simp [Function.comp_apply, h1, h2])
    exact congrFun hEq
  right_inv := by
    have hcomp : Continuous (punctureExtendFun hB hS f ∘ punctureExtendFun hB hS f.symm) :=
      (continuous_punctureExtendFun hB hS f).comp (continuous_punctureExtendFun hB hS f.symm)
    have hEq := Continuous.ext_on (dense_compl_of_finite hB hS) hcomp continuous_id (by
      intro x hx
      have h1 : punctureExtendFun hB hS f.symm x = (f.symm ⟨x, hx⟩ : M) :=
        punctureExtendFun_of_notMem hB hS f.symm hx
      have h2 : punctureExtendFun hB hS f (f.symm ⟨x, hx⟩ : M) = (f (f.symm ⟨x, hx⟩) : M) :=
        punctureExtendFun_of_notMem hB hS f (f.symm ⟨x, hx⟩).2
      simp [Function.comp_apply, h1, h2])
    exact congrFun hEq
  continuous_toFun := continuous_punctureExtendFun hB hS f
  continuous_invFun := continuous_punctureExtendFun hB hS f.symm

@[simp]
theorem punctureExtend_coe (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) (z : ↥Sᶜ) :
    punctureExtend hB hS f z.1 = (f z : M) :=
  punctureExtendFun_of_notMem hB hS f z.2

@[simp]
theorem punctureExtend_symm (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    (punctureExtend hB hS f).symm = punctureExtend hB hS f.symm := by
  rfl

theorem punctureExtend_eq_of_continuous (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) {g : M → M} (hg : Continuous g)
    (heq : ∀ z : ↥Sᶜ, g z.1 = (f z : M)) :
    g = punctureExtend hB hS f :=
  Continuous.ext_on (dense_compl_of_finite hB hS) hg (punctureExtend hB hS f).continuous
    fun x hx => (heq ⟨x, hx⟩).trans (punctureExtend_coe hB hS f ⟨x, hx⟩).symm

theorem punctureExtend_mem_iff (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) (x : M) :
    punctureExtend hB hS f x ∈ S ↔ x ∈ S := by
  constructor
  · intro hfx
    by_contra hx
    have hval : punctureExtend hB hS f x = (f ⟨x, hx⟩ : M) := punctureExtend_coe hB hS f ⟨x, hx⟩
    exact (f ⟨x, hx⟩).2 (hval ▸ hfx)
  · intro hx
    change punctureExtendFun hB hS f x ∈ S
    rw [punctureExtendFun_of_mem hB hS f hx]
    exact (Classical.choose_spec (exists_tendsto_at_puncture hB hS f hx)).1

/-- `punctureExtend` is a group homomorphism `(↥Sᶜ ≃ₜ ↥Sᶜ) →* (M ≃ₜ M)`. -/
def punctureExtendHom (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : (↥Sᶜ ≃ₜ ↥Sᶜ) →* (M ≃ₜ M) where
  toFun := punctureExtend hB hS
  map_one' := by
    ext x
    have hEq := punctureExtend_eq_of_continuous hB hS 1 continuous_id (fun _ => rfl)
    exact (congrFun hEq x).symm
  map_mul' f g := by
    ext x
    have hEq := punctureExtend_eq_of_continuous hB hS (f * g)
      ((punctureExtend hB hS f).continuous.comp (punctureExtend hB hS g).continuous)
      (fun z => by
        change punctureExtend hB hS f (punctureExtend hB hS g z.1) = ((f (g z) : ↥Sᶜ) : M)
        rw [punctureExtend_coe, punctureExtend_coe])
    exact (congrFun hEq x).symm

@[simp]
theorem punctureExtendHom_apply (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    punctureExtendHom hB hS f = punctureExtend hB hS f := by
  rfl

/-- The induced permutation homomorphism `(↥Sᶜ ≃ₜ ↥Sᶜ) →* Equiv.Perm S`. -/
def puncturePermHom (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : (↥Sᶜ ≃ₜ ↥Sᶜ) →* Equiv.Perm S where
  toFun f :=
    { toFun := fun s => ⟨punctureExtend hB hS f s.1, (punctureExtend_mem_iff hB hS f s.1).mpr s.2⟩
      invFun := fun s =>
        ⟨(punctureExtend hB hS f).symm s.1,
          (punctureExtend_mem_iff hB hS f.symm s.1).mpr s.2⟩
      left_inv := fun s => Subtype.ext ((punctureExtend hB hS f).symm_apply_apply s.1)
      right_inv := fun s => Subtype.ext ((punctureExtend hB hS f).apply_symm_apply s.1) }
  map_one' := by
    ext s
    exact congrArg (fun h : M ≃ₜ M => h s.1) (punctureExtendHom hB hS).map_one
  map_mul' f g := by
    ext s
    exact congrArg (fun h : M ≃ₜ M => h s.1) ((punctureExtendHom hB hS).map_mul f g)

@[simp]
theorem coe_puncturePermHom_apply (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (f : ↥Sᶜ ≃ₜ ↥Sᶜ) (s : S) :
    ((puncturePermHom hB hS f s : S) : M) = punctureExtend hB hS f s.1 := by
  rfl

private lemma punctureExtend_isotopy_near_puncture
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) {s : M} (hs : s ∈ S) {U : Set M} (hU : U ∈ 𝓝 s) :
    ∃ V ∈ 𝓝 s, ∃ A : Set M, IsOpen A ∧ s ∈ A ∧ closure A ⊆ U ∧
      V ⊆ (S \ {s})ᶜ ∧
      ∀ t : I, ∀ z : ↥Sᶜ, (z : M) ∈ V → (Φ.toContinuousMap (t, z) : M) ∈ A := by
  obtain ⟨A, hA_open, hsA, hA_cl_sub, hA_fr_sub⟩ := exists_open_closure_subset_sdiff hS hU
  let K₁ : Set ↥Sᶜ := Subtype.val ⁻¹' frontier A
  have hK₁_comp : IsCompact K₁ := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' K₁ = frontier A :=
      Set.image_preimage_eq_iff.mpr fun x hx => ⟨⟨x, hA_fr_sub hx⟩, rfl⟩
    simpa [himg] using isClosed_frontier.isCompact
  let K_all : Set M :=
    (fun p : I × ↥Sᶜ => (Φ.symm.toContinuousMap p : M)) '' ((_root_.Set.univ : Set I) ×ˢ K₁)
  have hK_all_closed : IsClosed K_all :=
    ((isCompact_univ.prod hK₁_comp).image
      (continuous_subtype_val.comp Φ.symm.toContinuousMap.continuous)).isClosed
  have hs_notK : s ∉ K_all := by
    rintro ⟨p, -, hp⟩
    dsimp only at hp
    exact (Φ.symm.toContinuousMap p).2 (hp ▸ hs)
  have hSdiff_nhds : (S \ {s})ᶜ ∈ 𝓝 s :=
    ((hS.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  have hN_nhds : A ∩ K_allᶜ ∩ (S \ {s})ᶜ ∈ 𝓝 s :=
    Filter.inter_mem
      (Filter.inter_mem (hA_open.mem_nhds hsA) (hK_all_closed.isOpen_compl.mem_nhds hs_notK))
      hSdiff_nhds
  obtain ⟨V, hV_nhds, hV_sub, hV_conn⟩ := hB s _ hN_nhds
  have hVs_sub : V \ {s} ⊆ Sᶜ := fun x hx hxS => (hV_sub hx.1).2 ⟨hxS, hx.2⟩
  obtain ⟨x₀, hx₀V, hx₀s⟩ := hV_conn.nonempty
  let z₀ : ↥Sᶜ := ⟨x₀, hVs_sub ⟨hx₀V, hx₀s⟩⟩
  let γ : I → M := fun t => (Φ.toContinuousMap (t, z₀) : M)
  have hγ_conn : IsConnected (γ '' (_root_.Set.univ : Set I)) :=
    isConnected_univ.image γ (by fun_prop : Continuous γ).continuousOn
  have hγ_meet : (γ '' (_root_.Set.univ : Set I) ∩ A).Nonempty := by
    refine ⟨γ 0, ⟨0, trivial, rfl⟩, ?_⟩
    have h0 : γ 0 = x₀ := congrArg Subtype.val (Φ.map_zero_left z₀)
    rw [h0]
    exact (hV_sub hx₀V).1.1
  have hγ_disj : Disjoint (γ '' (_root_.Set.univ : Set I)) (frontier A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, -, rfl⟩ hfr
    have hz₀_mem : x₀ ∈ K_all := by
      refine ⟨(t, Φ.toContinuousMap (t, z₀)), ⟨trivial, hfr⟩, ?_⟩
      exact congrArg Subtype.val (Φ.symm_apply_apply_slice t z₀)
    exact (hV_sub hx₀V).1.2 hz₀_mem
  have hγ_sub : γ '' (_root_.Set.univ : Set I) ⊆ A :=
    connected_subset_open_of_disjoint_frontier hγ_conn hA_open hγ_meet hγ_disj
  let V' : Set ↥Sᶜ := Subtype.val ⁻¹' (V \ {s})
  have hV'_conn : IsConnected V' := isConnected_preimage_subtypeVal hS hVs_sub hV_conn
  refine ⟨V, hV_nhds, A, hA_open, hsA, hA_cl_sub, fun x hx => (hV_sub hx).2, fun t z hzV => ?_⟩
  let W_t : Set M := (fun w : ↥Sᶜ => (Φ.toContinuousMap (t, w) : M)) '' V'
  have hWt_conn : IsConnected W_t :=
    hV'_conn.image _
      (by fun_prop : Continuous fun w : ↥Sᶜ => (Φ.toContinuousMap (t, w) : M)).continuousOn
  have hWt_meet : (W_t ∩ A).Nonempty :=
    ⟨γ t, ⟨z₀, ⟨hx₀V, hx₀s⟩, rfl⟩, hγ_sub ⟨t, trivial, rfl⟩⟩
  have hWt_disj : Disjoint W_t (frontier A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hwV', rfl⟩ hfr
    have hw_mem : (w : M) ∈ K_all := by
      refine ⟨(t, Φ.toContinuousMap (t, w)), ⟨trivial, hfr⟩, ?_⟩
      exact congrArg Subtype.val (Φ.symm_apply_apply_slice t w)
    exact (hV_sub hwV'.1).1.2 hw_mem
  have hWt_sub : W_t ⊆ A :=
    connected_subset_open_of_disjoint_frontier hWt_conn hA_open hWt_meet hWt_disj
  have hzs : (z : M) ≠ s := fun hEq => z.2 (hEq ▸ hs)
  exact hWt_sub ⟨z, ⟨hzV, hzs⟩, rfl⟩

private lemma punctureExtend_isotopy_fixes (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) (t : I) {s : M} (hs : s ∈ S) :
    punctureExtend hB hS (Φ.homeomorph t) s = s := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hsU₁, hfsU₂, hdisj⟩ := t2_separation (Ne.symm hne)
  obtain ⟨V, hV_nhds, A, _, _, hA_cl_sub, _, hV_map⟩ :=
    punctureExtend_isotopy_near_puncture hB hS Φ hs (hU₁.mem_nhds hsU₁)
  have hnb : (Filter.comap (Subtype.val : ↥Sᶜ → M) (𝓝 s)).NeBot := neBot_comap_val_nhds hB hS s
  have htend : Tendsto (fun z : ↥Sᶜ => (Φ.toContinuousMap (t, z) : M))
      (Filter.comap Subtype.val (𝓝 s)) (𝓝 (punctureExtend hB hS (Φ.homeomorph t) s)) := by
    have hcont : ContinuousAt (punctureExtend hB hS (Φ.homeomorph t)) s :=
      (punctureExtend hB hS (Φ.homeomorph t)).continuous.continuousAt
    have hcomap : Tendsto (Subtype.val : ↥Sᶜ → M) (Filter.comap Subtype.val (𝓝 s)) (𝓝 s) :=
      Filter.tendsto_comap
    exact (hcont.tendsto.comp hcomap).congr fun z => by
      change punctureExtend hB hS (Φ.homeomorph t) z.1 = (Φ.toContinuousMap (t, z) : M)
      rw [punctureExtend_coe, TauCeti.AmbientIsotopy.homeomorph_apply]
  have hmem_cl : punctureExtend hB hS (Φ.homeomorph t) s ∈ closure A :=
    isClosed_closure.mem_of_tendsto htend
      (Filter.mem_of_superset (Filter.preimage_mem_comap hV_nhds)
        fun z hz => subset_closure (hV_map t z hz))
  exact Set.disjoint_left.mp hdisj (hA_cl_sub hmem_cl) hfsU₂

private lemma continuous_punctureExtend_isotopy_fun
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) :
    Continuous (fun p : I × M => punctureExtend hB hS (Φ.homeomorph p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀ ∈ S
  · rw [ContinuousAt, punctureExtend_isotopy_fixes hB hS Φ t₀ hx₀, _root_.tendsto_nhds]
    intro U hU hx₀U
    obtain ⟨V, hV_nhds, A, _, _, hA_cl_sub, hV_sdiff, hV_map⟩ :=
      punctureExtend_isotopy_near_puncture hB hS Φ hx₀ (hU.mem_nhds hx₀U)
    have hmem : (_root_.Set.univ : Set I) ×ˢ V ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds Filter.univ_mem hV_nhds
    refine Filter.mem_of_superset hmem ?_
    rintro ⟨t, x⟩ ⟨-, hxV⟩
    by_cases hxx₀ : x = x₀
    · change punctureExtend hB hS (Φ.homeomorph t) x ∈ U
      rw [hxx₀, punctureExtend_isotopy_fixes hB hS Φ t hx₀]
      exact hx₀U
    · have hxS : x ∈ Sᶜ := fun hxS => hV_sdiff hxV ⟨hxS, hxx₀⟩
      have hval := punctureExtend_coe hB hS (Φ.homeomorph t) ⟨x, hxS⟩
      change punctureExtend hB hS (Φ.homeomorph t) x ∈ U
      rw [hval, TauCeti.AmbientIsotopy.homeomorph_apply]
      exact hA_cl_sub (subset_closure (hV_map t ⟨x, hxS⟩ hxV))
  · have hopen : IsOpen (Sᶜ : Set M) := hS.isClosed.isOpen_compl
    have hj_open : IsOpenEmbedding (Subtype.val : ↥Sᶜ → M) := hopen.isOpenEmbedding_subtypeVal
    let e : I × ↥Sᶜ → I × M := fun p => (p.1, p.2.1)
    have he_open : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap hj_open
    let p₀ : I × ↥Sᶜ := (t₀, ⟨x₀, hx₀⟩)
    have hmap : Filter.map e (𝓝 p₀) = 𝓝 (t₀, x₀) := he_open.map_nhds_eq p₀
    rw [ContinuousAt, ← hmap, Filter.tendsto_map'_iff]
    have hcont : ContinuousAt (fun p : I × ↥Sᶜ => (Φ.toContinuousMap p : M)) p₀ :=
      (continuous_subtype_val.comp Φ.toContinuousMap.continuous).continuousAt
    have hEq : (fun p : I × ↥Sᶜ => (Φ.toContinuousMap p : M)) =
        (fun p : I × M => punctureExtend hB hS (Φ.homeomorph p.1) p.2) ∘ e :=
      funext fun p => by
        change (Φ.toContinuousMap p : M) = punctureExtend hB hS (Φ.homeomorph p.1) p.2.1
        rw [punctureExtend_coe, TauCeti.AmbientIsotopy.homeomorph_apply]
    have hval0 : punctureExtend hB hS (Φ.homeomorph t₀) x₀ = (Φ.toContinuousMap p₀ : M) := by
      have hcoe := punctureExtend_coe hB hS (Φ.homeomorph t₀) ⟨x₀, hx₀⟩
      simpa [p₀, TauCeti.AmbientIsotopy.homeomorph_apply] using hcoe
    rw [← hEq, hval0]
    exact hcont

/-- Unique extension of an ambient isotopy `Φ` of `↥Sᶜ` to an ambient isotopy of `M` fixing `S`
pointwise. -/
def punctureExtendIsotopy (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) :
    TauCeti.AmbientIsotopy M where
  toFun p := punctureExtend hB hS (Φ.homeomorph p.1) p.2
  continuous_toFun := continuous_punctureExtend_isotopy_fun hB hS Φ
  map_zero_left' x := by
    have hslice0 : Φ.homeomorph 0 = 1 := by
      ext z
      rw [TauCeti.AmbientIsotopy.homeomorph_apply, Φ.map_zero_left z]
      rfl
    rw [hslice0]
    exact congrArg (fun h : M ≃ₜ M => h x) (punctureExtendHom hB hS).map_one
  isHomeomorph_total' := by
    let H : I × M ≃ₜ I × M :=
      { toFun := fun p => (p.1, punctureExtend hB hS (Φ.homeomorph p.1) p.2)
        invFun := fun p => (p.1, punctureExtend hB hS (Φ.symm.homeomorph p.1) p.2)
        left_inv := fun p => by
          refine Prod.ext rfl ?_
          dsimp only
          rw [Φ.homeomorph_symm p.1, ← punctureExtend_symm]
          exact (punctureExtend hB hS (Φ.homeomorph p.1)).symm_apply_apply p.2
        right_inv := fun p => by
          refine Prod.ext rfl ?_
          dsimp only
          rw [Φ.homeomorph_symm p.1, ← punctureExtend_symm]
          exact (punctureExtend hB hS (Φ.homeomorph p.1)).apply_symm_apply p.2
        continuous_toFun :=
          continuous_fst.prodMk (continuous_punctureExtend_isotopy_fun hB hS Φ)
        continuous_invFun :=
          continuous_fst.prodMk (continuous_punctureExtend_isotopy_fun hB hS Φ.symm) }
    exact H.isHomeomorph

@[simp]
theorem punctureExtendIsotopy_apply (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) (t : I) (x : M) :
    (punctureExtendIsotopy hB hS Φ).toContinuousMap (t, x) =
      punctureExtend hB hS (Φ.homeomorph t) x := by
  rfl

@[simp]
theorem punctureExtendIsotopy_finalHomeomorph (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) :
    (punctureExtendIsotopy hB hS Φ).finalHomeomorph =
      punctureExtend hB hS Φ.finalHomeomorph := by
  have h1 : Φ.homeomorph 1 = Φ.finalHomeomorph := by
    ext z
    rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
  ext x
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    punctureExtendIsotopy_apply, h1]

theorem punctureExtendIsotopy_fixes (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) (Φ : TauCeti.AmbientIsotopy ↥Sᶜ) (t : I) {s : M} (hs : s ∈ S) :
    (punctureExtendIsotopy hB hS Φ).toContinuousMap (t, s) = s :=
  punctureExtend_isotopy_fixes hB hS Φ t hs

/-- If `f : ↥Sᶜ ≃ₜ ↥Sᶜ` is isotopic to the identity, then `punctureExtend f` fixes every point
of `S`. -/
theorem puncturePermHom_eq_one_of_mem_isotopyIdentitySubgroup
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    {f : ↥Sᶜ ≃ₜ ↥Sᶜ} (hf : f ∈ isotopyIdentitySubgroup ↥Sᶜ) :
    puncturePermHom hB hS f = 1 := by
  rw [mem_isotopyIdentitySubgroup_iff] at hf
  obtain ⟨Φ, rfl⟩ := hf
  have h1 : Φ.finalHomeomorph = Φ.homeomorph 1 := by
    ext z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.homeomorph_apply]
  ext s
  rw [coe_puncturePermHom_apply, h1]
  exact punctureExtend_isotopy_fixes hB hS Φ 1 s.2

/-- Extension homomorphism `MappingClassGroup ↥Sᶜ →* MappingClassGroup M`. -/
def MappingClassGroup.punctureExtendHom (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : MappingClassGroup ↥Sᶜ →* MappingClassGroup M :=
  QuotientGroup.lift (isotopyIdentitySubgroup ↥Sᶜ)
    ((MappingClassGroup.mk (X := M)).comp (Homeomorph.punctureExtendHom hB hS)) (by
      intro f hf
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Homeomorph.punctureExtendHom_apply,
        MappingClassGroup.mk_eq_one_iff]
      rw [mem_isotopyIdentitySubgroup_iff] at hf
      obtain ⟨Φ, rfl⟩ := hf
      exact ⟨punctureExtendIsotopy hB hS Φ, punctureExtendIsotopy_finalHomeomorph hB hS Φ⟩)

@[simp]
theorem MappingClassGroup.punctureExtendHom_mk
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    MappingClassGroup.punctureExtendHom hB hS (MappingClassGroup.mk f) =
      MappingClassGroup.mk (punctureExtend hB hS f) := by
  rw [MappingClassGroup.punctureExtendHom]
  conv_lhs => arg 2; rw [MappingClassGroup.mk_def, QuotientGroup.mk'_apply]
  rw [QuotientGroup.lift_mk]
  rfl

/-- Permutation action of `MappingClassGroup ↥Sᶜ` on the finite puncture set `S`. -/
def MappingClassGroup.puncturePermHom (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : MappingClassGroup ↥Sᶜ →* Equiv.Perm S :=
  QuotientGroup.lift (isotopyIdentitySubgroup ↥Sᶜ) (Homeomorph.puncturePermHom hB hS) (by
    intro f hf
    rw [MonoidHom.mem_ker]
    exact puncturePermHom_eq_one_of_mem_isotopyIdentitySubgroup hB hS hf)

@[simp]
theorem MappingClassGroup.puncturePermHom_mk
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    MappingClassGroup.puncturePermHom hB hS (MappingClassGroup.mk f) =
      Homeomorph.puncturePermHom hB hS f := by
  rw [MappingClassGroup.puncturePermHom, MappingClassGroup.mk_def, QuotientGroup.mk'_apply,
    QuotientGroup.lift_mk]

/-- The *pure mapping class subgroup* of `MappingClassGroup ↥Sᶜ`: mapping classes whose unique
extension to `M` fixes every puncture in `S`. -/
def MappingClassGroup.pureSubgroup (hB : TopologicalSpace.HasPuncturedConnectedBasis M)
    {S : Set M} (hS : S.Finite) : Subgroup (MappingClassGroup ↥Sᶜ) :=
  (MappingClassGroup.puncturePermHom hB hS).ker

@[simp]
theorem MappingClassGroup.mem_pureSubgroup_mk
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    (f : ↥Sᶜ ≃ₜ ↥Sᶜ) :
    MappingClassGroup.mk f ∈ MappingClassGroup.pureSubgroup hB hS ↔
      ∀ s ∈ S, punctureExtend hB hS f s = s := by
  simp only [MappingClassGroup.pureSubgroup, MonoidHom.mem_ker,
    MappingClassGroup.puncturePermHom_mk]
  constructor
  · intro h s hs
    have hEq := Equiv.congr_fun h ⟨s, hs⟩
    simpa [Homeomorph.puncturePermHom] using congrArg Subtype.val hEq
  · intro h
    ext s
    exact h s.1 s.2

/-- The pure mapping class subgroup has finite index in `MappingClassGroup ↥Sᶜ`. -/
theorem MappingClassGroup.finiteIndex_pureSubgroup
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite) :
    (MappingClassGroup.pureSubgroup hB hS).FiniteIndex := by
  have _ : Finite S := hS.to_subtype
  have _ : Finite (Equiv.Perm S) := inferInstance
  exact Subgroup.finiteIndex_ker (MappingClassGroup.puncturePermHom hB hS)

/-- If an ambient isotopy `Φ` of `M` fixes every point of `S` at all times and has final
homeomorphism `punctureExtend f`, then `MappingClassGroup.mk f = 1` in `MappingClassGroup ↥Sᶜ`. -/
theorem MappingClassGroup.mk_eq_one_of_ambientIsotopy_fixing
    (hB : TopologicalSpace.HasPuncturedConnectedBasis M) {S : Set M} (hS : S.Finite)
    {f : ↥Sᶜ ≃ₜ ↥Sᶜ} (Φ : TauCeti.AmbientIsotopy M)
    (hfix : ∀ t : I, ∀ s ∈ S, Φ.toContinuousMap (t, s) = s)
    (hfin : Φ.finalHomeomorph = punctureExtend hB hS f) :
    MappingClassGroup.mk f = 1 := by
  rw [MappingClassGroup.mk_eq_one_iff]
  have hs_inv : ∀ t : I, ∀ x : M, Φ.toContinuousMap (t, x) ∈ (Sᶜ : Set M) ↔ x ∈ (Sᶜ : Set M) := by
    intro t x
    constructor
    · intro hfx hxS
      exact hfx ((hfix t x hxS).symm ▸ hxS)
    · intro hxS hfxS
      have hEq : Φ.toContinuousMap (t, x) = Φ.toContinuousMap (t, Φ.toContinuousMap (t, x)) :=
        (hfix t _ hfxS).symm
      have hslice_eq : Φ.homeomorph t x = Φ.homeomorph t (Φ.toContinuousMap (t, x)) := by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
        exact hEq
      have hxx : x = Φ.toContinuousMap (t, x) := (Φ.homeomorph t).injective hslice_eq
      exact hxS (hxx ▸ hfxS)
  refine ⟨Φ.restrict Sᶜ hs_inv, ?_⟩
  ext z
  have h1 : ((Φ.restrict Sᶜ hs_inv).finalHomeomorph z : M) = Φ.finalHomeomorph z.1 := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.coe_restrict_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
  rw [h1, hfin, punctureExtend_coe]

end PunctureExtension

end Homeomorph

/-! ### 4. Standard Puncture Normalization for Low-Complexity Surfaces -/

namespace TopologicalSpace

private lemma compl_range_homeomorph_of_homeo {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M} {T : Set N} (hST : e '' S = T) :
    Nonempty (↥(Sᶜ : Set M) ≃ₜ ↥(Tᶜ : Set N)) := by
  have hcompl : e '' Sᶜ = Tᶜ := by
    rw [e.image_compl, hST]
  exact ⟨(e.image Sᶜ).trans (Homeomorph.setCongr hcompl)⟩

private def onePoint_compl_infty_homeomorph_complex :
    ↥(({(OnePoint.infty : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) ≃ₜ ℂ :=
  ((Homeomorph.setCongr (by
    ext x
    induction x using OnePoint.rec <;> simp)).trans
    (OnePoint.isOpenEmbedding_coe.homeomorphImage Set.univ).symm).trans
    (Homeomorph.Set.univ ℂ)

private lemma onePoint_compl_infty_homeomorph_complex_coe (z : ℂ) :
    onePoint_compl_infty_homeomorph_complex ⟨(z : OnePoint ℂ), OnePoint.coe_ne_infty z⟩ = z := by
  have hEq := (OnePoint.isOpenEmbedding_coe.homeomorphImage Set.univ).apply_symm_apply
    ⟨(z : OnePoint ℂ), ⟨z, trivial, rfl⟩⟩
  exact OnePoint.coe_eq_coe.mp (congrArg Subtype.val hEq)

private lemma onePoint_coe_compl_infty_homeomorph_complex (x : OnePoint ℂ)
    (hx : x ≠ OnePoint.infty) :
    (onePoint_compl_infty_homeomorph_complex ⟨x, hx⟩ : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
    exact congrArg (fun w : ℂ => (w : OnePoint ℂ))
      (onePoint_compl_infty_homeomorph_complex_coe z)

private def onePoint_compl_image_coe_homeomorph (A : Set ℂ) :
    ↥((((fun z : ℂ => (z : OnePoint ℂ)) '' A ∪ {OnePoint.infty})ᶜ : Set (OnePoint ℂ))) ≃ₜ
      ↥(Aᶜ : Set ℂ) :=
  { toFun := fun x =>
      ⟨onePoint_compl_infty_homeomorph_complex ⟨x.1, fun h => x.2 (Or.inr h)⟩, by
        intro hmem
        apply x.2
        left
        exact ⟨onePoint_compl_infty_homeomorph_complex ⟨x.1, fun h => x.2 (Or.inr h)⟩, hmem,
          onePoint_coe_compl_infty_homeomorph_complex x.1 (fun h => x.2 (Or.inr h))⟩⟩
    invFun := fun z =>
      ⟨(z.1 : OnePoint ℂ), by
        rintro (⟨w, hw, hEq⟩ | hinf)
        · exact z.2 (OnePoint.coe_eq_coe.mp hEq ▸ hw)
        · exact OnePoint.coe_ne_infty z.1 hinf⟩
    left_inv := fun x =>
      Subtype.ext (onePoint_coe_compl_infty_homeomorph_complex x.1 (fun h => x.2 (Or.inr h)))
    right_inv := fun z => Subtype.ext (onePoint_compl_infty_homeomorph_complex_coe z.1)
    continuous_toFun :=
      (onePoint_compl_infty_homeomorph_complex.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _ }

private lemma extract_punctures_of_zero_boundary {g n : ℕ} {X : Type*} [TopologicalSpace X]
    {M : Type*} [TopologicalSpace M]
    (hX : IsOrientableSurfaceOfType g 0 n X)
    (hM : Nonempty (frontier (TauCeti.handlebody g) ≃ₜ M)) :
    ∃ p : Fin n → M, Function.Injective p ∧ Nonempty (X ≃ₜ ↥((Set.range p)ᶜ : Set M)) := by
  rcases hX with ⟨δ, q, -, hq, -, ⟨eX⟩⟩
  rcases hM with ⟨eM⟩
  have hδ_empty :
      δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = ∅ := by
    ext x
    simp
  have hset_eq :
      (δ '' (Set.univ ×ˢ (Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∪
        Set.range q)ᶜ = (Set.range q)ᶜ := by
    rw [hδ_empty, Set.empty_union]
  let p : Fin n → M := eM ∘ q
  have hp : Function.Injective p := eM.injective.comp hq
  have himg : eM '' Set.range q = Set.range p := by
    ext y
    simp [p]
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo eM himg
  exact ⟨p, hp, ⟨(eX.trans (Homeomorph.setCongr hset_eq)).trans eC⟩⟩

private lemma linearIndependent_complex_one_I :
    ∃ e₁ e₂ : ℂ, LinearIndependent ℝ ![e₁, e₂] := by
  refine ⟨1, Complex.I, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, mul_one] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  fin_cases i
  · exact hre
  · exact him

/-- Standard model for `(0, 0, 0)`: homeomorphic to `OnePoint ℂ`. -/
theorem nonempty_standardModel_onePoint_zero {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 0 0 0 X) : Nonempty (X ≃ₜ OnePoint ℂ) := by
  obtain ⟨p, -, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyZero_homeomorph_onePoint
  have hempty : (Set.range p)ᶜ = (Set.univ : Set (OnePoint ℂ)) := by
    ext x
    simp
  exact ⟨(e.trans (Homeomorph.setCongr hempty)).trans (Homeomorph.Set.univ _)⟩

/-- Standard model for `(0, 0, 1)`: homeomorphic to `ℂ`. -/
theorem nonempty_standardModel_onePoint_one {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 0 0 1 X) : Nonempty (X ≃ₜ ℂ) := by
  obtain ⟨p, -, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyZero_homeomorph_onePoint
  obtain ⟨q, hqp⟩ : ∃ q : OnePoint ℂ, q ≠ p 0 := by
    by_cases h0 : p 0 = OnePoint.infty
    · exact ⟨((0 : ℂ) : OnePoint ℂ), h0 ▸ OnePoint.coe_ne_infty (0 : ℂ)⟩
    · exact ⟨OnePoint.infty, Ne.symm h0⟩
  obtain ⟨g, -, hg⟩ := MulAction.is_two_pretransitive_iff.mp
    (OnePoint.instIsMultiplyPretransitiveGL (K := ℂ)) hqp (OnePoint.coe_ne_infty (0 : ℂ))
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g
  have himg : h '' Set.range p = {(OnePoint.infty : OnePoint ℂ)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [Fin.eq_zero i]
      exact hg
    · intro hy
      exact ⟨p 0, ⟨0, rfl⟩, by simpa [h, mem_singleton_iff.mp hy] using hg⟩
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo h himg
  exact ⟨(e.trans eC).trans onePoint_compl_infty_homeomorph_complex⟩

/-- Standard model for `(0, 0, 2)`: homeomorphic to `ℂ \ {0}`. -/
theorem nonempty_standardModel_onePoint_two {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 0 0 2 X) : Nonempty (X ≃ₜ ↥(({(0 : ℂ)}ᶜ : Set ℂ))) := by
  obtain ⟨p, hp, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyZero_homeomorph_onePoint
  have h01 : p 0 ≠ p 1 := fun hEq => by
    have hidx := hp hEq
    omega
  obtain ⟨g, hg0, hg1⟩ := MulAction.is_two_pretransitive_iff.mp
    (OnePoint.instIsMultiplyPretransitiveGL (K := ℂ)) h01 (OnePoint.coe_ne_infty (0 : ℂ))
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g
  have himg : h '' Set.range p = (fun z : ℂ => (z : OnePoint ℂ)) '' {(0 : ℂ)} ∪
      {(OnePoint.infty : OnePoint ℂ)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, rfl, hg0.symm⟩
      · exact Or.inr hg1
    · rintro (⟨w, hw, rfl⟩ | rfl)
      · rw [mem_singleton_iff.mp hw]
        exact ⟨p 0, ⟨0, rfl⟩, hg0⟩
      · exact ⟨p 1, ⟨1, rfl⟩, hg1⟩
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo h himg
  exact ⟨(e.trans eC).trans (onePoint_compl_image_coe_homeomorph {(0 : ℂ)})⟩

/-- Standard model for `(0, 0, 3)`: homeomorphic to `ℂ \ {0, 1}`. -/
theorem nonempty_standardModel_onePoint_three {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 0 0 3 X) :
    Nonempty (X ≃ₜ ↥(({(0 : ℂ), 1}ᶜ : Set ℂ))) := by
  obtain ⟨p, hp, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyZero_homeomorph_onePoint
  have h01 : p 0 ≠ p 1 := fun h => by have hidx := hp h; omega
  have h02 : p 0 ≠ p 2 := fun h => by have hidx := hp h; omega
  have h12 : p 1 ≠ p 2 := fun h => by have hidx := hp h; omega
  obtain ⟨g, hg0, hg1, hg2⟩ := OnePoint.exists_smul_zero_one_infty_eq h01 h02 h12
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g⁻¹
  have hh0 : h (p 0) = ((0 : ℂ) : OnePoint ℂ) := by
    change g⁻¹ • p 0 = _
    rw [← hg0, inv_smul_smul]
  have hh1 : h (p 1) = ((1 : ℂ) : OnePoint ℂ) := by
    change g⁻¹ • p 1 = _
    rw [← hg1, inv_smul_smul]
  have hh2 : h (p 2) = OnePoint.infty := by
    change g⁻¹ • p 2 = _
    rw [← hg2, inv_smul_smul]
  have himg : h '' Set.range p = (fun z : ℂ => (z : OnePoint ℂ)) '' {(0 : ℂ), 1} ∪
      {(OnePoint.infty : OnePoint ℂ)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, Or.inl rfl, hh0.symm⟩
      · exact Or.inl ⟨1, Or.inr rfl, hh1.symm⟩
      · exact Or.inr hh2
    · rintro (⟨w, rfl | rfl, rfl⟩ | rfl)
      · exact ⟨p 0, ⟨0, rfl⟩, hh0⟩
      · exact ⟨p 1, ⟨1, rfl⟩, hh1⟩
      · exact ⟨p 2, ⟨2, rfl⟩, hh2⟩
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo h himg
  exact ⟨(e.trans eC).trans (onePoint_compl_image_coe_homeomorph {(0 : ℂ), 1})⟩

/-- Standard model for `(0, 0, 4)`: homeomorphic to `ℂ \ {0, 1, 2}`. -/
theorem nonempty_standardModel_onePoint_four {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 0 0 4 X) :
    Nonempty (X ≃ₜ ↥(({(0 : ℂ), 1, 2}ᶜ : Set ℂ))) := by
  obtain ⟨p, hp, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyZero_homeomorph_onePoint
  have h01 : p 0 ≠ p 1 := fun h => by have hidx := hp h; omega
  have h02 : p 0 ≠ p 2 := fun h => by have hidx := hp h; omega
  have h12 : p 1 ≠ p 2 := fun h => by have hidx := hp h; omega
  obtain ⟨g, hg0, hg1, hg2⟩ := OnePoint.exists_smul_zero_one_infty_eq h01 h02 h12
  let h : OnePoint ℂ ≃ₜ OnePoint ℂ := Homeomorph.smul g⁻¹
  have hh0 : h (p 0) = ((0 : ℂ) : OnePoint ℂ) := by
    change g⁻¹ • p 0 = _
    rw [← hg0, inv_smul_smul]
  have hh1 : h (p 1) = ((1 : ℂ) : OnePoint ℂ) := by
    change g⁻¹ • p 1 = _
    rw [← hg1, inv_smul_smul]
  have hh2 : h (p 2) = OnePoint.infty := by
    change g⁻¹ • p 2 = _
    rw [← hg2, inv_smul_smul]
  have hh3_ne_inf : h (p 3) ≠ OnePoint.infty := by
    intro hEq
    have h32 : p 3 = p 2 := h.injective (hEq.trans hh2.symm)
    have hidx := hp h32
    omega
  obtain ⟨w, hw_eq⟩ : ∃ w : ℂ, h (p 3) = (w : OnePoint ℂ) := by
    induction h3 : h (p 3) using OnePoint.rec with
    | infty => exact absurd h3 hh3_ne_inf
    | coe w => exact ⟨w, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have h30 : p 3 = p 0 := h.injective (by rw [hw_eq, h0, hh0])
    have hidx := hp h30
    omega
  have hw1 : w ≠ 1 := by
    intro h1
    have h31 : p 3 = p 1 := h.injective (by rw [hw_eq, h1, hh1])
    have hidx := hp h31
    omega
  have himg : h '' Set.range p = (fun z : ℂ => (z : OnePoint ℂ)) '' {(0 : ℂ), 1, w} ∪
      {(OnePoint.infty : OnePoint ℂ)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, Or.inl rfl, hh0.symm⟩
      · exact Or.inl ⟨1, Or.inr (Or.inl rfl), hh1.symm⟩
      · exact Or.inr hh2
      · exact Or.inl ⟨w, Or.inr (Or.inr rfl), hw_eq.symm⟩
    · rintro (⟨z, rfl | rfl | rfl, rfl⟩ | rfl)
      · exact ⟨p 0, ⟨0, rfl⟩, hh0⟩
      · exact ⟨p 1, ⟨1, rfl⟩, hh1⟩
      · exact ⟨p 3, ⟨3, rfl⟩, hw_eq⟩
      · exact ⟨p 2, ⟨2, rfl⟩, hh2⟩
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo h himg
  let U : Set ℂ := ({(0 : ℂ), 1}ᶜ : Set ℂ)
  have hU_open_conn : IsOpen U ∧ IsConnected U := by
    have hfin : ({(0 : ℂ), 1} : Set ℂ).Finite := by simp
    simpa [U, Set.compl_eq_univ_sdiff] using
      isOpen_univ.isConnected_sdiff_of_finite isConnected_univ linearIndependent_complex_one_I hfin
  have hwU : w ∈ U := by simp [U, hw0, hw1]
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  obtain ⟨k, hk_mem, hkw⟩ := Homeomorph.exists_mem_normedBallPushSubgroup_apply_eq
    hU_open_conn.1 hU_open_conn.2 hwU h2U
  have hk_fix0 : k 0 = 0 :=
    Homeomorph.apply_eq_self_of_mem_normedBallPushSubgroup hk_mem (by simp [U])
  have hk_fix1 : k 1 = 1 :=
    Homeomorph.apply_eq_self_of_mem_normedBallPushSubgroup hk_mem (by simp [U])
  have hk_img : k '' ({(0 : ℂ), 1, w} : Set ℂ) = {(0 : ℂ), 1, 2} := by
    ext z
    simp [hk_fix0, hk_fix1, hkw]
  obtain ⟨ek⟩ := compl_range_homeomorph_of_homeo k hk_img
  exact ⟨((e.trans eC).trans (onePoint_compl_image_coe_homeomorph {(0 : ℂ), 1, w})).trans ek⟩

/-- Standard model for `(1, 0, 0)`: homeomorphic to `Circle × Circle`. -/
theorem nonempty_standardModel_torus_zero {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 1 0 0 X) : Nonempty (X ≃ₜ Circle × Circle) := by
  obtain ⟨p, -, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyOne_homeomorph_torus
  have hempty : (Set.range p)ᶜ = (Set.univ : Set (Circle × Circle)) := by
    ext x
    simp
  exact ⟨(e.trans (Homeomorph.setCongr hempty)).trans (Homeomorph.Set.univ _)⟩

/-- Standard model for `(1, 0, 1)`: homeomorphic to `(Circle × Circle) \ {(1, 1)}`. -/
theorem nonempty_standardModel_torus_one {X : Type*} [TopologicalSpace X]
    (hX : IsOrientableSurfaceOfType 1 0 1 X) :
    Nonempty (X ≃ₜ ↥(({((1 : Circle), (1 : Circle))}ᶜ : Set (Circle × Circle)))) := by
  obtain ⟨p, -, ⟨e⟩⟩ :=
    extract_punctures_of_zero_boundary hX nonempty_frontierHandlebodyOne_homeomorph_torus
  let h : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.mulLeft (p 0)⁻¹
  have himg : h '' Set.range p = {((1 : Circle), (1 : Circle))} := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [Fin.eq_zero i]
      change (p 0)⁻¹ * p 0 = 1
      exact inv_mul_cancel (p 0)
    · intro hy
      refine ⟨p 0, ⟨0, rfl⟩, ?_⟩
      change (p 0)⁻¹ * p 0 = y
      rw [inv_mul_cancel]
      exact hy.symm
  obtain ⟨eC⟩ := compl_range_homeomorph_of_homeo h himg
  exact ⟨e.trans eC⟩

end TopologicalSpace

end
