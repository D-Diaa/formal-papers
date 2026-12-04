module

public import PaperLib.NumericalAnalysis.FiniteElement.TriangleSobolev.RefInterp
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Global Conforming `P_1` Triangle Interpolation and Global `O(h)` `H^1` Error

Constructs the global conforming piecewise-`P_1` Lagrange nodal interpolant `globalP1TriInterp`
and its `W^{1,2}(Ω)` realization `globalP1TriInterpW1p` on any bounded regular open domain
`Ω : Opens Vec2` equipped with a conforming triangulation
`IsConformingTriangulation2D (Ω : Set Vec2) mesh`, proves the global `O(h)` `H^1` interpolation
error theorem for shape-regular and quasi-uniform meshes together with a Lipschitz-domain
Morrey representative wrapper and an explicit Frobenius `H^2` specialization for
`ContDiffOn ℝ 2 f (closure Ω)`, and supplies private positive and negative witnesses on the
reference triangle and the unit square `(0, 1)^2`.

## Main declarations

- Global conforming `P_1` interpolant: `PaperLib.FiniteElement.globalP1TriInterp`,
  `PaperLib.FiniteElement.globalP1TriInterp_def`,
  `PaperLib.FiniteElement.globalP1TriInterp_eqOn_triangle`,
  `PaperLib.FiniteElement.continuousOn_globalP1TriInterp`,
  `PaperLib.FiniteElement.globalP1TriInterp_mem_lagrangeFESubmodule`,
  `PaperLib.FiniteElement.locallyLipschitzOn_globalP1TriInterp`,
  `PaperLib.FiniteElement.exists_globalP1TriInterp_wkp`,
  `PaperLib.FiniteElement.globalP1TriInterpW1p`,
  `PaperLib.FiniteElement.value_globalP1TriInterpW1p_ae`.
- Global `O(h)` `H^1` error:
  `PaperLib.FiniteElement.exists_globalP1TriInterp_error_const`,
  `PaperLib.FiniteElement.exists_globalP1TriInterp_error_const_of_isQuasiUniform`,
  `PaperLib.FiniteElement.exists_globalP1TriInterp_error_const_of_isLipschitzDomainWith`,
  `PaperLib.FiniteElement.partialCoord2D`,
  `PaperLib.FiniteElement.exists_globalP1TriInterp_error_const_contDiffOn`.

## References
- S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2007, DOI: 10.1007/978-0-387-75934-0.
- J. H. Bramble and S. R. Hilbert, *Estimation of Linear Functionals on Sobolev Spaces with
  Application to Fourier Transforms and Spline Interpolation*, SIAM J. Numer. Anal. 7 (1970),
  DOI: 10.1137/0707006.
- J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  DOI: 10.1007/978-0-387-21738-3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff InnerProductSpace

open FiniteElement PaperLib.FiniteElement.TaylorHood

namespace PaperLib.FiniteElement

/-! ### 4. Global Conforming `P_1` Interpolant and Global `O(h)` `H^1` Error -/

section GlobalP1Error

/-- Global conforming piecewise-`P_1` nodal interpolant on `Ω` over `mesh`, agreeing with
`triP1InterpFun T pCont` on each `T.closedInterior` (`T ∈ mesh`) and vanishing outside
`closure Ω`. -/
def globalP1TriInterp (Ω : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (pCont : Vec2 → ℝ) (x : Vec2) : ℝ := by
  classical
  exact if _ : x ∈ closure (Ω : Set Vec2) then
    if h : ∃ T ∈ mesh, x ∈ T.closedInterior then triP1InterpFun h.choose pCont x else 0
  else 0

theorem globalP1TriInterp_def (Ω : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (pCont : Vec2 → ℝ) (x : Vec2) :
    globalP1TriInterp Ω mesh pCont x = by
      classical
      exact if _ : x ∈ closure (Ω : Set Vec2) then
        if h : ∃ T ∈ mesh, x ∈ T.closedInterior then triP1InterpFun h.choose pCont x else 0
      else 0 := by rfl

private theorem triP1InterpFun_eq_of_isConforming {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    (pCont : Vec2 → ℝ) {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh)
    {x : Vec2} (hx₁ : x ∈ T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) :
    triP1InterpFun T₁ pCont x = triP1InterpFun T₂ pCont x := by
  by_cases hne : T₁ = T₂
  · subst hne; rfl
  · rcases hconf.2.2 T₁ hT₁ T₂ hT₂ hne with hempty | hvert | hedge
    · exfalso; exact (Set.mem_empty_iff_false x).mp (hempty ▸ ⟨hx₁, hx₂⟩)
    · obtain ⟨i, j, hij, heq⟩ := hvert
      have hxpt : x = T₁.points i := Set.mem_singleton_iff.mp (heq ▸ ⟨hx₁, hx₂⟩)
      rw [hxpt, triP1InterpFun_apply_vertex, hij, triP1InterpFun_apply_vertex]
    · obtain ⟨i₁, i₂, j₁, j₂, _, _, h1, h2, heq⟩ := hedge
      exact triP1InterpFun_eq_of_mem_shared_edge pCont h1 h2 (heq ▸ ⟨hx₁, hx₂⟩)

/-- On every triangle `T ∈ mesh` of a conforming triangulation, `globalP1TriInterp Ω mesh pCont`
agrees everywhere on `T.closedInterior` with `triP1InterpFun T pCont`. -/
theorem globalP1TriInterp_eqOn_triangle {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    Set.EqOn (globalP1TriInterp Ω mesh pCont) (triP1InterpFun T pCont) T.closedInterior := by
  intro x hx
  classical
  have hxcl : x ∈ closure (Ω : Set Vec2) := by
    rw [← hconf.1]
    exact mem_biUnion hT hx
  have hex : ∃ T' ∈ mesh, x ∈ T'.closedInterior := ⟨T, hT, hx⟩
  rw [globalP1TriInterp_def]
  simp only [hxcl, ↓reduceDIte, hex]
  exact triP1InterpFun_eq_of_isConforming hconf pCont hex.choose_spec.1 hT
    hex.choose_spec.2 hx

/-- Global continuity of `globalP1TriInterp Ω mesh pCont` on `closure Ω`. -/
theorem continuousOn_globalP1TriInterp {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) :
    ContinuousOn (globalP1TriInterp Ω mesh pCont) (closure (Ω : Set Vec2)) := by
  have hcov : closure (Ω : Set Vec2) = ⋃ T : mesh, T.1.closedInterior := by
    rw [← hconf.1]
    ext x; simp
  rw [hcov]
  refine (locallyFinite_of_finite (fun T : mesh ↦ T.1.closedInterior)).continuousOn_iUnion
    (fun T ↦ T.1.isClosed_closedInterior) fun T ↦ ?_
  exact (continuous_triP1InterpFun T.1 pCont).continuousOn.congr
    (globalP1TriInterp_eqOn_triangle hconf pCont T.2)

/-- `globalP1TriInterp Ω mesh pCont` belongs to the conforming `P_1` Lagrange subspace
`lagrangeFESubmodule`. -/
theorem globalP1TriInterp_mem_lagrangeFESubmodule {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) :
    globalP1TriInterp Ω mesh pCont ∈
      lagrangeFESubmodule (Ω : Set Vec2)
        (Affine.Simplex.closedInterior '' (mesh : Set (Affine.Triangle ℝ Vec2))) 1 := by
  rw [mem_lagrangeFESubmodule_iff]
  refine ⟨continuousOn_globalP1TriInterp hconf pCont, ?_⟩
  rintro G ⟨T, hT, rfl⟩
  exact ⟨triP1InterpFun T pCont, triP1InterpFun_mem_polyFunSubmodule T pCont,
    globalP1TriInterp_eqOn_triangle hconf pCont hT⟩

private lemma lipschitzConst_triP1InterpFun (T : Affine.Triangle ℝ Vec2) (pCont : Vec2 → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (triP1InterpFun T pCont) := by
  let L := (triP1InterpAffineMap T pCont).linear.toContinuousLinearMap
  refine ⟨‖L‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, triP1InterpFun_eq_affineMap, triP1InterpFun_eq_affineMap]
  have hsub : triP1InterpAffineMap T pCont x - triP1InterpAffineMap T pCont y = L (x - y) := by
    have h := (triP1InterpAffineMap T pCont).map_vadd y (x - y)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
    rw [h, add_sub_cancel_right]; rfl
  rw [hsub]
  exact L.le_opNorm (x - y)

private lemma isCompact_closure_of_isConforming {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh) :
    IsCompact (closure D) := by
  rw [← hconf.1]
  exact mesh.isCompact_biUnion fun T _ ↦ T.isCompact_closedInterior

/-- Every conforming piecewise-`P_1` interpolant `globalP1TriInterp Ω mesh pCont` is locally
Lipschitz on `Ω`. -/
theorem locallyLipschitzOn_globalP1TriInterp {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) :
    LocallyLipschitzOn (Ω : Set Vec2) (globalP1TriInterp Ω mesh pCont) := by
  choose Kfun hKfun using fun T : mesh ↦ lipschitzConst_triP1InterpFun T.1 pCont
  let K : ℝ≥0 := Finset.univ.sup Kfun
  have hK_lip : ∀ T : mesh, LipschitzWith K (triP1InterpFun T.1 pCont) := fun T ↦
    (hKfun T).weaken (Finset.le_sup (Finset.mem_univ T))
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  refine ⟨K, Metric.ball x r, ?_, ?_⟩
  · rw [nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hx)]
    exact Metric.ball_mem_nhds x hr_pos
  · refine (convex_ball x r).lipschitzOnWith_of_finite_closed_cover
      (fun T : mesh ↦ T.1.closedInterior) (fun T ↦ T.1.isClosed_closedInterior) ?_ ?_
    · intro y hy
      have hycl : y ∈ closure (Ω : Set Vec2) := subset_closure (hr_sub hy)
      rw [← hconf.1] at hycl
      obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.mp hycl
      exact mem_iUnion.mpr ⟨⟨T, hT⟩, hyT⟩
    · intro T
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [globalP1TriInterp_eqOn_triangle hconf pCont T.2 ha.2,
        globalP1TriInterp_eqOn_triangle hconf pCont T.2 hb.2]
      exact (hK_lip T).dist_le_mul a b

/-- Existence and `L^2` weak derivative realization of `globalP1TriInterp Ω mesh pCont` inside
`W^{1,2}(Ω)` via `LocallyLipschitzOn.hasWeakFDerivOn_fderiv`. -/
theorem exists_globalP1TriInterp_wkp {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) :
    ∃ Ihp : TauCeti.Wkp volume Ω 2 1,
      (TauCeti.Wkp.value 1 Ihp : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)]
        globalP1TriInterp Ω mesh pCont := by
  let Ih := globalP1TriInterp Ω mesh pCont
  have hK_cl : IsCompact (closure (Ω : Set Vec2)) := isCompact_closure_of_isConforming hconf
  have : IsFiniteMeasure (volume.restrict (Ω : Set Vec2)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hK_cl.measure_lt_top⟩
  have hmem_val : MemLp Ih 2 (volume.restrict (Ω : Set Vec2)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (continuousOn_globalP1TriInterp hconf pCont)
      hK_cl Ω.isOpen.measurableSet subset_closure 2
  let B : ℝ := ∑ T ∈ mesh, ‖(triP1InterpAffineMap T pCont).linear.toContinuousLinearMap‖
  have hlip := locallyLipschitzOn_globalP1TriInterp hconf pCont
  have hweak := hlip.hasWeakFDerivOn_fderiv (μ := volume)
  have hbound : ∀ᵐ x ∂volume.restrict (Ω : Set Vec2), ‖fderiv ℝ Ih x‖ ≤ B := by
    have hnull_fr : volume (⋃ T ∈ mesh, frontier T.closedInterior) = 0 := by
      have h0 : volume (⋃ T ∈ (mesh : Set (Affine.Triangle ℝ Vec2)), frontier T.closedInterior) =
          0 := (measure_biUnion_null_iff mesh.countable_toSet).mpr fun T _ ↦
        volume_frontier_triangle_eq_zero T
      simpa using h0
    have hsub : (Ω : Set Vec2) ∩ (⋃ T ∈ mesh, frontier T.closedInterior)ᶜ ⊆
        ⋃ T ∈ mesh, (triInteriorOpen T : Set Vec2) := by
      intro x ⟨hxΩ, hxfr⟩
      have hxcl : x ∈ closure (Ω : Set Vec2) := subset_closure hxΩ
      rw [← hconf.1] at hxcl
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hxcl
      refine mem_biUnion hT ?_
      rw [coe_triInteriorOpen]
      have hnot : x ∉ frontier T.closedInterior := fun h ↦ hxfr (mem_biUnion hT h)
      have hcl : x ∈ closure T.closedInterior := subset_closure hxT
      exact by_contra fun hnot_int ↦ hnot ⟨hcl, hnot_int⟩
    have hae_not : ∀ᵐ x ∂volume.restrict (Ω : Set Vec2),
        x ∉ ⋃ T ∈ mesh, frontier T.closedInterior := by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull_fr] with x hx _
      exact hx
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hae_not] with x hxΩ hxfr
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hsub ⟨hxΩ, hxfr⟩)
    rw [coe_triInteriorOpen] at hxT
    have hev : Ih =ᶠ[nhds x] (triP1InterpAffineMap T pCont : Vec2 → ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds hxT] with y hy
      rw [← triP1InterpFun_eq_affineMap]
      exact globalP1TriInterp_eqOn_triangle hconf pCont hT (interior_subset hy)
    rw [hev.fderiv_eq]
    have hf_eq : ((triP1InterpAffineMap T pCont : Vec2 → ℝ)) =
        (fun _ ↦ triP1InterpAffineMap T pCont 0) +
          ((triP1InterpAffineMap T pCont).linear.toContinuousLinearMap : Vec2 → ℝ) := by
      ext z
      have hz := (triP1InterpAffineMap T pCont).map_vadd (0 : Vec2) z
      rw [vadd_eq_add, add_zero] at hz
      rw [hz, add_comm]; rfl
    have hd := (hasFDerivAt_const (triP1InterpAffineMap T pCont 0) x).add
      (triP1InterpAffineMap T pCont).linear.toContinuousLinearMap.hasFDerivAt
    simp only [zero_add] at hd
    rw [hf_eq, hd.fderiv]
    exact Finset.single_le_sum (fun T' _ ↦ norm_nonneg
      (triP1InterpAffineMap T' pCont).linear.toContinuousLinearMap) hT
  have hmem_deriv : MemLp (fderiv ℝ Ih) 2 (volume.restrict (Ω : Set Vec2)) :=
    MemLp.of_bound (measurable_fderiv ℝ Ih).aestronglyMeasurable B hbound
  obtain ⟨v, hv, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmem_val hmem_deriv hweak
  let w : TauCeti.Wkp volume Ω 2 1 := v
  exact ⟨w, by rw [TauCeti.Wkp.value_one]; exact hv⟩

/-- Canonical global `P_1` interpolant in `W^{1,2}(Ω)` over a conforming triangulation `mesh`. -/
def globalP1TriInterpW1p (Ω : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh) (pCont : Vec2 → ℝ) :
    TauCeti.Wkp volume Ω 2 1 :=
  (exists_globalP1TriInterp_wkp hconf pCont).choose

theorem globalP1TriInterpW1p_def (Ω : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh) (pCont : Vec2 → ℝ) :
    globalP1TriInterpW1p Ω mesh hconf pCont =
      (exists_globalP1TriInterp_wkp hconf pCont).choose := by rfl

theorem value_globalP1TriInterpW1p_ae (Ω : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh) (pCont : Vec2 → ℝ) :
    (TauCeti.Wkp.value 1 (globalP1TriInterpW1p Ω mesh hconf pCont) : Vec2 → ℝ) =ᵐ[
      volume.restrict (Ω : Set Vec2)] globalP1TriInterp Ω mesh pCont :=
  (exists_globalP1TriInterp_wkp hconf pCont).choose_spec

private lemma triInteriorOpen_le_of_isConforming {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    triInteriorOpen T ≤ Ω := by
  intro x hx
  change x ∈ (Ω : Set Vec2)
  rw [mem_triInteriorOpen_iff] at hx
  rw [← hreg]
  have hsub : T.closedInterior ⊆ closure (Ω : Set Vec2) := by
    rw [← hconf.1]; exact subset_biUnion_of_mem hT
  exact interior_mono hsub hx

private lemma restrictL_globalP1TriInterpW1p {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (pCont : Vec2 → ℝ) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    TauCeti.Wkp.restrictL (triInteriorOpen_le_of_isConforming hreg hconf hT) 1
      (globalP1TriInterpW1p Ω mesh hconf pCont) = triP1InterpW1p T pCont := by
  apply TauCeti.Wkp.ext 1; apply Lp.ext
  have hsub : (triInteriorOpen T : Set Vec2) ⊆ (Ω : Set Vec2) :=
    triInteriorOpen_le_of_isConforming hreg hconf hT
  have h1 := TauCeti.Wkp.value_restrictL_ae (triInteriorOpen_le_of_isConforming hreg hconf hT) 1
    (globalP1TriInterpW1p Ω mesh hconf pCont)
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub
    (value_globalP1TriInterpW1p_ae Ω mesh hconf pCont)
  have h3 : (globalP1TriInterp Ω mesh pCont) =ᵐ[volume.restrict (triInteriorOpen T : Set Vec2)]
      triP1InterpFun T pCont := by
    filter_upwards [ae_restrict_mem (triInteriorOpen T).isOpen.measurableSet] with x hx
    rw [coe_triInteriorOpen] at hx
    exact globalP1TriInterp_eqOn_triangle hconf pCont hT (interior_subset hx)
  exact Filter.EventuallyEq.trans h1
    (Filter.EventuallyEq.trans h2 (Filter.EventuallyEq.trans h3
      (value_triP1InterpW1p_ae T pCont).symm))

private lemma setIntegral_eq_sum_triInteriorOpen {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume.restrict (Ω : Set Vec2))) :
    ‖g‖ ^ 2 =
      ∑ T ∈ mesh.attach, ∫ x in (triInteriorOpen T.1 : Set Vec2), ‖g x‖ ^ 2 ∂volume := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g]
  let U : Set Vec2 := ⋃ T ∈ mesh, (triInteriorOpen T : Set Vec2)
  have hU_sub : U ⊆ (Ω : Set Vec2) := by
    refine iUnion₂_subset fun T hT ↦ ?_
    exact triInteriorOpen_le_of_isConforming hreg hconf hT
  have hnull_sdiff : volume ((Ω : Set Vec2) \ U) = 0 := by
    have hnull_fr : volume (⋃ T ∈ mesh, frontier T.closedInterior) = 0 := by
      have h0 : volume (⋃ T ∈ (mesh : Set (Affine.Triangle ℝ Vec2)), frontier T.closedInterior) =
          0 := (measure_biUnion_null_iff mesh.countable_toSet).mpr fun T _ ↦
        volume_frontier_triangle_eq_zero T
      simpa using h0
    refine measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_) hnull_fr
    have hxcl : x ∈ closure (Ω : Set Vec2) := subset_closure hxΩ
    rw [← hconf.1] at hxcl
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hxcl
    refine mem_biUnion hT ⟨subset_closure hxT, fun hx_int ↦ hxU ?_⟩
    exact mem_biUnion hT (mem_triInteriorOpen_iff.mpr hx_int)
  have hae_set : U =ᵐ[volume] (Ω : Set Vec2) := by
    have h1 : (U \ (Ω : Set Vec2)) = ∅ := Set.sdiff_eq_empty.mpr hU_sub
    have hdiff : volume (U \ (Ω : Set Vec2)) = 0 := by rw [h1, measure_empty]
    exact MeasureTheory.ae_eq_set.mpr ⟨hdiff, hnull_sdiff⟩
  have hint_Ω : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Ω : Set Vec2) volume :=
    (Lp.memLp g).integrable_norm_pow two_ne_zero
  have hint_T : ∀ T ∈ mesh, IntegrableOn (fun x ↦ ‖g x‖ ^ 2)
      (triInteriorOpen T : Set Vec2) volume := fun T hT ↦
    hint_Ω.mono_set (triInteriorOpen_le_of_isConforming hreg hconf hT)
  have hdisj : (mesh : Set (Affine.Triangle ℝ Vec2)).Pairwise
      (fun T₁ T₂ ↦ Disjoint (triInteriorOpen T₁ : Set Vec2) (triInteriorOpen T₂ : Set Vec2)) := by
    intro T₁ h₁ T₂ h₂ hne
    rw [coe_triInteriorOpen, coe_triInteriorOpen]
    exact hconf.2.1 T₁ h₁ T₂ h₂ hne
  rw [← setIntegral_congr_set hae_set,
    integral_biUnion_finset mesh (fun T _ ↦ (triInteriorOpen T).isOpen.measurableSet) hdisj hint_T]
  exact (Finset.sum_attach mesh (fun T ↦ ∫ x in (triInteriorOpen T : Set Vec2), ‖g x‖ ^ 2)).symm

private lemma sobolevSeminorm_sq_eq_sum_triangles {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2))
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
    (k m : ℕ) (hkm : k ≤ m) (u : TauCeti.Wkp volume Ω 2 m) :
    (sobolevSeminorm Ω k m hkm u) ^ 2 =
      ∑ T ∈ mesh.attach, (sobolevSeminorm (triInteriorOpen T.1) k m hkm
        (TauCeti.Wkp.restrictL (triInteriorOpen_le_of_isConforming hreg hconf T.2) m u)) ^ 2 := by
  cases k with
  | zero =>
    simp only [sobolevSeminorm_zero_order]
    rw [setIntegral_eq_sum_triInteriorOpen hreg hconf (TauCeti.Wkp.value m u)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
      (TauCeti.Wkp.value m
        (TauCeti.Wkp.restrictL (triInteriorOpen_le_of_isConforming hreg hconf T.2) m u))]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.value_restrictL_ae
      (triInteriorOpen_le_of_isConforming hreg hconf T.2) m u] with x hx
    rw [hx]
  | succ j =>
    simp only [sobolevSeminorm_succ_order]
    rw [setIntegral_eq_sum_triInteriorOpen hreg hconf
      (TauCeti.Wkp.iteratedGradient j (lowerOrderN Ω hkm u))]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [lowerOrderN_restrictL (triInteriorOpen_le_of_isConforming hreg hconf T.2) hkm u,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (TauCeti.Wkp.iteratedGradient j (TauCeti.Wkp.restrictL
          (triInteriorOpen_le_of_isConforming hreg hconf T.2) (j + 1) (lowerOrderN Ω hkm u)))]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.iteratedGradient_restrictL_ae
      (triInteriorOpen_le_of_isConforming hreg hconf T.2) j (lowerOrderN Ω hkm u)] with x hx
    rw [hx]

/-- **Global `O(h)` `H^1` Lagrange `P_1` interpolation error theorem** for shape-regular conforming
triangulations of a bounded regular open domain `Ω : Opens Vec2` (`C` depends only on `σ` and
`Metric.diam (Ω : Set Vec2)`). -/
theorem exists_globalP1TriInterp_error_const [DecidableEq (Set Vec2)] (Ω : Opens Vec2)
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2)) (σ : ℝ) :
    ∃ C > 0, ∀ (mesh : Finset (Affine.Triangle ℝ Vec2)) (hne : mesh.Nonempty)
      (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh),
      (∀ T ∈ mesh, IsShapeRegularTriangle σ T) →
      ∀ (p : TauCeti.Wkp volume Ω 2 2) {pCont : Vec2 → ℝ},
        ContinuousOn pCont (closure (Ω : Set Vec2)) →
        (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] pCont →
        ‖TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont‖ ≤
          C * meshWidth (mesh.image (·.closedInterior)) (hne.image _) *
            sobolevSeminorm Ω 2 2 le_rfl p := by
  obtain ⟨Ctri, hCtri, htri⟩ := exists_triangle_p1Interp_error_const σ
  let D := Metric.diam (Ω : Set Vec2)
  let C : ℝ := Real.sqrt ((Ctri * D) ^ 2 + Ctri ^ 2) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun mesh hne hconf hreg_tri p pCont hpCont hp_ae ↦ ?_⟩
  let h := meshWidth (mesh.image (·.closedInterior)) (hne.image _)
  have hh_nn : 0 ≤ h := meshWidth_nonneg _ _
  let err := TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont
  have herr_norm_sq : ‖err‖ ^ 2 =
      (sobolevSeminorm Ω 0 1 (Nat.zero_le 1) err) ^ 2 +
        (sobolevSeminorm Ω 1 1 le_rfl err) ^ 2 := by
    rw [norm_sq_eq_sum_sobolevSeminorm_sq Ω 1 err, Fin.sum_univ_two]; rfl
  have hp_H2_sq : (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 =
      ∑ T ∈ mesh.attach, (sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl
        (TauCeti.Wkp.restrictL (triInteriorOpen_le_of_isConforming hreg hconf T.2) 2 p)) ^ 2 :=
    sobolevSeminorm_sq_eq_sum_triangles hreg hconf 2 2 le_rfl p
  have herr_H0_sq : (sobolevSeminorm Ω 0 1 (Nat.zero_le 1) err) ^ 2 ≤
      (Ctri * D * h) ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 := by
    rw [sobolevSeminorm_sq_eq_sum_triangles hreg hconf 0 1 (Nat.zero_le 1) err, hp_H2_sq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    let hTΩ := triInteriorOpen_le_of_isConforming hreg hconf T.2
    let pT := TauCeti.Wkp.restrictL hTΩ 2 p
    have herrT : TauCeti.Wkp.restrictL hTΩ 1 err =
        TauCeti.Wkp.lowerOrder 1 pT - triP1InterpW1p T.1 pCont := by
      rw [show err = TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont from rfl,
        map_sub, TauCeti.Wkp.lowerOrder_restrictL,
        restrictL_globalP1TriInterpW1p hreg hconf pCont T.2]
    have hpT_cont : ContinuousOn pCont T.1.closedInterior :=
      hpCont.mono (by rw [← hconf.1]; exact subset_biUnion_of_mem T.2)
    have hpT_ae : (TauCeti.Wkp.value 2 pT : Vec2 → ℝ) =ᵐ[
        volume.restrict (triInteriorOpen T.1 : Set Vec2)] pCont :=
      (TauCeti.Wkp.value_restrictL_ae hTΩ 2 p).trans
        (ae_restrict_of_ae_restrict_of_subset hTΩ hp_ae)
    have hlocal := htri T.1 (hreg_tri T.1 T.2) pT hpT_cont hpT_ae 0 (Nat.zero_le 1)
    have hdT_le_h : Metric.diam T.1.closedInterior ≤ h :=
      le_meshWidth (hne.image _) (Finset.mem_image_of_mem _ T.2)
    have hdT_le_D : Metric.diam T.1.closedInterior ≤ D := by
      have hsub : T.1.closedInterior ⊆ closure (Ω : Set Vec2) := by
        rw [← hconf.1]; exact subset_biUnion_of_mem T.2
      have hcl_bdd : Bornology.IsBounded (closure (Ω : Set Vec2)) :=
        (isCompact_closure_of_isConforming hconf).isBounded
      dsimp only [D]
      rw [← Metric.diam_closure (s := (Ω : Set Vec2))]
      exact Metric.diam_mono hsub hcl_bdd
    have hstep : sobolevSeminorm (triInteriorOpen T.1) 0 1 (Nat.zero_le 1)
        (TauCeti.Wkp.restrictL hTΩ 1 err) ≤
        (Ctri * D * h) * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by
      rw [herrT]
      refine hlocal.trans ?_
      have hd_sq : (Metric.diam T.1.closedInterior) ^ (2 - 0) ≤ D * h := by
        rw [Nat.sub_zero, sq]
        exact mul_le_mul hdT_le_D hdT_le_h Metric.diam_nonneg Metric.diam_nonneg
      calc Ctri * (Metric.diam T.1.closedInterior) ^ (2 - 0) *
            sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT
          ≤ Ctri * (D * h) * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by
            gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _
        _ = (Ctri * D * h) * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hstep 2
  have herr_H1_sq : (sobolevSeminorm Ω 1 1 le_rfl err) ^ 2 ≤
      (Ctri * h) ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 := by
    rw [sobolevSeminorm_sq_eq_sum_triangles hreg hconf 1 1 le_rfl err, hp_H2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    let hTΩ := triInteriorOpen_le_of_isConforming hreg hconf T.2
    let pT := TauCeti.Wkp.restrictL hTΩ 2 p
    have herrT : TauCeti.Wkp.restrictL hTΩ 1 err =
        TauCeti.Wkp.lowerOrder 1 pT - triP1InterpW1p T.1 pCont := by
      rw [show err = TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont from rfl,
        map_sub, TauCeti.Wkp.lowerOrder_restrictL,
        restrictL_globalP1TriInterpW1p hreg hconf pCont T.2]
    have hpT_cont : ContinuousOn pCont T.1.closedInterior :=
      hpCont.mono (by rw [← hconf.1]; exact subset_biUnion_of_mem T.2)
    have hpT_ae : (TauCeti.Wkp.value 2 pT : Vec2 → ℝ) =ᵐ[
        volume.restrict (triInteriorOpen T.1 : Set Vec2)] pCont :=
      (TauCeti.Wkp.value_restrictL_ae hTΩ 2 p).trans
        (ae_restrict_of_ae_restrict_of_subset hTΩ hp_ae)
    have hlocal := htri T.1 (hreg_tri T.1 T.2) pT hpT_cont hpT_ae 1 le_rfl
    have hdT_le_h : Metric.diam T.1.closedInterior ≤ h :=
      le_meshWidth (hne.image _) (Finset.mem_image_of_mem _ T.2)
    have hstep : sobolevSeminorm (triInteriorOpen T.1) 1 1 le_rfl
        (TauCeti.Wkp.restrictL hTΩ 1 err) ≤
        (Ctri * h) * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by
      rw [herrT]
      refine hlocal.trans ?_
      have hd1 : (Metric.diam T.1.closedInterior) ^ (2 - 1) ≤ h := by simpa using hdT_le_h
      calc Ctri * (Metric.diam T.1.closedInterior) ^ (2 - 1) *
            sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT
          ≤ Ctri * h * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by
            gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _
        _ = (Ctri * h) * sobolevSeminorm (triInteriorOpen T.1) 2 2 le_rfl pT := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hstep 2
  have hcomb : ‖err‖ ^ 2 ≤ (C * h * sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 := by
    have hsum : ‖err‖ ^ 2 ≤ ((Ctri * D) ^ 2 + Ctri ^ 2) * h ^ 2 *
        (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 := by
      rw [herr_norm_sq]
      calc (sobolevSeminorm Ω 0 1 (Nat.zero_le 1) err) ^ 2 +
            (sobolevSeminorm Ω 1 1 le_rfl err) ^ 2
          ≤ (Ctri * D * h) ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 +
              (Ctri * h) ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 :=
            add_le_add herr_H0_sq herr_H1_sq
        _ = ((Ctri * D) ^ 2 + Ctri ^ 2) * h ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 := by ring
    have hC0 : Real.sqrt ((Ctri * D) ^ 2 + Ctri ^ 2) ≤ C := by dsimp [C]; linarith
    have hC0_sq : (Ctri * D) ^ 2 + Ctri ^ 2 ≤ C ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (Ctri * D) ^ 2 + Ctri ^ 2)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hC0 2
    refine hsum.trans ?_
    rw [show (C * h * sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 =
        C ^ 2 * h ^ 2 * (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC0_sq (sq_nonneg h)) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg hC.le hh_nn) (sobolevSeminorm_nonneg _ _ _ _ _)) hcomb

/-- **Quasi-uniform global `O(h)` `H^1` error theorem** (`IsQuasiUniformTriangulation σ τ mesh`).
-/
theorem exists_globalP1TriInterp_error_const_of_isQuasiUniform [DecidableEq (Set Vec2)]
    (Ω : Opens Vec2) (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2)) (σ τ : ℝ) :
    ∃ C > 0, ∀ (mesh : Finset (Affine.Triangle ℝ Vec2))
      (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
      (hqu : IsQuasiUniformTriangulation σ τ mesh)
      (p : TauCeti.Wkp volume Ω 2 2) {pCont : Vec2 → ℝ},
      ContinuousOn pCont (closure (Ω : Set Vec2)) →
      (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] pCont →
      ‖TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont‖ ≤
        C * meshWidth (mesh.image (·.closedInterior))
            ((isQuasiUniformTriangulation_iff.mp hqu).1.image _) *
          sobolevSeminorm Ω 2 2 le_rfl p := by
  obtain ⟨C, hC, herr⟩ := exists_globalP1TriInterp_error_const Ω hreg σ
  refine ⟨C, hC, fun mesh hconf hqu p pCont hpCont hp_ae ↦ ?_⟩
  obtain ⟨hne, _, hreg_tri, _⟩ := isQuasiUniformTriangulation_iff.mp hqu
  exact herr mesh hne hconf hreg_tri p hpCont hp_ae

/-- **Lipschitz-domain wrapper**: on any bounded Lipschitz domain `Ω : Opens Vec2`, every
`p ∈ W^{2,2}(Ω)` automatically has a canonical Morrey continuous representative `pCont` on
`closure Ω` via `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith`, yielding the global
`O(h)` `H^1` interpolation error estimate. -/
theorem exists_globalP1TriInterp_error_const_of_isLipschitzDomainWith [DecidableEq (Set Vec2)]
    (Ω : Opens Vec2) {L : ℝ≥0}
    (hΩ_lip : (vec2AffineEquivProdL2 '' (Ω : Set Vec2)).IsLipschitzDomainWith L)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Vec2)) (σ : ℝ) :
    ∃ C > 0, ∀ (mesh : Finset (Affine.Triangle ℝ Vec2)) (hne : mesh.Nonempty)
      (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh),
      (∀ T ∈ mesh, IsShapeRegularTriangle σ T) →
      ∀ p : TauCeti.Wkp volume Ω 2 2,
        ∃ pCont : Vec2 → ℝ, ContinuousOn pCont (closure (Ω : Set Vec2)) ∧
          (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] pCont ∧
          ‖TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf pCont‖ ≤
            C * meshWidth (mesh.image (·.closedInterior)) (hne.image _) *
              sobolevSeminorm Ω 2 2 le_rfl p := by
  have hreg := isLipschitzDomainWith_interior_closure_eq hΩ_lip
  obtain ⟨Trep, hTrep_ae⟩ :=
    exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith hΩ_lip hΩ_bdd
  obtain ⟨C, hC, herr⟩ := exists_globalP1TriInterp_error_const Ω hreg σ
  refine ⟨C, hC, fun mesh hne hconf hreg_tri p ↦ ?_⟩
  classical
  let pCont : Vec2 → ℝ := fun x ↦ if hx : x ∈ closure (Ω : Set Vec2) then Trep p ⟨x, hx⟩ else 0
  have hpCont : ContinuousOn pCont (closure (Ω : Set Vec2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (Trep p).continuous using 1
    ext x
    exact dite_eq_left x.property
  have hp_ae : (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] pCont := by
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr ?_
    filter_upwards [hTrep_ae p] with x hx hxΩ
    dsimp only [pCont]
    rw [dite_eq_left (subset_closure hxΩ)]
    exact (hx hxΩ).symm
  exact ⟨pCont, hpCont, hp_ae, herr mesh hne hconf hreg_tri p hpCont hp_ae⟩

/-- Coordinate partial derivative `∂_i φ(x)` in `Vec2` along `EuclideanSpace.single i 1`. -/
def partialCoord2D (i : Fin 2) (φ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0

theorem partialCoord2D_def (i : Fin 2) (φ : Vec2 → ℝ) (x : Vec2) :
    partialCoord2D i φ x =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := by rfl

@[simp]
theorem partialCoord2D_zero (φ : Vec2 → ℝ) (x : Vec2) :
    partialCoord2D 0 φ x = partialX φ x := by rfl

@[simp]
theorem partialCoord2D_one (φ : Vec2 → ℝ) (x : Vec2) :
    partialCoord2D 1 φ x = partialY φ x := by rfl

private lemma partialCoord2D_eq_fderiv {f : Vec2 → ℝ} {U : Set Vec2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {x : Vec2} (hx : x ∈ U) (j : Fin 2) :
    partialCoord2D j f x = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using hd.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  exact (hd'.comp_hasDerivAt 0 hline).deriv

private lemma partialCoord2D_two_eq_iteratedFDeriv {f : Vec2 → ℝ} {U : Set Vec2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : Vec2} (hx : x ∈ U) (i j : Fin 2) :
    partialCoord2D i (partialCoord2D j f) x = iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  let ej : Vec2 := EuclideanSpace.single j (1 : ℝ)
  let ei : Vec2 := EuclideanSpace.single i (1 : ℝ)
  have hev : (fun s : ℝ ↦ partialCoord2D j f (x + s • ei)) =ᶠ[nhds (0 : ℝ)]
      fun s ↦ fderiv ℝ f (x + s • ei) ej := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • ei) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : (fun s : ℝ ↦ x + s • ei) ⁻¹' U ∈ nhds (0 : ℝ) :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [hmem] with s hs
    exact partialCoord2D_eq_fderiv hU (hf.of_le (by norm_num)) hs j
  rw [partialCoord2D_def, hev.deriv_eq]
  have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let ev1 : (Vec2 [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ (fun _ ↦ ej)
  have hd_ev : HasFDerivAt (ev1 ∘ iteratedFDeriv ℝ 1 f)
      (ev1.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) x)) (x + (0 : ℝ) • ei) := by
    simpa using ev1.hasFDerivAt.comp x hdf.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • ei) ei 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
  have hd_comp : deriv ((ev1 ∘ iteratedFDeriv ℝ 1 f) ∘ (fun s : ℝ ↦ x + s • ei)) 0 =
      (ev1.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) x)) ei :=
    (hd_ev.comp_hasDerivAt 0 hline).deriv
  have hfn_eq : (fun s : ℝ ↦ fderiv ℝ f (x + s • ei) ej) =
      (ev1 ∘ iteratedFDeriv ℝ 1 f) ∘ (fun s : ℝ ↦ x + s • ei) := by
    ext s
    change fderiv ℝ f (x + s • ei) ej = iteratedFDeriv ℝ 1 f (x + s • ei) (fun _ ↦ ej)
    rw [iteratedFDeriv_one_apply]
  rw [hfn_eq, hd_comp]
  change (fderiv ℝ (iteratedFDeriv ℝ 1 f) x ei) (fun _ ↦ ej) =
    iteratedFDeriv ℝ (1 + 1) f x ![ei, ej]
  rw [iteratedFDeriv_succ_apply_left]
  congr 1; ext r; rw [Fin.eq_zero r]; rfl

private lemma norm_iteratedFDeriv_two_sq_le_sum
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Vec2) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      (A ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]) ^ 2 := by
  let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let S : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (A ![e i, e j]) ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ Real.sqrt S := by
    refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun m ↦ ?_
    have hm_rep : ∀ r : Fin 2, m r = m r 0 • e 0 + m r 1 • e 1 := fun r ↦ by
      ext k; fin_cases k <;> simp [e]
    have hAm : A m = ∑ i : Fin 2, ∑ j : Fin 2, (m 0 i * m 1 j) * A ![e i, e j] := by
      have hpair : m = ![m 0, m 1] := by ext r k; fin_cases r <;> rfl
      have h0 : A ![m 0, m 1] = m 0 0 * A ![e 0, m 1] + m 0 1 * A ![e 1, m 1] := by
        have hcons0 : ![m 0, m 1] = Function.update ![m 0, m 1] 0 (m 0 0 • e 0 + m 0 1 • e 1) := by
          ext r k; fin_cases r <;> simp [← hm_rep 0]
        have hu0 : Function.update ![m 0, m 1] 0 (m 0 0 • e 0) = ![m 0 0 • e 0, m 1] := by
          ext r k; fin_cases r <;> rfl
        have hu1 : Function.update ![m 0, m 1] 0 (m 0 1 • e 1) = ![m 0 1 • e 1, m 1] := by
          ext r k; fin_cases r <;> rfl
        have hs0 : Function.update ![e 0, m 1] 0 (m 0 0 • e 0) = ![m 0 0 • e 0, m 1] := by
          ext r k; fin_cases r <;> rfl
        have hs1 : Function.update ![e 1, m 1] 0 (m 0 1 • e 1) = ![m 0 1 • e 1, m 1] := by
          ext r k; fin_cases r <;> rfl
        have hid0 : Function.update ![e 0, m 1] 0 (e 0) = ![e 0, m 1] := by
          ext r k; fin_cases r <;> rfl
        have hid1 : Function.update ![e 1, m 1] 0 (e 1) = ![e 1, m 1] := by
          ext r k; fin_cases r <;> rfl
        rw [hcons0, A.map_update_add, hu0, hu1, ← hs0, ← hs1, A.map_update_smul,
          A.map_update_smul, smul_eq_mul, smul_eq_mul, hid0, hid1]
      have h1 : ∀ v : Vec2, A ![v, m 1] = m 1 0 * A ![v, e 0] + m 1 1 * A ![v, e 1] := fun v ↦ by
        have hcons1 : ![v, m 1] = Function.update ![v, m 1] 1 (m 1 0 • e 0 + m 1 1 • e 1) := by
          ext r k; fin_cases r <;> simp [← hm_rep 1]
        have hv0 : Function.update ![v, m 1] 1 (m 1 0 • e 0) = ![v, m 1 0 • e 0] := by
          ext r k; fin_cases r <;> rfl
        have hv1 : Function.update ![v, m 1] 1 (m 1 1 • e 1) = ![v, m 1 1 • e 1] := by
          ext r k; fin_cases r <;> rfl
        have ht0 : Function.update ![v, e 0] 1 (m 1 0 • e 0) = ![v, m 1 0 • e 0] := by
          ext r k; fin_cases r <;> rfl
        have ht1 : Function.update ![v, e 1] 1 (m 1 1 • e 1) = ![v, m 1 1 • e 1] := by
          ext r k; fin_cases r <;> rfl
        have hidv0 : Function.update ![v, e 0] 1 (e 0) = ![v, e 0] := by
          ext r k; fin_cases r <;> rfl
        have hidv1 : Function.update ![v, e 1] 1 (e 1) = ![v, e 1] := by
          ext r k; fin_cases r <;> rfl
        rw [hcons1, A.map_update_add, hv0, hv1, ← ht0, ← ht1, A.map_update_smul,
          A.map_update_smul, smul_eq_mul, smul_eq_mul, hidv0, hidv1]
      conv_lhs => rw [hpair, h0, h1 (e 0), h1 (e 1)]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun p ↦ m 0 p.1 * m 1 p.2) (fun p ↦ A ![e p.1, e p.2])
    have hsum_eq : ∑ p : Fin 2 × Fin 2, (m 0 p.1 * m 1 p.2) * A ![e p.1, e p.2] = A m := by
      rw [hAm, Fintype.sum_prod_type]
    have hS_eq : ∑ p : Fin 2 × Fin 2, (A ![e p.1, e p.2]) ^ 2 = S := by
      rw [Fintype.sum_prod_type]
    have hm_sq : ∑ p : Fin 2 × Fin 2, (m 0 p.1 * m 1 p.2) ^ 2 = (∏ r : Fin 2, ‖m r‖) ^ 2 := by
      have hm0 := norm_sq_eq_coord_sum (m 0)
      have hm1 := norm_sq_eq_coord_sum (m 1)
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.prod_univ_two, show (‖m 0‖ * ‖m 1‖) ^ 2 = ‖m 0‖ ^ 2 * ‖m 1‖ ^ 2 by ring, hm0, hm1]
      dsimp only
      ring
    rw [hsum_eq, hS_eq, hm_sq] at hcs
    have hnorm_sq : ‖A m‖ ^ 2 ≤ (Real.sqrt S * ∏ r : Fin 2, ‖m r‖) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hS_nn]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) hnorm_sq
  have hsq : ‖A‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rwa [Real.sq_sqrt hS_nn] at hsq

private lemma uniqueDiffOn_closure_of_isConforming {Ω : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh) :
    UniqueDiffOn ℝ (closure (Ω : Set Vec2)) := by
  intro x hx
  rw [← hconf.1] at hx
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hx
  have hconv : Convex ℝ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
  have hint : (interior T.closedInterior).Nonempty := by
    rw [← image_triangleAffineEquiv_refTriOpen T]
    exact nonempty_refTriOpen.image _
  exact (uniqueDiffOn_convex hconv hint x hxT).mono
    (by rw [← hconf.1]; exact subset_biUnion_of_mem hT)

/-- **Classical `C^2(\overline{\Omega})` Frobenius `H^2` specialization**:
every `f` of class `C^2` on `closure Ω` represents `p ∈ W^{2,2}(Ω)` and obeys the global `O(h)`
`H^1` interpolation error estimate against the explicit Frobenius `H^2(Ω)` norm. -/
theorem exists_globalP1TriInterp_error_const_contDiffOn [DecidableEq (Set Vec2)] (Ω : Opens Vec2)
    (hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2)) (σ : ℝ) :
    ∃ C > 0, ∀ (mesh : Finset (Affine.Triangle ℝ Vec2)) (hne : mesh.Nonempty)
      (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh),
      (∀ T ∈ mesh, IsShapeRegularTriangle σ T) →
      ∀ {f : Vec2 → ℝ}, ContDiffOn ℝ 2 f (closure (Ω : Set Vec2)) →
        ∃ p : TauCeti.Wkp volume Ω 2 2,
          (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)] f ∧
          ‖TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf f‖ ≤
            C * meshWidth (mesh.image (·.closedInterior)) (hne.image _) *
              (∫ x in (Ω : Set Vec2),
                f x ^ 2 + ‖grad2D f x‖ ^ 2 +
                  ∑ i : Fin 2, ∑ j : Fin 2,
                    (partialCoord2D i (partialCoord2D j f) x) ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, herr⟩ := exists_globalP1TriInterp_error_const Ω hreg σ
  refine ⟨C, hC, fun mesh hne hconf hreg_tri f hf ↦ ?_⟩
  have huniq : UniqueDiffOn ℝ (closure (Ω : Set Vec2)) :=
    uniqueDiffOn_closure_of_isConforming hconf
  have hK_cl : IsCompact (closure (Ω : Set Vec2)) := isCompact_closure_of_isConforming hconf
  have hf_open : ContDiffOn ℝ 2 f (Ω : Set Vec2) := hf.mono subset_closure
  have hwithin_eq : ∀ k ≤ 2, ∀ (x : Vec2), x ∈ (Ω : Set Vec2) →
      iteratedFDerivWithin ℝ k f (closure (Ω : Set Vec2)) x = iteratedFDeriv ℝ k f x :=
    fun k hk x hx ↦ iteratedFDerivWithin_eq_iteratedFDeriv huniq
      ((hf_open.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (mod_cast hk)) (subset_closure hx)
  have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ω : Set Vec2)) := by
    intro i hi
    have hcont_w : ContinuousOn (iteratedFDerivWithin ℝ i f (closure (Ω : Set Vec2)))
        (closure (Ω : Set Vec2)) :=
      hf.continuousOn_iteratedFDerivWithin (mod_cast hi) huniq
    have hmem_w : MemLp (iteratedFDerivWithin ℝ i f (closure (Ω : Set Vec2))) 2
        (volume.restrict (Ω : Set Vec2)) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hcont_w hK_cl Ω.isOpen.measurableSet
        subset_closure 2
    refine hmem_w.ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hwithin_eq i hi x hx
  obtain ⟨p, hp_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
    (mu := volume) (Omega := Ω) (p := 2) 2 hf_open hmem
  let e : Fin 2 → Vec2 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let F : Vec2 → ℝ := fun x ↦
    f x ^ 2 + ‖grad2D f x‖ ^ 2 + ∑ i : Fin 2, ∑ j : Fin 2,
      (partialCoord2D i (partialCoord2D j f) x) ^ 2
  let G : Vec2 → ℝ := fun x ↦
    f x ^ 2 +
      ((iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 0]) ^ 2 +
       (iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 1]) ^ 2) +
      ∑ i : Fin 2, ∑ j : Fin 2,
        (iteratedFDerivWithin ℝ 2 f (closure (Ω : Set Vec2)) x ![e i, e j]) ^ 2
  have hG_cont : ContinuousOn G (closure (Ω : Set Vec2)) := by
    have h0 : ContinuousOn f (closure (Ω : Set Vec2)) := hf.continuousOn
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)))
        (closure (Ω : Set Vec2)) := hf.continuousOn_iteratedFDerivWithin (by simp) huniq
    have h2 : ContinuousOn (iteratedFDerivWithin ℝ 2 f (closure (Ω : Set Vec2)))
        (closure (Ω : Set Vec2)) := hf.continuousOn_iteratedFDerivWithin (by simp) huniq
    have h1_ev : ∀ v : Fin 1 → Vec2, ContinuousOn
        (fun x ↦ iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x v)
        (closure (Ω : Set Vec2)) := fun v ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Vec2) ℝ v).continuous.comp_continuousOn h1
    have h2_ev : ∀ v : Fin 2 → Vec2, ContinuousOn
        (fun x ↦ iteratedFDerivWithin ℝ 2 f (closure (Ω : Set Vec2)) x v)
        (closure (Ω : Set Vec2)) := fun v ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Vec2) ℝ v).continuous.comp_continuousOn h2
    refine ((h0.pow 2).add (((h1_ev ![e 0]).pow 2).add ((h1_ev ![e 1]).pow 2))).add ?_
    simp_rw [Fin.sum_univ_two]
    exact (((h2_ev ![e 0, e 0]).pow 2).add ((h2_ev ![e 0, e 1]).pow 2)).add
      (((h2_ev ![e 1, e 0]).pow 2).add ((h2_ev ![e 1, e 1]).pow 2))
  have hFG_eq : ∀ x ∈ (Ω : Set Vec2), F x = G x := fun x hx ↦ by
    have hgrad_sq : ‖grad2D f x‖ ^ 2 =
        (iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 0]) ^ 2 +
          (iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 1]) ^ 2 := by
      have h0 : partialX f x = iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 0] := by
        rw [← partialCoord2D_zero,
          partialCoord2D_eq_fderiv Ω.isOpen (hf_open.of_le (by norm_num)) hx 0,
          hwithin_eq 1 (by decide) x hx, iteratedFDeriv_one_apply]
        rfl
      have h1 : partialY f x = iteratedFDerivWithin ℝ 1 f (closure (Ω : Set Vec2)) x ![e 1] := by
        rw [← partialCoord2D_one,
          partialCoord2D_eq_fderiv Ω.isOpen (hf_open.of_le (by norm_num)) hx 1,
          hwithin_eq 1 (by decide) x hx, iteratedFDeriv_one_apply]
        rfl
      rw [norm_sq_eq_coord_sum, grad2D_zero, grad2D_one, h0, h1]
    have hhes_eq : (∑ i : Fin 2, ∑ j : Fin 2, (partialCoord2D i (partialCoord2D j f) x) ^ 2) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          (iteratedFDerivWithin ℝ 2 f (closure (Ω : Set Vec2)) x ![e i, e j]) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialCoord2D_two_eq_iteratedFDeriv Ω.isOpen hf_open hx i j,
        hwithin_eq 2 le_rfl x hx]
    simp only [F, G, hgrad_sq, hhes_eq]
  have hG_int : IntegrableOn G (Ω : Set Vec2) volume :=
    (hG_cont.integrableOn_compact hK_cl).mono_set subset_closure
  have hF_int : IntegrableOn F (Ω : Set Vec2) volume :=
    hG_int.congr_fun (fun x hx ↦ (hFG_eq x hx).symm) Ω.isOpen.measurableSet
  have hD2_int : IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ 2 f x‖ ^ 2) (Ω : Set Vec2) volume :=
    (hmem 2 le_rfl).integrable_norm_pow two_ne_zero
  have hsem_sq : (sobolevSeminorm Ω 2 2 le_rfl p) ^ 2 ≤ ∫ x in (Ω : Set Vec2), F x ∂volume := by
    rw [sobolevSeminorm_of_contDiffOn Ω 2 2 le_rfl p hf_open hp_ae]
    have hnorm_lp : lpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (Ω : Set Vec2)) =
        ‖(hmem 2 le_rfl).toLp _‖ := by
      rw [Lp.norm_toLp, lpNorm]
    rw [hnorm_lp, (hmem 2 le_rfl).norm_toLp_sq]
    refine setIntegral_mono_ae_restrict hD2_int hF_int ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have h1 := norm_iteratedFDeriv_two_sq_le_sum (iteratedFDeriv ℝ 2 f x)
    have h2 : ∑ i : Fin 2, ∑ j : Fin 2, (iteratedFDeriv ℝ 2 f x ![e i, e j]) ^ 2 =
        ∑ i : Fin 2, ∑ j : Fin 2, (partialCoord2D i (partialCoord2D j f) x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialCoord2D_two_eq_iteratedFDeriv Ω.isOpen hf_open hx i j]
    have h3 : 0 ≤ f x ^ 2 + ‖grad2D f x‖ ^ 2 := by positivity
    dsimp only [F]
    linarith
  have hsem_le : sobolevSeminorm Ω 2 2 le_rfl p ≤
      (∫ x in (Ω : Set Vec2), F x ∂volume) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsem_sq
  have herr_p := herr mesh hne hconf hreg_tri p hf.continuousOn hp_ae
  refine ⟨p, hp_ae, herr_p.trans ?_⟩
  have hh_nn : 0 ≤ C * meshWidth (mesh.image (·.closedInterior)) (hne.image _) :=
    mul_nonneg hC.le (meshWidth_nonneg _ _)
  exact mul_le_mul_of_nonneg_left hsem_le hh_nn

end GlobalP1Error

/-! ### 5. Positive and Negative Interpolation Witnesses -/

section Witnesses

/-- **Positive witness 1 (affine exactness)**: the affine function `x ↦ 1 + 2 x₀ + 3 x₁` belongs
to `Module.polyFunSubmodule Vec2 1`, is reproduced exactly by `triP1InterpFun refTriangle2D`, and
achieves zero interpolation error under `refTriP1InterpL`. -/
private theorem refTriP1InterpL_affine_exact_witness :
    let q : Vec2 → ℝ := fun x ↦ 1 + 2 * x 0 + 3 * x 1
    q ∈ Module.polyFunSubmodule Vec2 1 ∧
      triP1InterpFun refTriangle2D q = q ∧
      ∃ w : TauCeti.Wkp volume refTriOpen 2 2,
        (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] q ∧
        refTriP1InterpL w = TauCeti.Wkp.lowerOrder 1 w ∧
        ‖TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w‖ = 0 := by
  let L : Vec2 →ₗ[ℝ] ℝ :=
    (2 : ℝ) • EuclideanSpace.projₗ (0 : Fin 2) + (3 : ℝ) • EuclideanSpace.projₗ (1 : Fin 2)
  let qAff : Vec2 →ᵃ[ℝ] ℝ := L.toAffineMap + AffineMap.const ℝ Vec2 1
  have hqAff : (qAff : Vec2 → ℝ) = fun x ↦ 1 + 2 * x 0 + 3 * x 1 := by
    ext x
    change (2 : ℝ) * x 0 + (3 : ℝ) * x 1 + 1 = 1 + 2 * x 0 + 3 * x 1
    ring
  have hmem : (fun x : Vec2 ↦ 1 + 2 * x 0 + 3 * x 1) ∈ Module.polyFunSubmodule Vec2 1 := by
    rw [← hqAff]; exact affineMap_mem_polyFunSubmodule_one qAff
  let w : TauCeti.Wkp volume refTriOpen 2 2 := refTriPolyToWkp 2 ⟨_, hmem⟩
  have hw := value_refTriPolyToWkp_ae 2 ⟨_, hmem⟩
  have hrep := refTriP1InterpL_of_mem_polyFunSubmodule w hmem hw
  refine ⟨hmem, triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hmem, w, hw, hrep, ?_⟩
  rw [hrep, sub_self, norm_zero]

private lemma contDiff_quadRefWitness :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x 0 * x 1) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma sobolevSeminorm_two_pos_of_contDiff {U : Opens Vec2} {f : Vec2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : TauCeti.Wkp volume U 2 2)
    (hp : (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] f)
    {x₀ : Vec2} (hx₀ : x₀ ∈ (U : Set Vec2)) (hne : iteratedFDeriv ℝ 2 f x₀ ≠ 0) :
    0 < sobolevSeminorm U 2 2 le_rfl p := by
  refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (fun hzero ↦ ?_)
  have hcd2 : ContDiffOn ℝ 2 f U := (hf.of_le (by simp)).contDiffOn
  rw [sobolevSeminorm_of_contDiffOn U 2 2 le_rfl p hcd2 hp] at hzero
  have hmem2 := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 p hcd2 hp 2 le_rfl
  have htoLp0 : ‖hmem2.toLp (iteratedFDeriv ℝ 2 f)‖ = 0 := by
    rw [Lp.norm_toLp, ← lpNorm]
    exact hzero.symm
  have hae2 : iteratedFDeriv ℝ 2 f =ᵐ[volume.restrict (U : Set Vec2)] 0 := by
    filter_upwards [hmem2.coeFn_toLp,
      Lp.coeFn_zero (Vec2 [×2]→L[ℝ] ℝ) (2 : ℝ≥0∞) (volume.restrict (U : Set Vec2))] with x h1 h2
    rw [← h1, norm_eq_zero.mp htoLp0, h2]
  have hae2' : ∀ᵐ x ∂volume, ∀ _ : x ∈ U,
      iteratedFDeriv ℝ 2 f x = (0 : Vec2 → Vec2 [×2]→L[ℝ] ℝ) x :=
    (ae_restrict_iff' U.isOpen.measurableSet).mp hae2
  have hcont_d2 : Continuous (iteratedFDeriv ℝ 2 f) :=
    hf.continuous_iteratedFDeriv (m := 2) (by simp)
  have hcl2 := IsOpen.ext_closure_of_ae_eq (μ := volume) U.isOpen
    hcont_d2.continuousOn.domRestrict continuous_const hae2'
  have hpt2 := congrArg (fun h ↦ h ⟨x₀, subset_closure hx₀⟩) hcl2
  exact hne hpt2

private lemma wkp_lowerOrder_pos_of_contDiff {U : Opens Vec2} {f : Vec2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : TauCeti.Wkp volume U 2 2)
    (hp : (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] f)
    {x₀ : Vec2} (hx₀ : x₀ ∈ (U : Set Vec2)) (hne : f x₀ ≠ 0) :
    0 < ‖TauCeti.Wkp.lowerOrder 1 p‖ := by
  rw [norm_pos_iff]
  intro hp0
  have hval0 : TauCeti.Wkp.value 2 p = 0 := by
    rw [TauCeti.Wkp.value_succ 1 p, hp0, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hae0 : f =ᵐ[volume.restrict (U : Set Vec2)] (0 : Vec2 → ℝ) := by
    filter_upwards [hp, Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume.restrict (U : Set Vec2))] with x h1 h2
    rw [← h1, hval0, h2]
  have hae0' : ∀ᵐ x ∂volume, ∀ _ : x ∈ U, f x = (0 : Vec2 → ℝ) x :=
    (ae_restrict_iff' U.isOpen.measurableSet).mp hae0
  have hcl := IsOpen.ext_closure_of_ae_eq (μ := volume) U.isOpen
    hf.continuous.continuousOn.domRestrict continuous_const hae0'
  have hpt := congrArg (fun h ↦ h ⟨x₀, subset_closure hx₀⟩) hcl
  exact hne hpt

/-- **Positive witness 2 (strictly positive quadratic error on `refTriOpen`)**: the quadratic
function `x ↦ x₀ x₁` vanishes at all three vertices of `refTriangle2D`, so its local `P_1`
interpolant vanishes identically while both the `W^{1,2}` interpolation error and `|·|_{H^2}`
seminorm are strictly positive. -/
private theorem exists_refTriOpen_p1Interp_pos_error_witness :
    ∃ w : TauCeti.Wkp volume refTriOpen 2 2,
      (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
        (fun x ↦ x 0 * x 1) ∧
      refTriP1InterpL w = 0 ∧
      0 < ‖TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w‖ ∧
      0 < sobolevSeminorm refTriOpen 2 2 le_rfl w := by
  let q₂ : Vec2 → ℝ := fun x ↦ x 0 * x 1
  obtain ⟨w, hw_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := refTriOpen) (p := 2) 2 isOpen_univ
    (contDiff_quadRefWitness.of_le (by simp)).contDiffOn isBounded_refTriOpen.isCompact_closure
    subset_closure (subset_univ _)
  have hq₂_cont : ContinuousOn q₂ refTriangle2D.closedInterior :=
    contDiff_quadRefWitness.continuous.continuousOn
  have hv_zero : ∀ i : Fin 3, refTriNodalEval i w = 0 := fun i ↦ by
    rw [refTriNodalEval_eq_of_ae_eq w hq₂_cont hw_ae i]
    fin_cases i <;> simp [q₂]
  have hI_zero : refTriP1InterpL w = 0 := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext
    filter_upwards [value_refTriP1InterpL_ae w,
      Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume.restrict (refTriOpen : Set Vec2))] with x h1 h2
    rw [h1, refTriP1InterpFun_def, ← TauCeti.Wkp.valueL_apply, map_zero, h2]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hv_zero i, zero_mul]
  have hx₀ : vec2 (1 / 3) (1 / 3) ∈ (refTriOpen : Set Vec2) := by
    rw [refTriOpen_def, mem_ofPred_eq]; norm_num
  have hnorm_pos : 0 < ‖TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w‖ := by
    rw [hI_zero, sub_zero]
    exact wkp_lowerOrder_pos_of_contDiff contDiff_quadRefWitness w hw_ae hx₀
      (by norm_num [q₂])
  have hsem_pos : 0 < sobolevSeminorm refTriOpen 2 2 le_rfl w := by
    refine sobolevSeminorm_two_pos_of_contDiff contDiff_quadRefWitness w hw_ae hx₀ ?_
    intro heq
    have hval1 : iteratedFDeriv ℝ 2 q₂ (vec2 (1 / 3) (1 / 3))
        ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)] = 1 := by
      rw [← partialCoord2D_two_eq_iteratedFDeriv isOpen_univ
        (contDiff_quadRefWitness.of_le (by simp)).contDiffOn (mem_univ _) 0 1]
      have h1 : ∀ y : Vec2, partialCoord2D 1 q₂ y = y 0 := fun y ↦ by
        rw [partialCoord2D_def]
        have hlin : (fun s : ℝ ↦ q₂ (y + s • EuclideanSpace.single (1 : Fin 2) 1)) =
            fun s ↦ y 0 * y 1 + y 0 * s := by
          ext s
          have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 0 1 := by
            ext j; fin_cases j <;> simp
          rw [he1]; simp [q₂]; ring
        rw [hlin]
        have hd : HasDerivAt (fun s : ℝ ↦ y 0 * y 1 + y 0 * s) (0 + y 0 * 1) 0 :=
          (hasDerivAt_const 0 (y 0 * y 1)).add ((hasDerivAt_id 0).const_mul (y 0))
        rw [zero_add, mul_one] at hd
        exact hd.deriv
      rw [partialCoord2D_def]
      have hlin0 : (fun s : ℝ ↦ partialCoord2D 1 q₂
          (vec2 (1 / 3) (1 / 3) + s • EuclideanSpace.single (0 : Fin 2) 1)) =
          fun s ↦ 1 / 3 + s := by
        ext s
        rw [h1]
        have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 := by
          ext j; fin_cases j <;> simp
        rw [he0]; simp
      rw [hlin0]
      have hd0 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) + s) (0 + 1) 0 :=
        (hasDerivAt_const 0 (1 / 3 : ℝ)).add (hasDerivAt_id 0)
      rw [zero_add] at hd0
      exact hd0.deriv
    have hpt3 := congrArg (fun A : Vec2 [×2]→L[ℝ] ℝ ↦
      A ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]) heq
    simp only [zero_apply] at hpt3
    linarith
  exact ⟨w, hw_ae, hI_zero, hnorm_pos, hsem_pos⟩

/-- **Positive witness 3 (global unit square triangulation & strictly positive `O(h)` error)**:
on the unit square `Ω = (0, 1)^2` triangulated into the lower-left reference triangle and
upper-right complement triangle, `globalP1TriInterp` of `f(x) = x₀ (1 - x₀)` vanishes identically,
yielding strictly positive global `H^1` interpolation error and `|·|_{H^2}` seminorm bounded by
Theorem~\ref{thm:tri-global-p1-error}. -/
private theorem exists_unitSquare_p1Interp_pos_error_witness :
    let Ω : Opens Vec2 := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    ∃ (mesh : Finset (Affine.Triangle ℝ Vec2))
      (hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh)
      (p : TauCeti.Wkp volume Ω 2 2),
      mesh.Nonempty ∧
      interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2) ∧
      (∀ T ∈ mesh, IsShapeRegularTriangle 4 T) ∧
      (TauCeti.Wkp.value 2 p : Vec2 → ℝ) =ᵐ[volume.restrict (Ω : Set Vec2)]
        (fun x ↦ x 0 * (1 - x 0)) ∧
      globalP1TriInterpW1p Ω mesh hconf (fun x ↦ x 0 * (1 - x 0)) = 0 ∧
      0 < ‖TauCeti.Wkp.lowerOrder 1 p -
          globalP1TriInterpW1p Ω mesh hconf (fun x ↦ x 0 * (1 - x 0))‖ ∧
      0 < sobolevSeminorm Ω 2 2 le_rfl p := by
  classical
  intro Ω
  let Φ : Vec2 ≃ᵃⁱ[ℝ] Vec2 :=
    (LinearIsometryEquiv.neg ℝ : Vec2 ≃ₗᵢ[ℝ] Vec2).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ Vec2 (vec2 1 1))
  have hΦ_apply : ∀ x : Vec2, Φ x = vec2 1 1 - x := fun x ↦ by
    change vec2 1 1 +ᵥ (-x) = vec2 1 1 - x
    rw [vadd_eq_add, sub_eq_add_neg]
  let T₀ : Affine.Triangle ℝ Vec2 := refTriangle2D
  let T₁ : Affine.Triangle ℝ Vec2 := T₀.map Φ.toAffineEquiv.toAffineMap
    (Φ.toAffineEquiv.injective)
  have hT₀_p1 : T₀.points 1 = vec2 1 0 := by ext j; fin_cases j <;> rfl
  have hT₀_p2 : T₀.points 2 = vec2 0 1 := by ext j; fin_cases j <;> rfl
  have hT₁_pt : ∀ i : Fin 3, T₁.points i = Φ (T₀.points i) := fun _ ↦ rfl
  have hT₁_p1 : T₁.points 1 = vec2 0 1 := by
    rw [hT₁_pt, hΦ_apply, hT₀_p1]; ext j; fin_cases j <;> simp
  have hT₁_p2 : T₁.points 2 = vec2 1 0 := by
    rw [hT₁_pt, hΦ_apply, hT₀_p2]; ext j; fin_cases j <;> simp
  have him_cl : T₁.closedInterior = Φ '' T₀.closedInterior := by
    rw [← T₁.convexHull_eq_closedInterior, ← T₀.convexHull_eq_closedInterior]
    have hr : Set.range T₁.points = Φ '' Set.range T₀.points := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨T₀.points i, ⟨i, rfl⟩, hi⟩,
        fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨i, hy⟩⟩
    rw [hr]
    exact (AffineMap.image_convexHull
      (Φ.toAffineEquiv.toAffineMap) (Set.range T₀.points)).symm
  have hT₁_cl : ∀ x : Vec2, x ∈ T₁.closedInterior ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
    intro x
    rw [him_cl]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_refTriangle2D_closedInterior_iff] at hy
      rw [hΦ_apply]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      constructor <;> [linarith; constructor <;> linarith]
    · intro ⟨hx0, hx1, hxsum⟩
      refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
      have hsymm : Φ.symm x = vec2 1 1 - x := by
        apply Φ.injective
        rw [Φ.apply_symm_apply, hΦ_apply]
        ext j; fin_cases j <;> simp
      rw [hsymm, mem_refTriangle2D_closedInterior_iff]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hT₁_int : ∀ x : Vec2, x ∈ (triInteriorOpen T₁ : Set Vec2) ↔
      x 0 < 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1 := by
    intro x
    have hsc : Φ '' (refTriOpen : Set Vec2) = (triInteriorOpen T₁ : Set Vec2) := by
      rw [coe_triInteriorOpen, ← interior_refTriangle2D_closedInterior]
      have him' : Φ.toHomeomorph '' T₀.closedInterior = T₁.closedInterior := him_cl.symm
      change Φ.toHomeomorph '' interior T₀.closedInterior = interior T₁.closedInterior
      rw [← him', Φ.toHomeomorph.image_interior]
    rw [← hsc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [refTriOpen_def, mem_ofPred_eq] at hy
      rw [hΦ_apply]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    · intro ⟨hx0, hx1, hxsum⟩
      refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
      have hsymm : Φ.symm x = vec2 1 1 - x := by
        apply Φ.injective
        rw [Φ.apply_symm_apply, hΦ_apply]
        ext j; fin_cases j <;> simp
      rw [hsymm, refTriOpen_def, mem_ofPred_eq]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      exact ⟨by linarith, by linarith, by linarith⟩
  let mesh : Finset (Affine.Triangle ℝ Vec2) := insert T₀ {T₁}
  have hmem_mesh : ∀ T, T ∈ mesh ↔ T = T₀ ∨ T = T₁ := fun T ↦ by
    change T ∈ insert T₀ ({T₁} : Finset (Affine.Triangle ℝ Vec2)) ↔ _
    rw [Finset.mem_insert, Finset.mem_singleton]
  have hne : mesh.Nonempty := ⟨T₀, (hmem_mesh T₀).mpr (Or.inl rfl)⟩
  let e2 : Vec2 ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ vec2 p.1 p.2
      left_inv := vec2_eta
      right_inv := fun _ ↦ rfl
      continuous_toFun := (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk
        (PiLp.continuous_apply 2 _ (1 : Fin 2))
      continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]) }
  have hΩ_cl : closure (Ω : Set Vec2) = {x : Vec2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by
    have hbox : (Ω : Set Vec2) = {x : Vec2 | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := by
      ext x; simp [Ω, mem_openBox_iff, Fin.forall_fin_two]
    have hpre : (Ω : Set Vec2) = e2 ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      ext x; rw [hbox]; rfl
    rw [hpre, ← e2.preimage_closure, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]
    ext x; rfl
  have hreg : interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2) := by
    have hpre : closure (Ω : Set Vec2) = e2 ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      rw [hΩ_cl]; ext x; rfl
    rw [hpre, ← e2.preimage_interior, interior_prod_eq, interior_Icc]
    ext x
    change (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) ↔ x ∈ (Ω : Set Vec2)
    simp [Ω, mem_openBox_iff, Fin.forall_fin_two]
  have hdiag_eq : T₀.closedInterior ∩ T₁.closedInterior = segment ℝ (vec2 1 0) (vec2 0 1) := by
    rw [segment_eq_image_lineMap]
    ext x
    change (x ∈ refTriangle2D.closedInterior ∧ x ∈ T₁.closedInterior) ↔ _
    rw [mem_refTriangle2D_closedInterior_iff, hT₁_cl]
    simp only [mem_image, mem_Icc, AffineMap.lineMap_apply_module]
    constructor
    · rintro ⟨⟨_, h1, hle⟩, ⟨_, h1u, hge⟩⟩
      refine ⟨x 1, ⟨h1, h1u⟩, ?_⟩
      ext j; fin_cases j
      · simp; linarith
      · simp
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  have hconf : IsConformingTriangulation2D (Ω : Set Vec2) mesh := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hΩ_cl]
      ext x
      simp only [mem_iUnion, hmem_mesh, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨T, rfl | rfl, hxT⟩
        · rw [mem_refTriangle2D_closedInterior_iff] at hxT
          exact ⟨⟨hxT.1, by linarith⟩, ⟨hxT.2.1, by linarith⟩⟩
        · rw [hT₁_cl] at hxT
          exact ⟨⟨by linarith, hxT.1⟩, ⟨by linarith, hxT.2.1⟩⟩
      · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
        by_cases hsum : x 0 + x 1 ≤ 1
        · exact ⟨T₀, Or.inl rfl, mem_refTriangle2D_closedInterior_iff.mpr ⟨h0l, h1l, hsum⟩⟩
        · exact ⟨T₁, Or.inr rfl, (hT₁_cl x).mpr ⟨h0u, h1u, (not_le.mp hsum).le⟩⟩
    · intro U₁ hU₁ U₂ hU₂ hne_u
      change U₁ ∈ mesh at hU₁; change U₂ ∈ mesh at hU₂
      rcases (hmem_mesh U₁).mp hU₁ with rfl | rfl <;>
        rcases (hmem_mesh U₂).mp hU₂ with rfl | rfl
      · exact (hne_u rfl).elim
      · rw [Set.disjoint_left]
        intro x hx1 hx2
        have hx1' : x ∈ (refTriOpen : Set Vec2) := by
          rwa [interior_refTriangle2D_closedInterior] at hx1
        rw [refTriOpen_def, mem_ofPred_eq] at hx1'
        have hx2' : x ∈ (triInteriorOpen T₁ : Set Vec2) := by
          rwa [coe_triInteriorOpen]
        rw [hT₁_int] at hx2'
        linarith [hx1'.2.2, hx2'.2.2]
      · rw [Set.disjoint_left]
        intro x hx1 hx2
        have hx1' : x ∈ (triInteriorOpen T₁ : Set Vec2) := by
          rwa [coe_triInteriorOpen]
        rw [hT₁_int] at hx1'
        have hx2' : x ∈ (refTriOpen : Set Vec2) := by
          rwa [interior_refTriangle2D_closedInterior] at hx2
        rw [refTriOpen_def, mem_ofPred_eq] at hx2'
        linarith [hx1'.2.2, hx2'.2.2]
      · exact (hne_u rfl).elim
    · intro U₁ hU₁ U₂ hU₂ hne_u
      change U₁ ∈ mesh at hU₁; change U₂ ∈ mesh at hU₂
      rcases (hmem_mesh U₁).mp hU₁ with rfl | rfl <;>
        rcases (hmem_mesh U₂).mp hU₂ with rfl | rfl
      · exact (hne_u rfl).elim
      · right; right
        refine ⟨1, 2, 2, 1, by decide, by decide, ?_, ?_, ?_⟩
        · rw [hT₀_p1, hT₁_p2]
        · rw [hT₀_p2, hT₁_p1]
        · rw [hT₀_p1, hT₀_p2, hdiag_eq]
      · right; right
        refine ⟨2, 1, 1, 2, by decide, by decide, ?_, ?_, ?_⟩
        · rw [hT₁_p2, hT₀_p1]
        · rw [hT₁_p1, hT₀_p2]
        · rw [Set.inter_comm, hT₁_p2, hT₁_p1, hdiag_eq]
      · exact (hne_u rfl).elim
  have hshape : ∀ T ∈ mesh, IsShapeRegularTriangle 4 T := by
    intro T hT
    rcases (hmem_mesh T).mp hT with rfl | rfl
    · exact isShapeRegularTriangle_refTriangle2D
    · rw [isShapeRegularTriangle_iff]
      have hdiam_T1 : Metric.diam T₁.closedInterior = Real.sqrt 2 := by
        rw [him_cl, Φ.isometry.diam_image]
        exact diam_refTriangle2D_closedInterior
      have hvol_T1 : volume.real T₁.closedInterior = 1 / 2 := by
        have hpre_cl : T₁.closedInterior = Φ.symm ⁻¹' T₀.closedInterior := by
          rw [him_cl]
          ext y
          rw [mem_image, mem_preimage]
          exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, Φ.symm_apply_apply],
            fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩⟩
        rw [hpre_cl, Measure.real, Φ.symm.measurePreserving.measure_preimage
          T₀.isClosed_closedInterior.measurableSet.nullMeasurableSet]
        exact volume_real_refTriangle2D_closedInterior
      rw [hdiam_T1, hvol_T1, Real.sq_sqrt (by norm_num)]
      norm_num
  let f : Vec2 → ℝ := fun x ↦ x 0 * (1 - x 0)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  obtain ⟨p, hp_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) 2 isOpen_univ (hf_cd.of_le (by simp)).contDiffOn
    (isCompact_closure_of_isConforming hconf) subset_closure (subset_univ _)
  have hI_pt : globalP1TriInterp Ω mesh f = 0 := by
    ext x
    by_cases hxcl : x ∈ closure (Ω : Set Vec2)
    · have hcov := hconf.1
      rw [← hcov] at hxcl
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hxcl
      rw [globalP1TriInterp_eqOn_triangle hconf f hT hxT, triP1InterpFun_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfi : f (T.points i) = 0 := by
        rcases (hmem_mesh T).mp hT with rfl | rfl
        · fin_cases i <;> simp [f, T₀]
        · rw [hT₁_pt, hΦ_apply]; fin_cases i <;> simp [f, T₀]
      rw [hfi, zero_mul]
    · rw [globalP1TriInterp_def]
      simp [hxcl]
  have hI_wkp : globalP1TriInterpW1p Ω mesh hconf f = 0 := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext
    filter_upwards [value_globalP1TriInterpW1p_ae Ω mesh hconf f,
      Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume.restrict (Ω : Set Vec2))] with x h1 h2
    rw [h1, hI_pt, ← TauCeti.Wkp.valueL_apply, map_zero, h2]
  have hx₀ : vec2 (1 / 2) (1 / 2) ∈ (Ω : Set Vec2) := by
    simp [Ω, mem_openBox_iff, Fin.forall_fin_two]; norm_num
  have hnorm_pos : 0 < ‖TauCeti.Wkp.lowerOrder 1 p - globalP1TriInterpW1p Ω mesh hconf f‖ := by
    rw [hI_wkp, sub_zero]
    exact wkp_lowerOrder_pos_of_contDiff hf_cd p hp_ae hx₀ (by norm_num [f])
  have hsem_pos : 0 < sobolevSeminorm Ω 2 2 le_rfl p := by
    refine sobolevSeminorm_two_pos_of_contDiff hf_cd p hp_ae hx₀ ?_
    intro heq
    have hval2 : iteratedFDeriv ℝ 2 f (vec2 (1 / 2) (1 / 2))
        ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] = -2 := by
      rw [← partialCoord2D_two_eq_iteratedFDeriv isOpen_univ
        (hf_cd.of_le (by simp)).contDiffOn (mem_univ _) 0 0]
      have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 := by
        ext j; fin_cases j <;> simp
      have h1 : ∀ y : Vec2, partialCoord2D 0 f y = 1 - 2 * y 0 := fun y ↦ by
        rw [partialCoord2D_def]
        have hlin : (fun s : ℝ ↦ f (y + s • EuclideanSpace.single (0 : Fin 2) 1)) =
            ((fun s : ℝ ↦ y 0 + s) * (fun s : ℝ ↦ 1 - (y 0 + s))) := by
          ext s; rw [he0]; simp [f]
        rw [hlin]
        have hadd : HasDerivAt (fun s : ℝ ↦ y 0 + s) (0 + 1) 0 :=
          (hasDerivAt_const 0 (y 0)).add (hasDerivAt_id 0)
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - (y 0 + s)) (0 - (0 + 1)) 0 :=
          (hasDerivAt_const 0 (1 : ℝ)).sub hadd
        have hd := hadd.mul hsub
        rw [hd.deriv]; ring
      rw [partialCoord2D_def]
      have hlin0 : (fun s : ℝ ↦ partialCoord2D 0 f
          (vec2 (1 / 2) (1 / 2) + s • EuclideanSpace.single (0 : Fin 2) 1)) =
          fun s ↦ (-2 : ℝ) * s := by
        ext s; rw [h1, he0]; simp; ring
      rw [hlin0]
      have hd0 : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) ((-2 : ℝ) * 1) 0 :=
        (hasDerivAt_id 0).const_mul (-2 : ℝ)
      rw [mul_one] at hd0
      exact hd0.deriv
    have hpt3 := congrArg (fun A : Vec2 [×2]→L[ℝ] ℝ ↦
      A ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]) heq
    simp only [zero_apply] at hpt3
    linarith
  exact ⟨mesh, hconf, p, hne, hreg, hshape, hp_ae, hI_wkp, hnorm_pos, hsem_pos⟩

/-- **Negative witness (non-affine quadratic counterexample)**: `x ↦ x₀ x₁` is `C^∞` on `ℝ²`,
fails membership in `Module.polyFunSubmodule Vec2 1`, and is not reproduced by
`triP1InterpFun refTriangle2D`. -/
private theorem exists_not_mem_polyFunSubmodule_one_witness :
    ∃ f : Vec2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ f ∉ Module.polyFunSubmodule Vec2 1 ∧
      triP1InterpFun refTriangle2D f ≠ f := by
  let f : Vec2 → ℝ := fun x ↦ x 0 * x 1
  have hne : triP1InterpFun refTriangle2D f ≠ f := fun heq ↦ by
    have hpt := congrFun heq (vec2 (1 / 3) (1 / 3))
    have hzero : triP1InterpFun refTriangle2D f (vec2 (1 / 3) (1 / 3)) = 0 := by
      rw [triP1InterpFun_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by fin_cases i <;> simp [f]
    rw [hzero] at hpt
    norm_num [f] at hpt
  exact ⟨f, contDiff_quadRefWitness,
    fun hf ↦ hne (triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hf), hne⟩

end Witnesses

end PaperLib.FiniteElement

end
