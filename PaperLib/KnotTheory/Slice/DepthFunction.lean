module

public import TauCeti.KnotTheory.SeifertSurface.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.Boundary.TransitionNormal
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Boundary-Transverse Ambient Depth Functions for Smooth Seifert Surfaces

Given a smooth knot `K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)` in the unit sphere of an
`(n + 1)`-dimensional real inner product space `E` and a smooth Seifert surface
`S : SeifertSurface K` embedded in `Sⁿ = ∂Dⁿ⁺¹`, radially pushing the interior of `S` into an
inward collar of `Dⁿ⁺¹` requires an ambient smooth function `G : sphere (0 : E) 1 → ℝ` that is
nonnegative on `S`, vanishes on `S` precisely along `∂S`, and has strictly positive inward normal
derivative at every boundary point of `S`. This module defines
`TauCeti.SeifertSurface.IsDepthFunction` and constructs such boundary-transverse ambient depth
functions via local immersion slice charts and
finite smooth partitions of unity on `Sⁿ`.

## Main declarations

* `TauCeti.SeifertSurface.IsDepthFunction`, `TauCeti.SeifertSurface.isDepthFunction_iff`:
  predicate characterizing smooth ambient depth functions `G : sphere (0 : E) 1 → ℝ` that are
  nonnegative on `S`, vanish on `S` precisely along `∂S`, and have strictly positive inward normal
  derivative at every boundary point in every maximal-atlas half-plane chart.
* `TauCeti.SeifertSurface.IsDepthFunction.pos_of_not_mem_boundary`,
  `TauCeti.SeifertSurface.IsDepthFunction.inward_deriv_pos_extChartAt`: interior positivity and
  preferred-chart specialization of inward normal derivative positivity.
* `TauCeti.SeifertSurface.exists_isDepthFunction`, `TauCeti.SeifertSurface.depthFunction`,
  `TauCeti.SeifertSurface.isDepthFunction_depthFunction`: existence and canonical witness of a
  smooth boundary-transverse ambient depth function for any smooth Seifert surface `S`.
* `TauCeti.SeifertSurface.exists_isDepthFunction_and_not_isDepthFunction_hemisphere`: concrete
  non-vacuity and separation witnesses on the hemisphere Seifert disc of a great circle in `Sⁿ`.
* `TauCeti.exists_halfSpace_straightening_chart`, `TauCeti.exists_collar_shear_chart`: inverse-
  function-theorem half-plane boundary-straightening charts and ambient collar-shear charts
  underlying radial pushing of smooth Seifert surfaces.
-/

@[expose] public section

noncomputable section

open Filter Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

section CoordChange

/-- At a boundary point of a charted space modeled on `EuclideanHalfSpace d` (`d ≠ 0`), any
coordinate transition between charts of the `C^∞` maximal atlas scales the inward normal (`0`-th)
coordinate of tangent vectors by a strictly positive real constant. -/
private lemma extendCoordChange_normal_pos {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace d)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡∂ d) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡∂ d) ∞ M)
    {x : M} (hx : x ∈ (𝓡∂ d).boundary M)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      (fderivWithin ℝ (e₂.extend (𝓡∂ d) ∘ (e₁.extend (𝓡∂ d)).symm)
        (range (𝓡∂ d)) (e₁.extend (𝓡∂ d) x) v) 0 = a * v 0 := by
  let I := 𝓡∂ d
  have hz {e : OpenPartialHomeomorph M (EuclideanHalfSpace d)}
      (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hxe : x ∈ e.source) :
      (e.extend I x) 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
      he hxe).mp hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    simpa only [I, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_toFun] using hb.symm
  have hd₁₂ : DifferentiableWithinAt ℝ (e₂.extend I ∘ (e₁.extend I).symm)
      (range I) (e₁.extend I x) := by
    have h := (I.contDiffWithinAt_extendCoordChange' he₁ he₂ hx₁ hx₂).differentiableWithinAt
      (by simp)
    change DifferentiableWithinAt ℝ (e₂.extend I ∘ (e₁.extend I).symm) (range I)
      (e₁.extend I x) at h
    exact h
  have hd₂₁ : DifferentiableWithinAt ℝ (e₁.extend I ∘ (e₂.extend I).symm)
      (range I) (e₂.extend I x) := by
    have h := (I.contDiffWithinAt_extendCoordChange' he₂ he₁ hx₂ hx₁).differentiableWithinAt
      (by simp)
    change DifferentiableWithinAt ℝ (e₁.extend I ∘ (e₂.extend I).symm) (range I)
      (e₂.extend I x) at h
    exact h
  have hcont_symm {e : OpenPartialHomeomorph M (EuclideanHalfSpace d)}
      (hxe : x ∈ e.source) :
      ContinuousWithinAt (e.extend I).symm (range I) (e.extend I x) := by
    have hc : ContinuousAt e.symm (I.symm (e.extend I x)) := by
      have h1 : I.symm (e.extend I x) = e x := by simp [I.left_inv]
      rw [h1]
      exact e.continuousAt_symm (e.map_source hxe)
    exact (hc.comp I.continuous_symm.continuousAt).continuousWithinAt
  let y := e₁.extend I x
  let D := fderivWithin ℝ (e₂.extend I ∘ (e₁.extend I).symm) (range I) y
  let D' := fderivWithin ℝ (e₁.extend I ∘ (e₂.extend I).symm) (range I) (e₂.extend I x)
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
  have hnonneg (v : EuclideanSpace ℝ (Fin d)) (hv : 0 ≤ v 0) : 0 ≤ (D v) 0 := by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (e₂.extend I ((e₁.extend I).symm z)) 0
    have hy0 : y 0 = 0 := hz he₁ hx₁
    have hx₁' : x ∈ (e₁.extend I).source := by rwa [e₁.extend_source]
    have hf0 : f y = 0 := by
      dsimp only [f, y]
      rw [(e₁.extend I).left_inv hx₁']
      exact hz he₂ hx₂
    have hsrc : (e₁.extend I).symm ⁻¹' e₂.source ∈ 𝓝[range I] y := by
      apply (hcont_symm hx₁).preimage_mem_nhdsWithin
      rw [(e₁.extend I).left_inv hx₁']
      exact e₂.open_source.mem_nhds hx₂
    have hmin : IsLocalMinOn f (range I) y := by
      filter_upwards [hsrc] with z _
      rw [hf0]
      have hm : e₂.extend I ((e₁.extend I).symm z) ∈ range I := by
        rw [OpenPartialHomeomorph.extend_coe]
        exact mem_range_self _
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    have hdf : HasFDerivWithinAt f (π.comp D) (range I) y :=
      π.hasFDerivAt.comp_hasFDerivWithinAt y hd₁₂.hasFDerivWithinAt
    have hcone : v ∈ posTangentConeAt (range I) y := by
      apply mem_posTangentConeAt_of_segment_subset
      apply I.convex_range.segment_subset (mem_range_self (e₁ x))
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp only [mem_ofPred_eq, PiLp.add_apply, hy0, zero_add]
      exact hv
    exact hmin.hasFDerivWithinAt_nonneg hdf hcone
  let ν := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin d) 1
  let a := (D ν) 0
  have hfactor (v : EuclideanSpace ℝ (Fin d)) : (D v) 0 = a * v 0 :=
    Module.Dual.apply_eq_mul_apply_of_nonneg (EuclideanSpace.projₗ (𝕜 := ℝ) 0)
      (π.comp D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (x := ν) (by simp [ν]) hnonneg v
  have ha : 0 ≤ a := hnonneg ν (by simp [ν])
  have hpos : 0 < a := by
    by_contra hn
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha
    have hx₁' : x ∈ (e₁.extend I).source := by rwa [e₁.extend_source]
    have hx₂' : x ∈ (e₂.extend I).source := by rwa [e₂.extend_source]
    have hcomp : HasFDerivWithinAt
        ((e₂.extend I ∘ (e₁.extend I).symm) ∘ (e₁.extend I ∘ (e₂.extend I).symm))
        (D.comp D') (range I) (e₂.extend I x) := by
      have hd₁₂' : HasFDerivWithinAt (e₂.extend I ∘ (e₁.extend I).symm) D (range I)
          ((e₁.extend I ∘ (e₂.extend I).symm) (e₂.extend I x)) := by
        simpa only [Function.comp_apply, (e₂.extend I).left_inv hx₂'] using hd₁₂.hasFDerivWithinAt
      refine hd₁₂'.comp (e₂.extend I x) hd₂₁.hasFDerivWithinAt ?_
      intro z _
      rw [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      exact mem_range_self _
    have hid_eq : id =ᶠ[𝓝[range I] (e₂.extend I x)]
        ((e₂.extend I ∘ (e₁.extend I).symm) ∘ (e₁.extend I ∘ (e₂.extend I).symm)) := by
      have hmem1 : (e₂.extend I).symm ⁻¹' e₁.source ∈ 𝓝[range I] (e₂.extend I x) := by
        apply (hcont_symm hx₂).preimage_mem_nhdsWithin
        rw [(e₂.extend I).left_inv hx₂']
        exact e₁.open_source.mem_nhds hx₁
      filter_upwards [(e₂.extend_target_mem_nhdsWithin hx₂), hmem1] with z hz₂ hz₁
      have hz₁' : (e₂.extend I).symm z ∈ (e₁.extend I).source := by rwa [e₁.extend_source]
      simp only [Function.comp_apply, id_eq]
      rw [(e₁.extend I).left_inv hz₁', (e₂.extend I).right_inv hz₂]
    have hud : UniqueDiffWithinAt ℝ (range I) (e₂.extend I x) :=
      I.uniqueDiffOn _ (mem_range_self (e₂ x))
    have huniq := (hcomp.congr_of_eventuallyEq hid_eq (by
      simp only [Function.comp_apply, (e₂.extend I).left_inv hx₂',
        (e₁.extend I).left_inv hx₁']; rfl)).fderivWithin hud
    have hid_fw : fderivWithin ℝ (id : EuclideanSpace ℝ (Fin d) → _) (range I)
        (e₂.extend I x) = ContinuousLinearMap.id ℝ _ := fderivWithin_id hud
    rw [hid_fw] at huniq
    have h := hfactor (D' ν)
    have hD : D (D' ν) = ν := by
      have := congrArg (· ν) huniq
      simpa using this.symm
    rw [hD, ha0, zero_mul] at h
    simp [ν] at h
  exact ⟨a, hpos, hfactor⟩

end CoordChange

section DepthFunction

attribute [local instance] Complex.finrank_real_complex_fact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

namespace SeifertSurface

/-- A smooth function `G : sphere (0 : E) 1 → ℝ` is a **boundary-transverse ambient depth function**
for a smooth Seifert surface `S : SeifertSurface K` if `G` is smooth on `Sⁿ`, nonnegative on `S`,
vanishes on `S` precisely along `∂S`, and has strictly positive inward normal derivative at every
boundary point `x₀ ∈ ∂S` in every chart `φ` of the `C^∞` maximal atlas of `S` around `x₀`. -/
structure IsDepthFunction (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ) : Prop where
  /-- The ambient depth function is `C^∞` on the unit sphere `Sⁿ`. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G
  /-- The depth function is nonnegative at every point of `S`. -/
  nonneg : ∀ x : S.carrier, 0 ≤ G (S.toFun x)
  /-- On `S`, the depth function vanishes precisely along the manifold boundary `∂S`. -/
  eq_zero_iff : ∀ x : S.carrier, G (S.toFun x) = 0 ↔ x ∈ (𝓡∂ 2).boundary S.carrier
  /-- At every boundary point `x₀ ∈ ∂S` and in every maximal-atlas chart `φ` around `x₀`, the
  inward directional derivative along `EuclideanSpace.single 0 1` within the model half-plane is
  strictly positive. -/
  inward_deriv_pos :
    ∀ x₀ ∈ (𝓡∂ 2).boundary S.carrier,
      ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier, x₀ ∈ φ.source →
        0 < fderivWithin ℝ (G ∘ S.toFun ∘ (φ.extend (𝓡∂ 2)).symm)
          (range (𝓡∂ 2)) (φ.extend (𝓡∂ 2) x₀) (EuclideanSpace.single 0 1)

/-- Fieldwise characterization of `SeifertSurface.IsDepthFunction`. -/
@[grind =]
theorem isDepthFunction_iff (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ) :
    S.IsDepthFunction G ↔
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G ∧
      (∀ x : S.carrier, 0 ≤ G (S.toFun x)) ∧
      (∀ x : S.carrier, G (S.toFun x) = 0 ↔ x ∈ (𝓡∂ 2).boundary S.carrier) ∧
      (∀ x₀ ∈ (𝓡∂ 2).boundary S.carrier,
        ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier, x₀ ∈ φ.source →
          0 < fderivWithin ℝ (G ∘ S.toFun ∘ (φ.extend (𝓡∂ 2)).symm)
            (range (𝓡∂ 2)) (φ.extend (𝓡∂ 2) x₀) (EuclideanSpace.single 0 1)) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.nonneg, h.eq_zero_iff, h.inward_deriv_pos⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- On the interior `S \ ∂S`, any boundary-transverse depth function is strictly positive. -/
theorem IsDepthFunction.pos_of_not_mem_boundary {S : SeifertSurface K} {G : sphere (0 : E) 1 → ℝ}
    (hG : S.IsDepthFunction G) {x : S.carrier} (hx : x ∉ (𝓡∂ 2).boundary S.carrier) :
    0 < G (S.toFun x) :=
  (hG.nonneg x).lt_of_ne' fun h0 ↦ hx ((hG.eq_zero_iff x).1 h0)

/-- Specialization of `IsDepthFunction.inward_deriv_pos` to the preferred extended chart
`extChartAt (𝓡∂ 2) x₀` at any boundary point `x₀ ∈ ∂S`. -/
theorem IsDepthFunction.inward_deriv_pos_extChartAt {S : SeifertSurface K}
    {G : sphere (0 : E) 1 → ℝ} (hG : S.IsDepthFunction G)
    {x₀ : S.carrier} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S.carrier) :
    0 < fderivWithin ℝ (G ∘ S.toFun ∘ (extChartAt (𝓡∂ 2) x₀).symm)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x₀ x₀) (EuclideanSpace.single 0 1) :=
  hG.inward_deriv_pos x₀ hx₀ (chartAt (EuclideanHalfSpace 2) x₀)
    (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_source _ x₀)

private lemma exists_local_depth_at (S : SeifertSurface K) (y : sphere (0 : E) 1) :
    ∃ (U : Set (sphere (0 : E) 1)) (g : sphere (0 : E) 1 → ℝ),
      IsOpen U ∧ y ∈ U ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ g U ∧
      (∀ z : S.carrier, S.toFun z ∈ U → 0 ≤ g (S.toFun z)) ∧
      (∀ z : S.carrier, S.toFun z ∈ U →
        (g (S.toFun z) = 0 ↔ z ∈ (𝓡∂ 2).boundary S.carrier)) ∧
      (∀ x₀ ∈ (𝓡∂ 2).boundary S.carrier, S.toFun x₀ ∈ U →
        ∃ (ψ : OpenPartialHomeomorph S.carrier (EuclideanHalfSpace 2)),
          ψ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier ∧ x₀ ∈ ψ.source ∧
          (∀ z ∈ ψ.source, S.toFun z ∈ U → g (S.toFun z) = (ψ.extend (𝓡∂ 2) z) 0)) := by
  classical
  by_cases hy : y ∈ range S.toFun
  · obtain ⟨x, rfl⟩ := hy
    let h := (S.isSmoothEmbedding.isImmersion.isImmersionAt x).isImmersionAtOfComplement_complement
    obtain ⟨W, hW_open, hW_pre⟩ :=
      S.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
    let U := h.codChart.source ∩ W
    have hU_open : IsOpen U := h.codChart.open_source.inter hW_open
    have hy_U : S.toFun x ∈ U := ⟨h.mem_codChart_source, by
      have : x ∈ S.toFun ⁻¹' W := by rw [hW_pre]; exact h.mem_domChart_source
      exact this⟩
    let g : sphere (0 : E) 1 → ℝ :=
      fun p ↦ (h.equiv.symm (h.codChart.extend (𝓡 n) p)).1 0
    have hg_smooth : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ g U := by
      have hcod : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (h.codChart.extend (𝓡 n)) h.codChart.source :=
        h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas
      have hlin : ContDiff ℝ ∞
          (fun v : EuclideanSpace ℝ (Fin n) ↦ (h.equiv.symm v).1 0) :=
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) _).comp
            h.equiv.symm.toContinuousLinearMap)).contDiff
      exact hlin.contMDiff.comp_contMDiffOn (hcod.mono inter_subset_left)
    have hg_eq : ∀ z : S.carrier, S.toFun z ∈ U →
        z ∈ h.domChart.source ∧ g (S.toFun z) = (h.domChart.extend (𝓡∂ 2) z) 0 := by
      intro z ⟨_, hzW⟩
      have hz_dom : z ∈ h.domChart.source := by rw [← hW_pre]; exact hzW
      have hz_ext : z ∈ (h.domChart.extend (𝓡∂ 2)).source := by rwa [h.domChart.extend_source]
      have hw := h.writtenInCharts ((h.domChart.extend (𝓡∂ 2)).map_source hz_ext)
      simp only [Function.comp_apply, (h.domChart.extend (𝓡∂ 2)).left_inv hz_ext] at hw
      refine ⟨hz_dom, ?_⟩
      simp only [g, hw, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨U, g, hU_open, hy_U, hg_smooth, ?_, ?_, ?_⟩
    · intro z hzU
      rw [(hg_eq z hzU).2]
      have hm : h.domChart.extend (𝓡∂ 2) z ∈ range (𝓡∂ 2) := by
        rw [OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    · intro z hzU
      obtain ⟨hz_dom, hgz⟩ := hg_eq z hzU
      rw [hgz, ModelWithCorners.boundary, mem_ofPred_eq,
        ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
          h.domChart_mem_maximalAtlas hz_dom,
        frontier_range_modelWithCornersEuclideanHalfSpace]
      simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanHalfSpace_toFun, mem_ofPred_eq, eq_comm]
    · intro x₀ _ hx₀U
      exact ⟨h.domChart, h.domChart_mem_maximalAtlas, (hg_eq x₀ hx₀U).1,
        fun z _ hzU ↦ (hg_eq z hzU).2⟩
  · have hclosed : IsClosed (range S.toFun) :=
      (isCompact_range S.isSmoothEmbedding.isEmbedding.continuous).isClosed
    refine ⟨(range S.toFun)ᶜ, fun _ ↦ 1, hclosed.isOpen_compl, hy, contMDiffOn_const,
      fun z hzU ↦ absurd (mem_range_self z) hzU,
      fun z hzU ↦ absurd (mem_range_self z) hzU,
      fun x₀ _ hx₀U ↦ absurd (mem_range_self x₀) hx₀U⟩

private lemma exists_fderivWithin_mul_local_depth (S : SeifertSurface K)
    {U : Set (sphere (0 : E) 1)} {η g : sphere (0 : E) 1 → ℝ}
    {x₀ : S.carrier} {φ : OpenPartialHomeomorph S.carrier (EuclideanHalfSpace 2)}
    (hU : IsOpen U) (hη : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ η)
    (hη_nonneg : 0 ≤ η (S.toFun x₀)) (hη_sub : tsupport η ⊆ U)
    (hg_zero : S.toFun x₀ ∈ U → g (S.toFun x₀) = 0)
    (hg_chart : S.toFun x₀ ∈ U →
      ∃ ψ : OpenPartialHomeomorph S.carrier (EuclideanHalfSpace 2),
        ψ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier ∧ x₀ ∈ ψ.source ∧
        ∀ z ∈ ψ.source, S.toFun z ∈ U → g (S.toFun z) = (ψ.extend (𝓡∂ 2) z) 0)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S.carrier)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier) (hx₀_φ : x₀ ∈ φ.source) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun u ↦ η (S.toFun ((φ.extend (𝓡∂ 2)).symm u)) *
        g (S.toFun ((φ.extend (𝓡∂ 2)).symm u))) L (range (𝓡∂ 2)) (φ.extend (𝓡∂ 2) x₀) ∧
      0 ≤ L (EuclideanSpace.single 0 1) ∧
      (0 < η (S.toFun x₀) → 0 < L (EuclideanSpace.single 0 1)) := by
  let u₀ := φ.extend (𝓡∂ 2) x₀
  have hx₀_ext : x₀ ∈ (φ.extend (𝓡∂ 2)).source := by rwa [φ.extend_source]
  have hu₀_symm : (φ.extend (𝓡∂ 2)).symm u₀ = x₀ := (φ.extend (𝓡∂ 2)).left_inv hx₀_ext
  have hcont_symm : ContinuousWithinAt (φ.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) u₀ := by
    have hc : ContinuousAt φ.symm ((𝓡∂ 2).symm u₀) :=
      (𝓡∂ 2).left_inv (φ x₀) ▸ φ.continuousAt_symm (φ.map_source hx₀_φ)
    exact (hc.comp (𝓡∂ 2).continuous_symm.continuousAt).continuousWithinAt
  have hcont_comp : ContinuousWithinAt (S.toFun ∘ (φ.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) u₀ :=
    S.isSmoothEmbedding.isEmbedding.continuous.continuousAt.comp_continuousWithinAt hcont_symm
  by_cases hmem : S.toFun x₀ ∈ tsupport η
  · have hx₀U : S.toFun x₀ ∈ U := hη_sub hmem
    obtain ⟨ψ, hψ, hx₀_ψ, hgψ⟩ := hg_chart hx₀U
    have hηS_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (η ∘ S.toFun) :=
      hη.comp S.isSmoothEmbedding.contMDiff
    have hφ_symm_smooth : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (φ.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) u₀ := by
      have h1 := contMDiffOn_extend_symm hφ
      have hu₀_img : u₀ ∈ (𝓡∂ 2) '' φ.target := ⟨φ x₀, φ.map_source hx₀_φ, rfl⟩
      have hnhds : (𝓡∂ 2) '' φ.target ∈ 𝓝[range (𝓡∂ 2)] u₀ := by
        rw [← φ.extend_target']
        exact φ.extend_target_mem_nhdsWithin hx₀_φ
      exact (h1 u₀ hu₀_img).mono_of_mem_nhdsWithin hnhds
    have hη_diff : DifferentiableWithinAt ℝ
        (fun u ↦ η (S.toFun ((φ.extend (𝓡∂ 2)).symm u))) (range (𝓡∂ 2)) u₀ := by
      have hat : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ (η ∘ S.toFun) ((φ.extend (𝓡∂ 2)).symm u₀) :=
        hu₀_symm.symm ▸ (hηS_smooth x₀)
      exact (contMDiffWithinAt_iff_contDiffWithinAt.1
        (hat.comp_contMDiffWithinAt u₀ hφ_symm_smooth)).differentiableWithinAt (by simp)
    have hd_trans : DifferentiableWithinAt ℝ
        (ψ.extend (𝓡∂ 2) ∘ (φ.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) u₀ := by
      have h :=
        ((𝓡∂ 2).contDiffWithinAt_extendCoordChange' hφ hψ hx₀_φ hx₀_ψ).differentiableWithinAt
          (by simp)
      change DifferentiableWithinAt ℝ (ψ.extend (𝓡∂ 2) ∘ (φ.extend (𝓡∂ 2)).symm)
        (range (𝓡∂ 2)) u₀ at h
      exact h
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
    let D_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      π₀.comp (fderivWithin ℝ (ψ.extend (𝓡∂ 2) ∘ (φ.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) u₀)
    have hg_fderiv : HasFDerivWithinAt (fun u ↦ g (S.toFun ((φ.extend (𝓡∂ 2)).symm u)))
        D_g (range (𝓡∂ 2)) u₀ := by
      have hbase : HasFDerivWithinAt
          (fun u ↦ (ψ.extend (𝓡∂ 2) ((φ.extend (𝓡∂ 2)).symm u)) 0) D_g (range (𝓡∂ 2)) u₀ :=
        π₀.hasFDerivAt.comp_hasFDerivWithinAt u₀ hd_trans.hasFDerivWithinAt
      have hmem1 : (φ.extend (𝓡∂ 2)).symm ⁻¹' ψ.source ∈ 𝓝[range (𝓡∂ 2)] u₀ :=
        hcont_symm.preimage_mem_nhdsWithin (hu₀_symm.symm ▸ ψ.open_source.mem_nhds hx₀_ψ)
      have hmem2 : (S.toFun ∘ (φ.extend (𝓡∂ 2)).symm) ⁻¹' U ∈ 𝓝[range (𝓡∂ 2)] u₀ := by
        apply hcont_comp.preimage_mem_nhdsWithin
        simpa only [Function.comp_apply, hu₀_symm] using hU.mem_nhds hx₀U
      have hev : (fun u ↦ g (S.toFun ((φ.extend (𝓡∂ 2)).symm u))) =ᶠ[𝓝[range (𝓡∂ 2)] u₀]
          (fun u ↦ (ψ.extend (𝓡∂ 2) ((φ.extend (𝓡∂ 2)).symm u)) 0) := by
        filter_upwards [hmem1, hmem2] with u hu₁ hu₂ using hgψ _ hu₁ hu₂
      exact hbase.congr_of_eventuallyEq hev (by rw [hu₀_symm]; exact hgψ x₀ hx₀_ψ hx₀U)
    have hg_u₀ : g (S.toFun x₀) = 0 := hg_zero hx₀U
    have hprod := hη_diff.hasFDerivWithinAt.mul hg_fderiv
    obtain ⟨a, ha_pos, ha_eq⟩ := extendCoordChange_normal_pos hφ hψ hx₀ hx₀_φ hx₀_ψ
    have hDg_e₀ : D_g (EuclideanSpace.single 0 1) = a := by
      simpa [D_g, π₀, u₀] using ha_eq (EuclideanSpace.single 0 1)
    refine ⟨_, hprod, ?_, fun hη_pos ↦ ?_⟩
    · simp only [smul_apply, hu₀_symm, hg_u₀, zero_smul, add_zero, hDg_e₀, smul_eq_mul]
      exact mul_nonneg hη_nonneg ha_pos.le
    · simp only [smul_apply, hu₀_symm, hg_u₀, zero_smul, add_zero, hDg_e₀, smul_eq_mul]
      exact mul_pos hη_pos ha_pos
  · have hmem_compl : (S.toFun ∘ (φ.extend (𝓡∂ 2)).symm) ⁻¹' (tsupport η)ᶜ ∈
        𝓝[range (𝓡∂ 2)] u₀ := by
      apply hcont_comp.preimage_mem_nhdsWithin
      simpa only [Function.comp_apply, hu₀_symm] using
        (isClosed_tsupport η).isOpen_compl.mem_nhds hmem
    have hzero_ev : (fun u ↦ η (S.toFun ((φ.extend (𝓡∂ 2)).symm u)) *
        g (S.toFun ((φ.extend (𝓡∂ 2)).symm u))) =ᶠ[𝓝[range (𝓡∂ 2)] u₀] (fun _ ↦ 0) := by
      filter_upwards [hmem_compl] with u hu
      have h0 : η (S.toFun ((φ.extend (𝓡∂ 2)).symm u)) = 0 :=
        image_eq_zero_of_notMem_tsupport hu
      rw [h0, zero_mul]
    have hη0 : η (S.toFun x₀) = 0 := image_eq_zero_of_notMem_tsupport hmem
    refine ⟨0, ?_, le_rfl, fun hpos ↦ absurd hpos (by simp [hη0])⟩
    exact (hasFDerivWithinAt_const (0 : ℝ) u₀ (range (𝓡∂ 2))).congr_of_eventuallyEq hzero_ev
      (by rw [hu₀_symm, hη0, zero_mul])

/-- **Existence of boundary-transverse ambient depth functions.** Every smooth Seifert surface
`S : SeifertSurface K` admits a smooth function `G : sphere (0 : E) 1 → ℝ` satisfying
`S.IsDepthFunction G`. -/
theorem exists_isDepthFunction (S : SeifertSurface K) :
    ∃ G : sphere (0 : E) 1 → ℝ, S.IsDepthFunction G := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  choose U g hU_open hyU hg_smooth hg_nonneg hg_zero hg_chart using exists_local_depth_at S
  obtain ⟨ι, hfin, f, hf_sub⟩ :=
    isCompact_univ.exists_smoothBumpCovering_isSubordinate (𝓡 n)
      fun y _ ↦ (hU_open y).mem_nhds (hyU y)
  let _ : Fintype ι := hfin
  let ρ : SmoothPartitionOfUnity ι (𝓡 n) (sphere (0 : E) 1) univ := f.toSmoothPartitionOfUnity
  have hρ_sub : ρ.IsSubordinate fun i ↦ U (f.c i) := hf_sub.toSmoothPartitionOfUnity
  let G : sphere (0 : E) 1 → ℝ := fun y ↦ ∑ i : ι, ρ i y * g (f.c i) y
  have hG_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G := by
    have hG_eq : G = fun y ↦ ∑ᶠ i : ι, ρ i y • g (f.c i) y :=
      funext fun _ ↦ (finsum_eq_sum_of_fintype ..).symm
    exact hG_eq ▸ hρ_sub.contMDiff_finsum_smul (fun i ↦ hU_open (f.c i)) fun i ↦ hg_smooth (f.c i)
  have hterm_nonneg (i : ι) (x : S.carrier) : 0 ≤ ρ i (S.toFun x) * g (f.c i) (S.toFun x) := by
    by_cases h0 : ρ i (S.toFun x) = 0
    · simp [h0]
    · exact mul_nonneg (ρ.nonneg i _)
        (hg_nonneg (f.c i) x (hρ_sub i (subset_closure (mem_support.2 h0))))
  have hG_nonneg : ∀ x : S.carrier, 0 ≤ G (S.toFun x) := fun x ↦
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i x
  have hG_zero (x : S.carrier) : G (S.toFun x) = 0 ↔ x ∈ (𝓡∂ 2).boundary S.carrier := by
    refine ⟨fun hG0 ↦ ?_, fun hxb ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i x).1 hG0
      obtain ⟨i, hi_pos⟩ := ρ.exists_pos_of_mem (mem_univ (S.toFun x))
      have hgi0 : g (f.c i) (S.toFun x) = 0 :=
        (mul_eq_zero.1 (hall i (Finset.mem_univ i))).resolve_left hi_pos.ne'
      exact (hg_zero (f.c i) x (hρ_sub i (subset_closure (mem_support.2 hi_pos.ne')))).1 hgi0
    · by_cases h0 : ρ i (S.toFun x) = 0
      · simp [h0]
      · rw [(hg_zero (f.c i) x (hρ_sub i (subset_closure (mem_support.2 h0)))).2 hxb, mul_zero]
  refine ⟨G, hG_smooth, hG_nonneg, hG_zero, ?_⟩
  intro x₀ hx₀ φ hφ hx₀_φ
  have hterm_deriv (i : ι) :=
    exists_fderivWithin_mul_local_depth S (hU_open (f.c i)) (ρ i).contMDiff (ρ.nonneg i _)
      (hρ_sub i) (fun h ↦ (hg_zero (f.c i) x₀ h).2 hx₀) (hg_chart (f.c i) x₀ hx₀) hx₀ hφ hx₀_φ
  choose L hL_fderiv hL_nonneg hL_pos using hterm_deriv
  have hsum_fderiv : HasFDerivWithinAt
      (G ∘ S.toFun ∘ (φ.extend (𝓡∂ 2)).symm) (∑ i : ι, L i) (range (𝓡∂ 2))
      (φ.extend (𝓡∂ 2) x₀) :=
    (HasFDerivWithinAt.sum (u := Finset.univ) fun i _ ↦ hL_fderiv i).congr
      (fun u _ ↦ by simp only [G, Function.comp_apply, Finset.sum_apply])
      (by simp only [G, Function.comp_apply, Finset.sum_apply])
  have hud : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) (φ.extend (𝓡∂ 2) x₀) :=
    (𝓡∂ 2).uniqueDiffOn _ (mem_range_self (φ x₀))
  rw [hsum_fderiv.fderivWithin hud, sum_apply]
  obtain ⟨i₀, hi₀_pos⟩ := ρ.exists_pos_of_mem (mem_univ (S.toFun x₀))
  exact Finset.sum_pos' (fun i _ ↦ hL_nonneg i) ⟨i₀, Finset.mem_univ i₀, hL_pos i₀ hi₀_pos⟩

/-- A chosen smooth boundary-transverse ambient depth function `Sⁿ → ℝ` for `S`. -/
def depthFunction (S : SeifertSurface K) : sphere (0 : E) 1 → ℝ :=
  S.exists_isDepthFunction.choose

/-- The canonical `depthFunction` of `S` satisfies `S.IsDepthFunction`. -/
theorem isDepthFunction_depthFunction (S : SeifertSurface K) :
    S.IsDepthFunction S.depthFunction :=
  S.exists_isDepthFunction.choose_spec

/-- On the hemisphere Seifert disc of a great circle `ι S¹ ⊆ Sⁿ` (`v` orthogonal to `ι ℂ`), there
exist both a genuine smooth boundary-transverse depth function and a smooth function `Sⁿ → ℝ` that
is not a depth function (for instance the constant function `1`, which fails to vanish on `∂D²`). -/
theorem exists_isDepthFunction_and_not_isDepthFunction_hemisphere
    {ι : ℂ →ₗᵢ[ℝ] E} {v : sphere (0 : E) 1} (hv : ∀ z, ⟪(v : E), ι z⟫_ℝ = 0) :
    (∃ G : sphere (0 : E) 1 → ℝ, (hemisphere (n := n) hv).IsDepthFunction G) ∧
      ∃ G : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G ∧
        ¬ (hemisphere (n := n) hv).IsDepthFunction G := by
  refine ⟨(hemisphere (n := n) hv).exists_isDepthFunction, fun _ ↦ 1, contMDiff_const, ?_⟩
  intro h1
  have hmem : (⟨(1 : ℂ), by simp⟩ : (hemisphere (n := n) hv).carrier) ∈
      (𝓡∂ 2).boundary (hemisphere (n := n) hv).carrier := by
    change (⟨(1 : ℂ), by simp⟩ : closedBall (0 : ℂ) 1) ∈
      (𝓡∂ 2).boundary (closedBall (0 : ℂ) 1)
    rw [boundary_closedBall]
    simp
  have hzero := (h1.eq_zero_iff ⟨(1 : ℂ), by simp⟩).2 hmem
  norm_num at hzero

end SeifertSurface

end DepthFunction

/-! ### Half-plane boundary-straightening and ambient collar-shear charts -/

section BoundaryStraighteningCharts

private lemma exists_ball_sign_iff_of_fderiv_pos
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {U₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hU₀ : IsOpen U₀) (hu₀ : u₀ ∈ U₀) (hu₀_zero : u₀ 0 = 0)
    (hg : ContDiffOn ℝ ∞ g U₀)
    (hg_zero : ∀ u ∈ U₀, u 0 = 0 → g u = 0)
    (hg_pos : 0 < fderiv ℝ g u₀ (EuclideanSpace.single 0 1)) :
    ∃ r > 0, Metric.ball u₀ r ⊆ U₀ ∧ ∀ u ∈ Metric.ball u₀ r, 0 ≤ u 0 ↔ 0 ≤ g u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hdg_cont : ContinuousOn (fun u ↦ fderiv ℝ g u e₀) U₀ := by
    have h1 : ContDiffOn ℝ 1 g U₀ := hg.of_le (by simp)
    exact (h1.continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const
  have hpos_open : IsOpen (U₀ ∩ (fun u ↦ fderiv ℝ g u e₀) ⁻¹' Ioi (0 : ℝ)) :=
    hdg_cont.isOpen_inter_preimage hU₀ isOpen_Ioi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpos_open u₀ ⟨hu₀, hg_pos⟩
  have hBU₀ : Metric.ball u₀ r ⊆ U₀ := fun u hu ↦ (hball hu).1
  refine ⟨r, hr, hBU₀, fun u hu ↦ ?_⟩
  let u' : EuclideanSpace ℝ (Fin 2) := u - (u 0) • e₀
  have hu'0 : u' 0 = 0 := by simp [u', e₀]
  have hu'1 : u' 1 = u 1 := by simp [u', e₀]
  have hu'B : u' ∈ Metric.ball u₀ r := by
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have hle : ‖u' - u₀‖ ≤ ‖u - u₀‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hu'0, hu'1, hu₀_zero, zero_sub, norm_neg, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact hle.trans_lt hu
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u' + t • e₀
  let I_t : Set ℝ := γ ⁻¹' Metric.ball u₀ r
  have hI_conv : Convex ℝ I_t := by
    intro a ha b hb α β hα hβ hαβ
    have : γ (α * a + β * b) = α • γ a + β • γ b := by
      ext i
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc u' i + (α * a + β * b) * e₀ i
          = (α + β) * u' i + (α * a + β * b) * e₀ i := by rw [hαβ, one_mul]
        _ = α * (u' i + a * e₀ i) + β * (u' i + b * e₀ i) := by ring
    change γ (α * a + β * b) ∈ Metric.ball u₀ r
    rw [this]
    exact (convex_ball u₀ r) ha hb hα hβ hαβ
  have h0_mem : (0 : ℝ) ∈ I_t := by simpa [I_t, γ] using hu'B
  have hu_eq : γ (u 0) = u := by ext i; fin_cases i <;> simp [γ, u', e₀]
  have hu0_mem : u 0 ∈ I_t := by simpa [I_t, hu_eq] using hu
  have hmono : StrictMonoOn (g ∘ γ) I_t := by
    refine strictMonoOn_of_deriv_pos hI_conv ?_ ?_
    · exact hg.continuousOn.comp (by fun_prop : Continuous γ).continuousOn fun _ ht ↦ hBU₀ ht
    · intro t ht
      have htB : t ∈ I_t := interior_subset ht
      have hg_diff : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        ((hg.contDiffAt (hU₀.mem_nhds (hBU₀ htB))).differentiableAt (by simp)).hasFDerivAt
      have hγ_deriv : HasDerivAt γ e₀ t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • e₀) ((1 : ℝ) • e₀) t :=
          (hasDerivAt_id t).smul_const e₀
        rw [one_smul] at h1
        exact h1.const_add u'
      rw [(hg_diff.comp_hasDerivAt t hγ_deriv).deriv]
      exact (hball htB).2
  have hg0 : (g ∘ γ) 0 = 0 := by simpa [γ] using hg_zero u' (hBU₀ hu'B) hu'0
  have hgu : (g ∘ γ) (u 0) = g u := by simp [hu_eq]
  exact (hmono.le_iff_le h0_mem hu0_mem).symm.trans (by rw [hg0, hgu])

private def halfSpaceRestrict
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hΨ_half : ∀ w ∈ Ψ.source, 0 ≤ w 0 ↔ 0 ≤ Ψ w 0) :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  toFun z := (𝓡∂ 2).symm (Ψ z.1)
  invFun z := (𝓡∂ 2).symm (Ψ.symm z.1)
  source := Subtype.val ⁻¹' Ψ.source
  target := Subtype.val ⁻¹' Ψ.target
  map_source' z hz := by
    rw [mem_preimage] at hz ⊢
    have hval : ((𝓡∂ 2).symm (Ψ z.1)).1 = Ψ z.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le
        ((hΨ_half z.1 hz).1 z.2))
    rw [hval]
    exact Ψ.map_source hz
  map_target' z hz := by
    rw [mem_preimage] at hz ⊢
    have h0 : 0 ≤ Ψ.symm z.1 0 := by
      rw [hΨ_half _ (Ψ.map_target hz), Ψ.right_inv hz]; exact z.2
    have hval : ((𝓡∂ 2).symm (Ψ.symm z.1)).1 = Ψ.symm z.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le h0)
    rw [hval]
    exact Ψ.map_target hz
  left_inv' z hz := by
    rw [mem_preimage] at hz
    have hval : ((𝓡∂ 2).symm (Ψ z.1)).1 = Ψ z.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le
        ((hΨ_half z.1 hz).1 z.2))
    rw [hval, Ψ.left_inv hz]
    exact modelWithCornersEuclideanHalfSpace_symm_apply_of_le z.2
  right_inv' z hz := by
    rw [mem_preimage] at hz
    have h0 : 0 ≤ Ψ.symm z.1 0 := by
      rw [hΨ_half _ (Ψ.map_target hz), Ψ.right_inv hz]; exact z.2
    have hval : ((𝓡∂ 2).symm (Ψ.symm z.1)).1 = Ψ.symm z.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le h0)
    rw [hval, Ψ.right_inv hz]
    exact modelWithCornersEuclideanHalfSpace_symm_apply_of_le z.2
  open_source := Ψ.open_source.preimage continuous_subtype_val
  open_target := Ψ.open_target.preimage continuous_subtype_val
  continuousOn_toFun :=
    (𝓡∂ 2).continuous_symm.comp_continuousOn
      (Ψ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hz ↦ hz)
  continuousOn_invFun :=
    (𝓡∂ 2).continuous_symm.comp_continuousOn
      (Ψ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hz ↦ hz)

private lemma halfSpaceRestrict_mem_maximalAtlas
    {Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (hΨ_half : ∀ w ∈ Ψ.source, 0 ≤ w 0 ↔ 0 ≤ Ψ w 0)
    (hΨ_fwd : ContDiffOn ℝ ∞ Ψ Ψ.source)
    (hΨ_symm : ContDiffOn ℝ ∞ Ψ.symm Ψ.target) :
    halfSpaceRestrict Ψ hΨ_half ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) := by
  refine (halfSpaceRestrict Ψ hΨ_half).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : EuclideanHalfSpace 2 ↦ Ψ z.1) (halfSpaceRestrict Ψ hΨ_half).source :=
      hΨ_fwd.contMDiffOn.comp (𝓡∂ 2).contMDiff.contMDiffOn fun z hz ↦ hz
    exact (𝓡∂ 2).contMDiffOn_symm.comp h1 fun z hz ↦ by
      rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
      exact (hΨ_half z.1 hz).1 z.2
  · have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : EuclideanHalfSpace 2 ↦ Ψ.symm z.1) (halfSpaceRestrict Ψ hΨ_half).target :=
      hΨ_symm.contMDiffOn.comp (𝓡∂ 2).contMDiff.contMDiffOn fun z hz ↦ hz
    exact (𝓡∂ 2).contMDiffOn_symm.comp h1 fun z hz ↦ by
      rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
        hΨ_half _ (Ψ.map_target hz), Ψ.right_inv hz]
      exact z.2

/-- Inverse-function-theorem normal form on `EuclideanHalfSpace 2` straightening a smooth function
`g` defined on an open neighborhood `U₀ ⊆ ℝ²` of a boundary point `u₀` (`u₀ 0 = 0`) that vanishes on
`{u ∈ U₀ | u 0 = 0}` with strictly positive inward partial derivative `∂₀ g(u₀) > 0` into the
`0`-th half-plane coordinate. -/
theorem exists_halfSpace_straightening_chart
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {U₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hU₀ : IsOpen U₀) (hu₀ : u₀ ∈ U₀) (hu₀_zero : u₀ 0 = 0)
    (hg : ContDiffOn ℝ ∞ g U₀)
    (hg_zero : ∀ u ∈ U₀, u 0 = 0 → g u = 0)
    (hg_pos : 0 < fderiv ℝ g u₀ (EuclideanSpace.single 0 1)) :
    ∃ (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (χ : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)),
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      χ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) ∧
      (⟨u₀, by simp [hu₀_zero]⟩ : EuclideanHalfSpace 2) ∈ χ.source ∧
      χ.source = Subtype.val ⁻¹' Ψ.source ∧
      χ.target = Subtype.val ⁻¹' Ψ.target ∧
      (∀ z ∈ χ.source, z.1 ∈ U₀ ∧ (χ z).1 = Ψ z.1 ∧ (χ z).1 0 = g z.1 ∧ (χ z).1 1 = z.1 1) ∧
      (∀ w ∈ χ.target, (χ.symm w).1 = Ψ.symm w.1 ∧ (Ψ.symm w.1) 1 = w.1 1 ∧
        g (Ψ.symm w.1) = w.1 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 1
  let Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ g u • e₀ + (π₁ u) • e₁
  have hΘ_zero (u : EuclideanSpace ℝ (Fin 2)) : Θ u 0 = g u := by simp [Θ, π₁, e₀, e₁]
  have hΘ_one (u : EuclideanSpace ℝ (Fin 2)) : Θ u 1 = u 1 := by simp [Θ, π₁, e₀, e₁]
  have hΘ_smooth : ContDiffOn ℝ ∞ Θ U₀ :=
    (hg.smul contDiffOn_const).add (π₁.contDiff.contDiffOn.smul contDiffOn_const)
  obtain ⟨r, hr, hBU₀, hsign⟩ :=
    exists_ball_sign_iff_of_fderiv_pos hU₀ hu₀ hu₀_zero hg hg_zero hg_pos
  have hg_diff_u₀ : HasFDerivAt g (fderiv ℝ g u₀) u₀ :=
    ((hg.contDiffAt (hU₀.mem_nhds hu₀)).differentiableAt (by simp)).hasFDerivAt
  let L_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (fderiv ℝ g u₀).smulRight e₀ + π₁.smulRight e₁
  have hΘ_fderiv : HasFDerivAt Θ L_clm u₀ :=
    (hg_diff_u₀.smul_const e₀).add (π₁.hasFDerivAt.smul_const e₁)
  have hL_inj : Function.Injective L_clm := by
    intro v₁ v₂ hv
    have hv' : L_clm (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    set w := v₁ - v₂
    have hw1 : w 1 = 0 := by
      have := congrArg (· (1 : Fin 2)) hv'
      simpa [L_clm, π₁, e₀, e₁] using this
    have hw_eq : w = (w 0) • e₀ := by
      ext i; fin_cases i
      · simp [e₀]
      · simp [e₀, hw1]
    have hw0 : w 0 = 0 := by
      have h0 := congrArg (· (0 : Fin 2)) hv'
      have h0' : fderiv ℝ g u₀ w = 0 := by simpa [L_clm, π₁, e₀, e₁] using h0
      rw [hw_eq, map_smul, smul_eq_mul] at h0'
      exact (mul_eq_zero.1 h0').resolve_right hg_pos.ne'
    have hw_zero : w = 0 := by rw [hw_eq, hw0, zero_smul]
    exact sub_eq_zero.1 hw_zero
  let L_equiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo L_clm.toLinearMap hL_inj).toContinuousLinearEquiv
  have hL_eq : (L_equiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ Θ u₀ := by
    rw [hΘ_fderiv.fderiv]; ext v; rfl
  obtain ⟨Ψ, hΨ_coe, hu₀Ψ, hΨ_sub, hΨ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (hΘ_smooth.mono hBU₀) Metric.isOpen_ball
      (Metric.mem_ball_self hr) (by simp) hL_eq
  have hΨ_fwd : ContDiffOn ℝ ∞ Ψ Ψ.source := hΨ_coe ▸ (hΘ_smooth.mono (hΨ_sub.trans hBU₀))
  have hΨ_half : ∀ w ∈ Ψ.source, 0 ≤ w 0 ↔ 0 ≤ Ψ w 0 := fun w hw ↦ by
    rw [hΨ_coe, hΘ_zero]; exact hsign w (hΨ_sub hw)
  let χ := halfSpaceRestrict Ψ hΨ_half
  refine ⟨Ψ, χ, hΨ_fwd, hΨ_symm,
    halfSpaceRestrict_mem_maximalAtlas hΨ_half hΨ_fwd hΨ_symm, hu₀Ψ, rfl, rfl, ?_, ?_⟩
  · intro z hz
    change z.1 ∈ Ψ.source at hz
    have h0 : 0 ≤ Ψ z.1 0 := (hΨ_half z.1 hz).1 z.2
    have hχz : (χ z).1 = Ψ z.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le h0)
    refine ⟨hBU₀ (hΨ_sub hz), hχz, ?_, ?_⟩
    · rw [hχz, hΨ_coe, hΘ_zero]
    · rw [hχz, hΨ_coe, hΘ_one]
  · intro w hw
    change w.1 ∈ Ψ.target at hw
    have h0 : 0 ≤ Ψ.symm w.1 0 := by
      rw [hΨ_half _ (Ψ.map_target hw), Ψ.right_inv hw]; exact w.2
    have hχw : (χ.symm w).1 = Ψ.symm w.1 :=
      congrArg Subtype.val (modelWithCornersEuclideanHalfSpace_symm_apply_of_le h0)
    have hΨinv : Θ (Ψ.symm w.1) = w.1 := hΨ_coe ▸ Ψ.right_inv hw
    refine ⟨hχw, ?_, ?_⟩
    · have := congrArg (· (1 : Fin 2)) hΨinv; simpa [hΘ_one] using this
    · have := congrArg (· (0 : Fin 2)) hΨinv; simpa [hΘ_zero] using this

private def collarShearCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1) : EuclideanSpace ℝ (Fin 2) :=
  (p.2.1 0) • EuclideanSpace.single 0 1 + ((L.symm p.1).1 1) • EuclideanSpace.single 1 1

private lemma contMDiff_collarShearCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ContMDiff ((𝓡 m).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (collarShearCoord L) := by
  have ht : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 ↦ p.2.1 0) :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.contMDiff.comp
      ((𝓡∂ 1).contMDiff.comp contMDiff_snd)
  have hp1 : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 ↦ (L.symm p.1).1 1) :=
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) F).comp
        L.symm.toContinuousLinearMap)).contDiff.contMDiff.comp contMDiff_fst
  exact (ht.smul contMDiff_const).add (hp1.smul contMDiff_const)

private lemma collarShearCoord_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1) (r : ℝ) :
    collarShearCoord L (p.1 + r • L (EuclideanSpace.single 0 1, 0), p.2) =
      collarShearCoord L p := by
  simp only [collarShearCoord, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  simp

private lemma exists_collarShearModel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {T : Set (EuclideanSpace ℝ (Fin m))} (hT : IsOpen T)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {s : EuclideanSpace ℝ (Fin 2) → ℝ} (hs : ContDiffOn ℝ ∞ s V) :
    ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1)
        (EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1),
      (∀ p, ψ p = (p.1 - s (collarShearCoord L p) • L (EuclideanSpace.single 0 1, 0), p.2)) ∧
      ψ.source = (T ×ˢ univ) ∩ collarShearCoord L ⁻¹' V ∩ ψ ⁻¹' (T ×ˢ univ) ∧
      ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ ψ ψ.source ∧
      ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ ψ.symm ψ.target := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let coord := collarShearCoord L
  have hcoord_smooth := contMDiff_collarShearCoord L
  let fwd0 : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 →
      EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 :=
    fun p ↦ (p.1 - s (coord p) • L (e₀, 0), p.2)
  let inv0 : EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 →
      EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1 :=
    fun p ↦ (p.1 + s (coord p) • L (e₀, 0), p.2)
  have hcoord_fwd (p) : coord (fwd0 p) = coord p := by
    simpa [fwd0, sub_eq_add_neg, ← neg_smul] using collarShearCoord_add_smul L p (-s (coord p))
  have hcoord_inv (q) : coord (inv0 q) = coord q :=
    collarShearCoord_add_smul L q (s (coord q))
  have hinv_fwd (p) : inv0 (fwd0 p) = p := by
    refine Prod.ext ?_ rfl
    change (p.1 - s (coord p) • L (e₀, 0)) + s (coord (fwd0 p)) • L (e₀, 0) = p.1
    rw [hcoord_fwd, sub_add_cancel]
  have hfwd_inv (q) : fwd0 (inv0 q) = q := by
    refine Prod.ext ?_ rfl
    change (q.1 + s (coord q) • L (e₀, 0)) - s (coord (inv0 q)) • L (e₀, 0) = q.1
    rw [hcoord_inv, add_sub_cancel_right]
  have hs_comp : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun p ↦ s (coord p)) (coord ⁻¹' V) :=
    hs.contMDiffOn.comp hcoord_smooth.contMDiffOn fun _ hp ↦ hp
  have hfwd0_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ fwd0 (coord ⁻¹' V) :=
    (contMDiffOn_fst.sub (hs_comp.smul contMDiffOn_const)).prodMk contMDiffOn_snd
  have hinv0_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ inv0 (coord ⁻¹' V) :=
    (contMDiffOn_fst.add (hs_comp.smul contMDiffOn_const)).prodMk contMDiffOn_snd
  let U0 := (T ×ˢ univ) ∩ coord ⁻¹' V ∩ fwd0 ⁻¹' (T ×ˢ univ)
  let W0 := (T ×ˢ univ) ∩ coord ⁻¹' V ∩ inv0 ⁻¹' (T ×ˢ univ)
  have hV_pre_open : IsOpen (coord ⁻¹' V) := hV.preimage hcoord_smooth.continuous
  have hU0_open : IsOpen U0 := by
    simpa only [U0, inter_assoc] using (hT.prod isOpen_univ).inter
      (hfwd0_smooth.continuousOn.isOpen_inter_preimage hV_pre_open (hT.prod isOpen_univ))
  have hW0_open : IsOpen W0 := by
    simpa only [W0, inter_assoc] using (hT.prod isOpen_univ).inter
      (hinv0_smooth.continuousOn.isOpen_inter_preimage hV_pre_open (hT.prod isOpen_univ))
  have hfwd_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ fwd0 U0 :=
    hfwd0_smooth.mono fun _ hp ↦ hp.1.2
  have hinv_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ inv0 W0 :=
    hinv0_smooth.mono fun _ hq ↦ hq.1.2
  refine ⟨{ toFun := fwd0, invFun := inv0, source := U0, target := W0
            map_source' := fun p ⟨⟨hp1, hpV⟩, hpfwd⟩ ↦
              ⟨⟨hpfwd, by change coord (fwd0 p) ∈ V; rwa [hcoord_fwd]⟩,
                by change inv0 (fwd0 p) ∈ T ×ˢ univ; rwa [hinv_fwd]⟩
            map_target' := fun q ⟨⟨hq1, hqV⟩, hqinv⟩ ↦
              ⟨⟨hqinv, by change coord (inv0 q) ∈ V; rwa [hcoord_inv]⟩,
                by change fwd0 (inv0 q) ∈ T ×ˢ univ; rwa [hfwd_inv]⟩
            left_inv' := fun p _ ↦ hinv_fwd p
            right_inv' := fun q _ ↦ hfwd_inv q
            open_source := hU0_open
            open_target := hW0_open
            continuousOn_toFun := hfwd_smooth.continuousOn
            continuousOn_invFun := hinv_smooth.continuousOn },
    fun _ ↦ rfl, rfl, hfwd_smooth, hinv_smooth⟩

/-- Target maximal-atlas chart on `N × EuclideanHalfSpace 1` shearing the `L (e₀, 0)` direction in
`cod` by a smooth graph `s` of the collar normal coordinate and the tangential `e₁` coordinate,
leaving the boundary-defining collar factor `EuclideanHalfSpace 1` unchanged. -/
theorem exists_collar_shear_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 m) ∞ N]
    (cod : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (hcod : cod ∈ IsManifold.maximalAtlas (𝓡 m) ∞ N)
    (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {s : EuclideanSpace ℝ (Fin 2) → ℝ} (hs : ContDiffOn ℝ ∞ s V) :
    ∃ (cod' : OpenPartialHomeomorph (N × EuclideanHalfSpace 1)
        (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1))),
      cod' ∈ IsManifold.maximalAtlas ((𝓡 m).prod (𝓡∂ 1)) ∞ (N × EuclideanHalfSpace 1) ∧
      (∀ p : N × EuclideanHalfSpace 1,
        p ∈ cod'.source ↔ p.1 ∈ cod.source ∧
          p.2.1 0 • EuclideanSpace.single 0 (1 : ℝ) +
            ((L.symm (cod p.1)).1 1) • EuclideanSpace.single 1 (1 : ℝ) ∈ V ∧
          cod p.1 - s (p.2.1 0 • EuclideanSpace.single 0 (1 : ℝ) +
            ((L.symm (cod p.1)).1 1) • EuclideanSpace.single 1 (1 : ℝ)) •
              L (EuclideanSpace.single 0 1, 0) ∈ cod.target) ∧
      (∀ y : N, ∀ w : EuclideanSpace ℝ (Fin 2), ∀ t : EuclideanHalfSpace 1,
        y ∈ cod.source →
        cod y = L ((s w) • EuclideanSpace.single 0 (1 : ℝ) +
            (w 1) • EuclideanSpace.single 1 (1 : ℝ), 0) →
        t.1 0 = w 0 → w ∈ V →
        cod' (y, t) = (L ((w 1) • EuclideanSpace.single 1 (1 : ℝ), 0), t)) := by
  obtain ⟨ψ, hψ_to, hψ_src, hψ_smooth, hψ_symm_smooth⟩ :=
    exists_collarShearModel L cod.open_target hV hs
  let codProd : OpenPartialHomeomorph (N × EuclideanHalfSpace 1)
      (EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1) :=
    cod.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let cod' : OpenPartialHomeomorph (N × EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) :=
    codProd.trans ψ
  have hcod_prod_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞
      codProd (cod.source ×ˢ univ) :=
    ((contMDiffOn_of_mem_maximalAtlas hcod).comp contMDiffOn_fst
      (fun _ (hp : _ ∈ cod.source ×ˢ univ) ↦ hp.1)).prodMk contMDiffOn_snd
  have hcod_symm_prod_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞
      codProd.symm (cod.target ×ˢ univ) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hcod).comp contMDiffOn_fst
      (fun _ (hp : _ ∈ cod.target ×ˢ univ) ↦ hp.1)).prodMk contMDiffOn_snd
  have htoF_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ cod' cod'.source := by
    have h1 : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ (ψ ∘ codProd) cod'.source :=
      hψ_smooth.comp (hcod_prod_smooth.mono inter_subset_left) fun _ hp ↦ hp.2
    rw [chartedSpaceSelf_prod] at h1
    exact h1
  have hinvF_smooth : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞
      cod'.symm cod'.target := by
    have h1 : ContMDiffOn ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞
        (codProd.symm ∘ ψ.symm) cod'.target :=
      hcod_symm_prod_smooth.comp (hψ_symm_smooth.mono fun _ hq ↦ hq.1) fun _ hq ↦ hq.2
    rw [chartedSpaceSelf_prod] at h1
    exact h1
  refine ⟨cod', cod'.mem_maximalAtlas_of_contMDiffOn htoF_smooth hinvF_smooth, ?_, ?_⟩
  · intro p
    simp only [cod', codProd, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source, hψ_src, hψ_to, collarShearCoord, mem_inter_iff, mem_prod,
      mem_univ, and_true, mem_preimage, OpenPartialHomeomorph.prod_apply,
      OpenPartialHomeomorph.refl_apply]
    exact ⟨fun ⟨h1, ⟨_, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ⟨cod.map_source h1, h2⟩, h3⟩⟩
  · intro y w t _ hcod_y htw _
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hw_eq : (t.1 0) • e₀ + (w 1) • e₁ = w := by
      rw [htw]; ext i; fin_cases i <;> simp [e₀, e₁]
    have hcoord_eq : collarShearCoord L (cod y, t) = w := by
      rw [hcod_y]
      simp only [collarShearCoord, ContinuousLinearEquiv.symm_apply_apply]
      have h1 : ((s w) • e₀ + (w 1) • e₁) 1 = w 1 := by simp [e₀, e₁]
      rw [h1, hw_eq]
    change ψ (cod y, t) = _
    rw [hψ_to, hcoord_eq, hcod_y]
    refine Prod.ext ?_ rfl
    calc L ((s w) • e₀ + (w 1) • e₁, 0) - s w • L (e₀, 0)
        = L (((s w) • e₀ + (w 1) • e₁, (0 : F)) - ((s w) • e₀, (0 : F))) := by
          rw [map_sub, ← map_smul]; congr 2; simp
      _ = L ((w 1) • e₁, 0) := by simp

end BoundaryStraighteningCharts

end TauCeti
