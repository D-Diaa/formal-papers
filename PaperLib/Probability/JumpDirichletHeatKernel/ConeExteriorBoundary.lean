/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereDirichletSpectrum
public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.StableExitProcess

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianBallMoments
import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Exterior-Cone Geometry and Boundary Survival Vanishing on Smooth Open Cones

For every smooth spherical domain `Ω ⊆ Sⁿ` (`d = n + 1`, `n ≥ 1`) in `EuclideanSpace ℝ (Fin d)`
and its associated open cone `K = TauCeti.Manifold.openConeOfSphere Ω`:

1. **Regular openness**: `interior (closure Ω) = Ω` and `interior (closure K) = K`, proved via
   local defining functions (`exists_defining`) and Fermat's critical-point theorem on `Sⁿ`.
2. **Pointwise exterior-cone geometry**: every boundary point `Q ∈ frontier K` admits `ε ∈ (0, π/2]`
   and a unit vector `ξ` with `puncturedConeSet Q ξ ε ⊆ Kᶜ` (`Q = 0` uses `frontier_nonempty` and
   an interior exterior sphere point; `Q ≠ 0` differentiates `ψ ∘ sphereUnitProj` via the nonzero
   spherical gradient `mgradient (𝓡 n) ψ q ≠ 0`).
3. **Brownian boundary survival vanishing**: specialization of exterior-cone boundary survival
   vanishing directly to `gaussianWholeSpaceKernel` and `stableKilledKernel d 2 K`, yielding
   `lim_{y → Q, y ∈ K} survivalProb (stableKilledKernel d 2 K) K t y volume = 0` at every
   `Q ∈ frontier K` and `t > 0`.

## Main declarations

* `ProbabilityTheory.interior_closure_of_isSmoothSphereDomain`,
  `ProbabilityTheory.interior_closure_openConeOfSphere`.
* `ProbabilityTheory.exists_exteriorCone_at_frontier_openConeOfSphere`.
* `ProbabilityTheory.tendsto_survivalProb_brownian_of_exteriorConeAt`,
  `ProbabilityTheory.tendsto_survivalProb_openConeOfSphere_frontier`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Regular Openness of Smooth Spherical Domains and Open Cones -/

section RegularOpenness

private lemma isOpen_preimage_sphereUnitProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Set (Metric.sphere (0 : E) 1)} (hV : IsOpen V) :
    IsOpen {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ V} := by
  let proj : ({0}ᶜ : Set E) → Metric.sphere (0 : E) 1 :=
    fun z ↦ TauCeti.Manifold.sphereUnitProj z.2
  have hproj_eq : proj = fun z : ({0}ᶜ : Set E) ↦
      ⟨‖(z : E)‖⁻¹ • (z : E), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm z.2)⟩ := by
    funext z
    exact TauCeti.Manifold.sphereUnitProj_def z.2
  have hproj_cont : Continuous proj := by
    rw [hproj_eq]
    exact Continuous.subtype_mk
      (((continuous_norm.comp continuous_subtype_val).inv₀
        fun z ↦ norm_ne_zero_iff.mpr z.2).smul continuous_subtype_val) _
  have heq : {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ V} =
      Subtype.val '' (proj ⁻¹' V) := by
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_preimage, Subtype.exists, mem_compl_iff,
      mem_singleton_iff, proj]
    constructor
    · rintro ⟨hy, hmem⟩; exact ⟨y, hy, hmem, rfl⟩
    · rintro ⟨a, ha, hmem, rfl⟩; exact ⟨ha, hmem⟩
  rw [heq]
  exact isOpen_compl_singleton.isOpenMap_subtype_val _ (hV.preimage hproj_cont)

private lemma exists_notMem_closure_of_isSmoothSphereDomain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) :
    ∃ p₀ : Metric.sphere (0 : E) 1, p₀ ∉ closure Ω := by
  obtain ⟨q₀, hq₀⟩ := hΩ.frontier_nonempty
  obtain ⟨U, hU_open, hq₀U, ψ, hψ_smooth, hgrad_ne, hdef⟩ := hΩ.exists_defining q₀ hq₀
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hq₀_not : q₀ ∉ Ω := fun hmem ↦ hq₀.2 (hΩ.isOpen.interior_eq.symm ▸ hmem)
  have hψ_le : ψ q₀ ≤ 0 := not_lt.mp ((hdef q₀ hq₀U).not.mp hq₀_not)
  have hψ_nn : 0 ≤ ψ q₀ := by
    have hq₀_cl : q₀ ∈ closure (U ∩ Ω) := by
      rw [_root_.mem_closure_iff]; intro V hV hqV
      obtain ⟨p, hpV, hpΩ⟩ := _root_.mem_closure_iff.mp hq₀.1 (V ∩ U) (hV.inter hU_open)
        ⟨hqV, hq₀U⟩
      exact ⟨p, hpV.1, hpV.2, hpΩ⟩
    have hsub : U ∩ Ω ⊆ {p | 0 ≤ ψ p} := fun p ⟨hpU, hpΩ⟩ ↦ le_of_lt ((hdef p hpU).mp hpΩ)
    exact (isClosed_le continuous_const hψ_cont).closure_subset_iff.mpr hsub hq₀_cl
  have hψ0 : ψ q₀ = 0 := le_antisymm hψ_le hψ_nn
  let chartInv : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : E) 1 :=
    (extChartAt (𝓡 n) q₀).symm
  have hself : extChartAt (𝓡 n) q₀ q₀ = 0 := TauCeti.extChartAt_sphere_apply_self q₀
  have hdiff_chart : DifferentiableAt ℝ (ψ ∘ chartInv) 0 := by
    rw [← hself, ← TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm]
    exact hψ_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hderiv_ne : fderiv ℝ (ψ ∘ chartInv) 0 ≠ 0 := by
    intro hzero
    apply hgrad_ne
    rw [TauCeti.Manifold.mgradient_eq_zero_iff, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
      hself]
    exact hzero
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hderiv_ne
  let sgn : ℝ := if 0 < fderiv ℝ (ψ ∘ chartInv) 0 v then -1 else 1
  have hsgn_neg : sgn * fderiv ℝ (ψ ∘ chartInv) 0 v < 0 := by
    by_cases hp : 0 < fderiv ℝ (ψ ∘ chartInv) 0 v
    · simp [sgn, hp]
    · have hlt : fderiv ℝ (ψ ∘ chartInv) 0 v < 0 := lt_of_le_of_ne (not_lt.mp hp) hv
      simp [sgn, hp, hlt]
  have hder' : HasDerivAt (fun t : ℝ ↦ (ψ ∘ chartInv) ((t * sgn) • v))
      (sgn * fderiv ℝ (ψ ∘ chartInv) 0 v) 0 := by
    have hsc : HasDerivAt (fun t : ℝ ↦ (t * sgn) • v) (sgn • v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * sgn) sgn 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const sgn
      simpa using h1.smul_const v
    have hdiff0 : HasFDerivAt (ψ ∘ chartInv) (fderiv ℝ (ψ ∘ chartInv) 0) ((0 * sgn) • v) := by
      simpa [zero_mul, zero_smul] using hdiff_chart.hasFDerivAt
    have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hsc
    rw [map_smul, smul_eq_mul] at hcomp
    exact hcomp
  have hchart_cont : ContinuousAt chartInv 0 := by
    rw [← hself]
    exact continuousAt_extChartAt_symm q₀
  have hU_ev : ∀ᶠ t : ℝ in 𝓝 0, chartInv ((t * sgn) • v) ∈ U := by
    have h0U : chartInv ((0 * sgn) • v) ∈ U := by
      have hleft : chartInv 0 = q₀ := by
        rw [← hself]
        exact (extChartAt (𝓡 n) q₀).left_inv (mem_extChartAt_source q₀)
      simpa [zero_mul, zero_smul, hleft] using hq₀U
    have hlin_cont : ContinuousAt (fun t : ℝ ↦ (t * sgn) • v) 0 :=
      ((continuous_id.mul continuous_const).smul continuous_const).continuousAt
    have h0_pt : ((0 : ℝ) * sgn) • v = 0 := by simp
    have hchart_cont' : ContinuousAt chartInv (((0 : ℝ) * sgn) • v) := h0_pt ▸ hchart_cont
    exact (ContinuousAt.comp (g := chartInv) (f := fun t : ℝ ↦ (t * sgn) • v)
      hchart_cont' hlin_cont).tendsto (hU_open.mem_nhds h0U)
  have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (ψ ∘ chartInv) ((t * sgn) • v) < 0 := by
    have h0val : (ψ ∘ chartInv) ((0 * sgn) • v) = 0 := by
      have hleft : chartInv 0 = q₀ := by
        rw [← hself]
        exact (extChartAt (𝓡 n) q₀).left_inv (mem_extChartAt_source q₀)
      simpa [zero_mul, zero_smul, hleft] using hψ0
    have htend := hder'.tendsto_slope_zero_right
    have hev_neg := htend.eventually (Iio_mem_nhds hsgn_neg)
    filter_upwards [hev_neg, self_mem_nhdsWithin] with t ht_sl ht_pos
    have ht0 : 0 < t := ht_pos
    rw [smul_eq_mul, h0val, sub_zero, zero_add] at ht_sl
    have hmul : t * (t⁻¹ * (ψ ∘ chartInv) ((t * sgn) • v)) < t * 0 :=
      mul_lt_mul_of_pos_left ht_sl ht0
    rwa [mul_inv_cancel_left₀ ht0.ne', mul_zero] at hmul
  obtain ⟨t, ht_U, ht_neg⟩ := ((hU_ev.filter_mono nhdsWithin_le_nhds).and hneg_ev).exists
  refine ⟨chartInv ((t * sgn) • v), fun hp₀_cl ↦ ?_⟩
  have hV_open : IsOpen (U ∩ {p | ψ p < 0}) :=
    hU_open.inter (isOpen_lt hψ_cont continuous_const)
  obtain ⟨r, ⟨hrU, hr_neg⟩, hrΩ⟩ :=
    _root_.mem_closure_iff.mp hp₀_cl (U ∩ {p | ψ p < 0}) hV_open ⟨ht_U, ht_neg⟩
  exact (not_lt.mpr (le_of_lt ((hdef r hrU).mp hrΩ))) (by simpa using hr_neg)

/-- Any smooth spherical domain `Ω ⊆ Sⁿ` satisfies `interior (closure Ω) = Ω`. -/
theorem interior_closure_of_isSmoothSphereDomain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun q hq ↦ by_contra fun hq_not ↦ ?_)
    (interior_maximal subset_closure hΩ.isOpen)
  have hq_front : q ∈ frontier Ω := ⟨interior_subset hq, by rwa [hΩ.isOpen.interior_eq]⟩
  obtain ⟨U, hU_open, hqU, ψ, hψ_smooth, hgrad_ne, hdef⟩ := hΩ.exists_defining q hq_front
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_le : ψ q ≤ 0 := not_lt.mp ((hdef q hqU).not.mp hq_not)
  have hmem_int : U ∩ interior (closure Ω) ∈ 𝓝 q :=
    (hU_open.inter isOpen_interior).mem_nhds ⟨hqU, hq⟩
  have hdense_sub : ∀ p ∈ U ∩ interior (closure Ω), 0 ≤ ψ p := by
    intro p ⟨hpU, hp_int⟩
    have hp_cl : p ∈ closure (U ∩ Ω) := by
      rw [_root_.mem_closure_iff]
      intro V hV hpV
      obtain ⟨r, hrV, hrΩ⟩ :=
        _root_.mem_closure_iff.mp (interior_subset hp_int) (V ∩ U) (hV.inter hU_open) ⟨hpV, hpU⟩
      exact ⟨r, hrV.1, hrV.2, hrΩ⟩
    have hsub : U ∩ Ω ⊆ {r | 0 ≤ ψ r} := fun r ⟨hrU, hrΩ⟩ ↦ le_of_lt ((hdef r hrU).mp hrΩ)
    exact (isClosed_le continuous_const hψ_cont).closure_subset_iff.mpr hsub hp_cl
  have hψ_nn : 0 ≤ ψ q := hdense_sub q ⟨hqU, hq⟩
  have hψ0 : ψ q = 0 := le_antisymm hψ_le hψ_nn
  have hmin : IsLocalMin ψ q := by
    filter_upwards [hmem_int] with p hp
    rw [hψ0]
    exact hdense_sub p hp
  exact hgrad_ne (TauCeti.Manifold.mgradient_eq_zero_iff.mpr
    (TauCeti.mem_criticalPoints.mp (hmin.mem_criticalPoints (I := 𝓡 n))))

/-- For every smooth spherical domain `Ω ⊆ Sⁿ`, the open cone `openConeOfSphere Ω` is regular open:
`interior (closure (openConeOfSphere Ω)) = openConeOfSphere Ω`. -/
theorem interior_closure_openConeOfSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {Ω : Set (Metric.sphere (0 : E) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) :
    interior (closure (TauCeti.Manifold.openConeOfSphere Ω)) =
      TauCeti.Manifold.openConeOfSphere Ω := by
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hK_open)
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨p₀, hp₀_not_cl⟩ := exists_notMem_closure_of_isSmoothSphereDomain hΩ
    obtain ⟨δ, hδ, hball_not_cl⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p₀
      hp₀_not_cl
    obtain ⟨r, hr0, hr_int⟩ : ∃ r : ℝ, 0 < r ∧ r • (p₀ : E) ∈ interior (closure K) := by
      have h0_int : (0 : E) ∈ interior (closure K) := hx
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
      refine ⟨ρ / 2, half_pos hρ, hρ_sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hρ).le,
        norm_eq_of_mem_sphere p₀, mul_one]
      exact half_lt_self hρ
    let W : Set E := {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ Metric.ball p₀ δ}
    have hW_open : IsOpen W := isOpen_preimage_sphereUnitProj Metric.isOpen_ball
    have hmem_W : r • (p₀ : E) ∈ W := by
      have hne : r • (p₀ : E) ≠ 0 := smul_ne_zero hr0.ne' (ne_zero_of_mem_unit_sphere p₀)
      refine ⟨hne, ?_⟩
      have heq : TauCeti.Manifold.sphereUnitProj hne = p₀ := by
        apply Subtype.ext
        rw [TauCeti.Manifold.coe_sphereUnitProj, norm_smul, Real.norm_of_nonneg hr0.le,
          norm_eq_of_mem_sphere p₀, mul_one, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      rw [heq]
      exact Metric.mem_ball_self hδ
    obtain ⟨y, hyW, hyK⟩ :=
      _root_.mem_closure_iff.mp (interior_subset hr_int) W hW_open hmem_W
    obtain ⟨hy0, hy_proj⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mp hyK
    have hy_ball : TauCeti.Manifold.sphereUnitProj hy0 ∈ Metric.ball p₀ δ := hyW.choose_spec
    exact hball_not_cl hy_ball (subset_closure hy_proj)
  have hx_cl : x ∈ closure K := interior_subset hx
  let p : Metric.sphere (0 : E) 1 := TauCeti.Manifold.sphereUnitProj hx0
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  have hp_int : p ∈ interior (closure Ω) := by
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    let γ : Metric.sphere (0 : E) 1 → E := fun q ↦ r • (q : E)
    have hγ_cont : Continuous γ := continuous_const.smul continuous_subtype_val
    have hγp : γ p = x := by
      simp only [γ, p, r, TauCeti.Manifold.coe_sphereUnitProj, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    have hpre : γ ⁻¹' closure K ⊆ closure Ω := by
      intro q hq_cl
      rw [_root_.mem_closure_iff]
      intro V hV hqV
      let U_cone : Set E := {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ V}
      have hU_cone_open : IsOpen U_cone := isOpen_preimage_sphereUnitProj hV
      have hγq_ne : γ q ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere q)
      have hγq_proj : TauCeti.Manifold.sphereUnitProj hγq_ne = q := by
        apply Subtype.ext
        rw [TauCeti.Manifold.coe_sphereUnitProj, norm_smul, Real.norm_of_nonneg hr.le,
          norm_eq_of_mem_sphere q, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      obtain ⟨y, hyU, hyK⟩ :=
        _root_.mem_closure_iff.mp hq_cl U_cone hU_cone_open ⟨hγq_ne, hγq_proj.symm ▸ hqV⟩
      obtain ⟨hy0, hyΩ⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mp hyK
      exact ⟨TauCeti.Manifold.sphereUnitProj hy0, hyU.choose_spec, hyΩ⟩
    exact Filter.mem_of_superset (hγ_cont.continuousAt.tendsto (hγp ▸ hx)) hpre
  rw [interior_closure_of_isSmoothSphereDomain hΩ] at hp_int
  exact TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hx0, hp_int⟩

end RegularOpenness

/-! ### Section 2: Pointwise Exterior-Cone Geometry at Every Cone Boundary Point -/

section PointwiseExteriorCone

private lemma exteriorCone_at_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {Ω : Set (Metric.sphere (0 : E) 1)} (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) :
    ∃ ε > 0, ε ≤ Real.pi / 2 ∧ ∃ ξ : E, ‖ξ‖ = 1 ∧
      puncturedConeSet 0 ξ ε ⊆ (TauCeti.Manifold.openConeOfSphere Ω)ᶜ := by
  obtain ⟨p₀, hp₀_not_cl⟩ := exists_notMem_closure_of_isSmoothSphereDomain hΩ
  obtain ⟨δ, hδ, hball_not_cl⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p₀ hp₀_not_cl
  let ε : ℝ := min (Real.pi / 4) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hδ)
  have hε_le : ε ≤ Real.pi / 2 := (min_le_left _ _).trans (by linarith [Real.pi_pos])
  refine ⟨ε, hε_pos, hε_le, (p₀ : E), norm_eq_of_mem_sphere p₀, fun z hz hzK ↦ ?_⟩
  rw [mem_puncturedConeSet_iff, sub_zero] at hz
  obtain ⟨hz_cos, hz_pos, _⟩ := hz
  obtain ⟨_, hpz⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mp hzK
  let u : Metric.sphere (0 : E) 1 := TauCeti.Manifold.sphereUnitProj (norm_pos_iff.mp hz_pos)
  have hcos_gt : 1 - ε ^ 2 / 2 ≤ Real.cos ε := by
    have hsin : Real.sin (ε / 2) ≤ ε / 2 := Real.sin_le (by positivity)
    have h1 : Real.cos ε = 1 - 2 * Real.sin (ε / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (ε / 2)
      rw [show 2 * (ε / 2) = ε by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (ε / 2)]
    have hsin_nn : 0 ≤ Real.sin (ε / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith
  have hu_inner : Real.cos ε ≤ ⟪(u : E), (p₀ : E)⟫ := by
    rw [TauCeti.Manifold.coe_sphereUnitProj, real_inner_smul_left]
    exact (le_inv_mul_iff₀ hz_pos).mpr (by linarith)
  have hdist_sq : dist u p₀ ^ 2 < δ ^ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere p₀]
    have hle1 : 2 - 2 * ⟪(u : E), (p₀ : E)⟫ ≤ ε ^ 2 := by linarith
    have hε_δ : ε ≤ δ / 2 := min_le_right _ _
    nlinarith
  have hdist : dist u p₀ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le hdist_sq
  exact hball_not_cl hdist (subset_closure hpz)

private lemma exteriorCone_at_nonzero_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {Ω : Set (Metric.sphere (0 : E) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) {Q : E}
    (hQ : Q ∈ frontier (TauCeti.Manifold.openConeOfSphere Ω)) (hQ0 : Q ≠ 0) :
    ∃ ε > 0, ε ≤ Real.pi / 2 ∧ ∃ ξ : E, ‖ξ‖ = 1 ∧
      puncturedConeSet Q ξ ε ⊆ (TauCeti.Manifold.openConeOfSphere Ω)ᶜ := by
  let q : Metric.sphere (0 : E) 1 := TauCeti.Manifold.sphereUnitProj hQ0
  have hq_not_Ω : q ∉ Ω := by
    intro hqΩ
    have hQ_in : Q ∈ TauCeti.Manifold.openConeOfSphere Ω :=
      TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hQ0, hqΩ⟩
    rw [← (TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen).interior_eq] at hQ_in
    exact hQ.2 hQ_in
  have hq_cl : q ∈ closure Ω := by
    rw [_root_.mem_closure_iff]
    intro V hV hqV
    let W : Set E := {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ V}
    have hW_open : IsOpen W := isOpen_preimage_sphereUnitProj hV
    obtain ⟨y, hyW, hyK⟩ := _root_.mem_closure_iff.mp hQ.1 W hW_open ⟨hQ0, hqV⟩
    obtain ⟨hy0, hyΩ⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mp hyK
    exact ⟨TauCeti.Manifold.sphereUnitProj hy0, hyW.choose_spec, hyΩ⟩
  have hq_front : q ∈ frontier Ω := ⟨hq_cl, by rwa [hΩ.isOpen.interior_eq]⟩
  obtain ⟨U, hU_open, hqU, ψ, hψ_smooth, hgrad_ne, hdef⟩ := hΩ.exists_defining q hq_front
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_le : ψ q ≤ 0 := not_lt.mp ((hdef q hqU).not.mp hq_not_Ω)
  have hψ_nn : 0 ≤ ψ q := by
    have hq_cl' : q ∈ closure (U ∩ Ω) := by
      rw [_root_.mem_closure_iff]; intro V hV hqV
      obtain ⟨p, hpV, hpΩ⟩ := _root_.mem_closure_iff.mp hq_front.1 (V ∩ U) (hV.inter hU_open)
        ⟨hqV, hqU⟩
      exact ⟨p, hpV.1, hpV.2, hpΩ⟩
    have hsub : U ∩ Ω ⊆ {p | 0 ≤ ψ p} := fun p ⟨hpU, hpΩ⟩ ↦ le_of_lt ((hdef p hpU).mp hpΩ)
    exact (isClosed_le continuous_const hψ_cont).closure_subset_iff.mpr hsub hq_cl'
  have hψ0 : ψ q = 0 := le_antisymm hψ_le hψ_nn
  let Ψ : E → ℝ := TauCeti.Manifold.sphereZeroHomogeneousExt ψ
  have hΨ_contDiff : ContDiffOn ℝ ∞ Ψ {0}ᶜ :=
    TauCeti.Manifold.contDiffOn_sphereZeroHomogeneousExt isOpen_univ
      (hψ_smooth.contMDiffOn) |>.mono fun y hy ↦
        TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hy, mem_univ _⟩
  have hQ_norm_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hΨ_at_Q : ContDiffAt ℝ ∞ Ψ Q := hΨ_contDiff.contDiffAt (isOpen_compl_singleton.mem_nhds hQ0)
  have hΨ_diff : DifferentiableAt ℝ Ψ Q := hΨ_at_Q.differentiableAt (by simp)
  have hΨ_Q_val : Ψ Q = 0 := by
    change TauCeti.Manifold.sphereZeroHomogeneousExt ψ Q = 0
    rw [TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hQ0]
    exact hψ0
  let L : E →L[ℝ] ℝ := fderiv ℝ Ψ Q
  have hL_ne : L ≠ 0 := by
    intro hL0
    apply hgrad_ne
    rw [TauCeti.Manifold.mgradient_eq_zero_iff]
    let σ : Metric.sphere (0 : E) 1 → E := fun p ↦ ‖Q‖ • (p : E)
    have hσ_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) σ q :=
      ((((contDiff_const (c := ‖Q‖)).smul contDiff_id).contMDiff (n := (∞ : ℕ∞ω))).comp
        (contMDiff_coe_sphere (E := E) (n := n) (m := (∞ : ℕ∞ω)))).contMDiffAt.mdifferentiableAt
        (by simp)
    have hcomp_eq : ψ = Ψ ∘ σ := by
      funext p
      dsimp only [Function.comp_apply, Ψ, σ]
      rw [TauCeti.Manifold.sphereZeroHomogeneousExt_smul_pos hQ_norm_pos,
        TauCeti.Manifold.sphereZeroHomogeneousExt_coe_sphere]
    have hσq : σ q = Q := by
      simp only [σ, q, TauCeti.Manifold.coe_sphereUnitProj, smul_smul,
        mul_inv_cancel₀ hQ_norm_pos.ne', one_smul]
    have hΨ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) Ψ (σ q) := hσq ▸ hΨ_diff.mdifferentiableAt
    ext v
    have hderiv := mvfderiv_comp_apply q hΨ_md hσ_md v
    rw [← hcomp_eq] at hderiv
    have hderiv' : mvfderiv (𝓡 n) ψ q v =
        fderiv ℝ Ψ (σ q) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (σ q))
          ((mfderiv (𝓡 n) 𝓘(ℝ, E) σ q) v)) := by
      simpa [mvfderiv_eq_fderiv] using hderiv
    rw [hσq] at hderiv'
    change mvfderiv (𝓡 n) ψ q v =
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) Q) ((mfderiv (𝓡 n) 𝓘(ℝ, E) σ q) v)) at hderiv'
    rw [hL0, zero_apply] at hderiv'
    exact hderiv'
  let g : E := (InnerProductSpace.toDual ℝ E).symm L
  have hg_apply : ∀ v : E, L v = ⟪g, v⟫ := fun v ↦ by
    simp [g, InnerProductSpace.toDual_symm_apply]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hL_ne (by ext v; simp [hg_apply v, hg0])
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let ξ : E := -(‖g‖⁻¹ • g)
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne']
  have hLξ : L ξ = -‖g‖ := by
    rw [hg_apply, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      show -(‖g‖⁻¹ * ‖g‖ ^ 2) = -‖g‖ by field_simp [hg_pos.ne']]
  obtain ⟨rU, hrU_pos, hrU_sub⟩ : ∃ r > 0, r < ‖Q‖ ∧
      ∀ y ∈ Metric.ball Q r, ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ U := by
    have hW_open : IsOpen {y : E | ∃ hy : y ≠ 0, TauCeti.Manifold.sphereUnitProj hy ∈ U} :=
      isOpen_preimage_sphereUnitProj hU_open
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hW_open Q ⟨hQ0, hqU⟩
    refine ⟨min (r₁ / 2) (‖Q‖ / 2), lt_min (half_pos hr₁) (half_pos hQ_norm_pos),
      (min_le_right _ _).trans_lt (half_lt_self hQ_norm_pos), fun y hy ↦ hr₁_sub ?_⟩
    exact Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr₁).le) hy
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.eventually_nhds_iff.mp
    (hΨ_diff.hasFDerivAt.isLittleO.bound (by positivity : 0 < ‖g‖ / 4))
  let ε : ℝ := min (Real.pi / 6) (min rU r₂)
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min hrU_pos hr₂_pos)
  have hε_le : ε ≤ Real.pi / 2 := (min_le_left _ _).trans (by linarith [Real.pi_pos])
  refine ⟨ε, hε_pos, hε_le, ξ, hξ, fun z hz hzK ↦ ?_⟩
  rw [mem_puncturedConeSet_iff] at hz
  obtain ⟨hz_cos, hz_pos, hz_lt⟩ := hz
  have hz_rU : z ∈ Metric.ball Q rU := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_r₂ : dist z Q < r₂ := by
    rw [dist_eq_norm]
    exact hz_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hz0, hz_U⟩ := hrU_sub.2 z hz_rU
  have hz_proj_Ω : TauCeti.Manifold.sphereUnitProj hz0 ∈ Ω :=
    (TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mp hzK).choose_spec
  have hΨ_z_pos : 0 < Ψ z := by
    simpa only [Ψ, TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hz0] using
      (hdef _ hz_U).mp hz_proj_Ω
  have hrem := hr₂_bound hz_r₂
  rw [hΨ_Q_val, sub_zero] at hrem
  simp only [Real.norm_eq_abs] at hrem
  have hL_bound : |L ((z - Q) - ⟪z - Q, ξ⟫ • ξ)| ≤ ‖L‖ * ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ :=
    L.le_opNorm _
  have hL_norm : ‖L‖ = ‖g‖ := by
    simp only [L, g]
    exact (InnerProductSpace.toDual ℝ E).symm.norm_map L |>.symm.trans rfl
  have horth_sq : ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ ^ 2 = ‖z - Q‖ ^ 2 - ⟪z - Q, ξ⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hξ, mul_one, sq_abs, real_inner_smul_right]
    ring
  have hε_le_pi6 : ε ≤ Real.pi / 6 := min_le_left _ _
  have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos ε :=
    Real.strictAntiOn_cos.antitoneOn ⟨hε_pos.le, hε_le_pi6.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hε_le_pi6
  have hcos_z : (Real.sqrt 3 / 2) * ‖z - Q‖ ≤ ⟪z - Q, ξ⟫ := by
    rw [Real.cos_pi_div_six] at hcos_ge
    exact (mul_le_mul_of_nonneg_right hcos_ge hz_pos.le).trans hz_cos
  have hinner_le : ⟪z - Q, ξ⟫ ≤ ‖z - Q‖ := by
    simpa only [hξ, mul_one] using real_inner_le_norm (z - Q) ξ
  have horth_le_sq : ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖z - Q‖ ^ 2 := by
    rw [horth_sq]
    have hsq : (3 / 4 : ℝ) * ‖z - Q‖ ^ 2 ≤ ⟪z - Q, ξ⟫ ^ 2 := by
      have hnonneg : 0 ≤ (Real.sqrt 3 / 2) * ‖z - Q‖ := by positivity
      calc (3 / 4 : ℝ) * ‖z - Q‖ ^ 2
          = ((Real.sqrt 3 / 2) * ‖z - Q‖) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ ⟪z - Q, ξ⟫ ^ 2 := sq_le_sq' (by linarith) hcos_z
    linarith
  have horth_le : ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ ≤ (1 / 2 : ℝ) * ‖z - Q‖ := by
    have h1 : ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖z - Q‖) ^ 2 := by
      nlinarith
    exact le_of_sq_le_sq h1 (by positivity)
  have hL_split : L (z - Q) = ⟪z - Q, ξ⟫ * L ξ + L ((z - Q) - ⟪z - Q, ξ⟫ • ξ) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; abel
  have hL_orth_abs : |L ((z - Q) - ⟪z - Q, ξ⟫ • ξ)| ≤ (1 / 2 : ℝ) * ‖g‖ * ‖z - Q‖ := by
    calc |L ((z - Q) - ⟪z - Q, ξ⟫ • ξ)|
        ≤ ‖L‖ * ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ := hL_bound
      _ = ‖g‖ * ‖(z - Q) - ⟪z - Q, ξ⟫ • ξ‖ := by rw [hL_norm]
      _ ≤ ‖g‖ * ((1 / 2 : ℝ) * ‖z - Q‖) := mul_le_mul_of_nonneg_left horth_le hg_pos.le
      _ = (1 / 2 : ℝ) * ‖g‖ * ‖z - Q‖ := by ring
  have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    refine Real.lt_sqrt_of_sq_lt (by norm_num)
  have hL_neg : L (z - Q) ≤ -((1 / 4 : ℝ) * ‖g‖ * ‖z - Q‖) := by
    have hmain : ⟪z - Q, ξ⟫ * L ξ ≤ -(Real.sqrt 3 / 2) * ‖g‖ * ‖z - Q‖ := by
      rw [hLξ]; nlinarith
    have hrem_abs := (abs_le.mp hL_orth_abs).2
    nlinarith [mul_pos hg_pos hz_pos]
  have hrem' := (abs_le.mp hrem).1
  change |Ψ z - L (z - Q)| ≤ ‖g‖ / 4 * ‖z - Q‖ at hrem
  have hΨ_le : Ψ z ≤ L (z - Q) + ‖g‖ / 4 * ‖z - Q‖ := by linarith [(abs_le.mp hrem).2]
  linarith

/-- Every boundary point `Q ∈ frontier (openConeOfSphere Ω)` of a smooth open cone admits
`ε ∈ (0, π/2]` and a unit vector `ξ` whose truncated cone `puncturedConeSet Q ξ ε`
lies completely in `(openConeOfSphere Ω)ᶜ`. -/
theorem exists_exteriorCone_at_frontier_openConeOfSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {Ω : Set (Metric.sphere (0 : E) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) {Q : E}
    (hQ : Q ∈ frontier (TauCeti.Manifold.openConeOfSphere Ω)) :
    ∃ ε > 0, ε ≤ Real.pi / 2 ∧ ∃ ξ : E, ‖ξ‖ = 1 ∧
      puncturedConeSet Q ξ ε ⊆ (TauCeti.Manifold.openConeOfSphere Ω)ᶜ := by
  by_cases hQ0 : Q = 0
  · subst hQ0; exact exteriorCone_at_origin hΩ
  · exact exteriorCone_at_nonzero_frontier hΩ hQ hQ0

end PointwiseExteriorCone

/-! ### Section 3: Brownian Boundary Survival Vanishing on Smooth Open Cones -/

section BrownianBoundarySurvival

private lemma integrable_gaussianWholeSpaceKernel_right {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussianWholeSpaceKernel t x y) volume :=
  Integrable.of_integral_ne_zero
    (by rw [integral_gaussianWholeSpaceKernel_eq_one ht x]; exact one_ne_zero)

private lemma exists_brownian_cone_step_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hD_open : IsOpen D) {Q ξ : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hξ : ‖ξ‖ = 1) (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2)
    (hcone_sub : puncturedConeSet Q ξ ε ⊆ Dᶜ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      ∀ {ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)},
        0 < ρ → ρ ≤ ε → ‖z - Q‖ ≤ ρ →
        survivalProb (stableKilledKernel d 2 D) D (ρ ^ (2 : ℝ)) z volume ≤ 1 - c₀ := by
  have hsys := isIsotropicStableExitProcess_canonical (d := d) hd (α := 2) zero_lt_two le_rfl
  let c₀_ker : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2)
  have hc₀_ker : 0 < c₀_ker := by positivity
  have hcos_lt : Real.cos ε < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hε0.le, hεπ.trans (by linarith [Real.pi_pos])⟩ hε0
  rw [Real.cos_zero] at hcos_lt
  have h1c : 0 < 1 - Real.cos ε := by linarith
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_unitBall_pos d
  let c₁ : ℝ := c₀_ker * ((1 - Real.cos ε) / 4) ^ d *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨min (1 / 2) c₁, lt_min (by norm_num) hc₁_pos, min_le_left _ _,
    fun {ρ z} hρ hρε hz ↦ ?_⟩
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hεπ⟩
  let c : EuclideanSpace ℝ (Fin d) := Q + (ρ / 2) • ξ
  let R : ℝ := (ρ / 4) * (1 - Real.cos ε)
  have hR : 0 < R := by positivity
  have hR_le_quarter : R ≤ ρ / 4 := by
    simpa only [R] using mul_le_of_le_one_right (by positivity : 0 ≤ ρ / 4) (by linarith)
  have hB_sub_cone : Metric.ball c R ⊆ puncturedConeSet Q ξ ε := by
    intro w hw
    let v : EuclideanSpace ℝ (Fin d) := w - c
    have hv_lt : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm, v] using hw
    have hv_le_quarter : ‖v‖ < ρ / 4 := hv_lt.trans_le hR_le_quarter
    have hwQ_eq : w - Q = (ρ / 2) • ξ + v := by simp only [v, c]; abel
    have hsmul_norm : ‖(ρ / 2) • ξ‖ = ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hρ).le, hξ, mul_one]
    have hwQ_upper : ‖w - Q‖ ≤ ρ / 2 + ‖v‖ := by
      rw [hwQ_eq]; exact (norm_add_le _ _).trans_eq (by rw [hsmul_norm])
    have hwQ_lower : ρ / 2 - ‖v‖ ≤ ‖w - Q‖ := by
      have h1 := norm_sub_norm_le ((ρ / 2) • ξ) (-v)
      rw [sub_neg_eq_add, ← hwQ_eq, hsmul_norm, norm_neg] at h1
      linarith
    have hinner_ge : ρ / 2 - ‖v‖ ≤ ⟪w - Q, ξ⟫ := by
      rw [hwQ_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow,
        mul_one, RCLike.conj_to_real]
      have hcs : |⟪v, ξ⟫| ≤ ‖v‖ := by
        simpa only [hξ, mul_one] using abs_real_inner_le_norm v ξ
      linarith [(abs_le.mp hcs).1]
    rw [mem_puncturedConeSet_iff]
    refine ⟨?_, by linarith, by linarith⟩
    have hmul : Real.cos ε * ‖w - Q‖ ≤ Real.cos ε * (ρ / 2 + ‖v‖) :=
      mul_le_mul_of_nonneg_left hwQ_upper hcos_nn
    have hgap : (1 + Real.cos ε) * ‖v‖ ≤ (1 - Real.cos ε) * (ρ / 2) := by
      calc (1 + Real.cos ε) * ‖v‖ ≤ (1 + Real.cos ε) * R :=
            mul_le_mul_of_nonneg_left hv_lt.le (by linarith)
        _ = (1 - Real.cos ε) * (ρ / 2) * ((1 + Real.cos ε) / 2) := by simp only [R]; ring
        _ ≤ (1 - Real.cos ε) * (ρ / 2) :=
            mul_le_of_le_one_right (by positivity) (by linarith [Real.cos_le_one ε])
    linarith
  have hD_sub_Bc : D ⊆ (Metric.ball c R)ᶜ := subset_compl_comm.mp (hB_sub_cone.trans hcone_sub)
  have ht : 0 < ρ ^ (2 : ℝ) := Real.rpow_pos_of_pos hρ 2
  have hρ2 : ρ ^ (2 : ℝ) = ρ ^ 2 := Real.rpow_natCast ρ 2
  have hgauss_lb : ∀ w ∈ Metric.ball c R,
      c₀_ker * (ρ ^ d)⁻¹ ≤ gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w := by
    intro w hw
    have hwQ : ‖w - Q‖ ≤ ρ := by
      have hv_lt : ‖w - c‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      have hsmul_norm : ‖(ρ / 2) • ξ‖ = ρ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (half_pos hρ).le, hξ, mul_one]
      rw [show w - Q = (ρ / 2) • ξ + (w - c) by simp only [c]; abel]
      have htri := norm_add_le ((ρ / 2) • ξ) (w - c)
      rw [hsmul_norm] at htri
      linarith [hv_lt.le, hR_le_quarter]
    have hzw : ‖z - w‖ ≤ 2 * ρ := by
      calc ‖z - w‖ = ‖(z - Q) - (w - Q)‖ := by congr 1; abel
        _ ≤ ‖z - Q‖ + ‖w - Q‖ := norm_sub_le _ _
        _ ≤ 2 * ρ := by linarith
    have hzw_sq : ‖z - w‖ ^ 2 ≤ 4 * (ρ ^ (2 : ℝ)) := by
      rw [hρ2]; nlinarith [norm_nonneg (z - w)]
    rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * (ρ ^ (2 : ℝ) / 2) = (2 * Real.pi) * (ρ ^ (2 : ℝ)) by ring,
      show 4 * (ρ ^ (2 : ℝ) / 2) = 2 * (ρ ^ (2 : ℝ)) by ring,
      Real.mul_rpow (by positivity) ht.le]
    have hpow : (ρ ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) = (ρ ^ d)⁻¹ := by
      rw [hρ2, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le,
        show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
        Real.rpow_neg hρ.le, Real.rpow_natCast]
    have hexp : Real.exp (-2) ≤ Real.exp (-‖z - w‖ ^ 2 / (2 * ρ ^ (2 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [hpow]
    calc c₀_ker * (ρ ^ d)⁻¹
        = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹) * Real.exp (-2) := by
          simp only [c₀_ker]; ring
      _ ≤ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹) *
            Real.exp (-‖z - w‖ ^ 2 / (2 * ρ ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (ρ ^ d)⁻¹ *
            Real.exp (-‖z - w‖ ^ 2 / (2 * ρ ^ (2 : ℝ))) := rfl
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hint_g : Integrable (fun w ↦ gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w) volume :=
    integrable_gaussianWholeSpaceKernel_right ht z
  have hball_lb : c₁ ≤ ∫ w in Metric.ball c R, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w := by
    have hc_int : IntegrableOn (fun _ ↦ c₀_ker * (ρ ^ d)⁻¹) (Metric.ball c R) volume :=
      integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
    have hle := setIntegral_mono_on hc_int hint_g.integrableOn Metric.isOpen_ball.measurableSet
      hgauss_lb
    rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d c hR] at hle
    have hRpow : R ^ d = ρ ^ d * ((1 - Real.cos ε) / 4) ^ d := by
      rw [← mul_pow]; congr 1; simp only [R]; ring
    rw [hRpow] at hle
    have hρd : ρ ^ d ≠ 0 := (pow_pos hρ d).ne'
    rw [show ρ ^ d * ((1 - Real.cos ε) / 4) ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c₀_ker * (ρ ^ d)⁻¹) = c₁ by
      simp only [c₁]; field_simp [hρd]] at hle
    exact hle
  have hsplit : (∫ w in Metric.ball c R, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w) +
      (∫ w in (Metric.ball c R)ᶜ, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w) = 1 := by
    rw [integral_add_compl Metric.isOpen_ball.measurableSet hint_g,
      integral_gaussianWholeSpaceKernel_eq_one ht z]
  have hsurv_le : survivalProb (stableKilledKernel d 2 D) D (ρ ^ (2 : ℝ)) z volume ≤
      ∫ w in (Metric.ball c R)ᶜ, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w := by
    rw [survivalProb_apply]
    calc ∫ w in D, stableKilledKernel d 2 D (ρ ^ (2 : ℝ)) z w
        ≤ ∫ w in D, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w :=
          setIntegral_mono_on (hpD.integrableOn ht z) hint_g.integrableOn hD_open.measurableSet
            fun w _ ↦ by
              simpa [isotropicStableKernel_two] using
                stableKilledKernel_le_ambient (d := d) (α := 2) D (ρ ^ (2 : ℝ)) z w
      _ ≤ ∫ w in (Metric.ball c R)ᶜ, gaussianWholeSpaceKernel (ρ ^ (2 : ℝ)) z w :=
          setIntegral_mono_set hint_g.integrableOn
            (ae_of_all _ fun w ↦ gaussianWholeSpaceKernel_nonneg (ρ ^ (2 : ℝ)) z w)
            hD_sub_Bc.eventuallySubset
  have hc₀_le : min (1 / 2) c₁ ≤ c₁ := min_le_right _ _
  linarith

private lemma brownian_survivalProb_add_eq_integral {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hD_open : IsOpen D) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    survivalProb (stableKilledKernel d 2 D) D (s₁ + s₂) y volume =
      ∫ z in D, stableKilledKernel d 2 D s₁ y z *
        survivalProb (stableKilledKernel d 2 D) D s₂ z volume := by
  have hsys := isIsotropicStableExitProcess_canonical (d := d) hd (α := 2) zero_lt_two le_rfl
  have hq := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hmeas_surv : Measurable (fun z ↦ survivalProb (stableKilledKernel d 2 D) D s₂ z volume) := by
    have hprod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableKilledKernel d 2 D s₂ zw.1 zw.2) :=
      hq.measurable.comp (measurable_const.prodMk measurable_id)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hint_rhs : IntegrableOn (fun z ↦ stableKilledKernel d 2 D s₁ y z *
      survivalProb (stableKilledKernel d 2 D) D s₂ z volume) D volume := by
    have hmeas_l : Measurable (fun z ↦ stableKilledKernel d 2 D s₁ y z) :=
      hq.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (hq.integrableOn hs₁ y).mono' (hmeas_l.mul hmeas_surv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hq.measurableSet] with z _
    rw [Real.norm_of_nonneg (mul_nonneg (hq.nonneg hs₁ y z) (hq.survivalProb_nonneg hs₂ z))]
    exact mul_le_of_le_one_right (hq.nonneg hs₁ y z) (hq.survivalProb_le_one hs₂ z)
  have hmeas_prod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stableKilledKernel d 2 D s₁ y zw.1 *
        stableKilledKernel d 2 D s₂ zw.1 zw.2)) :=
    ENNReal.measurable_ofReal.comp <|
      (hq.measurable.comp ((measurable_const (a := s₁)).prodMk
        ((measurable_const (a := y)).prodMk measurable_fst))).mul
      (hq.measurable.comp ((measurable_const (a := s₂)).prodMk
        (measurable_fst.prodMk measurable_snd)))
  have hofReal : ENNReal.ofReal (survivalProb (stableKilledKernel d 2 D) D (s₁ + s₂) y volume) =
      ENNReal.ofReal (∫ z in D, stableKilledKernel d 2 D s₁ y z *
        survivalProb (stableKilledKernel d 2 D) D s₂ z volume) := by
    calc ENNReal.ofReal (survivalProb (stableKilledKernel d 2 D) D (s₁ + s₂) y volume)
        = ∫⁻ w in D, ENNReal.ofReal (stableKilledKernel d 2 D (s₁ + s₂) y w) := by
            rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal
              (hq.integrableOn (add_pos hs₁ hs₂) y)
              (ae_of_all _ fun w ↦ hq.nonneg (add_pos hs₁ hs₂) y w)]
      _ = ∫⁻ w in D, ∫⁻ z in D, ENNReal.ofReal (stableKilledKernel d 2 D s₁ y z *
              stableKilledKernel d 2 D s₂ z w) := by
            refine lintegral_congr fun w ↦ ?_
            rw [hq.chapmanKolmogorov hs₁ hs₂ y w,
              ofReal_integral_eq_lintegral_ofReal (hq.integrableOn_mul hs₁ hs₂ y w)
                (ae_of_all _ fun z ↦ mul_nonneg (hq.nonneg hs₁ y z) (hq.nonneg hs₂ z w))]
      _ = ∫⁻ z in D, ∫⁻ w in D, ENNReal.ofReal (stableKilledKernel d 2 D s₁ y z *
              stableKilledKernel d 2 D s₂ z w) :=
            (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
      _ = ∫⁻ z in D, ENNReal.ofReal (stableKilledKernel d 2 D s₁ y z) *
            ∫⁻ w in D, ENNReal.ofReal (stableKilledKernel d 2 D s₂ z w) := by
            refine lintegral_congr fun z ↦ ?_
            simp_rw [ENNReal.ofReal_mul (hq.nonneg hs₁ y z)]
            exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hq.measurable.comp ((measurable_const (a := s₂)).prodMk
                ((measurable_const (a := z)).prodMk measurable_id))))
      _ = ∫⁻ z in D, ENNReal.ofReal (stableKilledKernel d 2 D s₁ y z *
            survivalProb (stableKilledKernel d 2 D) D s₂ z volume) := by
            refine lintegral_congr fun z ↦ ?_
            rw [ENNReal.ofReal_mul (hq.nonneg hs₁ y z), survivalProb_apply,
              ofReal_integral_eq_lintegral_ofReal (hq.integrableOn hs₂ z)
                (ae_of_all _ fun w ↦ hq.nonneg hs₂ z w)]
      _ = ENNReal.ofReal (∫ z in D, stableKilledKernel d 2 D s₁ y z *
            survivalProb (stableKilledKernel d 2 D) D s₂ z volume) :=
            (ofReal_integral_eq_lintegral_ofReal hint_rhs
              (ae_of_all _ fun z ↦ mul_nonneg (hq.nonneg hs₁ y z)
                (hq.survivalProb_nonneg hs₂ z))).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (hq.survivalProb_nonneg (add_pos hs₁ hs₂) y)
    (integral_nonneg fun z ↦ mul_nonneg (hq.nonneg hs₁ y z)
      (hq.survivalProb_nonneg hs₂ z))).mp hofReal

private lemma brownian_survivalProb_step_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hD_open : IsOpen D) {Q y : EuclideanSpace ℝ (Fin d)} {c₀ M η ε tk : ℝ}
    (hc₀_le : c₀ ≤ 1 / 2) (hM : 2 ≤ M) (htk : 0 < tk)
    (hstep_cone : ∀ {ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)},
      0 < ρ → ρ ≤ ε → ‖z - Q‖ ≤ ρ →
      survivalProb (stableKilledKernel d 2 D) D (ρ ^ (2 : ℝ)) z volume ≤ 1 - c₀)
    (htail : ∫ z in {z | (M / 2) * tk ^ (1 / 2 : ℝ) ≤ ‖z - y‖},
      gaussianWholeSpaceKernel tk y z ≤ c₀ * η / 4)
    (hy_le : ‖y - Q‖ ≤ tk ^ (1 / 2 : ℝ)) (hRk_le : M * tk ^ (1 / 2 : ℝ) ≤ ε) :
    survivalProb (stableKilledKernel d 2 D) D ((M ^ (2 : ℝ) + 1) * tk) y volume ≤
      (1 - c₀) * survivalProb (stableKilledKernel d 2 D) D tk y volume + c₀ * η / 4 := by
  have hM0 : 0 < M := by linarith
  have hsys := isIsotropicStableExitProcess_canonical (d := d) hd (α := 2) zero_lt_two le_rfl
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  let Rk : ℝ := M * tk ^ (1 / 2 : ℝ)
  have hRk_pos : 0 < Rk := mul_pos hM0 (Real.rpow_pos_of_pos htk _)
  have hRk_pow : Rk ^ (2 : ℝ) = M ^ (2 : ℝ) * tk := by
    simp only [Rk]
    rw [Real.mul_rpow hM0.le (Real.rpow_nonneg htk.le _), ← Real.rpow_mul htk.le,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  let Δt : ℝ := M ^ (2 : ℝ) * tk
  have hΔt : 0 < Δt := mul_pos (Real.rpow_pos_of_pos hM0 2) htk
  have hsum_t : (M ^ (2 : ℝ) + 1) * tk = tk + Δt := by simp only [Δt]; ring
  rw [hsum_t, brownian_survivalProb_add_eq_integral hd hD_open htk hΔt y]
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall Q Rk
  have hA_meas : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hmeas_surv : Measurable (fun z ↦
      survivalProb (stableKilledKernel d 2 D) D Δt z volume) := by
    have hprod : Measurable (fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableKilledKernel d 2 D Δt zw.1 zw.2) :=
      hpD.measurable.comp (measurable_const.prodMk measurable_id)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hint_prod : IntegrableOn (fun z ↦ stableKilledKernel d 2 D tk y z *
      survivalProb (stableKilledKernel d 2 D) D Δt z volume) D volume := by
    have hmeas_l : Measurable (fun z ↦ stableKilledKernel d 2 D tk y z) :=
      hpD.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (hpD.integrableOn htk y).mono' (hmeas_l.mul hmeas_surv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z _
    rw [Real.norm_of_nonneg (mul_nonneg (hpD.nonneg htk y z) (hpD.survivalProb_nonneg hΔt z))]
    exact mul_le_of_le_one_right (hpD.nonneg htk y z) (hpD.survivalProb_le_one hΔt z)
  have hsplit : (∫ z in D, stableKilledKernel d 2 D tk y z *
        survivalProb (stableKilledKernel d 2 D) D Δt z volume) =
      (∫ z in D ∩ A, stableKilledKernel d 2 D tk y z *
        survivalProb (stableKilledKernel d 2 D) D Δt z volume) +
      ∫ z in D ∩ Aᶜ, stableKilledKernel d 2 D tk y z *
        survivalProb (stableKilledKernel d 2 D) D Δt z volume := by
    rw [← setIntegral_union
      (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
      (hD_open.measurableSet.inter hA_meas.compl)
      (hint_prod.mono_set inter_subset_left) (hint_prod.mono_set inter_subset_left),
      ← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [hsplit]
  have hpart1 : ∫ z in D ∩ A, stableKilledKernel d 2 D tk y z *
        survivalProb (stableKilledKernel d 2 D) D Δt z volume ≤
      (1 - c₀) * survivalProb (stableKilledKernel d 2 D) D tk y volume := by
    calc ∫ z in D ∩ A, stableKilledKernel d 2 D tk y z *
            survivalProb (stableKilledKernel d 2 D) D Δt z volume
        ≤ ∫ z in D ∩ A, stableKilledKernel d 2 D tk y z * (1 - c₀) := by
          refine setIntegral_mono_on (hint_prod.mono_set inter_subset_left)
            ((hpD.integrableOn_set htk y (D ∩ A)).mul_const (1 - c₀))
            (hD_open.measurableSet.inter hA_meas) fun z hz ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hpD.nonneg htk y z)
          have hzQ : ‖z - Q‖ ≤ Rk := by
            simpa only [A, Metric.mem_closedBall, dist_eq_norm] using hz.2
          have hcone_b := hstep_cone hRk_pos hRk_le hzQ
          rwa [hRk_pow] at hcone_b
      _ = (∫ z in D ∩ A, stableKilledKernel d 2 D tk y z) * (1 - c₀) :=
          integral_mul_const (1 - c₀) _
      _ ≤ (∫ z in D, stableKilledKernel d 2 D tk y z) * (1 - c₀) :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set (hpD.integrableOn htk y)
              (ae_of_all _ fun z ↦ hpD.nonneg htk y z) inter_subset_left.eventuallySubset)
            (by linarith)
      _ = (1 - c₀) * survivalProb (stableKilledKernel d 2 D) D tk y volume := by
          rw [survivalProb_apply, mul_comm]
  have hsub_tail : D ∩ Aᶜ ⊆ {z | (M / 2) * tk ^ (1 / 2 : ℝ) ≤ ‖z - y‖} := by
    intro z hz
    have hzQ : Rk < ‖z - Q‖ := by
      simpa only [A, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] using hz.2
    have htri : ‖z - Q‖ ≤ ‖z - y‖ + ‖y - Q‖ := by
      rw [show z - Q = (z - y) + (y - Q) by abel]
      exact norm_add_le _ _
    have hy_half : ‖y - Q‖ ≤ Rk / 2 := by
      have : tk ^ (1 / 2 : ℝ) ≤ (M / 2) * tk ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg htk.le _) (by linarith)
      have hhalf : Rk / 2 = (M / 2) * tk ^ (1 / 2 : ℝ) := by simp only [Rk]; ring
      linarith
    have hhalf : Rk / 2 = (M / 2) * tk ^ (1 / 2 : ℝ) := by simp only [Rk]; ring
    simp only [mem_ofPred_eq]
    linarith
  have hint_g := integrable_gaussianWholeSpaceKernel_right htk y
  have hpart2 : ∫ z in D ∩ Aᶜ, stableKilledKernel d 2 D tk y z *
        survivalProb (stableKilledKernel d 2 D) D Δt z volume ≤ c₀ * η / 4 := by
    calc ∫ z in D ∩ Aᶜ, stableKilledKernel d 2 D tk y z *
            survivalProb (stableKilledKernel d 2 D) D Δt z volume
        ≤ ∫ z in D ∩ Aᶜ, gaussianWholeSpaceKernel tk y z := by
          refine setIntegral_mono_on (hint_prod.mono_set inter_subset_left)
            hint_g.integrableOn (hD_open.measurableSet.inter hA_meas.compl) fun z _ ↦ ?_
          exact (mul_le_of_le_one_right (hpD.nonneg htk y z)
            (hpD.survivalProb_le_one hΔt z)).trans
            (by simpa [isotropicStableKernel_two] using
              stableKilledKernel_le_ambient (d := d) (α := 2) D tk y z)
      _ ≤ ∫ z in {z | (M / 2) * tk ^ (1 / 2 : ℝ) ≤ ‖z - y‖}, gaussianWholeSpaceKernel tk y z :=
          setIntegral_mono_set hint_g.integrableOn
            (ae_of_all _ fun z ↦ gaussianWholeSpaceKernel_nonneg tk y z) hsub_tail.eventuallySubset
      _ ≤ c₀ * η / 4 := htail
  linarith

/-- Pointwise exterior-cone Brownian boundary survival vanishing: if `1 ≤ d`, `D ⊆ ℝᵈ` is open,
and `Q ∈ frontier D` admits a truncated exterior cone `puncturedConeSet Q ξ ε ⊆ Dᶜ` (`‖ξ‖ = 1`,
`0 < ε ≤ π / 2`), then for every `t > 0`, `survivalProb (stableKilledKernel d 2 D) D t y volume → 0`
as `y → Q` within `D`. -/
theorem tendsto_survivalProb_brownian_of_exteriorConeAt {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d) (hD_open : IsOpen D)
    {Q ξ : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hQ : Q ∈ frontier D) (hξ : ‖ξ‖ = 1) (hε0 : 0 < ε)
    (hεπ : ε ≤ Real.pi / 2) (hcone_sub : puncturedConeSet Q ξ ε ⊆ Dᶜ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ survivalProb (stableKilledKernel d 2 D) D t y volume)
      (nhdsWithin Q D) (𝓝 0) := by
  have hsys := isIsotropicStableExitProcess_canonical (d := d) hd (α := 2) zero_lt_two le_rfl
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨c₀, hc₀_pos, hc₀_le, hstep_cone⟩ :=
    exists_brownian_cone_step_le hd hD_open hξ hε0 hεπ hcone_sub
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let δ_tail : ℝ := c₀ * η / 4
  have hδ_tail : 0 < δ_tail := by positivity
  let C_d : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hCd : 0 < C_d := by positivity
  let M' : ℝ := max 1 (16 * C_d / δ_tail)
  have hM'1 : 1 ≤ M' := le_max_left _ _
  have hM'0 : 0 < M' := zero_lt_one.trans_le hM'1
  let M : ℝ := 2 * M'
  have hM : 2 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 < M := by linarith
  have htail : ∀ {s : ℝ}, 0 < s → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ z in {z | (M / 2) * s ^ (1 / 2 : ℝ) ≤ ‖z - y‖}, gaussianWholeSpaceKernel s y z ≤
        c₀ * η / 4 := by
    intro s hs y
    have ha : 0 ≤ (M / 2) * s ^ (1 / 2 : ℝ) := by positivity
    have hgt := gaussianWholeSpaceKernel_tail_le hs ha y
    have hsq : ((M / 2) * s ^ (1 / 2 : ℝ)) ^ 2 = M' ^ 2 * s := by
      rw [show M / 2 = M' by dsimp [M]; ring, mul_pow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hs.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hexp_le :
        Real.exp (-(((M / 2) * s ^ (1 / 2 : ℝ)) ^ 2 / (4 * s))) ≤ Real.exp (-M' / 4) := by
      rw [show -M' / 4 = -(M' / 4) by ring]
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hM'sq : M' ≤ M' ^ 2 := by nlinarith
      nlinarith
    have hinv : Real.exp (-M' / 4) ≤ 4 / M' := by
      have hexp : M' / 4 ≤ Real.exp (M' / 4) := by linarith [Real.add_one_le_exp (M' / 4)]
      rw [show -M' / 4 = -(M' / 4) by ring, Real.exp_neg, show 4 / M' = (M' / 4)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hexp
    have hM'_ge : 16 * C_d / δ_tail ≤ M' := le_max_right _ _
    have h4_le : C_d * (4 / M') ≤ δ_tail := by
      rw [mul_div_assoc', div_le_iff₀ hM'0]
      have hmul := (div_le_iff₀ hδ_tail).mp hM'_ge
      linarith
    have hcomb : C_d * Real.exp (-(((M / 2) * s ^ (1 / 2 : ℝ)) ^ 2 / (4 * s))) ≤ δ_tail :=
      (mul_le_mul_of_nonneg_left (hexp_le.trans hinv) hCd.le).trans h4_le
    exact hgt.trans (by simpa [C_d, δ_tail] using hcomb)
  let L : ℝ := M ^ (2 : ℝ) + 1
  have hL_gt1 : 1 < L := by
    have : 0 < M ^ (2 : ℝ) := Real.rpow_pos_of_pos hM0 2
    linarith
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ (1 - c₀) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_tendsto (η / 2) (half_pos hη)
  have hN_lt : (1 - c₀) ^ N < η / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) N)] at h
    exact h
  let δ₁ : ℝ := ε / (M * L ^ ((N : ℝ) / 2))
  let δ₂ : ℝ := (t / L ^ N) ^ (1 / 2 : ℝ)
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := Real.rpow_pos_of_pos (div_pos ht (pow_pos hL_pos N)) _
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hyD hy_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpD.survivalProb_nonneg ht y)]
  have hy_ne_Q : y ≠ Q := fun heq ↦ hQ.2 (hD_open.interior_eq.symm ▸ (heq ▸ hyD))
  let r : ℝ := ‖y - Q‖
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hy_ne_Q
  have hr_lt_δ₁ : r < δ₁ := (by simpa only [dist_eq_norm] using hy_dist : r < min δ₁ δ₂).trans_le
    (min_le_left _ _)
  have hr_lt_δ₂ : r < δ₂ := (by simpa only [dist_eq_norm] using hy_dist : r < min δ₁ δ₂).trans_le
    (min_le_right _ _)
  let tk : ℕ → ℝ := fun k ↦ L ^ k * r ^ (2 : ℝ)
  have htk_pos : ∀ k, 0 < tk k := fun k ↦ mul_pos (pow_pos hL_pos k) (Real.rpow_pos_of_pos hr_pos 2)
  have htk_rpow : ∀ k, (tk k) ^ (1 / 2 : ℝ) = L ^ ((k : ℝ) / 2) * r := fun k ↦ by
    simp only [tk]
    rw [Real.mul_rpow (pow_nonneg hL_pos.le k) (Real.rpow_nonneg hr_pos.le 2),
      ← Real.rpow_natCast L k, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hr_pos.le,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, mul_one_div]
  have hind : ∀ k ≤ N,
      survivalProb (stableKilledKernel d 2 D) D (tk k) y volume ≤ (1 - c₀) ^ k + η / 4 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hle1 := hpD.survivalProb_le_one (htk_pos 0) y
      rw [pow_zero]
      linarith
    | succ k ih =>
      intro hkN
      have hk_lt : k < N := hkN
      have hrec : tk (k + 1) = (M ^ (2 : ℝ) + 1) * tk k := by
        simp only [tk, L, pow_succ]; ring
      have hy_le : ‖y - Q‖ ≤ (tk k) ^ (1 / 2 : ℝ) := by
        rw [htk_rpow k]
        have hL_ge1 : 1 ≤ L ^ ((k : ℝ) / 2) :=
          Real.one_le_rpow hL_gt1.le (div_nonneg (Nat.cast_nonneg k) zero_le_two)
        simpa only [r] using le_mul_of_one_le_left hr_pos.le hL_ge1
      have hRk_le : M * (tk k) ^ (1 / 2 : ℝ) ≤ ε := by
        rw [htk_rpow k]
        have hL_mono : L ^ ((k : ℝ) / 2) ≤ L ^ ((N : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hL_gt1.le
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) zero_le_two)
        have h1 : M * (L ^ ((k : ℝ) / 2) * r) ≤ M * L ^ ((N : ℝ) / 2) * r := by
          nlinarith [mul_le_mul_of_nonneg_left hL_mono hM0.le]
        have h2 : M * L ^ ((N : ℝ) / 2) * r < ε := by
          have hmul := (lt_div_iff₀ (by positivity : 0 < M * L ^ ((N : ℝ) / 2))).mp hr_lt_δ₁
          linarith
        linarith
      have hstep := brownian_survivalProb_step_le hd hD_open hc₀_le hM (htk_pos k) hstep_cone
        (htail (htk_pos k) y) hy_le hRk_le
      rw [← hrec] at hstep
      have hih := ih hk_lt.le
      have h1c₀ : 0 ≤ 1 - c₀ := by linarith
      have hcomb : (1 - c₀) * survivalProb (stableKilledKernel d 2 D) D (tk k) y volume +
          c₀ * η / 4 ≤ (1 - c₀) * ((1 - c₀) ^ k + η / 4) + c₀ * η / 4 := by
        nlinarith
      calc survivalProb (stableKilledKernel d 2 D) D (tk (k + 1)) y volume
          ≤ (1 - c₀) * ((1 - c₀) ^ k + η / 4) + c₀ * η / 4 := hstep.trans hcomb
        _ = (1 - c₀) ^ (k + 1) + η / 4 := by rw [pow_succ']; ring
  have htN_le : tk N ≤ t := by
    have hr_pow : r ^ (2 : ℝ) ≤ t / L ^ N := by
      have h1 := Real.rpow_le_rpow hr_pos.le hr_lt_δ₂.le zero_le_two
      rwa [show δ₂ ^ (2 : ℝ) = t / L ^ N by
        simp only [δ₂, ← Real.rpow_mul (div_pos ht (pow_pos hL_pos N)).le,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]] at h1
    have hmul := (le_div_iff₀ (pow_pos hL_pos N)).mp hr_pow
    simpa only [tk, mul_comm] using hmul
  have hanti := hpD.survivalProb_antitone_time (htk_pos N) htN_le y
  have hN_bound := hind N le_rfl
  linarith

/-- For every smooth spherical domain `Ω ⊆ Sⁿ` (`d = n + 1`), every boundary point
`Q ∈ frontier (openConeOfSphere Ω)`, and every time `t > 0`, the Brownian survival probability
`survivalProb (stableKilledKernel d 2 (openConeOfSphere Ω)) (openConeOfSphere Ω) t y volume` tends
to `0` as `y → Q` within `openConeOfSphere Ω`. -/
theorem tendsto_survivalProb_openConeOfSphere_frontier {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) {Q : EuclideanSpace ℝ (Fin d)}
    (hQ : Q ∈ frontier (TauCeti.Manifold.openConeOfSphere Ω)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ survivalProb (stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω))
        (TauCeti.Manifold.openConeOfSphere Ω) t y volume)
      (𝓝[TauCeti.Manifold.openConeOfSphere Ω] Q) (𝓝 0) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1 := Fact.out
  rw [finrank_euclideanSpace_fin] at hfin
  have hd : 1 ≤ d := by omega
  have hK_open : IsOpen (TauCeti.Manifold.openConeOfSphere Ω) :=
    TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  obtain ⟨ε, hε0, hεπ, ξ, hξ, hcone_sub⟩ :=
    exists_exteriorCone_at_frontier_openConeOfSphere hΩ hQ
  exact tendsto_survivalProb_brownian_of_exteriorConeAt hd hK_open hQ hξ hε0 hεπ hcone_sub ht

end BrownianBoundarySurvival

end ProbabilityTheory

end
