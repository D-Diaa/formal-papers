/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiconvexMollifier

import PaperLib.Analysis.Convex.MollifiedSemiconvexity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integration by Parts Inequality for Nonnegative Locally Semi-Convex Functions

This module proves the Alexandrov integration by parts inequality for nonnegative locally
semi-convex functions on bounded open domains `Ω` in a finite-dimensional real inner product
space `E` equipped with an additive Haar measure `μ`:

* `Convex.setLIntegral_pos_alexandrovLaplacian_add_sq_gradient_le`: unconditionally on `ℝ≥0∞`, for
  any bounded open `Ω ⊆ E` and any locally semi-convex, `Ω`-Lipschitz, `0 ≤ u` function continuous
  on `closure Ω` and vanishing on `frontier Ω`,
  `∫⁻ x in Ω, ofReal (u x * Δ_a u x) + ∫⁻ x in Ω, ofReal (‖∇ u x‖²) ≤`
  `∫⁻ x in Ω, ofReal (-(u x * Δ_a u x))`.
* `Convex.semiconvex_ibp_ineq`: whenever `(u Δ_a u)⁻` is integrable on `Ω`, `u * Δ_a u` and
  `‖∇ u‖²` are integrable on `Ω` and `∫ x in Ω, ‖∇ u x‖² ≤ -∫ x in Ω, u x * Δ_a u x`.
* `Convex.semiconvex_ibp_ineq_quad_ball_witness`: active witnesses on `(-1, 1) ⊆ ℝ¹` demonstrating
  both exact equality for `1 - x²` and strict inequality for `max (1 - x²) (4x²(1 - x²))`.
* `Convex.semiconvex_ibp_ineq_sharpness_witness`: sharpness counterexample `|x| - 1` on `(-1, 1)`
  showing that dropping `0 ≤ u` breaks the inequality.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory
  MeasureTheory.Measure Metric Set
open scoped Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Smooth truncation ramps and gradient Lipschitz bound -/

section Helpers

private lemma norm_gradient_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L f)
    (x : E) : ‖∇ f x‖ ≤ L := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hLip

private def rampDeriv (δ t : ℝ) : ℝ := max 0 (min 1 ((t - δ) / δ))

private def ramp (δ s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, rampDeriv δ t

private lemma continuous_rampDeriv (δ : ℝ) : Continuous (rampDeriv δ) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))

private lemma rampDeriv_nonneg (δ t : ℝ) : 0 ≤ rampDeriv δ t := le_max_left _ _

private lemma rampDeriv_le_one (δ t : ℝ) : rampDeriv δ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma rampDeriv_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    rampDeriv δ t = 0 := by
  have h1 : (t - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [rampDeriv, min_eq_right (h1.trans zero_le_one), h1]

private lemma rampDeriv_eq_one_of_two_mul_le {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) :
    rampDeriv δ t = 1 := by
  have h1 : 1 ≤ (t - δ) / δ := (one_le_div hδ).2 (by linarith)
  simp [rampDeriv, min_eq_left h1]

private lemma hasDerivAt_ramp (δ s : ℝ) : HasDerivAt (ramp δ) (rampDeriv δ s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_rampDeriv δ).intervalIntegrable 0 s)
    ((continuous_rampDeriv δ).stronglyMeasurableAtFilter _ _)
    (continuous_rampDeriv δ).continuousAt

private lemma contDiff_ramp (δ : ℝ) : ContDiff ℝ 1 (ramp δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_ramp δ s).differentiableAt, ?_⟩
  have heq : deriv (ramp δ) = rampDeriv δ := funext fun s ↦ (hasDerivAt_ramp δ s).deriv
  rw [heq]
  exact continuous_rampDeriv δ

private lemma ramp_eq_zero_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ δ) : ramp δ s = 0 := by
  rw [ramp, intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
  by_cases hs0 : 0 ≤ s
  · rw [uIcc_of_le hs0] at ht
    exact rampDeriv_eq_zero_of_le hδ (ht.2.trans hs)
  · rw [uIcc_of_ge (le_of_not_ge hs0)] at ht
    exact rampDeriv_eq_zero_of_le hδ (ht.2.trans hδ.le)

private lemma ramp_nonneg {δ s : ℝ} (hs : 0 ≤ s) : 0 ≤ ramp δ s :=
  intervalIntegral.integral_nonneg hs fun t _ ↦ rampDeriv_nonneg δ t

private lemma ramp_le_self {δ s : ℝ} (hs : 0 ≤ s) : ramp δ s ≤ s := by
  have h1 : ramp δ s ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hs ((continuous_rampDeriv δ).intervalIntegrable 0 s)
      intervalIntegrable_const fun t _ ↦ rampDeriv_le_one δ t
  simpa using h1

private lemma rampDeriv_anti {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (ht : 0 ≤ t) :
    rampDeriv δ₂ t ≤ rampDeriv δ₁ t := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  have hquot : (t - δ₂) / δ₂ ≤ (t - δ₁) / δ₁ := by
    rw [sub_div, sub_div, div_self hδ₂.ne', div_self hδ₁.ne']
    gcongr
  exact max_le_max_left 0 (min_le_min_left 1 hquot)

private lemma ramp_anti {δ₁ δ₂ s : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hs : 0 ≤ s) :
    ramp δ₂ s ≤ ramp δ₁ s :=
  intervalIntegral.integral_mono_on hs ((continuous_rampDeriv δ₂).intervalIntegrable 0 s)
    ((continuous_rampDeriv δ₁).intervalIntegrable 0 s)
    fun _ ht ↦ rampDeriv_anti hδ₁ hδ₁₂ ht.1

private lemma tendsto_rampDeriv_nat {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ ↦ rampDeriv (1 / ((m : ℝ) + 1)) s) atTop
      (𝓝 (if 0 < s then (1 : ℝ) else 0)) := by
  by_cases hs0 : 0 < s
  · rw [show (if 0 < s then (1 : ℝ) else 0) = 1 by simp [hs0]]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop N) fun m hm ↦ ?_)
    have hδ : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    have hm_gt : 2 / s < (m : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hm.trans (Nat.le_succ _))
    have h2δ : 2 * (1 / ((m : ℝ) + 1)) ≤ s := by
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      calc 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) := by ring
        _ ≤ s := (div_le_iff₀ hm_pos).2 (by
            have h1 := (div_lt_iff₀ hs0).1 hm_gt; linarith)
    exact (rampDeriv_eq_one_of_two_mul_le hδ h2δ).symm
  · have hseq0 : s = 0 := le_antisymm (not_lt.1 hs0) hs
    rw [show (if 0 < s then (1 : ℝ) else 0) = 0 by simp [hs0], hseq0]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    exact (rampDeriv_eq_zero_of_le (by positivity)
      (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))).symm

private lemma tendsto_ramp_nat {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ ↦ ramp (1 / ((m : ℝ) + 1)) s) atTop (𝓝 s) := by
  have hdiff : ∀ m : ℕ, s - ramp (1 / ((m : ℝ) + 1)) s ≤ 2 * (1 / ((m : ℝ) + 1)) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hsplit : s = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by simp
    have hsub_eq : s - ramp δ s = ∫ t in (0 : ℝ)..s, (1 - rampDeriv δ t) := by
      rw [ramp]
      conv_lhs => arg 1; rw [hsplit]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_rampDeriv δ).intervalIntegrable 0 s)]
    rw [hsub_eq]
    by_cases hs2 : s ≤ 2 * δ
    · calc ∫ t in (0 : ℝ)..s, (1 - rampDeriv δ t)
          ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hs
              (intervalIntegrable_const.sub ((continuous_rampDeriv δ).intervalIntegrable 0 s))
              intervalIntegrable_const fun t _ ↦ by linarith [rampDeriv_nonneg δ t]
        _ = s := by simp
        _ ≤ 2 * δ := hs2
    · have hs2' : 2 * δ ≤ s := le_of_not_ge hs2
      have h02 : (0 : ℝ) ≤ 2 * δ := by positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_const.sub ((continuous_rampDeriv δ).intervalIntegrable 0 (2 * δ)))
        (intervalIntegrable_const.sub ((continuous_rampDeriv δ).intervalIntegrable (2 * δ) s))]
      have hpart1 : ∫ t in (0 : ℝ)..2 * δ, (1 - rampDeriv δ t) ≤ 2 * δ := by
        calc ∫ t in (0 : ℝ)..2 * δ, (1 - rampDeriv δ t)
            ≤ ∫ _ in (0 : ℝ)..2 * δ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on h02
                (intervalIntegrable_const.sub
                  ((continuous_rampDeriv δ).intervalIntegrable 0 (2 * δ)))
                intervalIntegrable_const fun t _ ↦ by linarith [rampDeriv_nonneg δ t]
          _ = 2 * δ := by simp
      have hpart2 : ∫ t in 2 * δ..s, (1 - rampDeriv δ t) = 0 := by
        rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
        rw [uIcc_of_le hs2'] at ht
        rw [rampDeriv_eq_one_of_two_mul_le hδ ht.1, sub_self]
      linarith
  have ht0 : Tendsto (fun m : ℕ ↦ s - 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat) :
      Tendsto (fun m : ℕ ↦ s - 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 (s - 2 * 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds
    (fun m ↦ by linarith [hdiff m]) (fun m ↦ ramp_le_self hs)

private lemma ramp_div_self_mul_mono_nat {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    Monotone (fun m : ℕ ↦ (ramp (1 / ((m : ℝ) + 1)) s / s) * a) := fun m n hmn ↦ by
  refine mul_le_mul_of_nonneg_right ?_ ha
  by_cases hs0 : s = 0
  · simp [hs0]
  · exact div_le_div_of_nonneg_right (ramp_anti (by positivity) (by gcongr) hs) hs

private lemma tendsto_ramp_div_self_mul_nat {s : ℝ} (hs : 0 ≤ s) {a : ℝ} :
    Tendsto (fun m : ℕ ↦ (ramp (1 / ((m : ℝ) + 1)) s / s) * a) atTop
      (𝓝 (if s = 0 then 0 else a)) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · rw [show (if s = 0 then 0 else a) = a by simp [hs0]]
    have h1 := ((tendsto_ramp_nat hs).div_const s).mul_const a
    simpa [div_self hs0] using h1

end Helpers

/-! ### 2. Main Alexandrov integration by parts inequality -/

section MainIBP

private lemma ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx']

private lemma ennreal_ofReal_add_le_of_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal b ≤ ENNReal.ofReal (a + b) + ENNReal.ofReal (-a) := by
  have hreal : max a 0 + b ≤ max (a + b) 0 + max (-a) 0 := by
    by_cases ha0 : 0 ≤ a
    · simp [max_eq_left ha0, max_eq_left (add_nonneg ha0 hb), max_eq_right (neg_nonpos.2 ha0)]
    · have ha' : a < 0 := lt_of_not_ge ha0
      by_cases hab : 0 ≤ a + b
      · simp [max_eq_right ha'.le, max_eq_left hab, max_eq_left (neg_nonneg.2 ha'.le)]
      · simp [max_eq_right ha'.le, max_eq_right (le_of_not_ge hab),
          max_eq_left (neg_nonneg.2 ha'.le)]
        linarith
  have h1 := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (le_max_right _ _) hb,
    ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)] at h1
  simpa [ofReal_max_zero] using h1

/-- **Unconditional ENNReal Alexandrov integration by parts inequality for nonnegative locally
semi-convex functions.** For any bounded open domain `Ω ⊆ E` and any `0 ≤ u` function continuous on
`closure Ω`, vanishing on `frontier Ω`, Lipschitz on `Ω`, and locally semi-convex on `Ω`,
$$\int_\Omega (u \Delta_a u)^+\, d\mu + \int_\Omega \|\nabla u\|^2\, d\mu \le
  \int_\Omega (u \Delta_a u)^-\, d\mu.$$ -/
theorem setLIntegral_pos_alexandrovLaplacian_add_sq_gradient_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u : E → ℝ} {L : ℝ≥0}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ x ∈ frontier Ω, u x = 0) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hu_lip : LipschitzOnWith L u Ω) (hu_sc : IsLocallySemiConvexOn Ω u) :
    (∫⁻ x in Ω, ENNReal.ofReal (u x * alexandrovLaplacian u x) ∂μ) +
        (∫⁻ x in Ω, ENNReal.ofReal (‖∇ u x‖ ^ 2) ∂μ) ≤
      ∫⁻ x in Ω, ENNReal.ofReal (-(u x * alexandrovLaplacian u x)) ∂μ := by
  let U : E → ℝ := Ω.indicator u
  have hU_lip : LipschitzWith L U :=
    hu_lip.lipschitzWith_indicator_of_continuousOn_closure hΩ hu_cont hu_bdry
  have hU_cont : Continuous U := hU_lip.continuous
  have hU_cpt : HasCompactSupport U :=
    HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure
      ((Function.support_subset_iff.2 fun x hx ↦
        by_contra fun h ↦ hx (indicator_of_notMem h u)).trans subset_closure)
  have hU_int : Integrable U μ := hU_cont.integrable_of_hasCompactSupport hU_cpt
  have hU_loc : LocallyIntegrable U μ := hU_int.locallyIntegrable
  have hU_eq : ∀ x ∈ Ω, U x = u x := fun x hx ↦ indicator_of_mem hx u
  have hU_nonneg : ∀ x, 0 ≤ U x := fun x ↦ by
    dsimp only [U]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]; exact hu_nonneg x hx
    · rw [indicator_of_notMem hx]
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hΩ_fin : μ Ω < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  let u_k : ℕ → E → ℝ := fun k ↦
    ((ContDiffBump.shrinking (c := (0 : E)) one_pos k).normed μ) ⋆[lsmul ℝ ℝ, μ] U
  have hu_k_cd2 : ∀ k, ContDiff ℝ 2 (u_k k) := fun k ↦
    (ContDiffBump.shrinking (c := (0 : E)) one_pos
      k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ContDiffBump.shrinking (c := (0 : E)) one_pos k).contDiff_normed hU_loc
  have hu_k_lip : ∀ k, LipschitzWith L (u_k k) := fun k ↦
    lipschitzWith_convolution_shrinking one_pos k hU_lip hU_cpt
  have hrOut_tend :
      Tendsto (fun k : ℕ ↦ (ContDiffBump.shrinking (c := (0 : E)) one_pos k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦
      (ContDiffBump.rOut_shrinking one_pos k).symm
  have hu_k_unif : TendstoUniformly u_k U atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hrOut_tend hU_lip.uniformContinuous
  have hae_alex : ∀ᵐ x ∂(μ.restrict Ω),
      DifferentiableAt ℝ u x ∧ ∃! A : E →L[ℝ] E, A.IsSymmetric ∧
        (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
          =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
    rw [ae_restrict_iff' hΩ_meas]
    exact hu_sc.ae_existsUnique_isSymmetric_isLittleO hΩ
  have hae_grad_conv : ∀ᵐ x ∂(μ.restrict Ω),
      Tendsto (fun k ↦ ∇ (u_k k) x) atTop (𝓝 (∇ u x)) := by
    filter_upwards [hae_alex, ae_restrict_mem hΩ_meas] with x hx hxΩ
    have hnh : U =ᶠ[𝓝 x] u := Eventually.mono (hΩ.mem_nhds hxΩ) hU_eq
    have hUd : DifferentiableAt ℝ U x := hx.1.congr_of_eventuallyEq hnh
    rw [← hnh.gradient_eq]
    exact tendsto_gradient_convolution_at_differentiable hU_loc one_pos hUd
  have hae_lap_conv : ∀ᵐ x ∂(μ.restrict Ω),
      Tendsto (fun k ↦ Δ (u_k k) x) atTop (𝓝 (alexandrovLaplacian u x)) := by
    filter_upwards [hae_alex, ae_restrict_mem hΩ_meas] with x hx hxΩ
    obtain ⟨_, A, ⟨hAsym, hT⟩, _⟩ := hx
    have hnh : U =ᶠ[𝓝 x] u := Eventually.mono (hΩ.mem_nhds hxΩ) hU_eq
    have hTU : (fun x' ↦ U x' - U x - ⟪∇ U x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
      have hgr : ∇ U x = ∇ u x := hnh.gradient_eq
      have hv : U x = u x := hnh.eq_of_nhds
      refine hT.congr' (hnh.mono fun z hz ↦ by simp [hz.symm, hv, hgr]) EventuallyEq.rfl
    rw [← alexandrovLaplacian_congr_nhds hnh]
    exact tendsto_laplacian_convolution_at_alexandrov hU_loc one_pos hAsym hTU
  have hae_fermat : ∀ᵐ x ∂(μ.restrict Ω), u x = 0 → ∇ u x = 0 := by
    filter_upwards [hae_alex, ae_restrict_mem hΩ_meas] with x _ hxΩ hx0
    have hmin : IsLocalMin u x := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds hxΩ) fun y hy ↦ ?_
      rw [hx0]
      exact hu_nonneg y hy
    have hfd0 : fderiv ℝ u x = 0 := hmin.fderiv_eq_zero
    rw [gradient, hfd0, map_zero]
  have hu_meas : AEStronglyMeasurable u (μ.restrict Ω) :=
    (hu_cont.mono subset_closure).aestronglyMeasurable hΩ_meas
  have hgrad_meas : AEStronglyMeasurable (fun x ↦ ‖∇ u x‖ ^ 2) (μ.restrict Ω) := by
    have hseq_meas : ∀ k, AEStronglyMeasurable (fun x ↦ ∇ (u_k k) x) (μ.restrict Ω) := fun k ↦
      ((hu_k_cd2 k).gradient_right (m := 1) le_rfl).continuous.aestronglyMeasurable
    have hgr_m : AEStronglyMeasurable (fun x ↦ ∇ u x) (μ.restrict Ω) :=
      aestronglyMeasurable_of_tendsto_ae atTop hseq_meas hae_grad_conv
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable hgr_m
  have hlap_meas : AEStronglyMeasurable (alexandrovLaplacian u) (μ.restrict Ω) :=
    hu_sc.aestronglyMeasurable_alexandrovLaplacian hΩ
  have hulap_meas : AEStronglyMeasurable (fun x ↦ u x * alexandrovLaplacian u x) (μ.restrict Ω) :=
    hu_meas.mul hlap_meas
  obtain ⟨Mu, hMu⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hu_cont
  let M0 : ℝ := max Mu 0
  have hM0_nonneg : 0 ≤ M0 := le_max_right _ _
  have hU_le_M0 : ∀ x, U x ≤ M0 := fun x ↦ by
    dsimp only [U]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact ((le_abs_self _).trans (hMu x (subset_closure hx))).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx]; exact hM0_nonneg
  have huk_bounds : ∀ k x, 0 ≤ u_k k x ∧ u_k k x ≤ M0 := fun k x ↦ by
    let b := ContDiffBump.shrinking (c := (0 : E)) one_pos k
    set ρ := b.normed μ
    obtain ⟨Cρ, hCρ⟩ :=
      b.continuous_normed.bounded_above_of_compact_support (b.hasCompactSupport_normed (μ := μ))
    have h1 : Integrable (fun z ↦ ρ z * U (x - z)) μ :=
      (hU_int.comp_sub_left x).bdd_mul (c := Cρ) b.continuous_normed.aestronglyMeasurable
        (Filter.Eventually.of_forall hCρ)
    have h2 : Integrable (fun z ↦ ρ z * M0) μ := b.integrable_normed.mul_const M0
    have hev : u_k k x = ∫ z, ρ z * U (x - z) ∂μ := by
      dsimp only [u_k, b, ρ]
      simp [convolution_def, lsmul_apply, smul_eq_mul]
    rw [hev]
    refine ⟨integral_nonneg fun z ↦ mul_nonneg (b.nonneg_normed z) (hU_nonneg _), ?_⟩
    calc ∫ z, ρ z * U (x - z) ∂μ ≤ ∫ z, ρ z * M0 ∂μ :=
          integral_mono h1 h2 fun z ↦ mul_le_mul_of_nonneg_left (hU_le_M0 _) (b.nonneg_normed z)
      _ = M0 := by rw [integral_mul_const, b.integral_normed, one_mul]
  have hstep : ∀ m : ℕ,
      (∫⁻ x in Ω, ENNReal.ofReal
          ((ramp (1 / ((m : ℝ) + 1)) (u x) / u x) *
            max (u x * alexandrovLaplacian u x) 0) ∂μ) +
        (∫⁻ x in Ω, ENNReal.ofReal
          (rampDeriv (1 / ((m : ℝ) + 1)) (u x) * ‖∇ u x‖ ^ 2) ∂μ) ≤
        ∫⁻ x in Ω, ENNReal.ofReal (-(u x * alexandrovLaplacian u x)) ∂μ := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let Kδ : Set E := {x ∈ closure Ω | δ / 2 ≤ u x}
    have hKδ_closed : IsClosed Kδ := by
      have h1 : IsClosed (closure Ω ∩ u ⁻¹' Ici (δ / 2)) :=
        hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
      simpa [Kδ, Set.inter_def, Set.mem_preimage, Set.mem_Ici] using h1
    have hKδ_cpt : IsCompact Kδ :=
      hΩb.isCompact_closure.of_isClosed_subset hKδ_closed fun _ hx ↦ hx.1
    have hKδ_Ω : Kδ ⊆ Ω := fun x hx ↦ by
      by_contra hxΩ
      have hx0 : u x = 0 := hu_bdry x ⟨hx.1, by rwa [hΩ.interior_eq]⟩
      linarith [hx.2]
    choose ry hry Cy hryΩ hsemi_y using fun y : Kδ ↦
      hu_sc.exists_ball_isSemiConvexOn hΩ (hKδ_Ω y.2)
    obtain ⟨t, ht⟩ := hKδ_cpt.elim_finite_subcover (fun y : Kδ ↦ ball y.1 (ry y / 2))
      (fun _ ↦ isOpen_ball) fun x hx ↦
        mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hry ⟨x, hx⟩))⟩
    let ε₀ : ℝ := if hne : t.Nonempty then t.inf' hne (fun y ↦ ry y / 2) else 1
    have hε₀_pos : 0 < ε₀ := by
      by_cases hne : t.Nonempty
      · simp only [ε₀, dite_eq_left_of_eq_true (eq_true hne), Finset.lt_inf'_iff]
        exact fun y _ ↦ half_pos (hry y)
      · simp [ε₀, hne]
    let Cδ : ℝ := max 0 (if hne : t.Nonempty then t.sup' hne Cy else 0)
    have hCδ_nonneg : 0 ≤ Cδ := le_max_left _ _
    let Mδ : ℝ := (Module.finrank ℝ E : ℝ) * Cδ
    have hMδ_nonneg : 0 ≤ Mδ := mul_nonneg (Nat.cast_nonneg _) hCδ_nonneg
    obtain ⟨K₁, hK₁⟩ :=
      Filter.eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hu_k_unif (δ / 2) (half_pos hδ))
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε₀)
    let K₀ : ℕ := max K₁ K₂
    have hsupp_k : ∀ k ≥ K₀, ∀ x, ramp δ (u_k k x) ≠ 0 → x ∈ Kδ := fun k hk x hnz ↦ by
      have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hdist : dist (U x) (u_k k x) < δ / 2 := hK₁ k hk1 x
      have huk_gt : δ < u_k k x := by
        by_contra hle; push Not at hle
        exact hnz (ramp_eq_zero_of_le hδ hle)
      have hUx_ge : δ / 2 < U x := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith
      have hxΩ : x ∈ Ω := by
        by_contra hxn
        have h0 : U x = 0 := indicator_of_notMem hxn u
        linarith
      rw [hU_eq x hxΩ] at hUx_ge
      exact ⟨subset_closure hxΩ, hUx_ge.le⟩
    have hlap_k : ∀ k ≥ K₀, ∀ x ∈ Kδ, -Mδ ≤ Δ (u_k k) x := fun k hk x hxK ↦ by
      have hk2 : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
      have hrad : 1 / ((k : ℝ) + 1) < ε₀ / 2 := by
        have h1 : 2 / ε₀ < (k : ℝ) + 1 :=
          lt_of_lt_of_le hK₂ (by exact_mod_cast hk2.trans (Nat.le_succ _))
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by positivity : (0 : ℝ) < 2)]
        have h2 := (div_lt_iff₀ hε₀_pos).1 h1
        linarith
      obtain ⟨y, hy_mem, hyx⟩ := mem_iUnion₂.1 (ht hxK)
      have hne : t.Nonempty := ⟨y, hy_mem⟩
      have hCy_le : Cy y ≤ Cδ := by
        have hsup : Cy y ≤ t.sup' hne Cy := Finset.le_sup' Cy hy_mem
        dsimp only [Cδ]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact hsup.trans (le_max_right _ _)
      have hsemi_Cδ : TauCeti.IsSemiConvexOn Cδ (ball y.1 (ry y)) u :=
        (hsemi_y y).mono hCy_le
      have hε_le : ε₀ ≤ ry y / 2 := by
        dsimp only [ε₀]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact Finset.inf'_le (fun z ↦ ry z / 2) hy_mem
      exact laplacian_convolution_ge_of_isSemiConvexOn one_pos k hε₀_pos hrad hyx
        (hryΩ y) hsemi_Cδ hU_eq hU_int hε_le
    have hshift_nonneg : ∀ k ≥ K₀, ∀ x, 0 ≤ ramp δ (u_k k x) * (Δ (u_k k) x + Mδ) := by
      intro k hk x
      by_cases hnz : ramp δ (u_k k x) = 0
      · simp [hnz]
      · exact mul_nonneg (ramp_nonneg (huk_bounds k x).1)
          (by linarith [hlap_k k hk x (hsupp_k k hk x hnz)])
    have hibp_k : ∀ k ≥ K₀,
        ∫ x in Ω, rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2 ∂μ =
          -∫ x in Ω, ramp δ (u_k k x) * Δ (u_k k) x ∂μ := fun k hk ↦ by
      let v : E → ℝ := fun x ↦ ramp δ (u_k k x)
      have hv_cd : ContDiff ℝ 1 v := (contDiff_ramp δ).comp ((hu_k_cd2 k).of_le (by norm_num))
      have hv_cpt : HasCompactSupport v :=
        HasCompactSupport.of_support_subset_isCompact hKδ_cpt fun x hx ↦ hsupp_k k hk x hx
      have hgrad_v : ∀ x, ∇ v x = rampDeriv δ (u_k k x) • ∇ (u_k k) x := fun x ↦ by
        have hfd1 : HasFDerivAt (u_k k) (innerSL ℝ (∇ (u_k k) x)) x :=
          ((hu_k_cd2 k).differentiable (by norm_num) x).hasGradientAt.hasFDerivAt
        have hfd_v : HasFDerivAt v
            ((rampDeriv δ (u_k k x)) • innerSL ℝ (∇ (u_k k) x)) x :=
          (hasDerivAt_ramp δ (u_k k x)).comp_hasFDerivAt x hfd1
        have hsymm : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (∇ (u_k k) x)) =
            ∇ (u_k k) x := by
          apply (InnerProductSpace.toDual ℝ E).injective
          ext w
          simp
        rw [gradient, hfd_v.fderiv, map_smul, hsymm]
      have hibp :=
        TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
          (hu_k_cd2 k) hv_cd hv_cpt
      have hlhs_zero : ∀ x ∉ Ω, ⟪∇ (u_k k) x, ∇ v x⟫_ℝ = 0 := fun x hx ↦ by
        have hv0 : v =ᶠ[𝓝 x] 0 := by
          have hcompl : Kδᶜ ∈ 𝓝 x :=
            hKδ_closed.isOpen_compl.mem_nhds fun hxK ↦ hx (hKδ_Ω hxK)
          filter_upwards [hcompl] with z hz
          by_contra hnz
          exact hz (hsupp_k k hk z hnz)
        have hgr0 : ∇ v x = 0 := by
          rw [gradient, hv0.fderiv_eq]
          simp [show (0 : E → ℝ) = fun _ ↦ 0 from rfl]
        simp [hgr0]
      have hlhs : ∫ x, ⟪∇ (u_k k) x, ∇ v x⟫_ℝ ∂μ =
          ∫ x in Ω, rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2 ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hlhs_zero]
        refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
        rw [hgrad_v x, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hrhs_zero : ∀ x ∉ Ω, v x * Δ (u_k k) x = 0 := fun x hx ↦ by
        have hvn : v x = 0 := by
          by_contra hnz
          exact hx (hKδ_Ω (hsupp_k k hk x hnz))
        simp [v, hvn]
      have hrhs : -∫ x, v x * Δ (u_k k) x ∂μ =
          -∫ x in Ω, ramp δ (u_k k x) * Δ (u_k k) x ∂μ := by
        congr 1
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hrhs_zero).symm
      rw [← hlhs, ← hrhs, hibp]
    have hgrad_lim : Tendsto
        (fun k : ℕ ↦ ∫ x in Ω, rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ x in Ω, rampDeriv δ (u x) * ‖∇ u x‖ ^ 2 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (L : ℝ) ^ 2)
        (fun k ↦ (((continuous_rampDeriv δ).comp ((hu_k_cd2 k).continuous)).mul
          (((hu_k_cd2 k).gradient_right (m := 1)
            le_rfl).continuous.norm.pow 2)).aestronglyMeasurable)
        (integrableOn_const hΩ_fin.ne) (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
      · have hnn : 0 ≤ rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2 :=
          mul_nonneg (rampDeriv_nonneg _ _) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        have h1 : rampDeriv δ (u_k k x) ≤ 1 := rampDeriv_le_one _ _
        have h2 : ‖∇ (u_k k) x‖ ≤ (L : ℝ) :=
          norm_gradient_le_of_lipschitzWith (hu_k_lip k) x
        have h2sq : ‖∇ (u_k k) x‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (∇ (u_k k) x)]) h2
        calc rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2
            ≤ 1 * ‖∇ (u_k k) x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = ‖∇ (u_k k) x‖ ^ 2 := one_mul _
          _ ≤ (L : ℝ) ^ 2 := h2sq
      · filter_upwards [hae_grad_conv, ae_restrict_mem hΩ_meas] with x hgx hxΩ
        have hpt : Tendsto (fun k ↦ u_k k x) atTop (𝓝 (U x)) :=
          hu_k_unif.tendstoUniformlyOn.tendsto_at (mem_univ x)
        rw [hU_eq x hxΩ] at hpt
        have h1 : Tendsto (fun k ↦ rampDeriv δ (u_k k x)) atTop (𝓝 (rampDeriv δ (u x))) :=
          (continuous_rampDeriv δ).continuousAt.tendsto.comp hpt
        have h2 : Tendsto (fun k ↦ ‖∇ (u_k k) x‖ ^ 2) atTop (𝓝 (‖∇ u x‖ ^ 2)) :=
          (continuous_norm.pow 2).continuousAt.tendsto.comp hgx
        exact h1.mul h2
    have hramp_lim : Tendsto
        (fun k : ℕ ↦ ∫ x in Ω, Mδ * ramp δ (u_k k x) ∂μ) atTop
        (𝓝 (∫ x in Ω, Mδ * ramp δ (u x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mδ * M0)
        (fun k ↦ (continuous_const.mul ((contDiff_ramp δ).continuous.comp
          (hu_k_cd2 k).continuous)).aestronglyMeasurable)
        (integrableOn_const hΩ_fin.ne) (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
      · have h0 : 0 ≤ ramp δ (u_k k x) := ramp_nonneg (huk_bounds k x).1
        have hle : ramp δ (u_k k x) ≤ M0 := (ramp_le_self (huk_bounds k x).1).trans
          (huk_bounds k x).2
        rw [Real.norm_of_nonneg (mul_nonneg hMδ_nonneg h0)]
        exact mul_le_mul_of_nonneg_left hle hMδ_nonneg
      · filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
        have hpt : Tendsto (fun k ↦ u_k k x) atTop (𝓝 (U x)) :=
          hu_k_unif.tendstoUniformlyOn.tendsto_at (mem_univ x)
        rw [hU_eq x hxΩ] at hpt
        exact tendsto_const_nhds.mul ((contDiff_ramp δ).continuous.continuousAt.tendsto.comp hpt)
    let A : ℝ := ∫ x in Ω, rampDeriv δ (u x) * ‖∇ u x‖ ^ 2 ∂μ
    let B : ℝ := ∫ x in Ω, Mδ * ramp δ (u x) ∂μ
    have hA_nonneg : 0 ≤ A :=
      integral_nonneg fun _ ↦ mul_nonneg (rampDeriv_nonneg _ _) (sq_nonneg _)
    have hB_nonneg : 0 ≤ B := by
      refine setIntegral_nonneg hΩ_meas fun x hxΩ ↦
        mul_nonneg hMδ_nonneg (ramp_nonneg (hu_nonneg x hxΩ))
    have hshift_eq : ∀ k ≥ K₀,
        ∫ x in Ω, ramp δ (u_k k x) * (Δ (u_k k) x + Mδ) ∂μ =
          -(∫ x in Ω, rampDeriv δ (u_k k x) * ‖∇ (u_k k) x‖ ^ 2 ∂μ) +
            ∫ x in Ω, Mδ * ramp δ (u_k k x) ∂μ := fun k hk ↦ by
      have hi1 : IntegrableOn (fun x ↦ ramp δ (u_k k x) * Δ (u_k k) x) Ω μ :=
        (((contDiff_ramp δ).continuous.comp (hu_k_cd2 k).continuous).mul
          (hu_k_cd2 k).continuous_laplacian).continuousOn.integrableOn_compact
          hΩb.isCompact_closure |>.mono_set subset_closure
      have hi2 : IntegrableOn (fun x ↦ Mδ * ramp δ (u_k k x)) Ω μ :=
        (continuous_const.mul ((contDiff_ramp δ).continuous.comp
          (hu_k_cd2 k).continuous)).continuousOn.integrableOn_compact
          hΩb.isCompact_closure |>.mono_set subset_closure
      have hfn : (fun x ↦ ramp δ (u_k k x) * (Δ (u_k k) x + Mδ)) =
          fun x ↦ ramp δ (u_k k x) * Δ (u_k k) x + Mδ * ramp δ (u_k k x) := by
        ext x; ring
      rw [hfn, integral_add hi1 hi2, hibp_k k hk]
      ring
    have hlim_shift : Tendsto
        (fun j : ℕ ↦ ∫ x in Ω, ramp δ (u_k (j + K₀) x) * (Δ (u_k (j + K₀)) x + Mδ) ∂μ)
        atTop (𝓝 (-A + B)) := by
      have heq_fn : (fun j : ℕ ↦
            ∫ x in Ω, ramp δ (u_k (j + K₀) x) * (Δ (u_k (j + K₀)) x + Mδ) ∂μ) =
          fun j : ℕ ↦
            -(∫ x in Ω, rampDeriv δ (u_k (j + K₀) x) * ‖∇ (u_k (j + K₀)) x‖ ^ 2 ∂μ) +
              ∫ x in Ω, Mδ * ramp δ (u_k (j + K₀) x) ∂μ :=
        funext fun j ↦ hshift_eq (j + K₀) (Nat.le_add_left K₀ j)
      rw [heq_fn]
      exact (hgrad_lim.comp (tendsto_add_atTop_nat K₀)).neg.add
        (hramp_lim.comp (tendsto_add_atTop_nat K₀))
    have hAB_le : 0 ≤ -A + B :=
      ge_of_tendsto hlim_shift (Eventually.of_forall fun j ↦
        integral_nonneg fun x ↦ hshift_nonneg (j + K₀) (Nat.le_add_left K₀ j) x)
    have hfatou :
        ∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)) ∂μ ≤
          ENNReal.ofReal (-A + B) := by
      let F : ℕ → E → ℝ≥0∞ :=
        fun j x ↦ ENNReal.ofReal (ramp δ (u_k (j + K₀) x) * (Δ (u_k (j + K₀)) x + Mδ))
      have hF_meas : ∀ j, AEMeasurable (F j) (μ.restrict Ω) := fun j ↦
        ((((contDiff_ramp δ).continuous.comp (hu_k_cd2 (j + K₀)).continuous).mul
          ((hu_k_cd2 (j + K₀)).continuous_laplacian.add
            continuous_const)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      have hF_pt : ∀ᵐ x ∂(μ.restrict Ω),
          Tendsto (fun j ↦ F j x) atTop
            (𝓝 (ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)))) := by
        filter_upwards [hae_lap_conv, ae_restrict_mem hΩ_meas] with x hlx hxΩ
        have hpt : Tendsto (fun k ↦ u_k k x) atTop (𝓝 (U x)) :=
          hu_k_unif.tendstoUniformlyOn.tendsto_at (mem_univ x)
        rw [hU_eq x hxΩ] at hpt
        have h1 : Tendsto (fun j ↦ ramp δ (u_k (j + K₀) x)) atTop (𝓝 (ramp δ (u x))) :=
          ((contDiff_ramp δ).continuous.continuousAt.tendsto.comp hpt).comp
            (tendsto_add_atTop_nat K₀)
        have h2 : Tendsto (fun j ↦ Δ (u_k (j + K₀)) x + Mδ) atTop
            (𝓝 (alexandrovLaplacian u x + Mδ)) :=
          (hlx.comp (tendsto_add_atTop_nat K₀)).add tendsto_const_nhds
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.mul h2)
      have hFat : ∫⁻ x in Ω, liminf (fun j ↦ F j x) atTop ∂μ ≤
          liminf (fun j ↦ ∫⁻ x in Ω, F j x ∂μ) atTop :=
        lintegral_liminf_le' hF_meas
      have hlhs_eq :
          ∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)) ∂μ =
            ∫⁻ x in Ω, liminf (fun j ↦ F j x) atTop ∂μ :=
        lintegral_congr_ae (hF_pt.mono fun _ hx ↦ hx.liminf_eq.symm)
      have hrhs_eq :
          liminf (fun j ↦ ∫⁻ x in Ω, F j x ∂μ) atTop = ENNReal.ofReal (-A + B) := by
        have hofReal_int : ∀ j,
            ∫⁻ x in Ω, F j x ∂μ =
              ENNReal.ofReal
                (∫ x in Ω, ramp δ (u_k (j + K₀) x) * (Δ (u_k (j + K₀)) x + Mδ) ∂μ) :=
          fun j ↦ by
            have hi : IntegrableOn
                (fun x ↦ ramp δ (u_k (j + K₀) x) * (Δ (u_k (j + K₀)) x + Mδ)) Ω μ :=
              (((contDiff_ramp δ).continuous.comp (hu_k_cd2 (j + K₀)).continuous).mul
                ((hu_k_cd2 (j + K₀)).continuous_laplacian.add
                  continuous_const)).continuousOn.integrableOn_compact
                hΩb.isCompact_closure |>.mono_set subset_closure
            exact (ofReal_integral_eq_lintegral_ofReal hi
              (Eventually.of_forall fun x ↦ hshift_nonneg _ (Nat.le_add_left K₀ j) x)).symm
        simp_rw [hofReal_int]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_shift).liminf_eq
      rw [hlhs_eq, ← hrhs_eq]
      exact hFat
    have hshift_split :
        (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ) +
            ENNReal.ofReal B ≤
          (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)) ∂μ) +
            ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ := by
      have hiB : IntegrableOn (fun x ↦ Mδ * ramp δ (u x)) Ω μ := by
        have hbm : AEStronglyMeasurable (fun x ↦ Mδ * ramp δ (u x)) (μ.restrict Ω) :=
          (continuous_const.mul (contDiff_ramp δ).continuous).comp_aestronglyMeasurable hu_meas
        refine (integrable_const (Mδ * M0)).mono' hbm ?_
        filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
        have h0 : 0 ≤ ramp δ (u x) := ramp_nonneg (hu_nonneg x hxΩ)
        have hu_le : u x ≤ M0 :=
          ((le_abs_self _).trans (hMu x (subset_closure hxΩ))).trans (le_max_left _ _)
        rw [Real.norm_of_nonneg (mul_nonneg hMδ_nonneg h0)]
        exact mul_le_mul_of_nonneg_left ((ramp_le_self (hu_nonneg x hxΩ)).trans hu_le) hMδ_nonneg
      have hBramp :
          ENNReal.ofReal B = ∫⁻ x in Ω, ENNReal.ofReal (Mδ * ramp δ (u x)) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hiB
          (Eventually.mono (ae_restrict_mem hΩ_meas) fun x hxΩ ↦
            mul_nonneg hMδ_nonneg (ramp_nonneg (hu_nonneg x hxΩ)))
      have hm1 : AEMeasurable
          (fun x ↦ ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x)) (μ.restrict Ω) :=
        (((contDiff_ramp δ).continuous.comp_aestronglyMeasurable hu_meas).mul
          hlap_meas).aemeasurable.ennreal_ofReal
      have hm2 : AEMeasurable
          (fun x ↦ ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)))
          (μ.restrict Ω) :=
        (((contDiff_ramp δ).continuous.comp_aestronglyMeasurable hu_meas).mul
          (hlap_meas.add aestronglyMeasurable_const)).aemeasurable.ennreal_ofReal
      rw [hBramp, ← lintegral_add_left' hm1, ← lintegral_add_left' hm2]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
      have h1 := ennreal_ofReal_add_le_of_nonneg (ramp δ (u x) * alexandrovLaplacian u x)
        (mul_nonneg hMδ_nonneg (ramp_nonneg (δ := δ) (hu_nonneg x hxΩ)))
      rwa [show ramp δ (u x) * alexandrovLaplacian u x + Mδ * ramp δ (u x) =
        ramp δ (u x) * (alexandrovLaplacian u x + Mδ) by ring] at h1
    have hcombine :
        (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ) +
            ENNReal.ofReal A ≤
          ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ := by
      have h1 :
          (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ) +
              ENNReal.ofReal A + ENNReal.ofReal B ≤
            (∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ) +
              ENNReal.ofReal B := by
        calc (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ) +
                ENNReal.ofReal A + ENNReal.ofReal B
            = (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ) +
                ENNReal.ofReal B + ENNReal.ofReal A := by ac_rfl
          _ ≤ (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)) ∂μ) +
                ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ +
                ENNReal.ofReal A := by gcongr
          _ = (∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * (alexandrovLaplacian u x + Mδ)) ∂μ) +
                ENNReal.ofReal A +
                ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ := by
              ac_rfl
          _ ≤ ENNReal.ofReal (-A + B) + ENNReal.ofReal A +
                ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ := by
              gcongr
          _ = ENNReal.ofReal B +
                ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ := by
              rw [← ENNReal.ofReal_add hAB_le hA_nonneg]; simp
          _ = _ := add_comm _ _
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
    have hA_eq : ENNReal.ofReal A =
        ∫⁻ x in Ω, ENNReal.ofReal (rampDeriv δ (u x) * ‖∇ u x‖ ^ 2) ∂μ := by
      have hiA : IntegrableOn (fun x ↦ rampDeriv δ (u x) * ‖∇ u x‖ ^ 2) Ω μ := by
        have hmA : AEStronglyMeasurable (fun x ↦ rampDeriv δ (u x) * ‖∇ u x‖ ^ 2) (μ.restrict Ω) :=
          ((continuous_rampDeriv δ).comp_aestronglyMeasurable hu_meas).mul hgrad_meas
        refine (integrable_const ((L : ℝ) ^ 2)).mono' hmA ?_
        filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
        have hnh : U =ᶠ[𝓝 x] u := Eventually.mono (hΩ.mem_nhds hxΩ) hU_eq
        have hgx : ‖∇ u x‖ ≤ (L : ℝ) := by
          rw [← hnh.gradient_eq]; exact norm_gradient_le_of_lipschitzWith hU_lip x
        have hnn : 0 ≤ rampDeriv δ (u x) * ‖∇ u x‖ ^ 2 :=
          mul_nonneg (rampDeriv_nonneg _ _) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        calc rampDeriv δ (u x) * ‖∇ u x‖ ^ 2
            ≤ 1 * ‖∇ u x‖ ^ 2 := mul_le_mul_of_nonneg_right (rampDeriv_le_one _ _) (sq_nonneg _)
          _ ≤ (L : ℝ) ^ 2 := by nlinarith [norm_nonneg (∇ u x)]
      exact ofReal_integral_eq_lintegral_ofReal hiA
        (Eventually.of_forall fun _ ↦ mul_nonneg (rampDeriv_nonneg _ _) (sq_nonneg _))
    have hlhs_pos :
        ∫⁻ x in Ω, ENNReal.ofReal
            ((ramp δ (u x) / u x) * max (u x * alexandrovLaplacian u x) 0) ∂μ ≤
          ∫⁻ x in Ω, ENNReal.ofReal (ramp δ (u x) * alexandrovLaplacian u x) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
      rw [← ofReal_max_zero (ramp δ (u x) * alexandrovLaplacian u x)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx0 : u x = 0
      · simp [hx0, ramp_eq_zero_of_le hδ (by linarith : (0 : ℝ) ≤ δ)]
      · have hratio : 0 ≤ ramp δ (u x) / u x :=
          div_nonneg (ramp_nonneg (hu_nonneg x hxΩ)) (hu_nonneg x hxΩ)
        rw [mul_max_of_nonneg _ _ hratio, mul_zero,
          show (ramp δ (u x) / u x) * (u x * alexandrovLaplacian u x) =
            ramp δ (u x) * alexandrovLaplacian u x by
            rw [← mul_assoc, div_mul_cancel₀ _ hx0]]
    have hrhs_neg :
        ∫⁻ x in Ω, ENNReal.ofReal (-(ramp δ (u x) * alexandrovLaplacian u x)) ∂μ ≤
          ∫⁻ x in Ω, ENNReal.ofReal (-(u x * alexandrovLaplacian u x)) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
      by_cases hx0 : u x = 0
      · simp [hx0, ramp_eq_zero_of_le hδ (by linarith : (0 : ℝ) ≤ δ)]
      · have hux_pos : 0 < u x := lt_of_le_of_ne (hu_nonneg x hxΩ) (Ne.symm hx0)
        have hr_le : ramp δ (u x) ≤ u x := ramp_le_self hux_pos.le
        have hr_nn : 0 ≤ ramp δ (u x) := ramp_nonneg hux_pos.le
        by_cases hlap0 : alexandrovLaplacian u x ≤ 0
        · exact ENNReal.ofReal_le_ofReal (neg_le_neg (mul_le_mul_of_nonpos_right hr_le hlap0))
        · have hlap_pos : 0 ≤ alexandrovLaplacian u x := le_of_not_ge hlap0
          have h1 : -(ramp δ (u x) * alexandrovLaplacian u x) ≤ 0 :=
            neg_nonpos.2 (mul_nonneg hr_nn hlap_pos)
          rw [ENNReal.ofReal_of_nonpos h1]
          exact bot_le
    exact (add_le_add hlhs_pos le_rfl).trans ((hA_eq ▸ hcombine).trans hrhs_neg)
  let Fpos : ℕ → E → ℝ≥0∞ := fun m x ↦
    ENNReal.ofReal ((ramp (1 / ((m : ℝ) + 1)) (u x) / u x) * max (u x * alexandrovLaplacian u x) 0)
  let Fgrad : ℕ → E → ℝ≥0∞ := fun m x ↦
    ENNReal.ofReal (rampDeriv (1 / ((m : ℝ) + 1)) (u x) * ‖∇ u x‖ ^ 2)
  have hFpos_meas : ∀ m, AEMeasurable (Fpos m) (μ.restrict Ω) := fun m ↦
    ((((((contDiff_ramp (1 / ((m : ℝ) + 1))).continuous.comp_aestronglyMeasurable
      hu_meas).aemeasurable.div hu_meas.aemeasurable).mul
        (hulap_meas.sup aestronglyMeasurable_const).aemeasurable).ennreal_ofReal))
  have hFgrad_meas : ∀ m, AEMeasurable (Fgrad m) (μ.restrict Ω) := fun m ↦
    ((((continuous_rampDeriv (1 / ((m : ℝ) + 1))).comp_aestronglyMeasurable
      hu_meas).aemeasurable.mul hgrad_meas.aemeasurable).ennreal_ofReal)
  have hFpos_mono : ∀ᵐ x ∂(μ.restrict Ω), Monotone (fun m ↦ Fpos m x) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ m n hmn
    exact ENNReal.ofReal_le_ofReal
      (ramp_div_self_mul_mono_nat (hu_nonneg x hxΩ) (le_max_right _ _) hmn)
  have hFgrad_mono : ∀ᵐ x ∂(μ.restrict Ω), Monotone (fun m ↦ Fgrad m x) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ m n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact rampDeriv_anti (by positivity) (by gcongr) (hu_nonneg x hxΩ)
  have hFpos_tend : ∀ᵐ x ∂(μ.restrict Ω),
      Tendsto (fun m ↦ Fpos m x) atTop (𝓝 (ENNReal.ofReal (u x * alexandrovLaplacian u x))) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hxΩ
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_ramp_div_self_mul_nat (hu_nonneg x hxΩ) (a := max (u x * alexandrovLaplacian u x) 0))
    dsimp only [Function.comp_def] at ht
    by_cases hx0 : u x = 0
    · simp [Fpos, hx0]
    · simpa [Fpos, hx0, ofReal_max_zero] using ht
  have hFgrad_tend : ∀ᵐ x ∂(μ.restrict Ω),
      Tendsto (fun m ↦ Fgrad m x) atTop (𝓝 (ENNReal.ofReal (‖∇ u x‖ ^ 2))) := by
    filter_upwards [hae_fermat, ae_restrict_mem hΩ_meas] with x hferm hxΩ
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_rampDeriv_nat (hu_nonneg x hxΩ)).mul_const (‖∇ u x‖ ^ 2))
    dsimp only [Function.comp_def] at ht
    by_cases hx0 : 0 < u x
    · simpa [Fgrad, hx0] using ht
    · have hux0 : u x = 0 := le_antisymm (not_lt.1 hx0) (hu_nonneg x hxΩ)
      have hgx0 : ∇ u x = 0 := hferm hux0
      simp [Fgrad, hgx0]
  have ht1 := lintegral_tendsto_of_tendsto_of_monotone hFpos_meas hFpos_mono hFpos_tend
  have ht2 := lintegral_tendsto_of_tendsto_of_monotone hFgrad_meas hFgrad_mono hFgrad_tend
  exact le_of_tendsto (ht1.add ht2) (Eventually.of_forall hstep)

/-- **Alexandrov integration by parts inequality on `ℝ` for nonnegative locally semi-convex
functions.** If `(u Δ_a u)⁻` is integrable on the bounded open domain `Ω`, then both `u * Δ_a u`
and `‖∇ u‖²` are integrable on `Ω` and
$$\int_\Omega \|\nabla u\|^2\, d\mu \le -\int_\Omega u \Delta_a u\, d\mu.$$ -/
theorem semiconvex_ibp_ineq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u : E → ℝ} {L : ℝ≥0}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ x ∈ frontier Ω, u x = 0) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hu_lip : LipschitzOnWith L u Ω) (hu_sc : IsLocallySemiConvexOn Ω u)
    (hu_neg_int : IntegrableOn (fun x ↦ max (-(u x * alexandrovLaplacian u x)) 0) Ω μ) :
    IntegrableOn (fun x ↦ u x * alexandrovLaplacian u x) Ω μ ∧
      IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ ∧
        ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ ≤ -∫ x in Ω, u x * alexandrovLaplacian u x ∂μ := by
  let U : E → ℝ := Ω.indicator u
  have hU_lip : LipschitzWith L U :=
    hu_lip.lipschitzWith_indicator_of_continuousOn_closure hΩ hu_cont hu_bdry
  have hU_cont : Continuous U := hU_lip.continuous
  have hU_cpt : HasCompactSupport U :=
    HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure
      ((Function.support_subset_iff.2 fun x hx ↦
        by_contra fun h ↦ hx (indicator_of_notMem h u)).trans subset_closure)
  have hU_int : Integrable U μ := hU_cont.integrable_of_hasCompactSupport hU_cpt
  have hU_loc : LocallyIntegrable U μ := hU_int.locallyIntegrable
  have hU_eq : ∀ x ∈ Ω, U x = u x := fun x hx ↦ indicator_of_mem hx u
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hΩ_fin : μ Ω < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  have hu_meas : AEStronglyMeasurable u (μ.restrict Ω) :=
    (hu_cont.mono subset_closure).aestronglyMeasurable hΩ_meas
  have hlap_meas : AEStronglyMeasurable (alexandrovLaplacian u) (μ.restrict Ω) :=
    hu_sc.aestronglyMeasurable_alexandrovLaplacian hΩ
  have hulap_meas : AEStronglyMeasurable (fun x ↦ u x * alexandrovLaplacian u x) (μ.restrict Ω) :=
    hu_meas.mul hlap_meas
  have hgrad_meas : AEStronglyMeasurable (fun x ↦ ‖∇ u x‖ ^ 2) (μ.restrict Ω) := by
    let u_k : ℕ → E → ℝ := fun k ↦
      ((ContDiffBump.shrinking (c := (0 : E)) one_pos k).normed μ) ⋆[lsmul ℝ ℝ, μ] U
    have hu_k_cd2 : ∀ k, ContDiff ℝ 2 (u_k k) := fun k ↦
      (ContDiffBump.shrinking (c := (0 : E)) one_pos
        k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ContDiffBump.shrinking (c := (0 : E)) one_pos k).contDiff_normed hU_loc
    have hseq_meas : ∀ k, AEStronglyMeasurable (fun x ↦ ∇ (u_k k) x) (μ.restrict Ω) := fun k ↦
      ((hu_k_cd2 k).gradient_right (m := 1) le_rfl).continuous.aestronglyMeasurable
    have hae_alex : ∀ᵐ x ∂(μ.restrict Ω), DifferentiableAt ℝ u x := by
      rw [ae_restrict_iff' hΩ_meas]
      exact (hu_sc.ae_existsUnique_isSymmetric_isLittleO (μ := μ) hΩ).mono fun _ h hx ↦ (h hx).1
    have hae_grad : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun k ↦ ∇ (u_k k) x) atTop (𝓝 (∇ u x)) := by
      filter_upwards [hae_alex, ae_restrict_mem hΩ_meas] with x hx hxΩ
      have hnh : U =ᶠ[𝓝 x] u := Eventually.mono (hΩ.mem_nhds hxΩ) hU_eq
      rw [← hnh.gradient_eq]
      exact tendsto_gradient_convolution_at_differentiable hU_loc one_pos
        (hx.congr_of_eventuallyEq hnh)
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_tendsto_ae atTop hseq_meas hae_grad)
  have hlin := setLIntegral_pos_alexandrovLaplacian_add_sq_gradient_le
    (μ := μ) hΩ hΩb hu_cont hu_bdry hu_nonneg hu_lip hu_sc
  have hneg_lt : ∫⁻ x in Ω, ENNReal.ofReal (-(u x * alexandrovLaplacian u x)) ∂μ < ⊤ := by
    have h_eq :
        ∫⁻ x in Ω, ENNReal.ofReal (-(u x * alexandrovLaplacian u x)) ∂μ =
          ∫⁻ x in Ω, ENNReal.ofReal (max (-(u x * alexandrovLaplacian u x)) 0) ∂μ :=
      lintegral_congr fun x ↦ (ofReal_max_zero _).symm
    rw [h_eq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).1
      hu_neg_int.hasFiniteIntegral
  have hpos_lt : ∫⁻ x in Ω, ENNReal.ofReal (u x * alexandrovLaplacian u x) ∂μ < ⊤ :=
    lt_of_le_of_lt (le_add_right le_rfl |>.trans hlin) hneg_lt
  have hgrad_lt : ∫⁻ x in Ω, ENNReal.ofReal (‖∇ u x‖ ^ 2) ∂μ < ⊤ :=
    lt_of_le_of_lt (le_add_left le_rfl |>.trans hlin) hneg_lt
  have hpos_int : IntegrableOn (fun x ↦ max (u x * alexandrovLaplacian u x) 0) Ω μ := by
    refine ⟨hulap_meas.sup aestronglyMeasurable_const, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ (le_max_right _ _ : (0 : ℝ) ≤ _))]
    simpa [ofReal_max_zero] using hpos_lt
  have hgrad_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ := by
    refine ⟨hgrad_meas, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hulap_int : IntegrableOn (fun x ↦ u x * alexandrovLaplacian u x) Ω μ := by
    have hsplit : (fun x ↦ u x * alexandrovLaplacian u x) =
        fun x ↦ max (u x * alexandrovLaplacian u x) 0 -
          max (-(u x * alexandrovLaplacian u x)) 0 := by
      ext x
      by_cases hx : 0 ≤ u x * alexandrovLaplacian u x
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]
      · have hx' : u x * alexandrovLaplacian u x ≤ 0 := le_of_not_ge hx
        simp [max_eq_right hx', max_eq_left (neg_nonneg.2 hx')]
    rw [hsplit]
    exact hpos_int.sub hu_neg_int
  refine ⟨hulap_int, hgrad_int, ?_⟩
  have hI_pos := ofReal_integral_eq_lintegral_ofReal hpos_int
    (Eventually.of_forall fun _ ↦ le_max_right _ _)
  have hI_grad := ofReal_integral_eq_lintegral_ofReal hgrad_int
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hI_neg := ofReal_integral_eq_lintegral_ofReal hu_neg_int
    (Eventually.of_forall fun _ ↦ le_max_right _ _)
  simp_rw [ofReal_max_zero] at hI_pos hI_neg
  rw [← hI_pos, ← hI_grad, ← hI_neg] at hlin
  have hp : 0 ≤ ∫ x in Ω, max (u x * alexandrovLaplacian u x) 0 ∂μ :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hg : 0 ≤ ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_add hp hg] at hlin
  have hle_real := (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ (le_max_right _ _ : (0 : ℝ) ≤ _))).1 hlin
  have hint_split : ∫ x in Ω, u x * alexandrovLaplacian u x ∂μ =
      ∫ x in Ω, max (u x * alexandrovLaplacian u x) 0 ∂μ -
        ∫ x in Ω, max (-(u x * alexandrovLaplacian u x)) 0 ∂μ := by
    rw [← integral_sub hpos_int hu_neg_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 ≤ u x * alexandrovLaplacian u x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]
    · have hx' : u x * alexandrovLaplacian u x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.2 hx')]
  rw [hint_split]
  linarith

end MainIBP

/-! ### 3. Non-vacuity and sharpness witnesses on `(-1, 1) ⊆ ℝ` -/

section Witnesses

private lemma ball_zero_one_real : ball (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
  ext t; simp [mem_ball, abs_lt]

private lemma real_gradient_eq_deriv {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    ∇ f x = d := by
  rw [gradient, hf.hasFDerivAt.fderiv]
  apply (InnerProductSpace.toDual ℝ ℝ).injective
  ext
  simp [mul_comm]

private lemma real_laplacian_eq_deriv2 {f g g' : ℝ → ℝ} {d₂ x : ℝ}
    (hfg : f =ᶠ[𝓝 x] g) (hg_cd : ContDiffAt ℝ 2 g x)
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' d₂ x) :
    alexandrovLaplacian f x = d₂ := by
  rw [alexandrovLaplacian_congr_nhds hfg, alexandrovLaplacian_eq_laplacian_of_contDiffAt hg_cd,
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have he_diag : ∀ i : Fin (Module.finrank ℝ ℝ),
      fderiv ℝ (fderiv ℝ g) x (stdOrthonormalBasis ℝ ℝ i) (stdOrthonormalBasis ℝ ℝ i) = d₂ := by
    intro i
    set e : ℝ := stdOrthonormalBasis ℝ ℝ i
    have he_sq : e ^ 2 = 1 := by
      have h1 := (stdOrthonormalBasis ℝ ℝ).norm_eq_one i
      rw [Real.norm_eq_abs] at h1
      nlinarith [sq_abs e]
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fderiv ℝ g) x e e = fderiv ℝ (fun y ↦ fderiv ℝ g y e) x e := by
      rw [fderiv_clm_apply hd_fd (differentiableAt_const e)]
      simp
    have hnh_e : (fun y ↦ fderiv ℝ g y e) =ᶠ[𝓝 x] fun y ↦ g' y * e :=
      hg.mono fun y hy ↦ by simp [hy.hasFDerivAt.fderiv, mul_comm]
    have h2 : HasDerivAt (fun y ↦ g' y * e) (d₂ * e) x := hg'.mul_const e
    have h3 : fderiv ℝ (fun y ↦ fderiv ℝ g y e) x e = (d₂ * e) * e := by
      rw [hnh_e.fderiv_eq, h2.hasFDerivAt.fderiv]
      simp [mul_comm]
    rw [h1, h3, mul_assoc, ← sq e, he_sq, mul_one]
  simp_rw [he_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, nsmul_eq_mul, Nat.cast_one, one_mul]

private lemma setIntegral_ball_zero_one_real (g : ℝ → ℝ) :
    ∫ x in ball (0 : ℝ) 1, g x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [ball_zero_one_real, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma intervalIntegral_split_half {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, g t = (∫ t in (-1 : ℝ)..(-1 / 2), g t) +
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), g t) + (∫ t in (1 / 2 : ℝ)..1, g t) := by
  have h12 : IntervalIntegrable g volume (-1) (1 / 2) :=
    hg.mono_set (uIcc_subset_uIcc (by simp) (by constructor <;> norm_num))
  have h23 : IntervalIntegrable g volume (1 / 2) 1 :=
    hg.mono_set (uIcc_subset_uIcc (by constructor <;> norm_num) (by simp))
  have h1a : IntervalIntegrable g volume (-1) (-1 / 2) :=
    h12.mono_set (uIcc_subset_uIcc (by simp) (by constructor <;> norm_num))
  have h1b : IntervalIntegrable g volume (-1 / 2) (1 / 2) :=
    h12.mono_set (uIcc_subset_uIcc (by constructor <;> norm_num) (by simp))
  rw [← intervalIntegral.integral_add_adjacent_intervals h12 h23,
    ← intervalIntegral.integral_add_adjacent_intervals h1a h1b]

private lemma ae_ball_zero_one_split_half :
    ∀ᵐ t ∂(volume.restrict (ball (0 : ℝ) 1)),
      t ∈ Ioo (-1 : ℝ) (-1 / 2) ∨ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∨ t ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hmem : ∀ᵐ t ∂(volume.restrict (ball (0 : ℝ) 1)), t ∈ Ioo (-1 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    rwa [← ball_zero_one_real]
  have hne1 : ∀ᵐ t ∂(volume.restrict (ball (0 : ℝ) 1)), t ≠ -1 / 2 := by
    rw [ae_iff]; simp
  have hne2 : ∀ᵐ t ∂(volume.restrict (ball (0 : ℝ) 1)), t ≠ 1 / 2 := by
    rw [ae_iff]; simp
  filter_upwards [hmem, hne1, hne2] with t ht h1ne h2ne
  rcases lt_trichotomy t (-1 / 2) with h1 | h1 | h1
  · exact Or.inl ⟨ht.1, h1⟩
  · exact (h1ne h1).elim
  · rcases lt_trichotomy t (1 / 2) with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact (h2ne h2).elim
    · exact Or.inr (Or.inr ⟨h2, ht.2⟩)

/-- **Concrete equality and strict-inequality witnesses on `(-1, 1) ⊆ ℝ`.**
On `Ω = ball (0 : ℝ) 1`, the smooth concave quadratic `u t = 1 - t²` satisfies all hypotheses of
`semiconvex_ibp_ineq` and attains exact equality
`∫ x in Ω, ‖∇ u x‖² = 8 / 3 = -∫ x in Ω, u x * Δ_a u x`,
whereas the non-`C¹` piecewise quadratic `w t = max (1 - t²) (4 t² (1 - t²))` satisfies all
hypotheses and exhibits strict slack `∫ x in Ω, ‖∇ w x‖² = 1159 / 105 < 3263 / 210 = -∫ x in Ω,
w x * Δ_a w x`. -/
theorem semiconvex_ibp_ineq_quad_ball_witness :
    let Ω : Set ℝ := ball 0 1
    let u : ℝ → ℝ := fun t ↦ 1 - t ^ 2
    let w : ℝ → ℝ := fun t ↦ max (1 - t ^ 2) (4 * t ^ 2 * (1 - t ^ 2))
    (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn u (closure Ω) ∧
        (∀ x ∈ frontier Ω, u x = 0) ∧ (∀ x ∈ Ω, 0 ≤ u x) ∧ LipschitzOnWith 2 u Ω ∧
        IsLocallySemiConvexOn Ω u ∧
        IntegrableOn (fun x ↦ max (-(u x * alexandrovLaplacian u x)) 0) Ω volume ∧
        ∫ x in Ω, ‖∇ u x‖ ^ 2 = 8 / 3 ∧
        -∫ x in Ω, u x * alexandrovLaplacian u x = 8 / 3) ∧
      (ContinuousOn w (closure Ω) ∧ (∀ x ∈ frontier Ω, w x = 0) ∧ (∀ x ∈ Ω, 0 ≤ w x) ∧
        LipschitzOnWith 8 w Ω ∧ IsLocallySemiConvexOn Ω w ∧
        IntegrableOn (fun x ↦ max (-(w x * alexandrovLaplacian w x)) 0) Ω volume ∧
        ∫ x in Ω, ‖∇ w x‖ ^ 2 = 1159 / 105 ∧
        -∫ x in Ω, w x * alexandrovLaplacian w x = 3263 / 210 ∧
        ∫ x in Ω, ‖∇ w x‖ ^ 2 < -∫ x in Ω, w x * alexandrovLaplacian w x) := by
  intro Ω u w
  have hΩ : IsOpen Ω := isOpen_ball
  have hΩb : Bornology.IsBounded Ω := isBounded_ball
  have hcl : closure Ω = Icc (-1 : ℝ) 1 := by
    dsimp only [Ω]; rw [ball_zero_one_real, closure_Ioo (by norm_num)]
  have hfr : frontier Ω = {-1, 1} := by
    dsimp only [Ω]; rw [ball_zero_one_real, frontier_Ioo (by norm_num)]
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_id.pow 2)
  have hu_deriv : ∀ t, HasDerivAt u (-2 * t) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by simp)
  have hu_deriv2 : ∀ t, HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := fun t ↦
    ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by norm_num)
  have hu_grad : ∀ t, ‖∇ u t‖ ^ 2 = 4 * t ^ 2 := fun t ↦ by
    rw [real_gradient_eq_deriv (hu_deriv t), Real.norm_eq_abs, sq_abs]; ring
  have hu_lap : ∀ t, alexandrovLaplacian u t = -2 := fun t ↦
    real_laplacian_eq_deriv2 EventuallyEq.rfl hu_cd.contDiffAt
      (Eventually.of_forall hu_deriv) (hu_deriv2 t)
  have hu_lip : LipschitzOnWith 2 u Ω := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    dsimp only [Ω] at hx hy; rw [ball_zero_one_real] at hx hy
    rw [Real.dist_eq, Real.dist_eq, show u x - u y = -(x + y) * (x - y) by dsimp only [u]; ring,
      abs_mul, abs_neg, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
      (abs_nonneg _)
  have hu_sc : IsLocallySemiConvexOn Ω u :=
    isLocallySemiConvexOn_of_contDiffOn_two hΩ hu_cd.contDiffOn
  have hu_neg_int : IntegrableOn (fun x ↦ max (-(u x * alexandrovLaplacian u x)) 0) Ω volume := by
    have hcont : ContinuousOn (fun x ↦ max (-(u x * (-2 : ℝ))) 0) (closure Ω) :=
      ((hu_cd.continuous.mul continuous_const).neg.max continuous_const).continuousOn
    refine (hcont.integrableOn_compact isCompact_closure_ball |>.mono_set subset_closure).congr_fun
      (fun x _ ↦ by simp [hu_lap x]) measurableSet_ball
  have hu_grad_int : ∫ x in Ω, ‖∇ u x‖ ^ 2 = 8 / 3 := by
    simp_rw [hu_grad]
    dsimp only [Ω]
    rw [setIntegral_ball_zero_one_real]
    have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ 4 / 3 * s ^ 3) (4 * t ^ 2) t :=
      fun t _ ↦ ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)]
    norm_num
  have hu_lap_int : -∫ x in Ω, u x * alexandrovLaplacian u x = 8 / 3 := by
    simp_rw [hu_lap]
    dsimp only [Ω]
    rw [setIntegral_ball_zero_one_real]
    have hF : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -2 * s + 2 / 3 * s ^ 3) ((1 - t ^ 2) * (-2)) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).add
        ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub (continuous_pow 2)).mul continuous_const).intervalIntegrable _ _)]
    norm_num
  let p₂ : ℝ → ℝ := fun t ↦ 4 * t ^ 2 * (1 - t ^ 2)
  have hp₂_cd : ContDiff ℝ 2 p₂ :=
    (contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.sub (contDiff_id.pow 2))
  have hp₂_deriv : ∀ t, HasDerivAt p₂ (8 * t - 16 * t ^ 3) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t))).congr_deriv
      (by norm_num; ring)
  have hp₂_deriv2 : ∀ t, HasDerivAt (fun s : ℝ ↦ 8 * s - 16 * s ^ 3) (8 - 48 * t ^ 2) t :=
    fun t ↦
      (((hasDerivAt_id t).const_mul (8 : ℝ)).sub
        ((hasDerivAt_pow 3 t).const_mul (16 : ℝ))).congr_deriv (by norm_num; ring)
  have hw_lip_p₂ : LipschitzOnWith 8 p₂ Ω := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    dsimp only [Ω] at hx hy; rw [ball_zero_one_real] at hx hy
    rw [Real.dist_eq, Real.dist_eq, show p₂ x - p₂ y = 4 * (x + y) * (1 - (x ^ 2 + y ^ 2)) *
      (x - y) by dsimp only [p₂]; ring, abs_mul, abs_mul]
    have h1 : |4 * (x + y)| ≤ 8 := abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hxsq : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
    have hysq : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 1 := ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩
    have h2 : |1 - (x ^ 2 + y ^ 2)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |4 * (x + y)| * |1 - (x ^ 2 + y ^ 2)| * |x - y|
        ≤ 8 * 1 * |x - y| := mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _ = 8 * |x - y| := by ring
  have hw_lip : LipschitzOnWith 8 w Ω := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    have h1 := (hu_lip.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num : ((2 : ℝ≥0) : ℝ) ≤ (8 : ℝ≥0)) dist_nonneg)
    have h2 := hw_lip_p₂.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h1 h2 ⊢
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp only [w]
    · have hu_le : u y ≤ max (u x) (p₂ x) + ((8 : ℝ≥0) : ℝ) * dist x y := by
        linarith [le_max_left (u x) (p₂ x)]
      have hp_le : p₂ y ≤ max (u x) (p₂ x) + ((8 : ℝ≥0) : ℝ) * dist x y := by
        linarith [le_max_right (u x) (p₂ x)]
      linarith [max_le hu_le hp_le]
    · have hu_le : u x ≤ max (u y) (p₂ y) + ((8 : ℝ≥0) : ℝ) * dist x y := by
        linarith [le_max_left (u y) (p₂ y)]
      have hp_le : p₂ x ≤ max (u y) (p₂ y) + ((8 : ℝ≥0) : ℝ) * dist x y := by
        linarith [le_max_right (u y) (p₂ y)]
      linarith [max_le hu_le hp_le]
  have hw_sc : IsLocallySemiConvexOn Ω w := by
    let g₁ : ℝ → ℝ := fun t ↦ u t + 20 * t ^ 2
    let g₂ : ℝ → ℝ := fun t ↦ p₂ t + 20 * t ^ 2
    have hg₁_d1 : Differentiable ℝ g₁ :=
      fun t ↦ ((hu_deriv t).add ((hasDerivAt_pow 2 t).const_mul 20)).differentiableAt
    have hg₁_d_eq : deriv g₁ = fun t : ℝ ↦ 38 * t := funext fun t ↦
      ((hu_deriv t).add ((hasDerivAt_pow 2 t).const_mul 20)).deriv.trans (by ring)
    have hg₁_cv : ConvexOn ℝ Ω g₁ := by
      refine convexOn_of_deriv2_nonneg' (convex_ball 0 1) hg₁_d1.differentiableOn ?_ fun t _ ↦ ?_
      · rw [hg₁_d_eq]; exact (differentiable_id.const_mul 38).differentiableOn
      · change 0 ≤ deriv (deriv g₁) t
        rw [hg₁_d_eq]
        have h : HasDerivAt (fun s : ℝ ↦ 38 * s) 38 t :=
          ((hasDerivAt_id t).const_mul (38 : ℝ)).congr_deriv (by norm_num)
        rw [h.deriv]; norm_num
    have hg₂_d1 : Differentiable ℝ g₂ := fun t ↦
      ((hp₂_deriv t).add ((hasDerivAt_pow 2 t).const_mul 20)).differentiableAt
    have hg₂_d_eq : deriv g₂ = fun t : ℝ ↦ 48 * t - 16 * t ^ 3 := funext fun t ↦
      ((hp₂_deriv t).add ((hasDerivAt_pow 2 t).const_mul 20)).deriv.trans (by ring)
    have hg₂_cv : ConvexOn ℝ Ω g₂ := by
      refine convexOn_of_deriv2_nonneg' (convex_ball 0 1) hg₂_d1.differentiableOn ?_ fun t ht ↦ ?_
      · rw [hg₂_d_eq]
        exact ((differentiable_id.const_mul 48).sub
          ((differentiable_pow 3).const_mul 16)).differentiableOn
      · change 0 ≤ deriv (deriv g₂) t
        rw [hg₂_d_eq]
        have h : HasDerivAt (fun s : ℝ ↦ 48 * s - 16 * s ^ 3) (48 - 48 * t ^ 2) t :=
          (((hasDerivAt_id t).const_mul (48 : ℝ)).sub
            ((hasDerivAt_pow 3 t).const_mul (16 : ℝ))).congr_deriv (by norm_num; ring)
        rw [h.deriv]
        rw [ball_zero_one_real] at ht
        nlinarith [ht.1, ht.2]
    have hg_cv : ConvexOn ℝ Ω (fun t ↦ w t + (40 / 2 : ℝ) * ‖t‖ ^ 2) := by
      have heq : (fun t ↦ w t + (40 / 2 : ℝ) * ‖t‖ ^ 2) = fun t ↦ max (g₁ t) (g₂ t) := by
        ext t; simp only [w, u, p₂, g₁, g₂, Real.norm_eq_abs, sq_abs, max_add_add_right]; ring_nf
      rw [heq]; exact hg₁_cv.sup hg₂_cv
    exact IsLocallySemiConvexOn.of_isSemiConvexOn
      ((TauCeti.isSemiConvexOn_iff_convexOn hΩ (convex_ball 0 1)).2 hg_cv)
  have hw_loc_u : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), w =ᶠ[𝓝 x] u := fun x hx ↦ by
    have hlt : p₂ x < u x := by
      dsimp only [p₂, u]
      have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : 4 * x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      nlinarith
    filter_upwards [(hp₂_cd.continuous.sub hu_cd.continuous).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (sub_lt_zero.mpr hlt))] with y hy
    simp only [mem_preimage, mem_Iio] at hy
    exact max_eq_left (sub_lt_zero.mp hy).le
  have hw_loc_p₂ : ∀ x ∈ Ioo (-1 : ℝ) (-1 / 2) ∪ Ioo (1 / 2 : ℝ) 1, w =ᶠ[𝓝 x] p₂ := fun x hx ↦ by
    have hlt : u x < p₂ x := by
      dsimp only [p₂, u]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : 0 < 1 - x ^ 2 := by nlinarith
        have hb : 1 < 4 * x ^ 2 := by nlinarith
        nlinarith
      · have ha : 0 < 1 - x ^ 2 := by nlinarith
        have hb : 1 < 4 * x ^ 2 := by nlinarith
        nlinarith
    filter_upwards [(hu_cd.continuous.sub hp₂_cd.continuous).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (sub_lt_zero.mpr hlt))] with y hy
    simp only [mem_preimage, mem_Iio] at hy
    exact max_eq_right (sub_lt_zero.mp hy).le
  let gw : ℝ → ℝ := fun t ↦ if |t| < 1 / 2 then 4 * t ^ 2 else (8 * t - 16 * t ^ 3) ^ 2
  let gl : ℝ → ℝ := fun t ↦ if |t| < 1 / 2 then u t * (-2) else p₂ t * (8 - 48 * t ^ 2)
  have hmid_abs : ∀ {t : ℝ}, t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) → |t| < 1 / 2 := fun ht ↦
    abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  have hgw_ae : (fun x ↦ ‖∇ w x‖ ^ 2) =ᵐ[volume.restrict Ω] gw := by
    filter_upwards [ae_ball_zero_one_split_half] with x hx
    rcases hx with hx1 | hx2 | hx3
    · have hnh := hw_loc_p₂ x (Or.inl hx1)
      have habs : ¬ |x| < 1 / 2 := by rw [not_lt, le_abs]; right; linarith [hx1.2]
      rw [hnh.gradient_eq, real_gradient_eq_deriv (hp₂_deriv x), Real.norm_eq_abs, sq_abs]
      simp only [gw, habs, ↓reduceIte]
    · have hnh := hw_loc_u x hx2
      have habs : |x| < 1 / 2 := hmid_abs hx2
      rw [hnh.gradient_eq, real_gradient_eq_deriv (hu_deriv x), Real.norm_eq_abs, sq_abs]
      simp only [gw, habs, ↓reduceIte]; ring
    · have hnh := hw_loc_p₂ x (Or.inr hx3)
      have habs : ¬ |x| < 1 / 2 := by rw [not_lt, le_abs]; left; linarith [hx3.1]
      rw [hnh.gradient_eq, real_gradient_eq_deriv (hp₂_deriv x), Real.norm_eq_abs, sq_abs]
      simp only [gw, habs, ↓reduceIte]
  have hgl_ae : (fun x ↦ w x * alexandrovLaplacian w x) =ᵐ[volume.restrict Ω] gl := by
    filter_upwards [ae_ball_zero_one_split_half] with x hx
    rcases hx with hx1 | hx2 | hx3
    · have hnh := hw_loc_p₂ x (Or.inl hx1)
      have habs : ¬ |x| < 1 / 2 := by rw [not_lt, le_abs]; right; linarith [hx1.2]
      rw [hnh.eq_of_nhds, real_laplacian_eq_deriv2 hnh hp₂_cd.contDiffAt
        (Eventually.of_forall hp₂_deriv) (hp₂_deriv2 x)]
      simp only [gl, habs, ↓reduceIte]
    · have hnh := hw_loc_u x hx2
      have habs : |x| < 1 / 2 := hmid_abs hx2
      rw [hnh.eq_of_nhds, real_laplacian_eq_deriv2 hnh hu_cd.contDiffAt
        (Eventually.of_forall hu_deriv) (hu_deriv2 x)]
      simp only [gl, habs, ↓reduceIte]
    · have hnh := hw_loc_p₂ x (Or.inr hx3)
      have habs : ¬ |x| < 1 / 2 := by rw [not_lt, le_abs]; left; linarith [hx3.1]
      rw [hnh.eq_of_nhds, real_laplacian_eq_deriv2 hnh hp₂_cd.contDiffAt
        (Eventually.of_forall hp₂_deriv) (hp₂_deriv2 x)]
      simp only [gl, habs, ↓reduceIte]
  have hgw_int : IntegrableOn gw Ω volume := by
    have hm : AEStronglyMeasurable gw (volume.restrict Ω) :=
      (Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        (measurable_const.mul (measurable_id.pow_const 2))
        (((measurable_const.mul measurable_id).sub
          (measurable_const.mul (measurable_id.pow_const 3))).pow_const 2)).aestronglyMeasurable
    refine (integrableOn_const (C := (600 : ℝ)) isBounded_ball.measure_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    rw [ball_zero_one_real] at ht
    have htabs : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    have htp3 : |t ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) htabs
    dsimp only [gw]; split_ifs <;> rw [Real.norm_eq_abs]
    · rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
    · rw [abs_sq]
      have h1 : |8 * t - 16 * t ^ 3| ≤ 24 := by
        calc |8 * t - 16 * t ^ 3| ≤ |8 * t| + |16 * t ^ 3| := abs_sub _ _
          _ = 8 * |t| + 16 * |t ^ 3| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ 24 := by linarith
      calc (8 * t - 16 * t ^ 3) ^ 2 = |8 * t - 16 * t ^ 3| ^ 2 := (sq_abs _).symm
        _ ≤ 24 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (8 * t - 16 * t ^ 3)]) h1
        _ ≤ 600 := by norm_num
  have hgl_int : IntegrableOn gl Ω volume := by
    have hm : AEStronglyMeasurable gl (volume.restrict Ω) :=
      (Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        ((measurable_const.sub (measurable_id.pow_const 2)).mul measurable_const)
        (((measurable_const.mul (measurable_id.pow_const 2)).mul
          (measurable_const.sub (measurable_id.pow_const 2))).mul
          (measurable_const.sub (measurable_const.mul
            (measurable_id.pow_const 2))))).aestronglyMeasurable
    refine (integrableOn_const (C := (200 : ℝ)) isBounded_ball.measure_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    rw [ball_zero_one_real] at ht
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
    dsimp only [gl, u, p₂]; split_ifs <;> rw [Real.norm_eq_abs]
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h1 : |4 * t ^ 2 * (1 - t ^ 2)| ≤ 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have h2 : |8 - 48 * t ^ 2| ≤ 40 := abs_le.2 ⟨by linarith, by linarith⟩
      calc |4 * t ^ 2 * (1 - t ^ 2) * (8 - 48 * t ^ 2)|
          = |4 * t ^ 2 * (1 - t ^ 2)| * |8 - 48 * t ^ 2| := abs_mul _ _
        _ ≤ 4 * 40 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ ≤ 200 := by norm_num
  have hw_neg_int : IntegrableOn (fun x ↦ max (-(w x * alexandrovLaplacian w x)) 0) Ω volume := by
    have hneg_gl : IntegrableOn (fun x ↦ max (-gl x) 0) Ω volume :=
      hgl_int.neg.sup (integrableOn_const (C := (0 : ℝ)) isBounded_ball.measure_lt_top.ne)
    exact hneg_gl.congr_fun_ae (hgl_ae.symm.mono fun _ h ↦ by simp [h])
  have hgw_ii : IntervalIntegrable gw volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ball_zero_one_real ▸ hgw_int
  have hgl_ii : IntervalIntegrable gl volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ball_zero_one_real ▸ hgl_int
  have hw_grad_int : ∫ x in Ω, ‖∇ w x‖ ^ 2 = 1159 / 105 := by
    rw [integral_congr_ae hgw_ae, setIntegral_ball_zero_one_real,
      intervalIntegral_split_half hgw_ii]
    have hpart : ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, gw t = (8 * t - 16 * t ^ 3) ^ 2) →
        ∫ t in a..b, gw t = (64 / 3 * b ^ 3 - 256 / 5 * b ^ 5 + 256 / 7 * b ^ 7) -
          (64 / 3 * a ^ 3 - 256 / 5 * a ^ 5 + 256 / 7 * a ^ 7) := fun a b hab hsub ↦ by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hsub, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab.le]
      have hF : ∀ t ∈ uIcc a b, HasDerivAt
          (fun s : ℝ ↦ 64 / 3 * s ^ 3 - 256 / 5 * s ^ 5 + 256 / 7 * s ^ 7)
          ((8 * t - 16 * t ^ 3) ^ 2) t := fun t _ ↦ by
        have h := (((hasDerivAt_pow 3 t).const_mul (64 / 3 : ℝ)).sub
          ((hasDerivAt_pow 5 t).const_mul (256 / 5 : ℝ))).add
          ((hasDerivAt_pow 7 t).const_mul (256 / 7 : ℝ))
        convert h using 1; ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((((continuous_const.mul continuous_id).sub
          (continuous_const.mul (continuous_pow 3))).pow 2).intervalIntegrable _ _)
    have hp1 := hpart (-1) (-1 / 2) (by norm_num) fun t ht ↦ by
      have hn : ¬ |t| < 1 / 2 := by rw [not_lt, le_abs]; right; linarith [ht.2]
      simp only [gw, hn, ↓reduceIte]
    have hp3 := hpart (1 / 2) 1 (by norm_num) fun t ht ↦ by
      have hn : ¬ |t| < 1 / 2 := by rw [not_lt, le_abs]; left; linarith [ht.1]
      simp only [gw, hn, ↓reduceIte]
    have hp2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2), gw t = 1 / 3 := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
          simp only [gw, hmid_abs ht, ↓reduceIte] :
          EqOn gw (fun t ↦ 4 * t ^ 2) (Ioo (-1 / 2) (1 / 2))),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hF : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ ↦ 4 / 3 * s ^ 3) (4 * t ^ 2) t := fun t _ ↦ by
        convert ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)]
      norm_num
    rw [hp1, hp2, hp3]; norm_num
  have hw_lap_int : -∫ x in Ω, w x * alexandrovLaplacian w x = 3263 / 210 := by
    rw [integral_congr_ae hgl_ae, setIntegral_ball_zero_one_real,
      intervalIntegral_split_half hgl_ii]
    have hpart : ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, gl t = p₂ t * (8 - 48 * t ^ 2)) →
        ∫ t in a..b, gl t = (32 / 3 * b ^ 3 - 224 / 5 * b ^ 5 + 192 / 7 * b ^ 7) -
          (32 / 3 * a ^ 3 - 224 / 5 * a ^ 5 + 192 / 7 * a ^ 7) := fun a b hab hsub ↦ by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hsub, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab.le]
      have hF : ∀ t ∈ uIcc a b, HasDerivAt
          (fun s : ℝ ↦ 32 / 3 * s ^ 3 - 224 / 5 * s ^ 5 + 192 / 7 * s ^ 7)
          (p₂ t * (8 - 48 * t ^ 2)) t := fun t _ ↦ by
        have h := (((hasDerivAt_pow 3 t).const_mul (32 / 3 : ℝ)).sub
          ((hasDerivAt_pow 5 t).const_mul (224 / 5 : ℝ))).add
          ((hasDerivAt_pow 7 t).const_mul (192 / 7 : ℝ))
        convert h using 1; dsimp only [p₂]; ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((hp₂_cd.continuous.mul (continuous_const.sub
          (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _)
    have hp1 := hpart (-1) (-1 / 2) (by norm_num) fun t ht ↦ by
      have hn : ¬ |t| < 1 / 2 := by rw [not_lt, le_abs]; right; linarith [ht.2]
      simp only [gl, hn, ↓reduceIte]
    have hp3 := hpart (1 / 2) 1 (by norm_num) fun t ht ↦ by
      have hn : ¬ |t| < 1 / 2 := by rw [not_lt, le_abs]; left; linarith [ht.1]
      simp only [gl, hn, ↓reduceIte]
    have hp2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2), gl t = -(11 / 6) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
          simp only [gl, hmid_abs ht, ↓reduceIte] :
          EqOn gl (fun t ↦ u t * (-2)) (Ioo (-1 / 2) (1 / 2))),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hF : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ ↦ -2 * s + 2 / 3 * s ^ 3) (u t * (-2)) t := fun t _ ↦ by
        have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).add
          ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))
        have hd_eq : (-2 : ℝ) * 1 + 2 / 3 * (3 * t ^ 2) = u t * (-2) := by
          dsimp only [u]; ring
        exact hd_eq ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((hu_cd.continuous.mul continuous_const).intervalIntegrable _ _)]
      norm_num
    rw [hp1, hp2, hp3]; norm_num
  have hu_all : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x = 0) ∧ (∀ x ∈ Ω, 0 ≤ u x) ∧ LipschitzOnWith 2 u Ω ∧
      IsLocallySemiConvexOn Ω u ∧
      IntegrableOn (fun x ↦ max (-(u x * alexandrovLaplacian u x)) 0) Ω volume ∧
      ∫ x in Ω, ‖∇ u x‖ ^ 2 = 8 / 3 ∧ -∫ x in Ω, u x * alexandrovLaplacian u x = 8 / 3 := by
    refine ⟨hΩ, hΩb, hu_cd.continuous.continuousOn, fun x hx ↦ ?_, fun x hx ↦ ?_, hu_lip,
      hu_sc, hu_neg_int, hu_grad_int, hu_lap_int⟩
    · rw [hfr] at hx; rcases hx with rfl | rfl <;> norm_num [u]
    · dsimp only [Ω] at hx; rw [ball_zero_one_real] at hx; dsimp only [u]; nlinarith [hx.1, hx.2]
  have hw_cont : ContinuousOn w (closure Ω) :=
    (hu_cd.continuous.max hp₂_cd.continuous).continuousOn
  have hw_bdry : ∀ x ∈ frontier Ω, w x = 0 := fun x hx ↦ by
    rw [hfr] at hx; rcases hx with rfl | rfl <;> norm_num [w]
  have hw_nn : ∀ x ∈ Ω, 0 ≤ w x := fun x hx ↦ le_trans (hu_all.2.2.2.2.1 x hx) (le_max_left _ _)
  exact ⟨hu_all, hw_cont, hw_bdry, hw_nn, hw_lip, hw_sc, hw_neg_int, hw_grad_int, hw_lap_int,
    by rw [hw_grad_int, hw_lap_int]; norm_num⟩

/-- **Sharpness witness on `(-1, 1) ⊆ ℝ`.**
The convex function `v t = |t| - 1` on `Ω = ball (0 : ℝ) 1` satisfies every hypothesis of
`semiconvex_ibp_ineq` except nonnegativity (`v ≤ 0` on `Ω`), and reverses the conclusion:
`∫ x in Ω, ‖∇ v x‖² = 2 > 0 = -∫ x in Ω, v x * Δ_a v x`. -/
theorem semiconvex_ibp_ineq_sharpness_witness :
    let Ω : Set ℝ := ball 0 1
    let v : ℝ → ℝ := fun t ↦ |t| - 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn v (closure Ω) ∧
      (∀ x ∈ frontier Ω, v x = 0) ∧ (∀ x ∈ Ω, v x ≤ 0) ∧ LipschitzOnWith 1 v Ω ∧
      IsLocallySemiConvexOn Ω v ∧
      IntegrableOn (fun x ↦ max (-(v x * alexandrovLaplacian v x)) 0) Ω volume ∧
      ∫ x in Ω, ‖∇ v x‖ ^ 2 = 2 ∧
      -∫ x in Ω, v x * alexandrovLaplacian v x = 0 ∧
      -∫ x in Ω, v x * alexandrovLaplacian v x < ∫ x in Ω, ‖∇ v x‖ ^ 2 := by
  intro Ω v
  have hΩ : IsOpen Ω := isOpen_ball
  have hΩb : Bornology.IsBounded Ω := isBounded_ball
  have hfr : frontier Ω = {-1, 1} := by
    dsimp only [Ω]; rw [ball_zero_one_real, frontier_Ioo (by norm_num)]
  have hv_cont : ContinuousOn v (closure Ω) :=
    (continuous_abs.sub continuous_const).continuousOn
  have hv_lip : LipschitzOnWith 1 v Ω := LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, v, sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le x y
  have hv_sc : IsLocallySemiConvexOn Ω v := by
    have hcv : ConvexOn ℝ Ω v := by
      refine ⟨convex_ball 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [v, smul_eq_mul]
      have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
        calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
          _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      linarith
    exact IsLocallySemiConvexOn.of_convexOn hcv
  have hae0 : ∀ᵐ t ∂(volume.restrict Ω), t ≠ 0 := by
    rw [ae_iff]; simp
  have hv_grad : (fun t ↦ ‖∇ v t‖ ^ 2) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae0] with t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hnh : v =ᶠ[𝓝 t] fun s ↦ -s - 1 :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by simp [v, abs_of_neg hs]
      have hd : HasDerivAt (fun s : ℝ ↦ -s - 1) (-1) t :=
        ((hasDerivAt_id t).neg.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by norm_num)
      rw [hnh.gradient_eq, real_gradient_eq_deriv hd, norm_neg, norm_one, one_pow]
    · have hnh : v =ᶠ[𝓝 t] fun s ↦ s - 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by simp [v, abs_of_pos hs]
      have hd : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by norm_num)
      rw [hnh.gradient_eq, real_gradient_eq_deriv hd, norm_one, one_pow]
  have hv_lap : (fun t ↦ v t * alexandrovLaplacian v t) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae0] with t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hnh : v =ᶠ[𝓝 t] fun s ↦ -s - 1 :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by simp [v, abs_of_neg hs]
      have hcd : ContDiff ℝ 2 (fun s : ℝ ↦ -s - 1) := contDiff_id.neg.sub contDiff_const
      have hlap := real_laplacian_eq_deriv2 hnh hcd.contDiffAt
        (Eventually.of_forall fun s ↦
          ((hasDerivAt_id s).neg.sub (hasDerivAt_const s (1 : ℝ))).congr_deriv (by norm_num))
        (hasDerivAt_const t (-1 : ℝ))
      simp [hlap]
    · have hnh : v =ᶠ[𝓝 t] fun s ↦ s - 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by simp [v, abs_of_pos hs]
      have hcd : ContDiff ℝ 2 (fun s : ℝ ↦ s - 1) := contDiff_id.sub contDiff_const
      have hlap := real_laplacian_eq_deriv2 hnh hcd.contDiffAt
        (Eventually.of_forall fun s ↦
          ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv (by norm_num))
        (hasDerivAt_const t (1 : ℝ))
      simp [hlap]
  have hv_neg_int : IntegrableOn (fun x ↦ max (-(v x * alexandrovLaplacian v x)) 0) Ω volume :=
    (integrableOn_zero (μ := volume) (s := Ω)).congr_fun_ae
      (hv_lap.symm.mono fun _ h ↦ by dsimp only at h ⊢; rw [← h]; norm_num)
  have hv_grad_int : ∫ x in Ω, ‖∇ v x‖ ^ 2 = 2 := by
    rw [integral_congr_ae hv_grad, setIntegral_ball_zero_one_real, intervalIntegral.integral_const]
    norm_num
  have hv_lap_int : -∫ x in Ω, v x * alexandrovLaplacian v x = 0 := by
    rw [integral_congr_ae hv_lap, integral_zero, neg_zero]
  refine ⟨hΩ, hΩb, hv_cont, fun x hx ↦ ?_, fun x hx ↦ ?_, hv_lip, hv_sc, hv_neg_int,
    hv_grad_int, hv_lap_int, ?_⟩
  · rw [hfr] at hx; rcases hx with rfl | rfl <;> norm_num [v]
  · dsimp only [Ω] at hx; rw [ball_zero_one_real] at hx; dsimp only [v]; linarith [abs_lt.2 hx]
  · rw [hv_grad_int, hv_lap_int]; norm_num

end Witnesses

end Convex

end
