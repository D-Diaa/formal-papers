module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BondSemigroup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Spatial Derivatives and Time Continuity of Discounted Bond Cumulants

This module formalizes, establishing
spatial derivative identities, short-time limits at `t = 0^+` under stochastic continuity,
monotonicity in the spectral parameter, and full time continuity on `ℝ≥0` of `bondPhi R P t lam`
and `bondPsi R P t lam`.

## Main declarations

* `ProbabilityTheory.deriv_bondPhi_bondPsi_eq`.
* `ProbabilityTheory.tendsto_bondPhi_bondPsi_zero`,
  `ProbabilityTheory.tendsto_deriv_bondPhi_bondPsi_zero`.
* `ProbabilityTheory.monotoneOn_bondPhi_and_add`.
* `ProbabilityTheory.continuous_bondPhi_time`, `ProbabilityTheory.continuous_bondPsi_time`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Lipschitz Estimates, Spatial Derivatives, and Short-Time Convergence -/

/-- Continuity at `0 : ℝ≥0` from right-hand convergence along `𝓝[>] 0`. -/
theorem tendsto_nhds_zero_nnreal_of_nhdsGT {α : Type*} [TopologicalSpace α]
    {f : ℝ≥0 → α} (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    Tendsto f (𝓝 0) (𝓝 (f 0)) := by
  intro U hU
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), f t ∈ U := hf hU
  rw [eventually_nhdsWithin_iff] at hmem
  refine hmem.mono fun t ht ↦ ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | hpos
  · exact mem_of_mem_nhds hU
  · exact ht hpos

/-- Elementary exponential bound `y * exp(-b * y) ≤ 1 / b` for `b > 0` and `y ≥ 0`. -/
theorem mul_exp_neg_le_inv_pos {b y : ℝ} (hb : 0 < b) (_hy : 0 ≤ y) :
    y * Real.exp (-b * y) ≤ 1 / b := by
  have hm := mul_le_mul_of_nonneg_right
    (show b * y ≤ Real.exp (b * y) by linarith [Real.add_one_le_exp (b * y)])
    (Real.exp_pos (-b * y)).le
  rw [← Real.exp_add, show b * y + -b * y = 0 by ring, Real.exp_zero, mul_assoc] at hm
  exact (le_div_iff₀' hb).mpr hm

private lemma abs_one_sub_mul_exp_neg_le_one {r : ℝ} (hr : 0 ≤ r) :
    |(1 - r) * Real.exp (-r)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total r 1 with hr1 | hr1
  · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]
    have he : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    nlinarith [Real.exp_pos (-r)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hr1)]
    have hm := mul_exp_neg_le_inv_pos zero_lt_one hr
    simp only [neg_one_mul, div_one] at hm
    nlinarith [Real.exp_pos (-r)]

private lemma abs_max_zero_sub_le (y₁ y₂ : ℝ) :
    |max 0 y₁ - max 0 y₂| ≤ |y₁ - y₂| := by
  rw [max_comm 0 y₁, max_comm 0 y₂]
  exact abs_max_sub_max_le_abs y₁ y₂ 0

private lemma abs_exp_neg_mul_max_sub_le {w y₁ y₂ : ℝ} (hw : 0 ≤ w) :
    |Real.exp (-w * max 0 y₁) - Real.exp (-w * max 0 y₂)| ≤ w * |y₁ - y₂| := by
  let f (z : ℝ) : ℝ := Real.exp (-w * z)
  have hdf : ∀ z ∈ Ici (0 : ℝ), HasDerivWithinAt f (-w * Real.exp (-w * z)) (Ici 0) z :=
    fun z _ ↦ ((((hasDerivAt_id' z).const_mul (-w)).exp).congr_deriv (by ring)).hasDerivWithinAt
  have hbd : ∀ z ∈ Ici (0 : ℝ), ‖-w * Real.exp (-w * z)‖ ≤ w := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hw, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-w * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hz])
    nlinarith [Real.exp_pos (-w * z)]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun z hz ↦ hdf z hz) hbd (convex_Ici 0) (le_max_left 0 y₂) (le_max_left 0 y₁)
  simp only [Real.norm_eq_abs, f] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le y₁ y₂) hw)

/-- Global `1`-Lipschitz bound for `y ↦ max 0 y * exp(-φ - ψ * max 0 y)` when `φ, ψ ≥ 0`. -/
theorem abs_mul_exp_neg_max_sub_le {φ ψ y₁ y₂ : ℝ} (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) :
    |max 0 y₁ * Real.exp (-φ - ψ * max 0 y₁) - max 0 y₂ * Real.exp (-φ - ψ * max 0 y₂)| ≤
      |y₁ - y₂| := by
  let f (z : ℝ) : ℝ := z * Real.exp (-φ - ψ * z)
  have hdf : ∀ z ∈ Ici (0 : ℝ),
      HasDerivWithinAt f (Real.exp (-φ) * ((1 - ψ * z) * Real.exp (-(ψ * z)))) (Ici 0) z :=
    fun z _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -φ - ψ * u) (-ψ) z :=
        (((hasDerivAt_id' z).const_mul ψ).const_sub (-φ)).congr_deriv (by ring)
      have h2 : HasDerivAt f (Real.exp (-φ) * ((1 - ψ * z) * Real.exp (-(ψ * z)))) z :=
        ((hasDerivAt_id' z).mul h1.exp).congr_deriv (by
          rw [show -φ - ψ * z = -φ + -(ψ * z) by ring, Real.exp_add]
          ring)
      exact h2.hasDerivWithinAt
  have hbd : ∀ z ∈ Ici (0 : ℝ),
      ‖Real.exp (-φ) * ((1 - ψ * z) * Real.exp (-(ψ * z)))‖ ≤ 1 := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-φ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hφ)
    have h1 := abs_one_sub_mul_exp_neg_le_one (mul_nonneg hψ (mem_Ici.mp hz))
    exact (mul_le_mul he h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun z hz ↦ hdf z hz) hbd (convex_Ici 0) (le_max_left 0 y₂) (le_max_left 0 y₁)
  simp only [Real.norm_eq_abs, one_mul, f] at hmv
  exact hmv.trans (abs_max_zero_sub_le y₁ y₂)

private lemma tendsto_integral_one_sub_exp_timeIntegral_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, |1 - Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))| ∂(P x))
      (𝓝 0) (𝓝 0) := by
  let _ := hM.isProbabilityMeasure hx
  have hadp_pos : StronglyAdapted ℱ (fun t ω ↦ max 0 (R t ω)) := fun t ↦
    (continuous_const.max continuous_id).comp_stronglyMeasurable (hM.stronglyAdapted t)
  have hrc_pos : ∀ ω, IsRightContinuous (fun t ↦ max 0 (R t ω)) := fun ω t ↦
    (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
      ((hM.isCadlag ω).isRightContinuous t)
  have hadp_I :=
    (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      hadp_pos hrc_pos).stronglyAdapted_timeIntegral
  have hdct : Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, |1 - Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))| ∂(P x))
      (𝓝 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂(P x))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦
        (continuous_abs.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub (Real.continuous_exp.comp_stronglyMeasurable
            ((hadp_I t).mono (ℱ.le t)).neg))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
        have hI : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω) :=
          intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg fun s _ ↦ le_max_left 0 _
        have h01 : 0 ≤ 1 - Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hI))
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg h01]
        linarith [Real.exp_pos (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))])
      (integrable_const 1)
      (Eventually.of_forall fun ω ↦ by
        let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ max 0 (R u ω),
          ⟨hrc_pos ω, fun u ↦ by
            obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
            exact ⟨_, (continuous_const.max continuous_id).continuousAt.tendsto.comp hl⟩⟩⟩
        have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, max 0 (R s.toNNReal ω)) :=
          intervalIntegral.continuous_primitive (fun a b ↦ yPath.intervalIntegrable a b) 0
        have hc : Continuous (fun t : ℝ≥0 ↦
            |1 - Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))|) :=
          continuous_abs.comp (continuous_const.sub (Real.continuous_exp.comp
            ((hprim.comp NNReal.continuous_coe).neg)))
        simpa using hc.tendsto 0)
  simpa only [integral_zero] using hdct

private lemma tendsto_integral_disc_lipschitz_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : 0 ≤ x) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {M L : ℝ} (hM_pos : 0 < M) (hL_pos : 0 < L)
    (hφ_bd : ∀ y, |φ y| ≤ M) (hφ_lip : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * |y₁ - y₂|) :
    Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) * φ (R t ω) ∂(P x))
      (𝓝 0) (𝓝 (φ x)) := by
  let _ := hM.isProbabilityMeasure hx
  let f (t : ℝ≥0) : ℝ :=
    ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) * φ (R t ω) ∂(P x)
  have hf0 : f 0 = φ x := by
    have hae : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), R s.toNNReal ω)) *
        φ (R 0 ω)) =ᵐ[P x] fun _ ↦ φ x :=
      (hM.ae_init hx).mono fun ω hω ↦ by
        dsimp only
        rw [NNReal.coe_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul, hω]
    dsimp only [f]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  change Tendsto f (𝓝 0) (𝓝 (φ x))
  rw [← hf0]
  refine tendsto_nhds_zero_nnreal_of_nhdsGT ?_
  rw [hf0, Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := η / (4 * L)
  have hε_pos : 0 < ε := div_pos hη (by positivity)
  have hI_lim := (tendsto_integral_one_sub_exp_timeIntegral_zero hM hx).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hI_ev := Metric.tendsto_nhds.mp hI_lim (η / (4 * M)) (div_pos hη (by positivity))
  have hp_lim : Tendsto (fun t : ℝ≥0 ↦ (P x).real {ω : Ω | ε < |R t ω - x|})
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hstoch hx hε_pos)
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp.congr fun t ↦ rfl
  have hp_ev := Metric.tendsto_nhds.mp hp_lim (η / (8 * M)) (div_pos hη (by positivity))
  filter_upwards [hI_ev, hp_ev] with t ht_I ht_p
  have hR_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  let E_bad : Set Ω := {ω : Ω | ε < |R t ω - x|}
  have hE_m : MeasurableSet E_bad :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hR_m.sub measurable_const))
  let W_t (ω : Ω) : ℝ := Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))
  have hadp_pos : StronglyAdapted ℱ (fun u ω ↦ max 0 (R u ω)) := fun u ↦
    (continuous_const.max continuous_id).comp_stronglyMeasurable (hM.stronglyAdapted u)
  have hrc_pos : ∀ ω, IsRightContinuous (fun u ↦ max 0 (R u ω)) := fun ω u ↦
    (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
      ((hM.isCadlag ω).isRightContinuous u)
  have hadp_Im :=
    (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      hadp_pos hrc_pos).stronglyAdapted_timeIntegral
  have hW_sm : StronglyMeasurable W_t :=
    Real.continuous_exp.comp_stronglyMeasurable ((hadp_Im t).mono (ℱ.le t)).neg
  have hf_eq : f t - φ x = ∫ ω, (W_t ω * φ (R t ω) - φ x) ∂(P x) := by
    have hint1 : Integrable (fun ω ↦ W_t ω * φ (R t ω)) (P x) :=
      Integrable.of_bound (hW_sm.mul (hφ_cont.comp_stronglyMeasurable
        ((hM.stronglyAdapted t).mono (ℱ.le t)))).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by
          dsimp only [W_t]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
                fun s _ ↦ le_max_left 0 _))
          exact (mul_le_mul he1 (hφ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
    have hc_ae : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) * φ (R t ω))
        =ᵐ[P x] fun ω ↦ W_t ω * φ (R t ω) :=
      (hM.ae_nonneg hx).mono fun ω hω ↦ by
        dsimp only [W_t]
        have hI : (∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)) =
            ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω :=
          intervalIntegral.integral_congr fun s _ ↦ max_eq_right (hω s.toNNReal)
        rw [hI]
    dsimp only [f]
    rw [integral_congr_ae hc_ae, integral_sub hint1 (integrable_const (φ x)),
      integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, hf_eq]
  have hint1 : Integrable (fun ω ↦ M * |1 - W_t ω|) (P x) :=
    Integrable.of_bound
      ((continuous_abs.comp_stronglyMeasurable
        (stronglyMeasurable_const.sub hW_sm)).const_mul M).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by
        have he1 : W_t ω ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
            fun s _ ↦ le_max_left 0 _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hM_pos, abs_abs,
          abs_of_nonneg (sub_nonneg.mpr he1)]
        nlinarith [Real.exp_pos (-(∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)))])
  have hint_ind : Integrable (E_bad.indicator (1 : Ω → ℝ)) (P x) :=
    (integrable_const (1 : ℝ)).indicator hE_m
  have hint3 : Integrable (fun ω ↦ 2 * M * E_bad.indicator 1 ω) (P x) :=
    hint_ind.const_mul (2 * M)
  have hint2 : Integrable (fun ω ↦ L * ε + 2 * M * E_bad.indicator 1 ω) (P x) :=
    (integrable_const (L * ε)).add hint3
  have hnorm_int : |∫ ω, (W_t ω * φ (R t ω) - φ x) ∂(P x)| ≤
      ∫ ω, (M * |1 - W_t ω| + (L * ε + 2 * M * E_bad.indicator 1 ω)) ∂(P x) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hintL : Integrable (fun ω ↦ |W_t ω * φ (R t ω) - φ x|) (P x) :=
      Integrable.of_bound
        (continuous_abs.comp_stronglyMeasurable
          ((hW_sm.mul (hφ_cont.comp_stronglyMeasurable
            ((hM.stronglyAdapted t).mono (ℱ.le t)))).sub
            stronglyMeasurable_const)).aestronglyMeasurable (2 * M)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have he1 : W_t ω ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
              fun s _ ↦ le_max_left 0 _))
          have h1 : |W_t ω * φ (R t ω)| ≤ M := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul he1 (hφ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
          have htri := norm_sub_le (W_t ω * φ (R t ω)) (φ x)
          simp only [Real.norm_eq_abs] at htri
          linarith [hφ_bd x])
    refine integral_mono hintL (hint1.add hint2) fun ω ↦ ?_
    have hsplit : W_t ω * φ (R t ω) - φ x =
        -(1 - W_t ω) * φ (R t ω) + (φ (R t ω) - φ x) := by ring
    have htri := norm_add_le (-(1 - W_t ω) * φ (R t ω)) (φ (R t ω) - φ x)
    simp only [Real.norm_eq_abs] at htri
    rw [hsplit]
    refine htri.trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_bd _) (abs_nonneg _)
    · by_cases hmem : ω ∈ E_bad
      · rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
        have htri2 := norm_sub_le (φ (R t ω)) (φ x)
        simp only [Real.norm_eq_abs] at htri2
        linarith [hφ_bd (R t ω), hφ_bd x, mul_pos hL_pos hε_pos]
      · rw [indicator_of_notMem hmem, mul_zero, add_zero]
        have hle : |R t ω - x| ≤ ε := not_lt.mp hmem
        exact (hφ_lip (R t ω) x).trans (mul_le_mul_of_nonneg_left hle hL_pos.le)
  have hrhs_eval : ∫ ω, (M * |1 - W_t ω| + (L * ε + 2 * M * E_bad.indicator 1 ω)) ∂(P x) =
      M * (∫ ω, |1 - W_t ω| ∂(P x)) + L * ε + 2 * M * (P x).real E_bad := by
    rw [integral_add hint1 hint2, integral_const_mul,
      integral_add (integrable_const (L * ε)) hint3,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator_one hE_m]
    ring
  rw [Real.dist_eq, sub_zero] at ht_I ht_p
  have hI_lt : M * ∫ ω, |1 - W_t ω| ∂(P x) < η / 4 := by
    have h1 := (le_abs_self _).trans_lt ht_I
    have h2 := mul_lt_mul_of_pos_left h1 hM_pos
    have hc : M * (η / (4 * M)) = η / 4 := by
      field_simp [hM_pos.ne']
    rwa [hc] at h2
  have hp_lt : 2 * M * (P x).real E_bad < η / 4 := by
    have h1 := (le_abs_self _).trans_lt ht_p
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 2 * M by positivity)
    have hc : 2 * M * (η / (8 * M)) = η / 4 := by
      field_simp [hM_pos.ne']
      ring
    rwa [hc] at h2
  have hε_eq : L * ε = η / 4 := by
    dsimp only [ε]
    field_simp [hL_pos.ne']
  linarith [hnorm_int.trans_eq hrhs_eval]

/-- Spatial derivative formulas for `bondPhi R P t` and `bondPsi R P t` on `(0, ∞)`. -/
theorem deriv_bondPhi_bondPsi_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    deriv (bondPhi R P t) lam = Real.exp (bondPhi R P t lam) *
      (∫ ω, R t ω * Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P 0)) ∧
    deriv (bondPhi R P t) lam + deriv (bondPsi R P t) lam =
      Real.exp (bondPhi R P t lam + bondPsi R P t lam) *
        (∫ ω, R t ω * Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω)
          ∂(P 1)) := by
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hdiff_x : ∀ (x : ℝ), 0 ≤ x →
      deriv (bondPhi R P t) lam + deriv (bondPsi R P t) lam * x =
        Real.exp (bondPhi R P t lam + bondPsi R P t lam * x) *
          ∫ ω, R t ω * Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω)
            ∂(P x) := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    let F (v : ℝ) (ω : Ω) : ℝ :=
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - v * R t ω)
    let F' (v : ℝ) (ω : Ω) : ℝ := -R t ω * F v ω
    have hF_sm : ∀ v : ℝ, StronglyMeasurable (F v) := fun v ↦
      Real.continuous_exp.comp_stronglyMeasurable
        (((hadp_I t).mono (ℱ.le t)).neg.sub (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul v))
    have hF0_int : Integrable (F lam) (P x) :=
      Integrable.of_bound (hF_sm lam).aestronglyMeasurable 1
        ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only [F]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
            fun s _ ↦ hω s.toNNReal
          linarith [mul_nonneg hlam.le (hω t)])
    have hF'_sm : AEStronglyMeasurable (F' lam) (P x) :=
      ((((hM.stronglyAdapted t).mono (ℱ.le t)).neg).mul (hF_sm lam)).aestronglyMeasurable
    have hs_nhds : Ioi (lam / 2) ∈ 𝓝 lam := Ioi_mem_nhds (half_lt_self hlam)
    have h_bound : ∀ᵐ ω ∂(P x), ∀ v ∈ Ioi (lam / 2), ‖F' v ω‖ ≤ 2 / lam :=
      (hM.ae_nonneg hx).mono fun ω hω v hv ↦ by
        dsimp only [F', F]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hω t),
          abs_of_pos (Real.exp_pos _)]
        have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
          fun s _ ↦ hω s.toNNReal
        have hle_e : Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - v * R t ω) ≤
            Real.exp (-(lam / 2) * R t ω) :=
          Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hv, hω t])
        exact (mul_le_mul_of_nonneg_left hle_e (hω t)).trans
          ((mul_exp_neg_le_inv_pos (half_pos hlam) (hω t)).trans_eq
            (by field_simp [hlam.ne']))
    have h_diff : ∀ᵐ ω ∂(P x), ∀ v ∈ Ioi (lam / 2), HasDerivAt (F · ω) (F' v ω) v :=
      Eventually.of_forall fun ω v _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
            u * R t ω) (-R t ω) v :=
          (((hasDerivAt_id' v).mul_const (R t ω)).const_sub _).congr_deriv (by ring)
        exact h1.exp.congr_deriv (by
          dsimp only [F', F]
          ring)
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun v ↦ (hF_sm v).aestronglyMeasurable) hF0_int hF'_sm
      h_bound (integrable_const (2 / lam)) h_diff).2
    have hd_rhs : HasDerivAt (fun v : ℝ ↦ Real.exp (-bondPhi R P t v - bondPsi R P t v * x))
        ((-deriv (bondPhi R P t) lam - deriv (bondPsi R P t) lam * x) *
          Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x)) lam := by
      have hp1 := (analyticOnNhd_bondPhi hM t lam hlam).differentiableAt.hasDerivAt
      have hp2 := (analyticOnNhd_bondPsi hM t lam hlam).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun v : ℝ ↦ -bondPhi R P t v - bondPsi R P t v * x)
          (-deriv (bondPhi R P t) lam - deriv (bondPsi R P t) lam * x) lam :=
        hp1.neg.sub (hp2.mul_const x)
      exact hlin.exp.congr_deriv (by ring)
    have hev : (fun v : ℝ ↦ ∫ ω, F v ω ∂(P x)) =ᶠ[𝓝 lam]
        fun v ↦ Real.exp (-bondPhi R P t v - bondPsi R P t v * x) := by
      filter_upwards [Ioi_mem_nhds hlam] with v hv
      exact integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t (mem_Ioi.mp hv).le
    have heq := (hd_int.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have hint_neg : ∫ ω, F' lam ω ∂(P x) =
        -∫ ω, R t ω * F lam ω ∂(P x) := by
      have hc : F' lam = fun ω ↦ -(R t ω * F lam ω) := by
        funext ω
        dsimp only [F']
        ring
      rw [hc, integral_neg]
    rw [hint_neg] at heq
    have hmul := congrArg (fun z ↦ -Real.exp (bondPhi R P t lam + bondPsi R P t lam * x) * z) heq
    have hexp_cancel : Real.exp (bondPhi R P t lam + bondPsi R P t lam * x) *
        Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero
      ring
    have hrhs_simp : -Real.exp (bondPhi R P t lam + bondPsi R P t lam * x) *
        ((-deriv (bondPhi R P t) lam - deriv (bondPsi R P t) lam * x) *
          Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x)) =
        deriv (bondPhi R P t) lam + deriv (bondPsi R P t) lam * x := by
      linear_combination (deriv (bondPhi R P t) lam + deriv (bondPsi R P t) lam * x) * hexp_cancel
    linarith [hmul, hrhs_simp]
  have h0 := hdiff_x 0 le_rfl
  have h1 := hdiff_x 1 zero_le_one
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  exact ⟨h0, h1⟩

/-- Short-time convergence `bondPhi R P t lam → 0` and `bondPsi R P t lam → lam` as `t → 0`. -/
theorem tendsto_bondPhi_bondPsi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t : ℝ≥0 ↦ bondPhi R P t lam) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 ↦ bondPsi R P t lam) (𝓝 0) (𝓝 lam) := by
  let φ_w (y : ℝ) : ℝ := Real.exp (-lam * max 0 y)
  have hφ_cont : Continuous φ_w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id))
  have hφ_bd : ∀ y, |φ_w y| ≤ 1 := fun y ↦ by
    dsimp only [φ_w]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (le_max_left 0 y)
  have hφ_lip : ∀ y₁ y₂, |φ_w y₁ - φ_w y₂| ≤ (lam + 1) * |y₁ - y₂| := fun y₁ y₂ ↦
    (abs_exp_neg_mul_max_sub_le hlam).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hexp_lim : ∀ (x : ℝ), 0 ≤ x →
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x))
        (𝓝 0) (𝓝 (Real.exp (-lam * x))) := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    have hlim := tendsto_integral_disc_lipschitz_zero hM hstoch hx hφ_cont
      zero_lt_one (by linarith) hφ_bd hφ_lip
    have hφx : φ_w x = Real.exp (-lam * x) := by
      dsimp only [φ_w]
      rw [max_eq_right hx]
    rw [hφx] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [← integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hlam]
    refine integral_congr_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
    dsimp only [φ_w]
    rw [max_eq_right (hω t), ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h0 := hexp_lim 0 le_rfl
  simp only [mul_zero, sub_zero, Real.exp_zero] at h0
  have hphi_lim : Tendsto (fun t : ℝ≥0 ↦ bondPhi R P t lam) (𝓝 0) (𝓝 0) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp h0).neg
    rw [Real.log_one, neg_zero] at hlog
    refine hlog.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_exp, neg_neg]
  have h1 := hexp_lim 1 zero_le_one
  simp only [mul_one] at h1
  have hsum_lim : Tendsto (fun t : ℝ≥0 ↦ bondPhi R P t lam + bondPsi R P t lam) (𝓝 0) (𝓝 lam) := by
    have hlog := ((Real.continuousAt_log (Real.exp_pos (-lam)).ne').tendsto.comp h1).neg
    rw [Real.log_exp, neg_neg] at hlog
    refine hlog.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_exp]
    ring
  have hpsi_lim : Tendsto (fun t : ℝ≥0 ↦ bondPsi R P t lam) (𝓝 0) (𝓝 lam) := by
    simpa using (hsum_lim.sub hphi_lim).congr fun t ↦ by ring
  exact ⟨hphi_lim, hpsi_lim⟩

/-- Short-time convergence `deriv (bondPhi R P t) lam → 0` and `deriv (bondPsi R P t) lam → 1`
as `t → 0` for `lam > 0`. -/
theorem tendsto_deriv_bondPhi_bondPsi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦ deriv (bondPhi R P t) lam) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 ↦ deriv (bondPsi R P t) lam) (𝓝 0) (𝓝 1) := by
  obtain ⟨hphi_lim, hpsi_lim⟩ :=
    tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hlam.le
  let q_w (y : ℝ) : ℝ := max 0 y * Real.exp (-lam * max 0 y)
  have hq_cont : Continuous q_w :=
    (continuous_const.max continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.max continuous_id)))
  have hq_bd : ∀ y, |q_w y| ≤ 1 / lam + 1 := fun y ↦ by
    dsimp only [q_w]
    rw [abs_mul, abs_of_nonneg (le_max_left 0 y), abs_of_pos (Real.exp_pos _)]
    have h1 := mul_exp_neg_le_inv_pos hlam (le_max_left 0 y)
    linarith
  have hq_lip : ∀ y₁ y₂, |q_w y₁ - q_w y₂| ≤ 1 * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h1 := abs_mul_exp_neg_max_sub_le (φ := 0) (ψ := lam) le_rfl hlam.le (y₁ := y₁) (y₂ := y₂)
    simpa [q_w] using h1
  have hint_lim : ∀ (x : ℝ), 0 ≤ x →
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, R t ω *
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x))
        (𝓝 0) (𝓝 (x * Real.exp (-lam * x))) := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    have hlim := tendsto_integral_disc_lipschitz_zero hM hstoch hx hq_cont
      (by positivity) zero_lt_one hq_bd hq_lip
    have hqx : q_w x = x * Real.exp (-lam * x) := by
      dsimp only [q_w]
      rw [max_eq_right hx]
    rw [hqx] at hlim
    refine hlim.congr fun t ↦ integral_congr_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
    dsimp only [q_w]
    rw [max_eq_right (hω t), ← mul_left_comm, ← Real.exp_add]
    exact congrArg (fun z ↦ R t ω * Real.exp z) (by ring)
  have hd_phi : Tendsto (fun t : ℝ≥0 ↦ deriv (bondPhi R P t) lam) (𝓝 0) (𝓝 0) := by
    have hm := (Real.continuous_exp.continuousAt.tendsto.comp hphi_lim).mul (hint_lim 0 le_rfl)
    simp only [Real.exp_zero, zero_mul, mul_zero] at hm
    exact hm.congr fun t ↦ (deriv_bondPhi_bondPsi_eq hM hA_c1 hB_c1 hA0 hB0 hmart t hlam).1.symm
  have hd_sum : Tendsto (fun t : ℝ≥0 ↦ deriv (bondPhi R P t) lam + deriv (bondPsi R P t) lam)
      (𝓝 0) (𝓝 1) := by
    have hm := (Real.continuous_exp.continuousAt.tendsto.comp (hphi_lim.add hpsi_lim)).mul
      (hint_lim 1 zero_le_one)
    have hone : Real.exp (0 + lam) * (1 * Real.exp (-lam * 1)) = 1 := by
      rw [zero_add, mul_one, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hone] at hm
    exact hm.congr fun t ↦ (deriv_bondPhi_bondPsi_eq hM hA_c1 hB_c1 hA0 hB0 hmart t hlam).2.symm
  have hd_psi : Tendsto (fun t : ℝ≥0 ↦ deriv (bondPsi R P t) lam) (𝓝 0) (𝓝 1) := by
    simpa using (hd_sum.sub hd_phi).congr fun t ↦ by ring
  exact ⟨hd_phi, hd_psi⟩

/-! ### 2. Monotonicity and Time Continuity of `bondPhi` and `bondPsi` -/

/-- Monotonicity of `bondPhi R P t` and `bondPhi R P t + bondPsi R P t` on `[0, ∞)`. -/
theorem monotoneOn_bondPhi_and_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) :
    MonotoneOn (bondPhi R P t) (Ici 0) ∧
    MonotoneOn (fun v ↦ bondPhi R P t v + bondPsi R P t v) (Ici 0) := by
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hmono_x : ∀ (x : ℝ), 0 ≤ x →
      MonotoneOn (fun v ↦ bondPhi R P t v + bondPsi R P t v * x) (Ici 0) :=
    fun x hx v₁ hv₁ v₂ hv₂ hle ↦ by
      let _ := hM.isProbabilityMeasure hx
      have hid1 := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hv₁
      have hid2 := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hv₂
      have hint : ∀ {v : ℝ}, 0 ≤ v → Integrable
          (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - v * R t ω)) (P x) :=
        fun {v} hv ↦ Integrable.of_bound
          (Real.continuous_exp.comp_stronglyMeasurable
            (((hadp_I t).mono (ℱ.le t)).neg.sub
              (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul v))).aestronglyMeasurable 1
          ((hM.ae_nonneg hx).mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
              fun s _ ↦ hω s.toNNReal
            linarith [mul_nonneg hv (hω t)])
      have hle_int : Real.exp (-bondPhi R P t v₂ - bondPsi R P t v₂ * x) ≤
          Real.exp (-bondPhi R P t v₁ - bondPsi R P t v₁ * x) := by
        rw [← hid2, ← hid1]
        exact integral_mono_ae (hint hv₂) (hint hv₁) ((hM.ae_nonneg hx).mono fun ω hω ↦
          Real.exp_le_exp.mpr (by nlinarith [hω t]))
      linarith [Real.exp_le_exp.mp hle_int]
  refine ⟨?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ hle
    simpa using hmono_x 0 le_rfl hv₁ hv₂ hle
  · intro v₁ hv₁ v₂ hv₂ hle
    simpa using hmono_x 1 zero_le_one hv₁ hv₂ hle

private lemma exists_tendsto_nhdsLT_bondPhi_bondPsi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∃ L_φ ≥ 0, Tendsto (fun s : ℝ≥0 ↦ bondPhi R P s lam) (𝓝[<] t₀) (𝓝 L_φ)) ∧
    (∃ L_ψ ≥ 0, Tendsto (fun s : ℝ≥0 ↦ bondPsi R P s lam) (𝓝[<] t₀) (𝓝 L_ψ)) := by
  have hexp_lt : ∀ (x : ℝ), 0 ≤ x →
      ∃ c > 0, Tendsto (fun s : ℝ≥0 ↦ Real.exp (-bondPhi R P s lam - bondPsi R P s lam * x))
        (𝓝[<] t₀) (𝓝 c) := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    let s_seq (n : ℕ) : ℝ≥0 := t₀ - 1 / ((n : ℝ≥0) + 1)
    have hs_lt : ∀ᶠ n : ℕ in atTop, s_seq n ∈ Iio t₀ := by
      obtain ⟨N, _⟩ := exists_nat_gt (1 / (t₀ : ℝ))
      filter_upwards [Filter.eventually_ge_atTop N] with n _
      dsimp only [s_seq, mem_Iio]
      have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
      exact tsub_lt_self ht₀ hpos
    have hs_lim : Tendsto s_seq atTop (𝓝[<] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s_seq ?_ hs_lt
      rw [← NNReal.tendsto_coe]
      have h1 : Tendsto (fun n : ℕ ↦ (t₀ : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t₀ : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (t₀ : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      refine h1.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t₀ : ℝ))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hlt_t : 1 / ((n : ℝ) + 1) < (t₀ : ℝ) := by
        rw [div_lt_iff₀ (Nat.cast_add_one_pos n)]
        have hstep : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
        have h2 := mul_lt_mul_of_pos_left (hN.trans_le hstep) (NNReal.coe_pos.mpr ht₀)
        rwa [mul_one_div_cancel (NNReal.coe_pos.mpr ht₀).ne'] at h2
      have hle_nn : (1 / ((n : ℝ≥0) + 1) : ℝ≥0) ≤ t₀ := by
        rw [← NNReal.coe_le_coe]
        exact_mod_cast hlt_t.le
      dsimp only [Function.comp_apply, s_seq]
      rw [NNReal.coe_sub hle_nn]
      push_cast
      rfl
    let l_fn (ω : Ω) : ℝ := limUnder atTop (fun n : ℕ ↦ max 0 (R (s_seq n) ω))
    have hl_meas : Measurable l_fn :=
      measurable_of_tendsto_metrizable (fun n ↦
        ((continuous_const (y := (0 : ℝ))).max continuous_id).measurable.comp
          (((hM.stronglyAdapted (s_seq n)).mono (ℱ.le _)).measurable))
        (tendsto_pi_nhds.mpr fun ω ↦ by
          obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT t₀
          have hm : Tendsto (fun n : ℕ ↦ max 0 (R (s_seq n) ω)) atTop (𝓝 (max 0 l)) :=
            (((continuous_const.max continuous_id).continuousAt.tendsto.comp hl).comp hs_lim)
              |>.congr fun _ ↦ rfl
          have heq_l : l_fn ω = max 0 l := hm.limUnder_eq
          exact heq_l ▸ hm)
    have hl_lim : ∀ ω : Ω, Tendsto (fun s : ℝ≥0 ↦ max 0 (R s ω)) (𝓝[<] t₀) (𝓝 (l_fn ω)) :=
      fun ω ↦ by
        obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT t₀
        have hm : Tendsto (fun s : ℝ≥0 ↦ max 0 (R s ω)) (𝓝[<] t₀) (𝓝 (max 0 l)) :=
          ((continuous_const.max continuous_id).continuousAt.tendsto.comp hl).congr fun _ ↦ rfl
        have hseq : Tendsto (fun n : ℕ ↦ max 0 (R (s_seq n) ω)) atTop (𝓝 (max 0 l)) :=
          (hm.comp hs_lim).congr fun _ ↦ rfl
        dsimp only [l_fn]
        rwa [hseq.limUnder_eq]
    let g_lim (ω : Ω) : ℝ :=
      Real.exp (-(∫ r in (0 : ℝ)..(t₀ : ℝ), max 0 (R r.toNNReal ω)) - lam * l_fn ω)
    have hadp_pos : StronglyAdapted ℱ (fun u ω ↦ max 0 (R u ω)) := fun u ↦
      (continuous_const.max continuous_id).comp_stronglyMeasurable (hM.stronglyAdapted u)
    have hrc_pos : ∀ ω, IsRightContinuous (fun u ↦ max 0 (R u ω)) := fun ω u ↦
      (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
        ((hM.isCadlag ω).isRightContinuous u)
    have hadp_Im :=
      (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        hadp_pos hrc_pos).stronglyAdapted_timeIntegral
    have hg_meas : Measurable g_lim :=
      Real.continuous_exp.measurable.comp
        ((((hadp_Im t₀).mono (ℱ.le t₀)).measurable.neg).sub (measurable_const.mul hl_meas))
    have hg_int : Integrable g_lim (P x) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        dsimp only [g_lim]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hI : 0 ≤ ∫ r in (0 : ℝ)..(t₀ : ℝ), max 0 (R r.toNNReal ω) :=
          intervalIntegral.integral_nonneg (μ := volume) t₀.coe_nonneg
            fun r _ ↦ le_max_left 0 (R r.toNNReal ω)
        have hl_nn : 0 ≤ l_fn ω :=
          ge_of_tendsto ((hl_lim ω).comp hs_lim)
            (Eventually.of_forall fun n ↦ le_max_left 0 (R (s_seq n) ω))
        linarith [hI, mul_nonneg hlam hl_nn])
    have hc_pos : 0 < ∫ ω, g_lim ω ∂(P x) := by
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hg_int]
      have hsupp : Function.support g_lim = univ :=
        eq_univ_iff_forall.mpr fun ω ↦ (Real.exp_pos _).ne'
      rw [hsupp]
      simp only [measure_univ, zero_lt_one]
    have hne_lt : NeBot (𝓝[<] t₀) := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
    have hdct : Tendsto (fun s : ℝ≥0 ↦ ∫ ω,
        Real.exp (-(∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω)) -
          lam * max 0 (R s ω)) ∂(P x))
        (𝓝[<] t₀) (𝓝 (∫ ω, g_lim ω ∂(P x))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun s ↦ (Real.continuous_exp.comp_stronglyMeasurable
          (((hadp_Im s).mono (ℱ.le s)).neg.sub
            (((continuous_const.max continuous_id).comp_stronglyMeasurable
              ((hM.stronglyAdapted s).mono (ℱ.le s))).const_mul lam))).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ Eventually.of_forall fun ω ↦ ?_)
        (integrable_const 1)
        (Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hI : 0 ≤ ∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω) :=
          intervalIntegral.integral_nonneg (μ := volume) s.coe_nonneg
            fun r _ ↦ le_max_left 0 (R r.toNNReal ω)
        linarith [hI, mul_nonneg hlam (le_max_left 0 (R s ω))]
      · let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ max 0 (R u ω),
          ⟨hrc_pos ω, fun u ↦ by
            obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
            exact ⟨_, (continuous_const.max continuous_id).continuousAt.tendsto.comp hl⟩⟩⟩
        have hprim : Continuous (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, max 0 (R r.toNNReal ω)) :=
          intervalIntegral.continuous_primitive (fun a b ↦ yPath.intervalIntegrable a b) 0
        have hI_tend : Tendsto (fun s : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω))
            (𝓝[<] t₀) (𝓝 (∫ r in (0 : ℝ)..(t₀ : ℝ), max 0 (R r.toNNReal ω))) :=
          ((hprim.comp NNReal.continuous_coe).tendsto t₀).mono_left nhdsWithin_le_nhds
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (hI_tend.neg.sub ((hl_lim ω).const_mul lam))
    refine ⟨∫ ω, g_lim ω ∂(P x), hc_pos, hdct.congr fun s ↦ ?_⟩
    rw [← integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx s hlam]
    refine integral_congr_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
    dsimp only
    have hI : (∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω)) =
        ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω :=
      intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
    rw [hI, max_eq_right (hω s)]
  have hne_lt : NeBot (𝓝[<] t₀) := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
  obtain ⟨c0, hc0_pos, hc0_lim⟩ := hexp_lt 0 le_rfl
  obtain ⟨c1, hc1_pos, hc1_lim⟩ := hexp_lt 1 zero_le_one
  simp only [mul_zero, sub_zero, mul_one] at hc0_lim hc1_lim
  have hphi_lt : Tendsto (fun s : ℝ≥0 ↦ bondPhi R P s lam) (𝓝[<] t₀) (𝓝 (-Real.log c0)) := by
    refine (((Real.continuousAt_log hc0_pos.ne').tendsto.comp hc0_lim).neg).congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_exp, neg_neg]
  have hsum_lt : Tendsto (fun s : ℝ≥0 ↦ bondPhi R P s lam + bondPsi R P s lam)
      (𝓝[<] t₀) (𝓝 (-Real.log c1)) := by
    refine (((Real.continuousAt_log hc1_pos.ne').tendsto.comp hc1_lim).neg).congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_exp]
    ring
  have hpsi_lt : Tendsto (fun s : ℝ≥0 ↦ bondPsi R P s lam)
      (𝓝[<] t₀) (𝓝 (-Real.log c1 - -Real.log c0)) :=
    (hsum_lt.sub hphi_lt).congr fun s ↦ by ring
  exact ⟨⟨-Real.log c0,
      ge_of_tendsto' hphi_lt fun s ↦ bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam,
      hphi_lt⟩,
    ⟨-Real.log c1 - -Real.log c0,
      ge_of_tendsto' hpsi_lt fun s ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam,
      hpsi_lt⟩⟩

/-- Continuity of `t ↦ bondPhi R P t lam` on `ℝ≥0` for every `lam ≥ 0`. -/
theorem continuous_bondPhi_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (fun t : ℝ≥0 ↦ bondPhi R P t lam) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t₀) with rfl | ht₀_pos
  · change Tendsto (fun t : ℝ≥0 ↦ bondPhi R P t lam) (𝓝 0) (𝓝 (bondPhi R P 0 lam))
    rw [bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam]
    exact (tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hlam).1
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · obtain ⟨⟨L_φ, _, hL_φ⟩, ⟨L_ψ, hL_ψ_nn, hL_ψ⟩⟩ :=
        exists_tendsto_nhdsLT_bondPhi_bondPsi hM hA_c1 hB_c1 hA0 hB0 hmart ht₀_pos hlam
      have hsub_zero : Tendsto (fun s : ℝ≥0 ↦ t₀ - s) (𝓝[<] t₀) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ≥0 ↦ t₀ - s) := continuous_const.sub continuous_id
        simpa only [tsub_self] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      have hrem_zero : Tendsto (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) (bondPsi R P s lam))
          (𝓝[<] t₀) (𝓝 0) := by
        have hu_lim :=
          ((tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart
            (add_nonneg hL_ψ_nn zero_le_one)).1).comp hsub_zero
        have hev_le : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀, bondPsi R P s lam ≤ L_ψ + 1 :=
          (Iio_mem_nhds (lt_add_one L_ψ) |> hL_ψ.eventually).mono fun _ h ↦ h.le
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim
          (Eventually.of_forall fun s ↦ bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart _
            (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam))
          (hev_le.mono fun s hs ↦
            (monotoneOn_bondPhi_and_add hM hA_c1 hB_c1 hA0 hB0 hmart (t₀ - s)).1
              (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam)
              (add_nonneg hL_ψ_nn zero_le_one) hs)
      have hconst_lim : Tendsto
          (fun s : ℝ≥0 ↦ bondPhi R P s lam + bondPhi R P (t₀ - s) (bondPsi R P s lam))
          (𝓝[<] t₀) (𝓝 (L_φ + 0)) := hL_φ.add hrem_zero
      have hev_eq : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀,
          bondPhi R P s lam + bondPhi R P (t₀ - s) (bondPsi R P s lam) = bondPhi R P t₀ lam :=
        eventually_nhdsWithin_of_forall fun s (hs : s < t₀) ↦ by
          have h1 := bondPhi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart s (t₀ - s) hlam
          rwa [add_tsub_cancel_of_le hs.le, eq_comm] at h1
      have hne_lt : NeBot (𝓝[<] t₀) := nhdsLT_neBot_of_exists_lt ⟨0, ht₀_pos⟩
      have hval : L_φ + 0 = bondPhi R P t₀ lam :=
        tendsto_nhds_unique hconst_lim (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm))
      rw [add_zero] at hval
      rw [ContinuousWithinAt, ← hval]
      exact hL_φ
    · have hsub_zero : Tendsto (fun s : ℝ≥0 ↦ s - t₀) (𝓝[>] t₀) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ≥0 ↦ s - t₀) := continuous_id.sub continuous_const
        simpa only [tsub_self] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      obtain ⟨hphi_0, hpsi_0⟩ :=
        tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hlam
      have hpsi_in : Tendsto (fun s : ℝ≥0 ↦ bondPsi R P (s - t₀) lam)
          (𝓝[>] t₀) (𝓝[Ici 0] lam) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hpsi_0.comp hsub_zero)
          (Eventually.of_forall fun s ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart _ hlam)
      have hc_t0 := (continuousOn_bondPhi hM hA0 hB0 hmart t₀ lam hlam).tendsto
      have hrhs : Tendsto
          (fun s : ℝ≥0 ↦ bondPhi R P (s - t₀) lam + bondPhi R P t₀ (bondPsi R P (s - t₀) lam))
          (𝓝[>] t₀) (𝓝 (0 + bondPhi R P t₀ lam)) :=
        (hphi_0.comp hsub_zero).add (hc_t0.comp hpsi_in)
      rw [zero_add] at hrhs
      refine hrhs.congr' (eventually_nhdsWithin_of_forall fun s (hs : t₀ < s) ↦ ?_)
      have h1 := bondPhi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart (s - t₀) t₀ hlam
      rwa [tsub_add_cancel_of_le hs.le, eq_comm] at h1

/-- Continuity of `t ↦ bondPsi R P t lam` on `ℝ≥0` for every `lam ≥ 0`. -/
theorem continuous_bondPsi_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (fun t : ℝ≥0 ↦ bondPsi R P t lam) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t₀) with rfl | ht₀_pos
  · change Tendsto (fun t : ℝ≥0 ↦ bondPsi R P t lam) (𝓝 0) (𝓝 (bondPsi R P 0 lam))
    rw [bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam]
    exact (tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hlam).2
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · obtain ⟨_, ⟨L_ψ, hL_ψ_nn, hL_ψ⟩⟩ :=
        exists_tendsto_nhdsLT_bondPhi_bondPsi hM hA_c1 hB_c1 hA0 hB0 hmart ht₀_pos hlam
      have hne_lt : NeBot (𝓝[<] t₀) := nhdsLT_neBot_of_exists_lt ⟨0, ht₀_pos⟩
      have hsub_zero : Tendsto (fun s : ℝ≥0 ↦ t₀ - s) (𝓝[<] t₀) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ≥0 ↦ t₀ - s) := continuous_const.sub continuous_id
        simpa only [tsub_self] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      have hrem_phi : Tendsto (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) (bondPsi R P s lam))
          (𝓝[<] t₀) (𝓝 0) := by
        have hu_lim :=
          ((tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart
            (add_nonneg hL_ψ_nn zero_le_one)).1).comp hsub_zero
        have hev_le : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀, bondPsi R P s lam ≤ L_ψ + 1 :=
          (Iio_mem_nhds (lt_add_one L_ψ) |> hL_ψ.eventually).mono fun _ h ↦ h.le
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim
          (Eventually.of_forall fun s ↦ bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart _
            (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam))
          (hev_le.mono fun s hs ↦
            (monotoneOn_bondPhi_and_add hM hA_c1 hB_c1 hA0 hB0 hmart (t₀ - s)).1
              (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam)
              (add_nonneg hL_ψ_nn zero_le_one) hs)
      have hval : L_ψ = bondPsi R P t₀ lam := by
        apply le_antisymm
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let u_lo : ℝ := max 0 (L_ψ - ε)
          have hu_lo_nn : 0 ≤ u_lo := le_max_left 0 _
          obtain ⟨hphi_lo, hpsi_lo⟩ :=
            tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hu_lo_nn
          have hlo_lim : Tendsto
              (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) u_lo + bondPsi R P (t₀ - s) u_lo)
              (𝓝[<] t₀) (𝓝 (0 + u_lo)) :=
            (hphi_lo.comp hsub_zero).add (hpsi_lo.comp hsub_zero)
          have hmid_lim : Tendsto
              (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) (bondPsi R P s lam) +
                bondPsi R P (t₀ - s) (bondPsi R P s lam))
              (𝓝[<] t₀) (𝓝 (0 + bondPsi R P t₀ lam)) := by
            refine (hrem_phi.add tendsto_const_nhds).congr' ?_
            exact eventually_nhdsWithin_of_forall fun s (hs : s < t₀) ↦ by
              have h1 := bondPsi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart s (t₀ - s) hlam
              rw [add_tsub_cancel_of_le hs.le] at h1
              dsimp only
              rw [h1]
          have hev_ge : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀, u_lo ≤ bondPsi R P s lam := by
            have h1 := Ioi_mem_nhds (sub_lt_self L_ψ hε) |> hL_ψ.eventually
            exact h1.mono fun s hs ↦
              max_le (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam) hs.le
          have hle := le_of_tendsto_of_tendsto hlo_lim hmid_lim (hev_ge.mono fun s hs ↦
            (monotoneOn_bondPhi_and_add hM hA_c1 hB_c1 hA0 hB0 hmart (t₀ - s)).2
              hu_lo_nn (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam) hs)
          linarith [le_max_right (0 : ℝ) (L_ψ - ε)]
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let u_hi : ℝ := L_ψ + ε
          have hu_hi_nn : 0 ≤ u_hi := add_nonneg hL_ψ_nn hε.le
          obtain ⟨hphi_hi, hpsi_hi⟩ :=
            tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hu_hi_nn
          have hhi_lim : Tendsto
              (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) u_hi + bondPsi R P (t₀ - s) u_hi)
              (𝓝[<] t₀) (𝓝 (0 + u_hi)) :=
            (hphi_hi.comp hsub_zero).add (hpsi_hi.comp hsub_zero)
          have hmid_lim : Tendsto
              (fun s : ℝ≥0 ↦ bondPhi R P (t₀ - s) (bondPsi R P s lam) +
                bondPsi R P (t₀ - s) (bondPsi R P s lam))
              (𝓝[<] t₀) (𝓝 (0 + bondPsi R P t₀ lam)) := by
            refine (hrem_phi.add tendsto_const_nhds).congr' ?_
            exact eventually_nhdsWithin_of_forall fun s (hs : s < t₀) ↦ by
              have h1 := bondPsi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart s (t₀ - s) hlam
              rw [add_tsub_cancel_of_le hs.le] at h1
              dsimp only
              rw [h1]
          have hev_le : ∀ᶠ s : ℝ≥0 in 𝓝[<] t₀, bondPsi R P s lam ≤ u_hi :=
            (Iio_mem_nhds (lt_add_of_pos_right L_ψ hε) |> hL_ψ.eventually).mono fun _ h ↦ h.le
          have hle := le_of_tendsto_of_tendsto hmid_lim hhi_lim (hev_le.mono fun s hs ↦
            (monotoneOn_bondPhi_and_add hM hA_c1 hB_c1 hA0 hB0 hmart (t₀ - s)).2
              (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s hlam) hu_hi_nn hs)
          linarith
      rw [ContinuousWithinAt, ← hval]
      exact hL_ψ
    · have hsub_zero : Tendsto (fun s : ℝ≥0 ↦ s - t₀) (𝓝[>] t₀) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ≥0 ↦ s - t₀) := continuous_id.sub continuous_const
        simpa only [tsub_self] using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      have hpsi_0 := (tendsto_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hlam).2
      have hpsi_in : Tendsto (fun s : ℝ≥0 ↦ bondPsi R P (s - t₀) lam)
          (𝓝[>] t₀) (𝓝[Ici 0] lam) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hpsi_0.comp hsub_zero)
          (Eventually.of_forall fun s ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart _ hlam)
      have hc_t0 := (continuousOn_bondPsi hM hA0 hB0 hmart t₀ lam hlam).tendsto
      refine (hc_t0.comp hpsi_in).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : t₀ < s) ↦ ?_)
      have h1 := bondPsi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart (s - t₀) t₀ hlam
      rwa [tsub_add_cancel_of_le hs.le, eq_comm] at h1

end ProbabilityTheory

end
