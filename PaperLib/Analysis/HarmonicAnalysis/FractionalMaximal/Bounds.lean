module

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic

import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Fractional Maximal Operators: Weak-Type Endpoints and Strong-Type `(p, q)` Bounds

This module proves off-diagonal weak-type `(p, q)` bounds (including `p = 1`) for the centered
fractional maximal operator `MeasureTheory.fractionalMaximalFunction`, the weak-type
`(1, n / (n - α))` endpoint for `TauCeti.rieszPotential` via Hedberg's inequality, lower
semicontinuity and Borel measurability of `fractionalMaximalFunction` on additive Haar spaces,
and strong-type `(p, q)` inequalities for both uncentered and centered fractional maximal
operators.

## Main declarations

* `MeasureTheory.rpow_mul_measure_lt_fractionalMaximalFunction_le`: weak-type `(p, q)` inequality
  for `fractionalMaximalFunction` (including `p = 1`).
* `MeasureTheory.exists_rpow_mul_measure_lt_rieszPotential_le`: weak-type `(1, n / (n - α))`
  endpoint for `TauCeti.rieszPotential`.
* `MeasureTheory.lowerSemicontinuous_fractionalMaximalFunction`,
  `MeasureTheory.measurable_fractionalMaximalFunction`,
  `MeasureTheory.eLpNorm_fractionalMaximalFunction_le_eLpNorm_uncenteredFractionalMaximalFunction`:
  lower semicontinuity, Borel measurability, and `eLpNorm` monotonicity on additive Haar spaces.
* `MeasureTheory.exists_eLpNorm_uncenteredFractionalMaximalFunction_le`,
  `MeasureTheory.exists_eLpNorm_fractionalMaximalFunction_le`: strong-type `(p, q)` fractional
  maximal inequalities for `0 ≤ α < finrank ℝ E` and `1 < p`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Weak-Type Endpoints and Strong-Type `(p, q)` Bounds (`thm:ha-fractional-endpoints`) -/

section WeakAndStrongBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private lemma setLAverage_enorm_le_eLpNorm_ball {F : Type*} [ENorm F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → F} (hf : AEStronglyMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ}
    (hp : 1 ≤ p) (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤
      μ (ball x r) ^ (-p⁻¹) * (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (ball x r))
    (f := fun y ↦ ‖f y‖ₑ) (p := 1) (q := ENNReal.ofReal p) (by simpa using hp) hf.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.restrict,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one, div_one, one_div,
    Measure.restrict_apply_univ] at hle
  simp only [eNorm_eq_self] at hle
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg_one (μ (ball x r))]
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [show μ (ball x r) ^ (-1 : ℝ) * ((∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ^ p⁻¹ *
    μ (ball x r) ^ (1 - p⁻¹)) = (μ (ball x r) ^ (-1 : ℝ) * μ (ball x r) ^ (1 - p⁻¹)) *
      (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ^ p⁻¹ by ring,
    ← ENNReal.rpow_add _ _ (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne,
    show (-1 : ℝ) + (1 - p⁻¹) = -p⁻¹ by ring]

/-- **Weak-type `(p, q)` inequality for `fractionalMaximalFunction`** (including `p = 1`): on a
nontrivial finite-dimensional real normed space `E` of dimension `n = finrank ℝ E ≥ 1` with additive
Haar measure `μ`, for `0 ≤ α`, `1 ≤ p`, `α * p < n`, and `q⁻¹ = p⁻¹ - α / n`,
`t ^ q * μ {x | t < M_{μ, α} f x} ≤ 4 ^ n * μ (ball 0 1) ^ (-(α * q / n)) * ‖f‖_{L^p(μ)} ^ q`. -/
theorem rpow_mul_measure_lt_fractionalMaximalFunction_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {α p q : ℝ}
    (hα : 0 ≤ α) (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E)
    (hpq : q⁻¹ = p⁻¹ - α / finrank ℝ E) (f : E → F) (t : ℝ≥0∞) :
    t ^ q * μ {x | t < fractionalMaximalFunction μ α f x} ≤
      4 ^ finrank ℝ E * μ (ball (0 : E) 1) ^ (-(α * q / finrank ℝ E)) *
        eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpinv_sub_pos : 0 < p⁻¹ - α / n := by
    rw [sub_pos, div_lt_iff₀ hn]
    have : α * p / p < n / p := (div_lt_div_iff_of_pos_right hp0).mpr hαp
    rw [mul_div_cancel_right₀ α hp0.ne'] at this
    exact this.trans_eq (by ring)
  have hq_pos : 0 < q := inv_pos.mp (hpq ▸ hpinv_sub_pos)
  have hp_le_q : p ≤ q := (inv_le_inv₀ hq_pos hp0).mp <| by
    rw [hpq]; exact sub_le_self _ (div_nonneg hα hn.le)
  have hω₀ : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hω_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) ∞ with hN_top | hN_top
  · rw [hN_top, ENNReal.top_rpow_of_pos hq_pos, ENNReal.mul_top (mul_ne_zero
      (pow_ne_zero _ (by norm_num)) (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hω₀) hω_top).ne')]
    exact le_top
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp [ENNReal.zero_rpow_of_pos hq_pos]
  rcases eq_or_ne t ∞ with rfl | ht_top; · simp
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hN_top
  have hfe : AEStronglyMeasurable (fun y ↦ ‖f y‖ₑ) μ := hfm.eNorm.aestronglyMeasurable
  let N := eLpNorm f (ENNReal.ofReal p) μ
  have hNp_eq : N ^ p = ∫⁻ y, ‖f y‖ₑ ^ p ∂μ := by
    dsimp only [N]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rcases eq_or_ne N 0 with hN₀ | hN₀
  · have h0_int : ∫⁻ y, ‖f y‖ₑ ^ p ∂μ = 0 := by rw [← hNp_eq, hN₀, ENNReal.zero_rpow_of_pos hp0]
    have hf₀ : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖(0 : E → ℝ≥0∞) y‖ₑ := by
      filter_upwards [(lintegral_eq_zero_iff' (hfe.aemeasurable.pow_const p)).mp h0_int] with y hy
      simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff, not_lt_of_gt hp0, and_false,
        or_false] at hy
      simp [hy.1]
    have hM₀ : fractionalMaximalFunction μ α f = 0 :=
      funext fun x ↦ (fractionalMaximalFunction_congr_ae hf₀).trans
        (fractionalMaximalFunction_zero μ α x)
    simp [hM₀]
  have hex : ∀ x ∈ {x | t < fractionalMaximalFunction μ α f x},
      ∃ r : ℝ, 0 < r ∧ t < ENNReal.ofReal (r ^ (α - n / p)) * μ (ball (0 : E) 1) ^ (-p⁻¹) *
        (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ^ p⁻¹ := fun x hx ↦ by
    obtain ⟨r, hr, hlt⟩ := lt_fractionalMaximalFunction_iff.mp hx
    refine ⟨r, hr, hlt.trans_le <| (mul_le_mul_right
      (setLAverage_enorm_le_eLpNorm_ball μ hfe hp x hr) _).trans_eq ?_⟩
    rw [Measure.addHaar_ball_of_pos μ x hr, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hω_top,
      ← mul_assoc, ← mul_assoc]
    congr 2
    rw [← Real.rpow_natCast r (finrank ℝ E),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr n), ← Real.rpow_mul hr.le,
      show n * -p⁻¹ = -(n / p) by ring, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hr, sub_eq_add_neg]
  choose! r hr₀ hrlt using hex
  have hnq_neg : α - n / p = -(n / q) := by
    have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := hn.ne'
    have : n * q⁻¹ = n / p - α := by rw [hpq]; dsimp only [n]; field_simp [hn_ne]
    linarith [div_eq_mul_inv n q]
  let B_const : ℝ := ((t / (μ (ball (0 : E) 1) ^ (-p⁻¹) * N)).toReal) ^ (-(q / n))
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      ∀ x ∈ {x | t < fractionalMaximalFunction μ α f x}, r x ∈ Ioc 0 R := by
    refine ⟨max 1 B_const, fun x hx ↦ ⟨hr₀ x hx, ?_⟩⟩
    have hglob : t < ENNReal.ofReal (r x ^ (-(n / q))) * (μ (ball (0 : E) 1) ^ (-p⁻¹) * N) := by
      refine (hrlt x hx).trans_le ?_
      rw [hnq_neg, mul_assoc]
      refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      exact (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)).trans_eq
        (by rw [← hNp_eq, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one])
    have hprod_ne0 : μ (ball (0 : E) 1) ^ (-p⁻¹) * N ≠ 0 :=
      mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hω₀) hω_top).ne' hN₀
    have hprod_top : μ (ball (0 : E) 1) ^ (-p⁻¹) * N ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hω₀ hω_top) hN_top
    have hdiv_lt := (ENNReal.div_lt_iff (.inl hprod_ne0) (.inl hprod_top)).mpr hglob
    have hreal_lt : (t / (μ (ball (0 : E) 1) ^ (-p⁻¹) * N)).toReal < r x ^ (-(n / q)) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.div_ne_top ht_top hprod_ne0)).mp hdiv_lt
    have h1 := Real.rpow_le_rpow_of_nonpos
      (ENNReal.toReal_pos (ENNReal.div_pos ht₀ hprod_top).ne' (ENNReal.div_ne_top ht_top hprod_ne0))
      hreal_lt.le (neg_nonpos.mpr (div_pos hq_pos hn).le)
    rw [← Real.rpow_mul (hr₀ x hx).le,
      show -(n / q) * -(q / n) = 1 by field_simp [hn.ne', hq_pos.ne'], Real.rpow_one] at h1
    exact h1.trans (le_max_right _ _)
  have hconst_top : 4 ^ finrank ℝ E * μ (ball (0 : E) 1) ^ (-(α * q / n)) * N ^ (q - p) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.rpow_ne_top_of_ne_zero hω₀ hω_top))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp_le_q) hN_top)
  have hvitali : t ^ q * μ {x | t < fractionalMaximalFunction μ α f x} ≤
      ∫⁻ y, 4 ^ finrank ℝ E * μ (ball (0 : E) 1) ^ (-(α * q / n)) *
        N ^ (q - p) * ‖f y‖ₑ ^ p ∂μ := by
    refine TauCeti.mul_measure_le_lintegral_of_forall_exists_ball fun x hx ↦ ⟨r x, hR x hx, ?_⟩
    have hr_pos : 0 < r x := hr₀ x hx
    have htq : t ^ q ≤ ENNReal.ofReal (r x ^ (-n)) * μ (ball (0 : E) 1) ^ (-(q / p)) *
        (∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ) ^ (q / p) := by
      refine (ENNReal.rpow_le_rpow (hrlt x hx).le hq_pos.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _), ← Real.rpow_mul hr_pos.le,
        hnq_neg, show -(n / q) * q = -n by field_simp [hq_pos.ne'],
        show -p⁻¹ * q = -(q / p) by ring, show p⁻¹ * q = q / p by ring]
    have hsplit_int : (∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ) ^ (q / p) ≤
        N ^ (q - p) * ∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ := by
      rcases eq_or_ne (∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ) 0 with hint0 | hint0
      · rw [hint0, ENNReal.zero_rpow_of_pos (div_pos hq_pos hp0), mul_zero]
      have hint_top : ∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ ≠ ∞ :=
        ne_top_of_le_ne_top (hNp_eq ▸ ENNReal.rpow_ne_top_of_nonneg hp0.le hN_top)
          (setLIntegral_le_lintegral _ _)
      rw [show q / p = (q / p - 1) + 1 by ring, ENNReal.rpow_add _ _ hint0 hint_top,
        ENNReal.rpow_one]
      refine mul_le_mul_left ?_ _
      exact (ENNReal.rpow_le_rpow (hNp_eq ▸ setLIntegral_le_lintegral _ _)
        (sub_nonneg.mpr ((one_le_div hp0).mpr hp_le_q))).trans_eq
        (by rw [← ENNReal.rpow_mul, show p * (q / p - 1) = q - p by field_simp [hp0.ne']])
    have hcb_vol : μ (closedBall x (4 * r x)) =
        4 ^ finrank ℝ E * ENNReal.ofReal (r x ^ n) * μ (ball (0 : E) 1) := by
      rw [Measure.addHaar_closedBall μ x (by positivity), mul_pow,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, Real.rpow_natCast]
    have hω_exp : μ (ball (0 : E) 1) ^ (-(q / p)) * μ (ball (0 : E) 1) =
        μ (ball (0 : E) 1) ^ (-(α * q / n)) := by
      have h1_pow := (ENNReal.rpow_add (-(q / p)) 1 hω₀ hω_top).symm
      rw [ENNReal.rpow_one] at h1_pow; rw [h1_pow]; congr 1
      have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := hn.ne'
      have h1 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq_pos.ne'
      rw [hpq] at h1; dsimp only [n] at h1 ⊢; field_simp [hp0.ne', hn_ne] at h1 ⊢; linarith
    have hr_cancel : ENNReal.ofReal (r x ^ (-n)) * ENNReal.ofReal (r x ^ n) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr_pos, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc t ^ q * μ (closedBall x (4 * r x))
      _ ≤ (ENNReal.ofReal (r x ^ (-n)) * μ (ball (0 : E) 1) ^ (-(q / p)) *
            (N ^ (q - p) * ∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ)) *
              (4 ^ finrank ℝ E * ENNReal.ofReal (r x ^ n) * μ (ball (0 : E) 1)) := by
          rw [hcb_vol]; exact mul_le_mul_left (htq.trans (mul_le_mul_right hsplit_int _)) _
      _ = 4 ^ finrank ℝ E * (ENNReal.ofReal (r x ^ (-n)) * ENNReal.ofReal (r x ^ n)) *
            (μ (ball (0 : E) 1) ^ (-(q / p)) * μ (ball (0 : E) 1)) * N ^ (q - p) *
              ∫⁻ y in ball x (r x), ‖f y‖ₑ ^ p ∂μ := by ring
      _ = ∫⁻ y in ball x (r x), 4 ^ finrank ℝ E * μ (ball (0 : E) 1) ^ (-(α * q / n)) *
            N ^ (q - p) * ‖f y‖ₑ ^ p ∂μ := by
          rw [hr_cancel, mul_one, hω_exp, lintegral_const_mul' _ _ hconst_top]
  refine hvitali.trans_eq ?_
  rw [lintegral_const_mul' _ _ hconst_top, ← hNp_eq, mul_assoc (_ * _),
    ← ENNReal.rpow_add _ _ hN₀ hN_top, sub_add_cancel]

private lemma rieszPotential_eq_of_measurable_le_lintegral_eq {F : Type*} [ENorm F] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : ℝ) {f : E → F} {g : E → ℝ≥0∞}
    (hgm : Measurable g) (hgf : ∀ y, g y ≤ ‖f y‖ₑ)
    (hIg : ∫⁻ y, ‖f y‖ₑ ∂μ = ∫⁻ y, g y ∂μ) (hI_top : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) (x : E) :
    TauCeti.rieszPotential μ α f x = TauCeti.rieszPotential μ α g x := by
  refine le_antisymm ?_ (TauCeti.rieszPotential_mono_ae (.of_forall fun y ↦ by simp [hgf y]))
  rw [TauCeti.rieszPotential_def, TauCeti.rieszPotential_def]
  simp only [eNorm_eq_self]
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφ_le ↦ ?_
  let k : E → ℝ≥0∞ := fun y ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E)
  have hk_meas : Measurable k := by fun_prop
  let S : Set E := {y | k y ≠ 0 ∧ k y ≠ ∞}
  have hS_meas : MeasurableSet S :=
    (hk_meas (measurableSet_singleton 0).compl).inter (hk_meas (measurableSet_singleton ∞).compl)
  let ψ : E → ℝ≥0∞ := S.indicator fun y ↦ φ y / k y
  have hψm : Measurable ψ := (hφm.div hk_meas).indicator hS_meas
  have hψ_le_f : ∀ y, ψ y ≤ ‖f y‖ₑ := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [ψ, indicator_of_mem hy]
      exact (ENNReal.div_le_iff hy.1 hy.2).mpr (by simpa [k, mul_comm] using hφ_le y)
    · simp [ψ, hy]
  have hmax_int : ∫⁻ y, max (g y) (ψ y) ∂μ = ∫⁻ y, g y ∂μ :=
    le_antisymm ((lintegral_mono fun y ↦ max_le (hgf y) (hψ_le_f y)).trans_eq hIg)
      (lintegral_mono fun y ↦ le_max_left _ _)
  have hae_eq : (fun y ↦ max (g y) (ψ y)) =ᵐ[μ] g :=
    (ae_eq_of_ae_le_of_lintegral_le (.of_forall fun y ↦ le_max_left _ _) (hIg ▸ hI_top)
      (hgm.max hψm).aemeasurable hmax_int.le).symm
  have hae_S : ∀ᵐ y ∂μ, y ∈ S := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := μ) x)] with y hy
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (h ▸ rfl))
    have hk_eq : k y = ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E)) := by
      dsimp [k]; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy]
    exact ⟨hk_eq ▸ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxy _)).ne',
      hk_eq ▸ ENNReal.ofReal_ne_top⟩
  refine lintegral_mono_ae ?_
  filter_upwards [hae_eq, hae_S] with y hy_max hyS
  calc φ y = k y * ψ y := by
        simp only [ψ, indicator_of_mem hyS, mul_comm (k y)]
        exact (ENNReal.div_mul_cancel hyS.1 hyS.2).symm
    _ ≤ k y * g y := mul_le_mul_right ((le_max_right (g y) (ψ y)).trans_eq hy_max) _

/-- **Weak-type `(1, n / (n - α))` endpoint for `TauCeti.rieszPotential`**: for `0 < α < n` on a
finite-dimensional real normed space `E` with additive Haar measure `μ`, there exists a constant
`C : ℝ≥0` depending only on `μ` and `α` such that for every `f : E → F` and `t : ℝ≥0∞`,
`t ^ (n / (n - α)) * μ {x | t < I_α f x} ≤ C * (∫⁻ x, ‖f x‖ₑ ∂μ) ^ (n / (n - α))`. -/
theorem exists_rpow_mul_measure_lt_rieszPotential_le {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : E → F) (t : ℝ≥0∞),
      t ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) *
        μ {x | t < TauCeti.rieszPotential μ α f x} ≤
          C * (∫⁻ x, ‖f x‖ₑ ∂μ) ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := hα.trans hαn
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.cast_pos.mp hn)
  obtain ⟨C_H, hC_H⟩ := TauCeti.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow
    (F := ℝ≥0∞) μ hα (p := 1) le_rfl (by simpa using hαn)
  let q : ℝ := n / (n - α)
  have hq_pos : 0 < q := div_pos hn (sub_pos.mpr hαn)
  let C_1 : ℝ≥0 := C_H + 1
  have hC1_pos : (0 : ℝ≥0) < C_1 := add_pos_of_nonneg_of_pos C_H.coe_nonneg zero_lt_one
  let K : ℝ≥0 := C_1 ^ q * 4 ^ finrank ℝ E
  have hK_nn_pos : 0 < K := mul_pos (NNReal.rpow_pos hC1_pos) (pow_pos (by norm_num) _)
  refine ⟨K, hK_nn_pos, fun f t ↦ ?_⟩
  have hK_pos : (0 : ℝ≥0∞) < K := ENNReal.coe_pos.mpr <|
    mul_pos (NNReal.rpow_pos hC1_pos) (pow_pos (by norm_num) _)
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ∂μ) ∞ with hI_top | hI_top
  · rw [hI_top, ENNReal.top_rpow_of_pos hq_pos, ENNReal.mul_top hK_pos.ne']; exact le_top
  rcases eq_or_ne t 0 with rfl | ht₀
  · rw [ENNReal.zero_rpow_of_pos hq_pos, zero_mul]; exact zero_le
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  obtain ⟨g, hgm, hgf, hIg⟩ := exists_measurable_le_lintegral_eq μ (fun x ↦ ‖f x‖ₑ)
  rw [funext (rieszPotential_eq_of_measurable_le_lintegral_eq μ α hgm hgf hIg hI_top), hIg]
  have hg_top : ∫⁻ x, g x ∂μ ≠ ∞ := hIg ▸ hI_top
  have heLp1 : eLpNorm g (1 : ℝ≥0) μ = ∫⁻ x, g x ∂μ := by
    simpa only [ENNReal.coe_one, eNorm_eq_self] using
      eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable
  rcases eq_or_ne (∫⁻ x, g x ∂μ) 0 with hI₀ | hI₀
  · have hg₀ : ∀ᵐ y ∂μ, ‖g y‖ₑ = ‖(0 : E → ℝ≥0∞) y‖ₑ := by
      filter_upwards [(lintegral_eq_zero_iff hgm).mp hI₀] with y hy; simp [hy]
    have hpot₀ : TauCeti.rieszPotential μ α g = 0 :=
      funext fun x ↦ (TauCeti.rieszPotential_congr_ae hg₀).trans (TauCeti.rieszPotential_zero μ α x)
    simp [hpot₀]
  set I := ∫⁻ x, g x ∂μ
  set A : ℝ≥0∞ := (C_1 : ℝ≥0∞) * I ^ (α / n)
  have hA_ne0 : A ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.mpr hC1_pos.ne')
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI₀) hg_top).ne'
  have hA_top : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (div_pos hα hn).le hg_top)
  have hsub : {x | t < TauCeti.rieszPotential μ α g x} ⊆
      {x | (t / A) ^ q < TauCeti.maximalFunction μ g x} := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢
    have hhed := hC_H g x
    simp only [NNReal.coe_one, mul_one, heLp1] at hhed
    have hlt : t < A * TauCeti.maximalFunction μ g x ^ (1 - α / n) :=
      hx.trans_le (hhed.trans (by
        rw [mul_right_comm]
        exact mul_le_mul_left (mul_le_mul_left
          (ENNReal.coe_le_coe.mpr (le_self_add : C_H ≤ C_H + 1)) _) _))
    have hpow_lt := ENNReal.rpow_lt_rpow
      ((ENNReal.div_lt_iff (.inl hA_ne0) (.inl hA_top)).mpr (by rwa [mul_comm])) hq_pos
    have hexp : (1 - α / n) * q = 1 := by
      have hna : n - α ≠ 0 := (sub_pos.mpr hαn).ne'
      dsimp only [q]; field_simp [hn.ne', hna]
    rwa [← ENNReal.rpow_mul, hexp, ENNReal.rpow_one] at hpow_lt
  have hweak : (t / A) ^ q * μ {x | (t / A) ^ q < TauCeti.maximalFunction μ g x} ≤
      4 ^ finrank ℝ E * I := by
    simpa only [eNorm_eq_self] using TauCeti.mul_measure_lt_maximalFunction_le μ g ((t / A) ^ q)
  have hAq_ne0 : A ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA_ne0) hA_top).ne'
  have hAq_top : A ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq_pos.le hA_top
  calc t ^ q * μ {x | t < TauCeti.rieszPotential μ α g x}
    _ = A ^ q * ((t / A) ^ q * μ {x | t < TauCeti.rieszPotential μ α g x}) := by
        rw [ENNReal.div_rpow_of_nonneg _ _ hq_pos.le, ← mul_assoc, mul_comm (A ^ q),
          ENNReal.div_mul_cancel hAq_ne0 hAq_top]
    _ ≤ A ^ q * (4 ^ finrank ℝ E * I) :=
        mul_le_mul_right ((mul_le_mul_right (measure_mono hsub) _).trans hweak) _
    _ = (K : ℝ≥0∞) * I ^ q := by
        have hI_exp : (α / n) * q + 1 = q := by
          have hna : n - α ≠ 0 := (sub_pos.mpr hαn).ne'
          dsimp only [q]; field_simp [hn.ne', hna]; ring
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
          show (K : ℝ≥0∞) = (C_1 : ℝ≥0∞) ^ q * 4 ^ finrank ℝ E by
            simp [K, ENNReal.coe_rpow_of_nonneg _ hq_pos.le],
          show ((C_1 : ℝ≥0∞) ^ q * I ^ (α / n * q)) * (4 ^ finrank ℝ E * I) =
            ((C_1 : ℝ≥0∞) ^ q * 4 ^ finrank ℝ E) * (I ^ (α / n * q) * I ^ (1 : ℝ)) by
              rw [ENNReal.rpow_one]; ring,
          ← ENNReal.rpow_add _ _ hI₀ hg_top, hI_exp]

/-- On a finite-dimensional real normed space with additive Haar measure `μ`, the centered
fractional maximal function `fractionalMaximalFunction μ α f` is lower semicontinuous for every
map `f : E → F` (with no measurability assumption on `f`). -/
theorem lowerSemicontinuous_fractionalMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : ℝ) (f : E → F) :
    LowerSemicontinuous (fractionalMaximalFunction μ α f) := by
  intro x t ht
  obtain ⟨r, hr, hlt⟩ := lt_fractionalMaximalFunction_iff.mp ht
  have hc₀ : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hc_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  let φ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (s ^ ((finrank ℝ E : ℝ) - α)) * μ (ball (0 : E) 1)
  have hφ_pos : ∀ s : ℝ, 0 < s → φ s ≠ 0 := fun s hs ↦
    mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne' hc₀
  have hφ_top : ∀ s : ℝ, φ s ≠ ∞ := fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_top
  have havg_eq (z : E) {s : ℝ} (hs : 0 < s) :
      ENNReal.ofReal (s ^ α) * ⨍⁻ y in ball z s, ‖f y‖ₑ ∂μ =
        (∫⁻ y in ball z s, ‖f y‖ₑ ∂μ) / φ s := by
    have hsα := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs α)).ne'
    have hprod : ENNReal.ofReal (s ^ α) * φ s = μ (ball z s) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
        add_sub_cancel, Real.rpow_natCast, Measure.addHaar_ball_of_pos μ z hs]
    rw [setLAverage_eq, ← hprod, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl hsα) (.inl ENNReal.ofReal_ne_top), ← mul_assoc,
      ← mul_assoc (ENNReal.ofReal (s ^ α)), ENNReal.mul_inv_cancel hsα ENNReal.ofReal_ne_top,
      one_mul, ← ENNReal.div_eq_inv_mul]
  rw [havg_eq x hr] at hlt
  have hmul : t * φ r < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := ENNReal.mul_lt_of_lt_div hlt
  have hcont : Tendsto (fun s : ℝ ↦ t * φ s) (𝓝 r) (𝓝 (t * φ r)) :=
    ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto _).comp
          (ContinuousAt.rpow_const continuousAt_id (.inl hr.ne'))) (.inr hc_top))
      (.inl (hφ_pos r hr))
  have hev : ∀ᶠ s : ℝ in 𝓝[>] r, t * φ s < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ :=
    (hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const hmul
  obtain ⟨s, hs, hrs⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s := hr.trans hrs
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hrs)] with z hz
  refine lt_of_lt_of_le ?_ (mul_setLAverage_le_fractionalMaximalFunction μ α f z hs_pos)
  rw [havg_eq z hs_pos, ENNReal.lt_div_iff_mul_lt (.inl (hφ_pos s hs_pos)) (.inl (hφ_top s))]
  refine hs.trans_le (lintegral_mono_set (ball_subset_ball' ?_))
  rw [dist_comm]; linarith [mem_ball.mp hz]

/-- Borel measurability of `fractionalMaximalFunction μ α f` on additive Haar spaces. -/
@[fun_prop]
theorem measurable_fractionalMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : ℝ) (f : E → F) :
    Measurable (fractionalMaximalFunction μ α f) :=
  (lowerSemicontinuous_fractionalMaximalFunction μ α f).measurable

/-- Unconditional `eLpNorm` monotonicity `‖M_{μ, α} f‖_{L^q} ≤ ‖M_{μ, α}^u f‖_{L^q}`. -/
theorem eLpNorm_fractionalMaximalFunction_le_eLpNorm_uncenteredFractionalMaximalFunction
    {F : Type*} [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] (α : ℝ) (f : E → F) (q : ℝ≥0∞) :
    eLpNorm (fractionalMaximalFunction μ α f) q μ ≤
      eLpNorm (uncenteredFractionalMaximalFunction μ α f) q μ :=
  eLpNorm_mono_eNorm (measurable_fractionalMaximalFunction μ α f).aestronglyMeasurable
    fun x ↦ by
      simpa only [eNorm_eq_self] using
        fractionalMaximalFunction_le_uncenteredFractionalMaximalFunction μ α f x

/-- **Strong-type `(p, q)` fractional maximal theorem (uncentered operator)**: for
`0 ≤ α < finrank ℝ E`, `1 < p`, and `q⁻¹ = p⁻¹ - α / finrank ℝ E`, there exists `C : ℝ≥0`
depending only on `μ`, `α`, and `p` such that `‖M_{μ, α}^u f‖_{L^q(μ)} ≤ C * ‖f‖_{L^p(μ)}`. -/
theorem exists_eLpNorm_uncenteredFractionalMaximalFunction_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 ≤ α)
    (hαn : α < finrank ℝ E) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F,
      eLpNorm (uncenteredFractionalMaximalFunction μ α f) q μ ≤ C * eLpNorm f p μ := by
  have hn : (0 : ℝ) < finrank ℝ E := hα.trans_lt hαn
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.cast_pos.mp hn)
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hqp : q = p := by ext; rw [zero_div, sub_zero] at hpq; exact inv_injective hpq
    rw [hqp]
    have hp_enn : (1 : ℝ≥0∞) < p := by exact_mod_cast hp
    let K_M : ℝ≥0∞ := 2 ^ finrank ℝ E *
      (ENNReal.ofReal (2 * (p : ℝ≥0∞).toReal * 2 ^ ((p : ℝ≥0∞).toReal - 1) /
        ((p : ℝ≥0∞).toReal - 1)) * 4 ^ finrank ℝ E) ^ (1 / (p : ℝ≥0∞).toReal) + 1
    have hKM_top : K_M ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num)))),
        ENNReal.one_ne_top⟩
    refine ⟨K_M.toNNReal, ENNReal.toNNReal_pos (zero_lt_one.trans_le le_add_self).ne' hKM_top,
      fun f ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hKM_top, uncenteredFractionalMaximalFunction_zero_order]
    by_cases hfm : AEStronglyMeasurable f μ
    · calc eLpNorm (TauCeti.uncenteredMaximalFunction μ f) p μ
        _ ≤ eLpNorm (fun x ↦ (2 ^ finrank ℝ E : ℝ≥0∞) * TauCeti.maximalFunction μ f x) p μ :=
            eLpNorm_mono_eNorm
              (TauCeti.measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable fun x ↦ by
                simpa only [eNorm_eq_self] using
                  TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ f x
        _ = (2 ^ finrank ℝ E : ℝ≥0∞) * eLpNorm (TauCeti.maximalFunction μ f) p μ :=
            eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp_enn)
        _ ≤ K_M * eLpNorm f p μ := by
            refine (mul_le_mul_right (TauCeti.eLpNorm_maximalFunction_le μ hfm.eNorm hp_enn
              ENNReal.coe_ne_top) _).trans ?_
            rw [TauCeti.maximalFunctionConst_def, ← mul_assoc]; gcongr; exact le_self_add
    · rw [eLpNorm_of_not_aestronglyMeasurable hfm,
        ENNReal.mul_top (zero_lt_one.trans_le le_add_self).ne']; exact le_top
  · rcases eq_or_ne q 0 with rfl | hq0
    · refine ⟨1, one_pos, fun f ↦ ?_⟩
      rw [ENNReal.coe_zero, eLpNorm_exponent_zero
        (measurable_uncenteredFractionalMaximalFunction μ α f).aestronglyMeasurable]
      exact zero_le
    obtain ⟨C_HLS, hHLS⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := F) μ hα_pos hp hpq
    let A : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) * (μ (ball (0 : E) 1))⁻¹
    have hA_top : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (measure_ball_pos μ 0 one_pos).ne')
    let K : ℝ≥0∞ := A * C_HLS + 1
    have hK_top : K ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hA_top ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
    refine ⟨K.toNNReal, ENNReal.toNNReal_pos (zero_lt_one.trans_le le_add_self).ne' hK_top,
      fun f ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hK_top]
    calc eLpNorm (uncenteredFractionalMaximalFunction μ α f) q μ
      _ ≤ eLpNorm (fun x ↦ A * TauCeti.rieszPotential μ α f x) q μ :=
          eLpNorm_mono_eNorm
            (measurable_uncenteredFractionalMaximalFunction μ α f).aestronglyMeasurable fun x ↦ by
              simpa only [eNorm_eq_self] using
                uncenteredFractionalMaximalFunction_le_rieszPotential μ hαn.le f x
      _ = A * eLpNorm (TauCeti.rieszPotential μ α f) q μ :=
          eLpNorm_const_mul_ennreal_of_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0))
      _ ≤ K * eLpNorm f p μ := by
          refine (mul_le_mul_right (hHLS f) A).trans ?_
          rw [← mul_assoc]; gcongr; exact le_self_add

/-- **Strong-type `(p, q)` fractional maximal theorem (centered operator)**: for
`0 ≤ α < finrank ℝ E`, `1 < p`, and `q⁻¹ = p⁻¹ - α / finrank ℝ E`, there exists `C : ℝ≥0`
depending only on `μ`, `α`, and `p` such that `‖M_{μ, α} f‖_{L^q(μ)} ≤ C * ‖f‖_{L^p(μ)}`. -/
theorem exists_eLpNorm_fractionalMaximalFunction_le {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 ≤ α)
    (hαn : α < finrank ℝ E) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F,
      eLpNorm (fractionalMaximalFunction μ α f) q μ ≤ C * eLpNorm f p μ :=
  let ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_uncenteredFractionalMaximalFunction_le (F := F) μ hα hαn hp hpq
  ⟨C, hC_pos, fun f ↦
    (eLpNorm_fractionalMaximalFunction_le_eLpNorm_uncenteredFractionalMaximalFunction
      μ α f q).trans (hC f)⟩

end WeakAndStrongBounds

end MeasureTheory
