module

public import PaperLib.Geometry.IndexTheory.BismutGoetteGenus
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Inverse-Square Cotangent Series and Rescaled Sine-Squared Limits

This module derives the Mittag-Leffler partial-fraction series for the inverse squared sine
function on both `ℂ \ ℤ` and `ℝ \ ℤ` by differentiating the cotangent difference expansion
`Complex.cot_sub_cot_series_rep`, together with rescaled arithmetic-progression series and their
asymptotic limits as the step size grows without bound.

## Main declarations

* `Complex.summable_one_div_add_sq`: unconditional summability of `k ↦ 1 / (z + k) ^ 2` over `ℤ`.
* `Complex.tsum_one_div_add_sq_eq_pi_sq_div_sin_sq`:
  `∑' k : ℤ, 1 / (z + k) ^ 2 = π ^ 2 / sin (π * z) ^ 2` for `z ∈ Complex.integerComplement`.
* `Real.summable_one_div_add_sq`, `Real.tsum_one_div_add_sq_eq_pi_sq_div_sin_sq`: real-axis
  counterparts of the inverse-square series identity for `x ∉ ℤ`.
* `Real.summable_one_div_add_mul_sq`, `Real.not_summable_one_div_add_zero_mul_sq`,
  `Real.tsum_one_div_add_mul_sq_eq`: rescaled series `∑' k : ℤ, 1 / (a + b * k) ^ 2` for `b ≠ 0`,
  together with failure of summability at `b = 0` when `a ≠ 0`.
* `Real.tsum_one_div_half_add_sq`: exact evaluation `∑' k : ℤ, 1 / (1 / 2 + k) ^ 2 = π ^ 2`.
* `Real.tendsto_pi_sq_div_mul_sq_sin_sq_zero_cocompact`,
  `Real.tendsto_pi_sq_div_mul_sq_sin_sq_zero`, `Real.tendsto_pi_sq_div_mul_sq_sin_sq_zero_atBot`:
  limit `π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2) → 1 / x ^ 2` along `cocompact ℝ`, `atTop`, and
  `atBot` for `x ≠ 0`.
* `Real.tendsto_pi_sq_div_mul_sq_sin_sq_shift_cocompact`,
  `Real.tendsto_pi_sq_div_mul_sq_sin_sq_shift`,
  `Real.tendsto_pi_sq_div_mul_sq_sin_sq_shift_atBot`:
  vanishing limit `π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2) → 0` along `cocompact ℝ`,
  `atTop`, and `atBot` when `c ∉ ℤ`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

private lemma eventually_abs_int_ge {M : ℝ} (hM : 0 < M) :
    ∀ᶠ k : ℤ in atBot ⊔ atTop, M ≤ |(k : ℝ)| := by
  rw [eventually_sup]
  refine ⟨(eventually_le_atBot (⌊-M⌋ - 1)).mono fun k hk ↦ ?_,
    (eventually_ge_atTop (⌈M⌉ + 1)).mono fun k hk ↦ ?_⟩
  · have h1 : (k : ℝ) ≤ (⌊-M⌋ : ℝ) - 1 := by exact_mod_cast hk
    have hkR : (k : ℝ) ≤ -M - 1 := by linarith [Int.floor_le (-M)]
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : (⌈M⌉ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hkR : M ≤ (k : ℝ) := by linarith [Int.le_ceil M]
    rw [abs_of_pos (by linarith)]; exact hkR

private lemma summable_const_div_int_sq (C : ℝ) :
    Summable fun k : ℤ ↦ C / (k : ℝ) ^ 2 := by
  simpa [div_eq_mul_inv, mul_comm] using
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C

private lemma half_abs_int_le_norm_add {z : ℂ} {k : ℤ} (hz : 2 * ‖z‖ ≤ |(k : ℝ)|) :
    |(k : ℝ)| / 2 ≤ ‖z + k‖ := by
  have htr := norm_sub_norm_le (k : ℂ) (-z)
  rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_intCast] at htr
  linarith

/-- Unconditional summability over `ℤ` of the inverse-square terms `1 / (z + k) ^ 2`. -/
theorem summable_one_div_add_sq (z : ℂ) :
    Summable fun k : ℤ ↦ 1 / (z + k) ^ 2 := by
  refine Summable.of_norm_bounded_eventually (summable_const_div_int_sq 4) ?_
  rw [Int.cofinite_eq]
  have hM0 : 0 < max 1 (2 * ‖z‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
  have h1 := half_abs_int_le_norm_add ((le_max_right _ _).trans hk)
  have hsq : (k : ℝ) ^ 2 / 4 ≤ ‖(z + k) ^ 2‖ := by
    calc (k : ℝ) ^ 2 / 4 = (|(k : ℝ)| / 2) ^ 2 := by rw [← sq_abs]; ring
      _ ≤ ‖z + k‖ ^ 2 := by gcongr
      _ = ‖(z + k) ^ 2‖ := (norm_pow _ 2).symm
  have hk2_pos : 0 < (k : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_pos hk_pos 2
  rw [norm_div, norm_one]
  calc 1 / ‖(z + k) ^ 2‖ ≤ 1 / ((k : ℝ) ^ 2 / 4) :=
        one_div_le_one_div_of_le (div_pos hk2_pos (by norm_num)) hsq
    _ = 4 / (k : ℝ) ^ 2 := by ring

private lemma hasDerivAt_pi_mul_cot_pi_mul {z : ℂ} (hz : z ∈ integerComplement) :
    HasDerivAt (fun w : ℂ ↦ (π : ℂ) * cot ((π : ℂ) * w))
      (-((π : ℂ) ^ 2 / sin ((π : ℂ) * z) ^ 2)) z := by
  have hsin : sin ((π : ℂ) * z) ≠ 0 := sin_pi_mul_ne_zero hz
  have hmul : HasDerivAt (fun w : ℂ ↦ (π : ℂ) * w) (π : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (π : ℂ)
  have hcos : HasDerivAt (fun w : ℂ ↦ cos ((π : ℂ) * w))
      (-sin ((π : ℂ) * z) * (π : ℂ)) z :=
    (hasDerivAt_cos ((π : ℂ) * z)).comp z hmul
  have hsin_d : HasDerivAt (fun w : ℂ ↦ sin ((π : ℂ) * w))
      (cos ((π : ℂ) * z) * (π : ℂ)) z :=
    (hasDerivAt_sin ((π : ℂ) * z)).comp z hmul
  have hcot_div : HasDerivAt (fun w : ℂ ↦ cos ((π : ℂ) * w) / sin ((π : ℂ) * w))
      ((-sin ((π : ℂ) * z) * (π : ℂ) * sin ((π : ℂ) * z) -
          cos ((π : ℂ) * z) * (cos ((π : ℂ) * z) * (π : ℂ))) /
        sin ((π : ℂ) * z) ^ 2) z :=
    hcos.fun_div hsin_d hsin
  have hcot : HasDerivAt (fun w : ℂ ↦ cot ((π : ℂ) * w))
      (-((π : ℂ) / sin ((π : ℂ) * z) ^ 2)) z := by
    have hfun : (fun w : ℂ ↦ cos ((π : ℂ) * w) / sin ((π : ℂ) * w)) =
        fun w : ℂ ↦ cot ((π : ℂ) * w) := by
      ext w
      exact (cot_eq_cos_div_sin ((π : ℂ) * w)).symm
    have hval : (-sin ((π : ℂ) * z) * (π : ℂ) * sin ((π : ℂ) * z) -
          cos ((π : ℂ) * z) * (cos ((π : ℂ) * z) * (π : ℂ))) /
        sin ((π : ℂ) * z) ^ 2 = -((π : ℂ) / sin ((π : ℂ) * z) ^ 2) := by
      have hnum : -sin ((π : ℂ) * z) * (π : ℂ) * sin ((π : ℂ) * z) -
          cos ((π : ℂ) * z) * (cos ((π : ℂ) * z) * (π : ℂ)) =
          -(π : ℂ) * (sin ((π : ℂ) * z) ^ 2 + cos ((π : ℂ) * z) ^ 2) := by ring
      rw [hnum, sin_sq_add_cos_sq, mul_one, neg_div]
    rw [hfun] at hcot_div
    exact hcot_div.congr_deriv hval
  have hid : (π : ℂ) * -((π : ℂ) / sin ((π : ℂ) * z) ^ 2) =
      -((π : ℂ) ^ 2 / sin ((π : ℂ) * z) ^ 2) := by ring
  exact (hcot.const_mul (π : ℂ)).congr_deriv hid

/-- Mittag-Leffler inverse-square series identity for `π^2 / sin(π z)^2` on `ℂ \ ℤ`. -/
theorem tsum_one_div_add_sq_eq_pi_sq_div_sin_sq {z : ℂ} (hz : z ∈ integerComplement) :
    ∑' k : ℤ, 1 / (z + k) ^ 2 = (π : ℂ) ^ 2 / sin ((π : ℂ) * z) ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_compl_range_intCast z hz
  let M : ℝ := max 1 (2 * (‖z‖ + δ / 2))
  let bound : ℤ → ℝ := fun k ↦ if |(k : ℝ)| < M then 4 / δ ^ 2 else 4 / (k : ℝ) ^ 2
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbound_sum : Summable bound := by
    refine (summable_const_div_int_sq 4).of_norm_bounded_eventually ?_
    rw [Int.cofinite_eq]
    refine (eventually_abs_int_ge hM_pos).mono fun k hk ↦ ?_
    have hk_not : ¬ |(k : ℝ)| < M := not_lt.mpr hk
    dsimp [bound]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not)]
    simp [abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) / (k : ℝ) ^ 2)]
  have hterm_tendsto : ∀ k : ℤ,
      Tendsto (fun w : ℂ ↦ 1 / ((z + k) * (w + k))) (𝓝[≠] z) (𝓝 (1 / (z + k) ^ 2)) := by
    intro k
    have hzk : z + k ≠ 0 := integerComplement_add_ne_zero hz k
    have hmul_ne : (z + k) * (z + k) ≠ 0 := mul_ne_zero hzk hzk
    have hcont : ContinuousAt (fun w : ℂ ↦ 1 / ((z + k) * (w + k))) z := by
      fun_prop (disch := exact hmul_ne)
    simpa [sq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbound_ev : ∀ᶠ w in 𝓝[≠] z, ∀ k : ℤ, ‖1 / ((z + k) * (w + k))‖ ≤ bound k := by
    refine Filter.eventually_of_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (half_pos hδ_pos))) fun w hw k ↦ ?_
    have hw_norm : ‖w‖ ≤ ‖z‖ + δ / 2 := by
      have hwz : ‖w - z‖ ≤ δ / 2 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ δ / 2 + ‖z‖ := by gcongr
        _ = ‖z‖ + δ / 2 := add_comm _ _
    have hdist_k : δ ≤ ‖z + k‖ := by
      by_contra hlt
      push Not at hlt
      have hmem : ((-k : ℤ) : ℂ) ∈ Metric.ball z δ := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, sub_neg_eq_add, add_comm] using hlt
      exact (hδ_ball hmem) ⟨-k, rfl⟩
    have hzk_half : δ / 2 ≤ ‖z + k‖ := by linarith
    have hwk_half : δ / 2 ≤ ‖w + k‖ := by
      have hwz : ‖w - z‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have htr := norm_sub_norm_le (z + k) (z - w)
      rw [show (z + k) - (z - w) = w + k by ring, norm_sub_rev] at htr
      linarith
    dsimp [bound]
    split_ifs with hkM
    · rw [norm_div, norm_one, norm_mul]
      have hprod : δ ^ 2 / 4 ≤ ‖z + k‖ * ‖w + k‖ := by
        calc δ ^ 2 / 4 = (δ / 2) * (δ / 2) := by ring
          _ ≤ ‖z + k‖ * ‖w + k‖ := mul_le_mul hzk_half hwk_half (by positivity) (by positivity)
      calc 1 / (‖z + k‖ * ‖w + k‖) ≤ 1 / (δ ^ 2 / 4) :=
            one_div_le_one_div_of_le (by positivity) hprod
        _ = 4 / δ ^ 2 := by ring
    · have hk_ge : M ≤ |(k : ℝ)| := le_of_not_gt hkM
      have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM_pos hk_ge
      have h1 := half_abs_int_le_norm_add
        (by linarith [le_max_right 1 (2 * (‖z‖ + δ / 2))] : 2 * ‖z‖ ≤ |(k : ℝ)|)
      have h2 := half_abs_int_le_norm_add
        (by linarith [le_max_right 1 (2 * (‖z‖ + δ / 2))] : 2 * ‖w‖ ≤ |(k : ℝ)|)
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_pos hk_pos 2
      have hprod : (k : ℝ) ^ 2 / 4 ≤ ‖z + k‖ * ‖w + k‖ := by
        calc (k : ℝ) ^ 2 / 4 = (|(k : ℝ)| / 2) * (|(k : ℝ)| / 2) := by rw [← sq_abs]; ring
          _ ≤ ‖z + k‖ * ‖w + k‖ := mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [norm_div, norm_one, norm_mul]
      calc 1 / (‖z + k‖ * ‖w + k‖) ≤ 1 / ((k : ℝ) ^ 2 / 4) :=
            one_div_le_one_div_of_le (div_pos hk2_pos (by norm_num)) hprod
        _ = 4 / (k : ℝ) ^ 2 := by ring
  have hrhs : Tendsto (fun w : ℂ ↦ ∑' k : ℤ, 1 / ((z + k) * (w + k))) (𝓝[≠] z)
      (𝓝 (∑' k : ℤ, 1 / (z + k) ^ 2)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hterm_tendsto hbound_ev
  have hlhs : Tendsto (fun w : ℂ ↦
      ((π : ℂ) * cot ((π : ℂ) * z) - (π : ℂ) * cot ((π : ℂ) * w)) / (w - z))
      (𝓝[≠] z) (𝓝 ((π : ℂ) ^ 2 / sin ((π : ℂ) * z) ^ 2)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_pi_mul_cot_pi_mul hz)).neg
    rw [neg_neg] at hs
    refine hs.congr fun w ↦ ?_
    simp [slope_def_field, div_eq_mul_inv]
    ring
  have hev_eq : (fun w : ℂ ↦
      ((π : ℂ) * cot ((π : ℂ) * z) - (π : ℂ) * cot ((π : ℂ) * w)) / (w - z)) =ᶠ[𝓝[≠] z]
      (fun w : ℂ ↦ ∑' k : ℤ, 1 / ((z + k) * (w + k))) := by
    have hmem : ({z}ᶜ : Set ℂ) ∩ Metric.ball z δ ∈ 𝓝[≠] z :=
      inter_mem_nhdsWithin {z}ᶜ (Metric.ball_mem_nhds z hδ_pos)
    refine Eventually.mono hmem fun w ⟨hw_ne, hw_ball⟩ ↦ ?_
    have hw_ic : w ∈ integerComplement := hδ_ball hw_ball
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr (by simpa using hw_ne)
    dsimp only
    rw [cot_sub_cot_series_rep hz hw_ic, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    field_simp [hwz]
  exact tendsto_nhds_unique (hrhs.congr' hev_eq.symm) hlhs

end Complex

namespace Real

/-- Unconditional summability over `ℤ` of `k ↦ 1 / (x + k) ^ 2` for real `x`. -/
theorem summable_one_div_add_sq (x : ℝ) :
    Summable fun k : ℤ ↦ 1 / (x + k) ^ 2 := by
  have hc := Complex.summable_one_div_add_sq (x : ℂ)
  rw [← Complex.summable_ofReal]
  refine hc.congr fun k ↦ ?_
  simp

/-- Inverse-square cotangent series identity on `ℝ \ ℤ`:
`∑' k : ℤ, 1 / (x + k) ^ 2 = π ^ 2 / sin (π * x) ^ 2`. -/
theorem tsum_one_div_add_sq_eq_pi_sq_div_sin_sq {x : ℝ} (hx : ∀ k : ℤ, x + k ≠ 0) :
    ∑' k : ℤ, 1 / (x + k) ^ 2 = π ^ 2 / sin (π * x) ^ 2 := by
  have hxC : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have hkx : (k : ℝ) = x := Complex.ofReal_inj.mp (by simpa using hk)
    exact hx (-k) (by push_cast; linarith)
  have hC := Complex.tsum_one_div_add_sq_eq_pi_sq_div_sin_sq hxC
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_tsum]
  push_cast
  simpa using hC

/-- Unconditional summability over `ℤ` of the rescaled series `k ↦ 1 / (a + b * k) ^ 2`
when `b ≠ 0`. -/
theorem summable_one_div_add_mul_sq (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Summable fun k : ℤ ↦ 1 / (a + b * k) ^ 2 := by
  have h := (summable_one_div_add_sq (a / b)).mul_left (1 / b ^ 2)
  refine h.congr fun k ↦ ?_
  field_simp [hb]

/-- Failure of summability of `k ↦ 1 / (a + 0 * k) ^ 2` when `a ≠ 0`, showing that `b ≠ 0` is
necessary in `Real.summable_one_div_add_mul_sq`. -/
theorem not_summable_one_div_add_zero_mul_sq {a : ℝ} (ha : a ≠ 0) :
    ¬ Summable fun k : ℤ ↦ 1 / (a + 0 * k) ^ 2 := by
  intro hsum
  simp only [zero_mul, add_zero] at hsum
  have h0 : 1 / a ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_cofinite_zero
  exact (one_div_ne_zero (pow_ne_zero 2 ha)) h0

/-- Rescaled inverse-square series identity for `a + b * k` avoiding `0` with `b ≠ 0`. -/
theorem tsum_one_div_add_mul_sq_eq {a b : ℝ} (hb : b ≠ 0) (hab : ∀ k : ℤ, a + b * k ≠ 0) :
    ∑' k : ℤ, 1 / (a + b * k) ^ 2 = π ^ 2 / (b ^ 2 * sin (π * a / b) ^ 2) := by
  have hab' : ∀ k : ℤ, a / b + k ≠ 0 := fun k hk ↦
    hab k (by calc a + b * k = b * (a / b + k) := by field_simp [hb]
      _ = 0 := by rw [hk, mul_zero])
  have hmul : (fun k : ℤ ↦ 1 / (a + b * k) ^ 2) =
      fun k : ℤ ↦ (1 / b ^ 2) * (1 / (a / b + k) ^ 2) := by
    ext k
    field_simp [hb]
  rw [hmul, tsum_mul_left, tsum_one_div_add_sq_eq_pi_sq_div_sin_sq hab']
  rw [mul_div_assoc']
  ring_nf

/-- Concrete evaluation at `x = 1 / 2`: `∑' k : ℤ, 1 / (1 / 2 + k) ^ 2 = π ^ 2`. -/
theorem tsum_one_div_half_add_sq :
    ∑' k : ℤ, 1 / ((1 / 2 : ℝ) + k) ^ 2 = π ^ 2 := by
  have hx : ∀ k : ℤ, (1 / 2 : ℝ) + k ≠ 0 := by
    intro k hk
    have h2 : (1 + 2 * k : ℤ) = 0 := by
      exact_mod_cast (show ((1 + 2 * k : ℤ) : ℝ) = 0 by push_cast; linarith)
    omega
  rw [tsum_one_div_add_sq_eq_pi_sq_div_sin_sq hx]
  have hsin : sin (π * (1 / 2 : ℝ)) = 1 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, sin_pi_div_two]
  rw [hsin, one_pow, div_one]

private lemma eventually_ne_zero_cocompact :
    ∀ᶠ b : ℝ in cocompact ℝ, b ≠ 0 := by
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  refine ⟨(eventually_le_atBot (-1)).mono fun b hb h0 ↦ by linarith,
    (eventually_ge_atTop 1).mono fun b hb h0 ↦ by linarith⟩

private lemma tendsto_const_div_cocompact (c : ℝ) :
    Tendsto (fun b : ℝ ↦ c / b) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  exact tendsto_sup.mpr
    ⟨tendsto_const_nhds.div_atBot tendsto_id, tendsto_const_nhds.div_atTop tendsto_id⟩

/-- As `|b| → ∞` along `cocompact ℝ`, `π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2)` converges to
`1 / x ^ 2` for `x ≠ 0`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_zero_cocompact {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2))
      (cocompact ℝ) (𝓝 (1 / x ^ 2)) := by
  have hp_ne : π * x ≠ 0 := mul_ne_zero pi_ne_zero hx
  have hu : Tendsto (fun b : ℝ ↦ π * x / b) (cocompact ℝ) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_div_cocompact (π * x), ?_⟩
    exact eventually_ne_zero_cocompact.mono fun b hb ↦ div_ne_zero hp_ne hb
  have hs : Tendsto (fun b : ℝ ↦ sin (π * x / b) / (π * x / b)) (cocompact ℝ) (𝓝 1) :=
    tendsto_sin_div_nhdsNE_zero.comp hu
  have hquot : Tendsto (fun b : ℝ ↦ (1 / x ^ 2) / (sin (π * x / b) / (π * x / b)) ^ 2)
      (cocompact ℝ) (𝓝 ((1 / x ^ 2) / (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.div (hs.pow 2) (by norm_num)
  have hlim : (1 / x ^ 2) / (1 : ℝ) ^ 2 = 1 / x ^ 2 := by norm_num
  rw [hlim] at hquot
  refine hquot.congr' (eventually_ne_zero_cocompact.mono fun b hb ↦ ?_)
  by_cases hsin : sin (π * x / b) = 0
  · simp [hsin]
  · field_simp [hb, hx, pi_ne_zero, hsin]

/-- As `b → ∞`, `π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2)` converges to `1 / x ^ 2` for `x ≠ 0`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2)) atTop (𝓝 (1 / x ^ 2)) :=
  (tendsto_pi_sq_div_mul_sq_sin_sq_zero_cocompact hx).mono_left atTop_le_cocompact

/-- As `b → -∞`, `π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2)` converges to `1 / x ^ 2` for `x ≠ 0`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_zero_atBot {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * x / b) ^ 2)) atBot (𝓝 (1 / x ^ 2)) :=
  (tendsto_pi_sq_div_mul_sq_sin_sq_zero_cocompact hx).mono_left atBot_le_cocompact

/-- As `|b| → ∞` along `cocompact ℝ`, `π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2)` converges
to `0` whenever `c ∉ ℤ`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_shift_cocompact {x c : ℝ} (hc : ∀ k : ℤ, c ≠ k) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2))
      (cocompact ℝ) (𝓝 0) := by
  have harg : Tendsto (fun b : ℝ ↦ π * (x + c * b) / b) (cocompact ℝ) (𝓝 (π * c)) := by
    have h0 : Tendsto (fun b : ℝ ↦ π * x / b + π * c) (cocompact ℝ) (𝓝 (0 + π * c)) :=
      (tendsto_const_div_cocompact (π * x)).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' (eventually_ne_zero_cocompact.mono fun b hb ↦ ?_)
    field_simp [hb]
  have hsin_c : sin (π * c) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h0
    exact hc k (mul_left_cancel₀ pi_ne_zero (by linarith))
  have hsin_lim : Tendsto (fun b : ℝ ↦ sin (π * (x + c * b) / b) ^ 2)
      (cocompact ℝ) (𝓝 (sin (π * c) ^ 2)) :=
    (continuous_sin.continuousAt.tendsto.comp harg).pow 2
  have hinv_b2 : Tendsto (fun b : ℝ ↦ 1 / b ^ 2) (cocompact ℝ) (𝓝 0) := by
    have hinv := (tendsto_const_div_cocompact (1 : ℝ)).pow 2
    simpa [div_pow, one_pow] using hinv
  have hprod : Tendsto
      (fun b : ℝ ↦ (1 / b ^ 2) * (π ^ 2 / sin (π * (x + c * b) / b) ^ 2))
      (cocompact ℝ) (𝓝 (0 * (π ^ 2 / sin (π * c) ^ 2))) :=
    hinv_b2.mul (tendsto_const_nhds.div hsin_lim (pow_ne_zero 2 hsin_c))
  rw [zero_mul] at hprod
  refine hprod.congr fun b ↦ ?_
  ring

/-- As `b → ∞`, `π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2)` converges to `0` whenever
`c ∉ ℤ`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_shift {x c : ℝ} (hc : ∀ k : ℤ, c ≠ k) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2)) atTop (𝓝 0) :=
  (tendsto_pi_sq_div_mul_sq_sin_sq_shift_cocompact hc).mono_left atTop_le_cocompact

/-- As `b → -∞`, `π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2)` converges to `0` whenever
`c ∉ ℤ`. -/
theorem tendsto_pi_sq_div_mul_sq_sin_sq_shift_atBot {x c : ℝ} (hc : ∀ k : ℤ, c ≠ k) :
    Tendsto (fun b : ℝ ↦ π ^ 2 / (b ^ 2 * sin (π * (x + c * b) / b) ^ 2)) atBot (𝓝 0) :=
  (tendsto_pi_sq_div_mul_sq_sin_sq_shift_cocompact hc).mono_left atBot_le_cocompact

end Real
