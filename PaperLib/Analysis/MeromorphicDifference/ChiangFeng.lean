module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import Mathlib.Analysis.Meromorphic.NormalForm

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Chiang--Feng Shift Proximity Estimates and Linear Difference Deficiency Bounds

This module formalizes the Chiang--Feng shift proximity theorem for meromorphic functions of finite
Nevanlinna order on `ℂ` together with its linear difference zero-deficiency bound:

1. **Arbitrary-Exponent Negative-Power Circle Averages**
   (`ValueDistribution.circleAverage_norm_sub_rpow_neg_le`,
   `ValueDistribution.circleIntegrable_norm_sub_rpow_neg`): for any `0 < r`, any exponent
   `0 < α < 1`, and any center `u : ℂ`, `w ↦ ‖w - u‖ ^ (-α)` is circle-integrable on `sphere 0 r`
   with circle average at most `2 / (1 - α) * r ^ (-α)`.
2. **Chiang--Feng Shift Proximity Theorem**
   (`ValueDistribution.proximity_shift_div_shift_isBigO_rpow`,
   `ValueDistribution.proximity_shift_div_isBigO_rpow`): for any meromorphic function `f : ℂ → ℂ`
   of finite order `HasOrderLE f σ` (`0 ≤ σ`), any complex shifts `η₁, η₂ : ℂ`, and every `ε > 0`,
   `proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ =O[atTop] fun r ↦ r ^ (σ - 1 + ε)` (and
   similarly `proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop] fun r ↦ r ^ (σ - 1 + ε)`).
3. **Linear Difference Zero-Counting Deficiency Bound**
   (`ValueDistribution.characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq` and its
   `MeromorphicNFOn` and `Differentiable` specializations):
   if `∑ j : Fin (m + 1), a j z * f (z + c j) = F z` codiscretely on `ℂ` with `F` not codiscretely
   zero, coefficients `a j` and right-hand side `F` of order at most `β ≥ 0`, and `f` of order at
   most `σ ≥ 0`, then `characteristic f ⊤ r - logCounting f 0 r = O(r ^ (max β (σ - 1) + ε))` for
   every `ε > 0`.

## Main declarations

* `ValueDistribution.circleAverage_norm_sub_rpow_neg_le`,
  `ValueDistribution.circleIntegrable_norm_sub_rpow_neg`
* `ValueDistribution.proximity_shift_div_shift_isBigO_rpow`,
  `ValueDistribution.proximity_shift_div_isBigO_rpow`
* `ValueDistribution.not_eventuallyEq_codiscrete_zero_of_meromorphicNFOn`,
  `ValueDistribution.not_eventuallyEq_codiscrete_zero_of_differentiable`,
  `ValueDistribution.characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq`,
  `ValueDistribution.characteristic_sub_logCounting_zero_isBigO_of_meromorphicNFOn`,
  `ValueDistribution.characteristic_sub_logCounting_zero_isBigO_of_differentiable`
-/

@[expose] public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate

namespace ValueDistribution

/-! ### Section 1: Arbitrary-Exponent Negative-Power Circle Averages -/

section NegativePowerCircleAverage

private lemma half_mul_abs_sin_le_norm_circleMap_sub_nonneg {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (θ : ℝ) :
    r / 2 * |Real.sin (θ / 2)| ≤ ‖circleMap 0 r θ - (a : ℂ)‖ := by
  have hsq : (r / 2 * |Real.sin (θ / 2)|) ^ 2 ≤ ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 := by
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hnormSq : ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 =
        (r - a) ^ 2 + 4 * r * a * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply,
        (show (circleMap 0 r θ - (a : ℂ)).re = r * Real.cos θ - a by simp [circleMap]),
        (show (circleMap 0 r θ - (a : ℂ)).im = r * Real.sin θ by simp [circleMap])]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * r * a * hc2
    rw [hnormSq, mul_pow, sq_abs]
    have hs_le : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
    rcases le_or_gt (r / 2) a with har | har
    · nlinarith [sq_nonneg (r - a), sq_nonneg (Real.sin (θ / 2))]
    · nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * r) ha)
        (sq_nonneg (Real.sin (θ / 2)))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

private lemma intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le {r a α : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hα0 : 0 < α) (hα1 : α < 1) :
    IntervalIntegrable (fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)) volume 0 (2 * π) ∧
      ∫ θ in 0..2 * π, ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α) ≤
        4 * π / (1 - α) * r ^ (-α) := by
  let f : ℝ → ℝ := fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)
  let g₁ : ℝ → ℝ := fun θ ↦ (r / (2 * π)) ^ (-α) * θ ^ (-α)
  have hg₁_int : IntervalIntegrable g₁ volume 0 π :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -α)).const_mul _
  have hf_meas : Measurable f :=
    (show Continuous fun θ : ℝ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ by fun_prop).measurable.pow_const _
  have hle₁ : ∀ θ ∈ Ioc (0 : ℝ) π, f θ ≤ g₁ θ := fun θ hθ ↦ by
    have hsin : θ / π ≤ Real.sin (θ / 2) := by
      simpa [(show 2 / π * (θ / 2) = θ / π by ring)] using
        Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    have hbound : r / (2 * π) * θ ≤ ‖circleMap 0 r θ - (a : ℂ)‖ :=
      (show r / (2 * π) * θ = r / 2 * (θ / π) by ring).le.trans <|
        (mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by positivity)).trans
          (half_mul_abs_sin_le_norm_circleMap_sub_nonneg hr ha θ)
    exact (Real.rpow_le_rpow_of_nonpos
      (mul_pos (div_pos hr (mul_pos zero_lt_two Real.pi_pos)) hθ.1) hbound
      (by linarith)).trans_eq (Real.mul_rpow (by positivity) hθ.1.le)
  have hf_int₁ : IntervalIntegrable f volume 0 π := by
    refine hg₁_int.mono_fun' hf_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle₁ θ hθ
  have hsymm : ∀ θ : ℝ, f (2 * π - θ) = f θ := fun θ ↦ by
    change ‖circleMap 0 r (2 * π - θ) - (a : ℂ)‖ ^ (-α) = ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-α)
    have hconj : conj (circleMap 0 r θ - (a : ℂ)) = circleMap 0 r (2 * π - θ) - (a : ℂ) := by
      rw [map_sub, Complex.conj_ofReal, conj_circleMap_zero]
      have hper := periodic_circleMap 0 r (-θ)
      rw [neg_add_eq_sub] at hper
      rw [← hper]
    rw [← hconj, RCLike.norm_conj]
  have hf_int₂ : IntervalIntegrable f volume π (2 * π) := by
    have hcomp := hf_int₁.comp_sub_left (2 * π)
    rw [show (2 * π - 0 : ℝ) = 2 * π by ring, show (2 * π - π : ℝ) = π by ring] at hcomp
    simpa only [hsymm] using hcomp.symm
  refine ⟨hf_int₁.trans hf_int₂, ?_⟩
  have hint_eq : ∫ θ in π..2 * π, f θ = ∫ θ in 0..π, f θ := by
    have h := intervalIntegral.integral_comp_sub_left f (2 * π) (a := π) (b := 2 * π)
    rw [show (2 * π - 2 * π : ℝ) = 0 by ring, show (2 * π - π : ℝ) = π by ring] at h
    simpa only [hsymm] using h
  have hint₁_le : ∫ θ in 0..π, f θ ≤ 2 * π / (1 - α) * r ^ (-α) := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hg₁_eval : ∫ θ in 0..π, g₁ θ = 2 ^ α * π / (1 - α) * r ^ (-α) := by
      change ∫ θ in 0..π, (r / (2 * π)) ^ (-α) * θ ^ (-α) = 2 ^ α * π / (1 - α) * r ^ (-α)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
        Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
        Real.div_rpow hr.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2 * π),
        Real.mul_rpow zero_le_two Real.pi_pos.le, div_inv_eq_mul]
      have hpi_pow : π ^ α * π ^ (-α + 1) = π := by
        rw [← Real.rpow_add Real.pi_pos]
        norm_num
      calc r ^ (-α) * (2 ^ α * π ^ α) * (π ^ (-α + 1) / (-α + 1))
          = r ^ (-α) * 2 ^ α * (π ^ α * π ^ (-α + 1)) / (-α + 1) := by ring
        _ = 2 ^ α * π / (1 - α) * r ^ (-α) := by rw [hpi_pow]; ring
    have h2pow : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le).trans_eq (Real.rpow_one 2)
    have hrpow_nn : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr.le _
    exact (intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hf_int₁ hg₁_int fun θ hθ ↦
      hle₁ θ ⟨hθ.1, hθ.2.le⟩).trans <| hg₁_eval.le.trans <|
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow Real.pi_pos.le)
            h1α_pos.le) hrpow_nn
  change ∫ θ in 0..2 * π, f θ ≤ 4 * π / (1 - α) * r ^ (-α)
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int₁ hf_int₂, hint_eq]
  exact (add_le_add hint₁_le hint₁_le).trans_eq (by ring)

/-- For any positive radius `0 < r`, any exponent `0 < α < 1`, and any complex center `u : ℂ`,
the function `w ↦ ‖w - u‖ ^ (-α)` is circle-integrable on `sphere 0 r` with circle average at most
`2 / (1 - α) * r ^ (-α)`. -/
private
theorem circleAverage_norm_sub_rpow_neg_le {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1)
    (u : ℂ) :
    CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ∧
      circleAverage (fun w ↦ ‖w - u‖ ^ (-α)) 0 r ≤ 2 / (1 - α) * r ^ (-α) := by
  let h : ℂ → ℝ := fun w ↦ ‖w - u‖ ^ (-α)
  let h₀ : ℂ → ℝ := fun w ↦ ‖w - (‖u‖ : ℂ)‖ ^ (-α)
  obtain ⟨hh₀_int, hh₀_le⟩ :=
    intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le hr (norm_nonneg u) hα0 hα1
  have hrot : ∀ θ : ℝ, h (circleMap 0 r (θ + Complex.arg u)) = h₀ (circleMap 0 r θ) := fun θ ↦ by
    change ‖circleMap 0 r (θ + Complex.arg u) - u‖ ^ (-α) =
      ‖circleMap 0 r θ - (‖u‖ : ℂ)‖ ^ (-α)
    have hmul : circleMap 0 1 (Complex.arg u) * (circleMap 0 r θ - (‖u‖ : ℂ)) =
        circleMap 0 r (θ + Complex.arg u) - u := by
      have hc1 : circleMap 0 1 (Complex.arg u) * circleMap 0 r θ =
          circleMap 0 r (θ + Complex.arg u) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
        rw [add_mul, Complex.exp_add]; ring
      have hc2 : circleMap 0 1 (Complex.arg u) * (‖u‖ : ℂ) = u := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I u
      rw [mul_sub, hc1, hc2]
    rw [← hmul, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  have hh_int : CircleIntegrable h 0 r := by
    rw [circleIntegrable_def]
    have hper : Function.Periodic (fun θ ↦ h (circleMap 0 r θ)) (2 * π) :=
      (periodic_circleMap 0 r).comp h
    have hper_int := hper.intervalIntegrable_iff (t₁ := Complex.arg u) (t₂ := 0)
    rw [zero_add] at hper_int
    refine hper_int.mp ?_
    have hh_rot : IntervalIntegrable (fun θ ↦ h (circleMap 0 r (θ + Complex.arg u)))
        volume 0 (2 * π) := by simpa only [hrot] using hh₀_int
    simpa only [neg_add_cancel_right, zero_sub, neg_neg, sub_neg_eq_add, zero_add,
      add_comm (2 * π) (Complex.arg u)] using hh_rot.comp_add_right (-Complex.arg u)
  refine ⟨hh_int, ?_⟩
  change circleAverage h 0 r ≤ 2 / (1 - α) * r ^ (-α)
  rw [circleAverage_eq_integral_add (Complex.arg u), smul_eq_mul,
    intervalIntegral.integral_congr fun θ _ ↦ hrot θ]
  exact (mul_le_mul_of_nonneg_left hh₀_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by field_simp [Real.pi_ne_zero]; ring)

/-- Circle-integrability of `fun w ↦ ‖w - u‖ ^ (-α)` on `sphere 0 r` for `0 < r` and
`0 < α < 1`. -/
private
theorem circleIntegrable_norm_sub_rpow_neg {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α < 1)
    (u : ℂ) :
    CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-α)) 0 r :=
  (circleAverage_norm_sub_rpow_neg_le hr hα0 hα1 u).1

end NegativePowerCircleAverage

/-! ### Section 2: Chiang--Feng Shift Proximity Estimate -/

section ShiftProximity

private lemma isBigO_const_rpow_atTop (C : ℝ) {σ' : ℝ} (hσ' : 0 < σ') :
    (fun _ : ℝ ↦ C) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
  (isLittleO_const_left.mpr <| .inr <|
    tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hσ')).isBigO

private lemma isBigO_of_eventually_nonneg_le {u v : ℝ → ℝ} (hu : ∀ᶠ r in atTop, 0 ≤ u r)
    (hle : u ≤ᶠ[atTop] v) {w : ℝ → ℝ} (hvw : v =O[atTop] w) :
    u =O[atTop] w :=
  (IsBigO.of_norm_eventuallyLE <| (hu.and hle).mono fun _ ⟨h0, huv⟩ ↦
    (Real.norm_of_nonneg h0).trans_le huv).trans hvw

private lemma real_log_one_add_le_rpow_div {u α : ℝ} (hu : 0 ≤ u) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.log (1 + u) ≤ u ^ α / α := by
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_ge : 1 ≤ 1 + u := by linarith
  have hp : (1 + u)⁻¹ ≤ (1 + u) ^ (-α) := by
    rw [← Real.rpow_neg_one (1 + u)]
    exact Real.rpow_le_rpow_of_exponent_le h1u_ge (by linarith)
  have hq : u / (1 + u) ≤ u ^ α * (1 + u) ^ (-α) := by
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp only [zero_div]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (by positivity) _)
    · have hdiv_pos : 0 < u / (1 + u) := div_pos hu_pos h1u_pos
      have hdiv_le : u / (1 + u) ≤ 1 := (div_le_one h1u_pos).mpr (by linarith)
      have hrpow := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hα1
      rw [Real.rpow_one, Real.div_rpow hu h1u_pos.le] at hrpow
      rw [Real.rpow_neg h1u_pos.le, ← div_eq_mul_inv]
      exact hrpow
  have hsum_ge : 1 ≤ (1 + u ^ α) * (1 + u) ^ (-α) := by
    have h1 : (1 + u)⁻¹ + u / (1 + u) = 1 := by field_simp [h1u_pos.ne']
    linarith
  have hpow_pos : 0 < (1 + u) ^ α := Real.rpow_pos_of_pos h1u_pos α
  have hpow_le : (1 + u) ^ α ≤ 1 + u ^ α := by
    have hmul := mul_le_mul_of_nonneg_right hsum_ge hpow_pos.le
    have hinv : (1 + u) ^ (-α) * (1 + u) ^ α = 1 := by
      rw [← Real.rpow_add h1u_pos, neg_add_cancel, Real.rpow_zero]
    rw [one_mul, mul_assoc, hinv, mul_one] at hmul
    exact hmul
  have hlog_pow : Real.log ((1 + u) ^ α) ≤ u ^ α :=
    (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
  rw [Real.log_rpow h1u_pos] at hlog_pow
  exact (le_div_iff₀' hα0).mpr hlog_pow

private lemma posLog_norm_blaschkeFactor_div_le {r R α : ℝ} (hr : 0 < r)
    (hR_lo : 2 * r < R) (hR_hi : R < 5 / 2 * r) (hα0 : 0 < α) (hα1 : α < 1)
    {a u₁ u₂ : ℂ} (ha : ‖a‖ < R) (hu₁ : ‖u₁‖ ≤ 5 / 4 * r) (hu₂ : ‖u₂‖ ≤ 5 / 4 * r)
    (h₁a : u₁ ≠ a) (h₂a : u₂ ≠ a) :
    log⁺ (‖blaschkeFactor R a u₁‖ / ‖blaschkeFactor R a u₂‖) ≤
      (‖u₁ - u₂‖ ^ α / α) * ‖u₂ - a‖ ^ (-α) + 20 / 7 * ‖u₁ - u₂‖ / r := by
  have hR : 0 < R := by linarith
  have hu₁R : ‖u₁‖ ≤ R := by linarith
  have hu₂R : ‖u₂‖ ≤ R := by linarith
  have hden₁ : (R : ℂ) ^ 2 - starRingEnd ℂ a * u₁ ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hu₁R
  have hden₂ : (R : ℂ) ^ 2 - starRingEnd ℂ a * u₂ ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hu₂R
  have hratio : ‖blaschkeFactor R a u₁‖ / ‖blaschkeFactor R a u₂‖ =
      (‖u₁ - a‖ / ‖u₂ - a‖) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₂‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖) := by
    simp only [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    field_simp [hR.ne', norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₁a),
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₂a), norm_ne_zero_iff.mpr hden₁,
      norm_ne_zero_iff.mpr hden₂]
  have hu₂a_pos : 0 < ‖u₂ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₂a)
  have htri₁ : ‖u₁ - a‖ ≤ ‖u₂ - a‖ + ‖u₁ - u₂‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (u₂ - a) (u₁ - u₂)
  have hfac₁ : ‖u₁ - a‖ / ‖u₂ - a‖ ≤ 1 + ‖u₁ - u₂‖ / ‖u₂ - a‖ := by
    rw [div_le_iff₀ hu₂a_pos, add_mul, one_mul, div_mul_cancel₀ _ hu₂a_pos.ne']
    linarith
  have hpl₁ : log⁺ (‖u₁ - a‖ / ‖u₂ - a‖) ≤ (‖u₁ - u₂‖ ^ α / α) * ‖u₂ - a‖ ^ (-α) := by
    refine (posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) hfac₁).trans ?_
    rw [posLog_eq_log (x := 1 + ‖u₁ - u₂‖ / ‖u₂ - a‖)
      (by rw [abs_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (by positivity))]
    refine (real_log_one_add_le_rpow_div (by positivity) hα0 hα1.le).trans_eq ?_
    rw [Real.div_rpow (norm_nonneg _) hu₂a_pos.le, Real.rpow_neg hu₂a_pos.le]
    ring
  have hden₁_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖ := norm_pos_iff.mpr hden₁
  have hden₁_ge : 7 / 8 * r ^ 2 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖ := by
    have h1 := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ a * u₁)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul,
      Complex.norm_conj] at h1
    have hR2 : 4 * r ^ 2 ≤ R ^ 2 := by nlinarith
    have hau₁ : ‖a‖ * ‖u₁‖ ≤ 25 / 8 * r ^ 2 := by
      have ha_lt : ‖a‖ ≤ 5 / 2 * r := by linarith
      nlinarith [norm_nonneg a, norm_nonneg u₁]
    linarith
  have htri₂ : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₂‖ ≤
      ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖ + ‖a‖ * ‖u₁ - u₂‖ := by
    have hid : (R : ℂ) ^ 2 - starRingEnd ℂ a * u₂ =
        ((R : ℂ) ^ 2 - starRingEnd ℂ a * u₁) + starRingEnd ℂ a * (u₁ - u₂) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj]
  have hquo₂ : ‖a‖ * ‖u₁ - u₂‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖ ≤
      20 / 7 * ‖u₁ - u₂‖ / r := by
    have hnum : ‖a‖ * ‖u₁ - u₂‖ ≤ 5 / 2 * r * ‖u₁ - u₂‖ := by
      have ha_le : ‖a‖ ≤ 5 / 2 * r := by linarith
      gcongr
    calc ‖a‖ * ‖u₁ - u₂‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖
        ≤ (5 / 2 * r * ‖u₁ - u₂‖) / (7 / 8 * r ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden₁_ge
      _ = 20 / 7 * ‖u₁ - u₂‖ / r := by field_simp [hr.ne']; ring
  have hfac₂ : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₂‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖ ≤
      1 + 20 / 7 * ‖u₁ - u₂‖ / r := by
    rw [div_le_iff₀ hden₁_pos, add_mul, one_mul]
    linarith [(div_le_iff₀ hden₁_pos).mp hquo₂]
  have hpl₂ :
      log⁺ (‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₂‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u₁‖) ≤
        20 / 7 * ‖u₁ - u₂‖ / r := by
    refine (posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) hfac₂).trans ?_
    rw [posLog_eq_log (x := 1 + 20 / 7 * ‖u₁ - u₂‖ / r)
      (by rw [abs_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (by positivity))]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  rw [hratio]
  exact posLog_mul.trans (add_le_add hpl₁ hpl₂)

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := continuousAt_id.add continuousAt_const
  filter_upwards [hcont.preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hcongr : f₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    have hinf : (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) := by
      ext z; rw [smul_eq_mul]
      rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    rw [hinf]
    exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin hcongr hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private lemma circleIntegrable_abs_planarPoissonIntegral_sub {f : ℂ → ℂ} {r R : ℝ} {η : ℂ}
    (hf : Meromorphic f) (hr : 0 < r) (hηR : r + ‖η‖ < R) :
    CircleIntegrable (fun z ↦
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + η) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z|) 0 r := by
  have hR : 0 < R := by linarith [norm_nonneg η]
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral
    (hf.meromorphicOn.circleIntegrable_log_norm (c := 0) (R := R))
  have hcont_p : ContinuousOn
      (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R) (ball (0 : ℂ) R) :=
    fun w hw ↦ (hharm w (by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hR]
      exact (mem_ball_zero_iff.mp hw).ne)).1.continuousAt.continuousWithinAt
  have hcont_sph : ContinuousOn (fun z ↦
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + η) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z|) (sphere (0 : ℂ) |r|) := by
    refine ContinuousOn.abs (ContinuousOn.sub ?_ (hcont_p.mono fun z hz ↦ ?_))
    · refine hcont_p.comp (continuous_id.add continuous_const).continuousOn fun z hz ↦ ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
      rw [mem_ball_zero_iff]
      exact (norm_add_le z η).trans_lt (by linarith)
    · rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_nonneg η]
  exact hcont_sph.circleIntegrable'

private lemma max_log_sub_zero_eq_posLog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (Real.log x - Real.log y) 0 = log⁺ (x / y) := by
  rw [← Real.log_div hx.ne' hy.ne', posLog_def, Pi.sup_apply, Pi.zero_apply]
  rcases le_total 1 (x / y) with h | h
  · have hlog : 0 ≤ Real.log (x / y) := Real.log_nonneg h
    rw [sup_of_le_right hlog, max_eq_left hlog]
  · have hlog : Real.log (x / y) ≤ 0 := Real.log_nonpos (div_pos hx hy).le h
    rw [sup_of_le_left hlog, max_eq_right hlog]

private lemma proximity_shift_div_shift_radial_bound {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) (η₁ η₂ : ℂ)
    {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : max 2 (4 * (‖η₁‖ + ‖η₂‖ + 1)) ≤ r) :
    let K_f := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let C_tot := 8 / 3 * (‖η₁‖ + ‖η₂‖) +
      (4 * ‖η₁ - η₂‖ ^ α / (α * (1 - α)) + 40 / 7 * ‖η₁ - η₂‖)
    proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ r ≤
      C_tot * r ^ (-α) * (4 * characteristic f ⊤ (5 * r) + 2 * K_f) := by
  classical
  intro K_f C_tot
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hr_eta : 4 * (‖η₁‖ + ‖η₂‖ + 1) ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hf
    (by linarith : 0 < 2 * r) (by linarith : 2 * r < 2 * r + 1)
  have hR_lo : 2 * r < R := hR_Ioo.1
  have hR_lt : R < 2 * r + 1 := hR_Ioo.2
  have hR_hi : R < 5 / 2 * r := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have h2R_lt : 2 * R < 5 * r := by linarith
  have hη₁R : r + ‖η₁‖ < R := by linarith [norm_nonneg η₂]
  have hη₂R : r + ‖η₂‖ < R := by linarith [norm_nonneg η₁]
  let D := divisor f (closedBall (0 : ℂ) R)
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
  let S : Finset ℂ := hD_fin.toFinset
  have hS_ball : ∀ a ∈ S, ‖a‖ < R := by
    intro a ha
    have ha_supp : a ∈ D.support := hD_fin.mem_toFinset.mp ha
    have ha_le : ‖a‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using D.supportWithinDomain ha_supp
    refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp ?_
    rw [divisor_apply hf.meromorphicOn (mem_closedBall_zero_iff.mpr ha_le),
      ← divisor_apply hf.meromorphicOn (mem_univ a),
      hR_sph a (by simpa [mem_sphere, dist_zero_right] using heq)]
  have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
    rw [divisor_apply hf.meromorphicOn (sphere_subset_closedBall hζ),
      ← divisor_apply hf.meromorphicOn (mem_univ ζ), hR_sph ζ hζ]
  have hcod_f : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w ∧ f w ≠ 0 :=
    Filter.Eventually.and hf.meromorphicOn.analyticAt_mem_codiscreteWithin
      (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
  have hcod_sph : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
      z ∈ sphere (0 : ℂ) |r| ∧ (AnalyticAt ℂ f (z + η₁) ∧ f (z + η₁) ≠ 0) ∧
        (AnalyticAt ℂ f (z + η₂) ∧ f (z + η₂) ≠ 0) :=
    Filter.Eventually.and (self_mem_codiscreteWithin _)
      (((eventually_codiscrete_comp_add η₁ hcod_f).and
        (eventually_codiscrete_comp_add η₂ hcod_f)).filter_mono
        (codiscreteWithin_mono (subset_univ _)))
  let P : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R
  let C_diff : ℝ := ‖η₁ - η₂‖
  let B₀ : ℂ → ℂ → ℝ := fun a z ↦
    (C_diff ^ α / α) * ‖z - (a - η₂)‖ ^ (-α) +
      (C_diff ^ α / α) * ‖z - (a - η₁)‖ ^ (-α) + 40 / 7 * C_diff / r
  have hpoint : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
      log⁺ ‖f (z + η₁) / f (z + η₂)‖ ≤
        (|P (z + η₁) - P z| + |P (z + η₂) - P z|) + ∑ a ∈ S, |(D a : ℝ)| * B₀ a z := by
    filter_upwards [hcod_sph] with z ⟨hz_sph, ⟨hf₁_an, hf₁_ne⟩, ⟨hf₂_an, hf₂_ne⟩⟩
    have hz_norm : ‖z‖ = r := by
      simpa [mem_sphere, dist_zero_right, abs_of_pos hr_pos] using hz_sph
    have hw₁_le : ‖z + η₁‖ ≤ 5 / 4 * r := (norm_add_le z η₁).trans (by linarith [norm_nonneg η₂])
    have hw₂_le : ‖z + η₂‖ ≤ 5 / 4 * r := (norm_add_le z η₂).trans (by linarith [norm_nonneg η₁])
    have hw₁_ball : z + η₁ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have hw₂_ball : z + η₂ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have hpj₁ := poisson_jensen_formula hR_pos hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
      hw₁_ball hf₁_an hf₁_ne
    have hpj₂ := poisson_jensen_formula hR_pos hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
      hw₂_ball hf₂_an hf₂_ne
    have hfinsum_eq : ∀ w : ℂ,
        (∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
          ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦ by
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
      simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact hD_fin.mem_toFinset.mpr ha.2.1
    rw [hfinsum_eq (z + η₁)] at hpj₁
    rw [hfinsum_eq (z + η₂)] at hpj₂
    have hw₁_not_S : z + η₁ ∉ S := fun hmem ↦ by
      have hsupp : D (z + η₁) ≠ 0 := hD_fin.mem_toFinset.mp hmem
      rw [divisor_apply hf.meromorphicOn (ball_subset_closedBall hw₁_ball),
        hf₁_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf₁_ne,
        WithTop.untop₀_zero] at hsupp
      exact hsupp rfl
    have hw₂_not_S : z + η₂ ∉ S := fun hmem ↦ by
      have hsupp : D (z + η₂) ≠ 0 := hD_fin.mem_toFinset.mp hmem
      rw [divisor_apply hf.meromorphicOn (ball_subset_closedBall hw₂_ball),
        hf₂_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf₂_ne,
        WithTop.untop₀_zero] at hsupp
      exact hsupp rfl
    have hlog_div : Real.log ‖f (z + η₁) / f (z + η₂)‖ =
        Real.log ‖f (z + η₁)‖ - Real.log ‖f (z + η₂)‖ := by
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hf₁_ne) (norm_ne_zero_iff.mpr hf₂_ne)]
    have hdiff : Real.log ‖f (z + η₁)‖ - Real.log ‖f (z + η₂)‖ =
        (P (z + η₁) - P (z + η₂)) + ∑ a ∈ S, (D a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + η₁)‖ -
            Real.log ‖blaschkeFactor R a (z + η₂)‖) := by
      have hsum : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (z + η₁)‖ -
          ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (z + η₂)‖ =
          ∑ a ∈ S, (D a : ℝ) *
            (Real.log ‖blaschkeFactor R a (z + η₁)‖ -
              Real.log ‖blaschkeFactor R a (z + η₂)‖) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      linarith
    have hP_le : P (z + η₁) - P (z + η₂) ≤ |P (z + η₁) - P z| + |P (z + η₂) - P z| := by
      linarith [le_abs_self (P (z + η₁) - P z), neg_le_abs (P (z + η₂) - P z)]
    have hsum_le : ∑ a ∈ S, (D a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + η₁)‖ -
            Real.log ‖blaschkeFactor R a (z + η₂)‖) ≤
        ∑ a ∈ S, |(D a : ℝ)| * B₀ a z := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h₁a : z + η₁ ≠ a := fun heq ↦ hw₁_not_S (heq ▸ ha)
      have h₂a : z + η₂ ≠ a := fun heq ↦ hw₂_not_S (heq ▸ ha)
      have hbf₁_pos : 0 < ‖blaschkeFactor R a (z + η₁)‖ :=
        norm_pos_iff.mpr (blaschkeFactor_ne_zero hR_pos (hS_ball a ha) (by linarith) h₁a)
      have hbf₂_pos : 0 < ‖blaschkeFactor R a (z + η₂)‖ :=
        norm_pos_iff.mpr (blaschkeFactor_ne_zero hR_pos (hS_ball a ha) (by linarith) h₂a)
      have hmul_abs : (D a : ℝ) *
            (Real.log ‖blaschkeFactor R a (z + η₁)‖ -
              Real.log ‖blaschkeFactor R a (z + η₂)‖) ≤
          |(D a : ℝ)| *
            (log⁺ (‖blaschkeFactor R a (z + η₁)‖ / ‖blaschkeFactor R a (z + η₂)‖) +
              log⁺ (‖blaschkeFactor R a (z + η₂)‖ / ‖blaschkeFactor R a (z + η₁)‖)) := by
        rw [← max_log_sub_zero_eq_posLog hbf₁_pos hbf₂_pos,
          ← max_log_sub_zero_eq_posLog hbf₂_pos hbf₁_pos]
        set y := Real.log ‖blaschkeFactor R a (z + η₁)‖ - Real.log ‖blaschkeFactor R a (z + η₂)‖
        have hy_abs : max y 0 + max (-y) 0 = |y| := by
          rcases le_total y 0 with hy | hy
          · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), abs_of_nonpos hy, zero_add]
          · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), abs_of_nonneg hy, add_zero]
        rw [show Real.log ‖blaschkeFactor R a (z + η₂)‖ - Real.log ‖blaschkeFactor R a (z + η₁)‖ =
          -y by ring, hy_abs, ← abs_mul]
        exact le_abs_self _
      have hb₁ := posLog_norm_blaschkeFactor_div_le hr_pos hR_lo hR_hi hα0 hα1
        (hS_ball a ha) hw₁_le hw₂_le h₁a h₂a
      have hb₂ := posLog_norm_blaschkeFactor_div_le hr_pos hR_lo hR_hi hα0 hα1
        (hS_ball a ha) hw₂_le hw₁_le h₂a h₁a
      have hsub₁ : (z + η₁) - (z + η₂) = η₁ - η₂ := by ring
      have hsub₂ : (z + η₂) - (z + η₁) = -(η₁ - η₂) := by ring
      have hza₂ : (z + η₂) - a = z - (a - η₂) := by ring
      have hza₁ : (z + η₁) - a = z - (a - η₁) := by ring
      rw [hsub₁, hza₂] at hb₁
      rw [hsub₂, norm_neg, hza₁] at hb₂
      have hB_le :
          log⁺ (‖blaschkeFactor R a (z + η₁)‖ / ‖blaschkeFactor R a (z + η₂)‖) +
            log⁺ (‖blaschkeFactor R a (z + η₂)‖ / ‖blaschkeFactor R a (z + η₁)‖) ≤
          B₀ a z := by
        calc log⁺ (‖blaschkeFactor R a (z + η₁)‖ / ‖blaschkeFactor R a (z + η₂)‖) +
              log⁺ (‖blaschkeFactor R a (z + η₂)‖ / ‖blaschkeFactor R a (z + η₁)‖)
            ≤ (‖η₁ - η₂‖ ^ α / α * ‖z - (a - η₂)‖ ^ (-α) + 20 / 7 * ‖η₁ - η₂‖ / r) +
                (‖η₁ - η₂‖ ^ α / α * ‖z - (a - η₁)‖ ^ (-α) + 20 / 7 * ‖η₁ - η₂‖ / r) :=
              add_le_add hb₁ hb₂
          _ = B₀ a z := by dsimp only [B₀, C_diff]; ring
      exact hmul_abs.trans (mul_le_mul_of_nonneg_left hB_le (abs_nonneg _))
    have hrhs_nn : 0 ≤ (|P (z + η₁) - P z| + |P (z + η₂) - P z|) +
        ∑ a ∈ S, |(D a : ℝ)| * B₀ a z := by
      refine add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (abs_nonneg _) ?_)
      dsimp only [B₀]
      positivity
    rw [posLog_def, Pi.sup_apply, Pi.zero_apply, hlog_div, hdiff]
    exact sup_le hrhs_nn (by linarith)
  have hint_lhs : CircleIntegrable (fun z ↦ log⁺ ‖f (z + η₁) / f (z + η₂)‖) 0 r :=
    ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
        hf)).meromorphicOn.circleIntegrable_posLog_norm
  have hint_P₁ := circleIntegrable_abs_planarPoissonIntegral_sub hf hr_pos hη₁R
  have hint_P₂ := circleIntegrable_abs_planarPoissonIntegral_sub hf hr_pos hη₂R
  have hint_B₀ : ∀ a ∈ S, CircleIntegrable (B₀ a) 0 r := fun a _ ↦
    (((circleIntegrable_norm_sub_rpow_neg hr_pos hα0 hα1 (a - η₂)).const_smul
        (a := C_diff ^ α / α)).add
      ((circleIntegrable_norm_sub_rpow_neg hr_pos hα0 hα1 (a - η₁)).const_smul
        (a := C_diff ^ α / α))).add
      (circleIntegrable_const (40 / 7 * C_diff / r) 0 r)
  have hint_sum : CircleIntegrable (fun z ↦ ∑ a ∈ S, |(D a : ℝ)| * B₀ a z) 0 r := by
    have heq : (fun z ↦ ∑ a ∈ S, |(D a : ℝ)| * B₀ a z) =
        ∑ a ∈ S, |(D a : ℝ)| • B₀ a := by ext z; simp [Finset.sum_apply]
    rw [heq]
    exact CircleIntegrable.sum S fun a ha ↦ (hint_B₀ a ha).const_smul
  have havg_P :
      circleAverage (fun z ↦ |P (z + η₁) - P z| + |P (z + η₂) - P z|) 0 r ≤
        8 / 3 * (‖η₁‖ + ‖η₂‖) * r⁻¹ * (proximity f ⊤ R + proximity f 0 R) := by
    rw [circleAverage_fun_add hint_P₁ hint_P₂]
    have hp₁ := circleAverage_abs_planarPoissonIntegral_log_norm_sub_le hf hr_pos hη₁R
    have hp₂ := circleAverage_abs_planarPoissonIntegral_log_norm_sub_le hf hr_pos hη₂R
    have hc₁ : 2 * ‖η₁‖ / (R - r - ‖η₁‖) ≤ 8 / 3 * ‖η₁‖ * r⁻¹ := by
      have hden : 3 / 4 * r ≤ R - r - ‖η₁‖ := by linarith [norm_nonneg η₂]
      calc 2 * ‖η₁‖ / (R - r - ‖η₁‖)
          ≤ 2 * ‖η₁‖ / (3 / 4 * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 8 / 3 * ‖η₁‖ * r⁻¹ := by field_simp [hr_pos.ne']; ring
    have hc₂ : 2 * ‖η₂‖ / (R - r - ‖η₂‖) ≤ 8 / 3 * ‖η₂‖ * r⁻¹ := by
      have hden : 3 / 4 * r ≤ R - r - ‖η₂‖ := by linarith [norm_nonneg η₁]
      calc 2 * ‖η₂‖ / (R - r - ‖η₂‖)
          ≤ 2 * ‖η₂‖ / (3 / 4 * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 8 / 3 * ‖η₂‖ * r⁻¹ := by field_simp [hr_pos.ne']; ring
    have hprox_nn : 0 ≤ proximity f ⊤ R + proximity f 0 R :=
      add_nonneg (proximity_nonneg R) (proximity_nonneg R)
    nlinarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hr_inv_le : r⁻¹ ≤ r ^ (-α) := by
    rw [← Real.rpow_neg_one r]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have havg_B₀ : ∀ a ∈ S, circleAverage (B₀ a) 0 r ≤
      (4 * C_diff ^ α / (α * (1 - α)) + 40 / 7 * C_diff) * r ^ (-α) := by
    intro a _
    have h₁ : CircleIntegrable ((C_diff ^ α / α) • fun z ↦ ‖z - (a - η₂)‖ ^ (-α)) 0 r :=
      (circleIntegrable_norm_sub_rpow_neg hr_pos hα0 hα1 (a - η₂)).const_smul
    have h₂ : CircleIntegrable ((C_diff ^ α / α) • fun z ↦ ‖z - (a - η₁)‖ ^ (-α)) 0 r :=
      (circleIntegrable_norm_sub_rpow_neg hr_pos hα0 hα1 (a - η₁)).const_smul
    have h₃ : CircleIntegrable (fun _ : ℂ ↦ 40 / 7 * C_diff / r) 0 r :=
      circleIntegrable_const _ 0 r
    rw [show B₀ a = ((C_diff ^ α / α) • fun z ↦ ‖z - (a - η₂)‖ ^ (-α)) +
        ((C_diff ^ α / α) • fun z ↦ ‖z - (a - η₁)‖ ^ (-α)) +
        fun _ : ℂ ↦ 40 / 7 * C_diff / r from rfl,
      circleAverage_add (h₁.add h₂) h₃, circleAverage_add h₁ h₂,
      circleAverage_smul, circleAverage_smul, smul_eq_mul, smul_eq_mul, circleAverage_const]
    have hb₂ := (circleAverage_norm_sub_rpow_neg_le hr_pos hα0 hα1 (a - η₂)).2
    have hb₁ := (circleAverage_norm_sub_rpow_neg_le hr_pos hα0 hα1 (a - η₁)).2
    have hcoeff_nn : 0 ≤ C_diff ^ α / α := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα0.le
    have hmul_eq : (C_diff ^ α / α) * (2 / (1 - α) * r ^ (-α)) +
        (C_diff ^ α / α) * (2 / (1 - α) * r ^ (-α)) =
        (4 * C_diff ^ α / (α * (1 - α))) * r ^ (-α) := by
      field_simp [hα0.ne', h1α_pos.ne']; ring
    have hrem_le : 40 / 7 * C_diff / r ≤ (40 / 7 * C_diff) * r ^ (-α) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hr_inv_le (by positivity)
    linarith [mul_le_mul_of_nonneg_left hb₂ hcoeff_nn, mul_le_mul_of_nonneg_left hb₁ hcoeff_nn]
  have hT_5r_nn : 0 ≤ characteristic f ⊤ (5 * r) :=
    characteristic_nonneg (by linarith : 1 ≤ 5 * r)
  have hKf_nn : 0 ≤ K_f := le_max_of_le_left (abs_nonneg _)
  have hprox_le_T : proximity f ⊤ R + proximity f 0 R ≤
      4 * characteristic f ⊤ (5 * r) + 2 * K_f := by
    have hp1 : proximity f ⊤ R ≤ characteristic f ⊤ R :=
      le_add_of_nonneg_right (logCounting_nonneg (f := f) (e := ⊤) hR1)
    have hp2 : proximity f 0 R ≤ characteristic f ⊤ R + K_f := by
      rw [← proximity_inv]
      have h1 : proximity f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R :=
        le_add_of_nonneg_right (logCounting_nonneg (f := f⁻¹) (e := ⊤) hR1)
      have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1
      linarith
    have hmono : characteristic f ⊤ R ≤ characteristic f ⊤ (5 * r) :=
      characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith)) (by linarith)
    linarith
  have hdiv_le_T : (∑ a ∈ S, |(D a : ℝ)|) ≤ 4 * characteristic f ⊤ (5 * r) + 2 * K_f := by
    have hsum_d := (sum_abs_divisor_closedBall_le_characteristic hf hR1
      (by linarith : R < 2 * R) hD_fin).2
    have h2eq : (2 * R) / (2 * R - R) = 2 := by field_simp [hR_pos.ne']; ring
    have hmono : characteristic f ⊤ (2 * R) ≤ characteristic f ⊤ (5 * r) :=
      characteristic_monotoneOn hf (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith))
        h2R_lt.le
    rw [h2eq] at hsum_d
    linarith
  rw [proximity_top]
  have hint_P12 : CircleIntegrable (fun z ↦ |P (z + η₁) - P z| + |P (z + η₂) - P z|) 0 r :=
    hint_P₁.add hint_P₂
  calc circleAverage (fun z ↦ log⁺ ‖f (z + η₁) / f (z + η₂)‖) 0 r
      ≤ circleAverage (fun z ↦
          (|P (z + η₁) - P z| + |P (z + η₂) - P z|) + ∑ a ∈ S, |(D a : ℝ)| * B₀ a z) 0 r :=
        circleAverage_mono_codiscreteWithin hr_pos.ne' hint_lhs (hint_P12.add hint_sum) hpoint
    _ = circleAverage (fun z ↦ |P (z + η₁) - P z| + |P (z + η₂) - P z|) 0 r +
          ∑ a ∈ S, |(D a : ℝ)| * circleAverage (B₀ a) 0 r := by
        rw [show (fun z ↦ (|P (z + η₁) - P z| + |P (z + η₂) - P z|) +
              ∑ a ∈ S, |(D a : ℝ)| * B₀ a z) =
            (fun z ↦ |P (z + η₁) - P z| + |P (z + η₂) - P z|) +
              fun z ↦ ∑ a ∈ S, |(D a : ℝ)| * B₀ a z from rfl,
          circleAverage_add hint_P12 hint_sum]
        congr 1
        have heq : (fun z ↦ ∑ a ∈ S, |(D a : ℝ)| * B₀ a z) =
            ∑ a ∈ S, |(D a : ℝ)| • B₀ a := by ext z; simp [Finset.sum_apply]
        rw [heq, circleAverage_sum fun a ha ↦ (hint_B₀ a ha).const_smul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [circleAverage_smul, smul_eq_mul]
    _ ≤ 8 / 3 * (‖η₁‖ + ‖η₂‖) * r⁻¹ * (proximity f ⊤ R + proximity f 0 R) +
          (∑ a ∈ S, |(D a : ℝ)|) *
            ((4 * C_diff ^ α / (α * (1 - α)) + 40 / 7 * C_diff) * r ^ (-α)) := by
        refine add_le_add havg_P ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (havg_B₀ a ha) (abs_nonneg _)
    _ ≤ 8 / 3 * (‖η₁‖ + ‖η₂‖) * r ^ (-α) * (4 * characteristic f ⊤ (5 * r) + 2 * K_f) +
          (4 * C_diff ^ α / (α * (1 - α)) + 40 / 7 * C_diff) * r ^ (-α) *
            (4 * characteristic f ⊤ (5 * r) + 2 * K_f) := by
        have hP_part :
            8 / 3 * (‖η₁‖ + ‖η₂‖) * r⁻¹ * (proximity f ⊤ R + proximity f 0 R) ≤
              8 / 3 * (‖η₁‖ + ‖η₂‖) * r ^ (-α) * (4 * characteristic f ⊤ (5 * r) + 2 * K_f) := by
          have h1 : 8 / 3 * (‖η₁‖ + ‖η₂‖) * r⁻¹ ≤ 8 / 3 * (‖η₁‖ + ‖η₂‖) * r ^ (-α) :=
            mul_le_mul_of_nonneg_left hr_inv_le (by positivity)
          exact mul_le_mul h1 hprox_le_T (add_nonneg (proximity_nonneg R) (proximity_nonneg R))
            (by positivity)
        have hB_part :
            (∑ a ∈ S, |(D a : ℝ)|) *
                ((4 * C_diff ^ α / (α * (1 - α)) + 40 / 7 * C_diff) * r ^ (-α)) ≤
              (4 * C_diff ^ α / (α * (1 - α)) + 40 / 7 * C_diff) * r ^ (-α) *
                (4 * characteristic f ⊤ (5 * r) + 2 * K_f) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hdiv_le_T (by positivity)
        exact add_le_add hP_part hB_part
    _ = C_tot * r ^ (-α) * (4 * characteristic f ⊤ (5 * r) + 2 * K_f) := by
        dsimp only [C_tot, C_diff]
        ring

private lemma isBigO_rpow_mono {g : ℝ → ℝ} {p q : ℝ}
    (hg : g =O[atTop] fun r : ℝ ↦ r ^ p) (hpq : p ≤ q) :
    g =O[atTop] fun r : ℝ ↦ r ^ q := by
  refine hg.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hr hpq

/-- **Chiang--Feng Shift Proximity Theorem**: for any meromorphic function `f : ℂ → ℂ` of
finite Nevanlinna order at most `σ` (`0 ≤ σ`), any complex shifts `η₁, η₂ : ℂ`, and every
`ε > 0`, the Nevanlinna proximity function of `z ↦ f (z + η₁) / f (z + η₂)` satisfies
`proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ =O[atTop] fun r ↦ r ^ (σ - 1 + ε)`. -/
theorem proximity_shift_div_shift_isBigO_rpow {f : ℂ → ℂ} (hf : Meromorphic f)
    {σ : ℝ} (hσ : 0 ≤ σ) (hord : HasOrderLE f σ) (η₁ η₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ =O[atTop] fun r : ℝ ↦ r ^ (σ - 1 + ε) := by
  by_cases htop : ∃ z : ℂ, meromorphicOrderAt f z = ⊤
  · have hf0 : f =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp htop
    have hq0 : (fun z ↦ f (z + η₁) / f (z + η₂)) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      (eventually_codiscrete_comp_add η₁ hf0).mono fun z hz ↦ by simp [hz]
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete hq0 (by linarith), proximity_const, norm_zero, posLog_zero,
      norm_zero, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_nonneg (by linarith) _
  · push Not at htop
    set ε' : ℝ := min (ε / 2) (1 / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'_half : ε' ≤ ε / 2 := min_le_left _ _
    have hε'_one_half : ε' ≤ 1 / 2 := min_le_right _ _
    set α : ℝ := 1 - ε'
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hσε'_pos : 0 < σ + ε' := by linarith
    have hT_5r : (fun r : ℝ ↦ characteristic f ⊤ (5 * r)) =O[atTop] fun r : ℝ ↦ r ^ (σ + ε') := by
      have htend : Tendsto (fun r : ℝ ↦ 5 * r) atTop atTop :=
        Filter.tendsto_id.const_mul_atTop (by norm_num)
      refine ((hasOrderLE_iff.mp hord) (σ + ε') (by linarith)).comp_tendsto htend |>.trans
        (IsBigO.of_bound (5 ^ (σ + ε')) ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hr0 : 0 ≤ r ^ (σ + ε') := Real.rpow_nonneg hr _
      rw [Function.comp_apply, Real.mul_rpow (by norm_num) hr,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hr0),
        Real.norm_of_nonneg hr0]
    let K_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    have hMT : (fun r : ℝ ↦ 4 * characteristic f ⊤ (5 * r) + 2 * K_f) =O[atTop]
        fun r : ℝ ↦ r ^ (σ + ε') :=
      (hT_5r.const_mul_left 4).add (isBigO_const_rpow_atTop (2 * K_f) hσε'_pos)
    let C_tot : ℝ := 8 / 3 * (‖η₁‖ + ‖η₂‖) +
      (4 * ‖η₁ - η₂‖ ^ α / (α * (1 - α)) + 40 / 7 * ‖η₁ - η₂‖)
    have hC_nn : 0 ≤ C_tot := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      dsimp only [C_tot]
      positivity
    have hprod_O :
        (fun r : ℝ ↦ C_tot * r ^ (-α) * (4 * characteristic f ⊤ (5 * r) + 2 * K_f)) =O[atTop]
          fun r : ℝ ↦ r ^ (σ - 1 + 2 * ε') := by
      have hrpow_O : (fun r : ℝ ↦ C_tot * r ^ (-α)) =O[atTop] fun r : ℝ ↦ r ^ (-α) :=
        (isBigO_refl _ _).const_mul_left C_tot
      refine (hrpow_O.mul hMT).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hexp : -α + (σ + ε') = σ - 1 + 2 * ε' := by dsimp only [α]; ring
      rw [← Real.rpow_add hr, hexp, one_mul]
    have hmain_O : proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ =O[atTop]
        fun r : ℝ ↦ r ^ (σ - 1 + 2 * ε') := by
      refine isBigO_of_eventually_nonneg_le
        (Eventually.of_forall fun r ↦ proximity_nonneg (f := fun z ↦ f (z + η₁) / f (z + η₂))
          (a := ⊤) r) ?_ hprod_O
      filter_upwards [eventually_ge_atTop (max 2 (4 * (‖η₁‖ + ‖η₂‖ + 1)))] with r hr
      exact proximity_shift_div_shift_radial_bound hf htop η₁ η₂ hα0 hα1 hr
    exact isBigO_rpow_mono hmain_O (by linarith)

/-- **Chiang--Feng Shift Proximity Theorem (unshifted denominator form)**: for any meromorphic
function `f : ℂ → ℂ` with `HasOrderLE f σ` (`0 ≤ σ`), any complex shift `c : ℂ`, and every
`ε > 0`,
`proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop] fun r ↦ r ^ (σ - 1 + ε)`. -/
theorem proximity_shift_div_isBigO_rpow {f : ℂ → ℂ} (hf : Meromorphic f)
    {σ : ℝ} (hσ : 0 ≤ σ) (hord : HasOrderLE f σ) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop] fun r : ℝ ↦ r ^ (σ - 1 + ε) := by
  simpa using proximity_shift_div_shift_isBigO_rpow hf hσ hord c 0 hε

end ShiftProximity

/-! ### Section 3: Linear Difference Equations and Zero-Counting Deficiency Bound -/

section LinearDifferenceDeficiency

/-- A function `F : ℂ → ℂ` in global meromorphic normal form on `ℂ` that is not the zero
function is not codiscretely zero on `ℂ`. -/
theorem not_eventuallyEq_codiscrete_zero_of_meromorphicNFOn {F : ℂ → ℂ}
    (hF : MeromorphicNFOn F univ) (hF0 : F ≠ 0) :
    ¬ (F =ᶠ[codiscrete ℂ] 0) := by
  intro hcod
  apply hF0
  ext z
  have hne : F =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z
  rcases meromorphicNFAt_iff_analyticAt_or.mp (hF (mem_univ z)) with hAn | ⟨_, _, hFz⟩
  · exact ((hAn.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp hne).eq_of_nhds
  · exact hFz

/-- A non-zero entire function `F : ℂ → ℂ` is not codiscretely zero on `ℂ`. -/
theorem not_eventuallyEq_codiscrete_zero_of_differentiable {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hF0 : F ≠ 0) :
    ¬ (F =ᶠ[codiscrete ℂ] 0) := by
  intro hcod
  apply hF0
  ext z
  have hne : F =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z
  exact ((hF.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp hne).eq_of_nhds

private lemma proximity_top_isBigO_of_hasOrderLE {h : ℂ → ℂ} {β ε : ℝ}
    (hord : HasOrderLE h β) (hε : 0 < ε) :
    proximity h ⊤ =O[atTop] fun r : ℝ ↦ r ^ (β + ε) := by
  refine isBigO_of_eventually_nonneg_le
    (Eventually.of_forall fun r ↦ proximity_nonneg (f := h) (a := ⊤) r) ?_
    ((hasOrderLE_iff.mp hord) (β + ε) (by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact le_add_of_nonneg_right (logCounting_nonneg (f := h) (e := ⊤) hr)

/-- **Linear Difference Zero-Counting Deficiency Bound**: suppose `a : Fin (m + 1) → ℂ → ℂ`,
`F : ℂ → ℂ`, and `f : ℂ → ℂ` are meromorphic on `ℂ` with `F` not codiscretely zero, and satisfy
`∑ j : Fin (m + 1), a j z * f (z + c j) = F z` codiscretely on `ℂ` for shifts
`c : Fin (m + 1) → ℂ`. If `0 ≤ β`, `HasOrderLE (a j) β` for every `j`, `HasOrderLE F β`, `0 ≤ σ`,
and `HasOrderLE f σ`, then for every `ε > 0`,
`(fun r : ℝ ↦ characteristic f ⊤ r - logCounting f 0 r) =O[atTop]
  fun r : ℝ ↦ r ^ (max β (σ - 1) + ε)`. -/
theorem characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq
    {m : ℕ} {a : Fin (m + 1) → ℂ → ℂ} {F : ℂ → ℂ} {c : Fin (m + 1) → ℂ} {f : ℂ → ℂ}
    (ha : ∀ j, Meromorphic (a j)) (hF : Meromorphic F) (hF0 : ¬ (F =ᶠ[codiscrete ℂ] 0))
    (hf : Meromorphic f)
    (heq : (fun z ↦ ∑ j : Fin (m + 1), a j z * f (z + c j)) =ᶠ[codiscrete ℂ] F)
    {β : ℝ} (hβ : 0 ≤ β) (ha_ord : ∀ j, HasOrderLE (a j) β) (hF_ord : HasOrderLE F β)
    {σ : ℝ} (hσ : 0 ≤ σ) (hf_ord : HasOrderLE f σ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ characteristic f ⊤ r - logCounting f 0 r) =O[atTop]
      fun r : ℝ ↦ r ^ (max β (σ - 1) + ε) := by
  have hntop_f : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz
    have hf0 : f =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, hz⟩
    have hshift0 : ∀ᶠ w in codiscrete ℂ, ∀ j : Fin (m + 1), f (w + c j) = 0 :=
      eventually_all.mpr fun j ↦ eventually_codiscrete_comp_add (c j) hf0
    apply hF0
    filter_upwards [heq, hshift0] with w hw_eq hw0
    rw [← hw_eq]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hw0 j]
  have hntop_F : ∀ z : ℂ, meromorphicOrderAt F z ≠ ⊤ := fun z hz ↦
    hF0 ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hF).mp ⟨z, hz⟩)
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hntop_f z
  have hF_ne : ∀ᶠ z in codiscrete ℂ, F z ≠ 0 :=
    hF.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hntop_F z
  let H : ℂ → ℂ := fun z ↦ ∑ j : Fin (m + 1), a j z * (f (z + c j) / f z)
  have hH_mero : Meromorphic H := Meromorphic.fun_sum fun j _ ↦
    (ha j).mul ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div hf)
  have hinv_eq : f⁻¹ =ᶠ[codiscrete ℂ] F⁻¹ * H := by
    filter_upwards [heq, hf_ne, hF_ne] with z hz_eq hfz hFz
    have hsum : H z * f z = F z := by
      dsimp only [H]
      rw [Finset.sum_mul, ← hz_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, div_mul_cancel₀ _ hfz]
    have hHz : H z ≠ 0 := left_ne_zero_of_mul (hsum.symm ▸ hFz)
    rw [Pi.inv_apply, Pi.mul_apply, Pi.inv_apply, ← hsum]
    field_simp [hfz, hHz]
  set γ : ℝ := max β (σ - 1) + ε
  have hγ_pos : 0 < γ := by
    have : β ≤ max β (σ - 1) := le_max_left _ _
    dsimp [γ]
    linarith
  have hβ_le : β + ε ≤ γ := by dsimp [γ]; linarith [le_max_left β (σ - 1)]
  have hσ_le : σ - 1 + ε ≤ γ := by dsimp [γ]; linarith [le_max_right β (σ - 1)]
  let K_F : ℝ := max |Real.log ‖F 0‖| |Real.log ‖meromorphicTrailingCoeffAt F 0‖|
  have hFinv_prox : proximity F⁻¹ ⊤ =O[atTop] fun r : ℝ ↦ r ^ γ := by
    have hchar_O : (fun r : ℝ ↦ characteristic F ⊤ r + K_F) =O[atTop] fun r : ℝ ↦ r ^ γ :=
      (isBigO_rpow_mono ((hasOrderLE_iff.mp hF_ord) (β + ε) (by linarith)) hβ_le).add
        (isBigO_const_rpow_atTop K_F hγ_pos)
    refine isBigO_of_eventually_nonneg_le
      (Eventually.of_forall fun r ↦ proximity_nonneg (f := F⁻¹) (a := ⊤) r) ?_ hchar_O
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have h1 : proximity F⁻¹ ⊤ r ≤ characteristic F⁻¹ ⊤ r :=
      le_add_of_nonneg_right (logCounting_nonneg (f := F⁻¹) (e := ⊤) hr)
    have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hF (R := r))).1
    linarith
  have hH_prox : proximity H ⊤ =O[atTop] fun r : ℝ ↦ r ^ γ := by
    have hterm_O : ∀ j : Fin (m + 1),
        proximity (fun z ↦ a j z * (f (z + c j) / f z)) ⊤ =O[atTop] fun r : ℝ ↦ r ^ γ := by
      intro j
      have ha_j := isBigO_rpow_mono (proximity_top_isBigO_of_hasOrderLE (ha_ord j) hε) hβ_le
      have hq_j := isBigO_rpow_mono
        (proximity_shift_div_isBigO_rpow hf hσ hf_ord (c j) hε) hσ_le
      refine isBigO_of_eventually_nonneg_le
        (Eventually.of_forall fun r ↦
          proximity_nonneg (f := fun z ↦ a j z * (f (z + c j) / f z)) (a := ⊤) r)
        (Eventually.of_forall fun r ↦ ?_) (ha_j.add hq_j)
      exact proximity_mul_top_le (ha j)
        ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div hf) r
    have hsum_O : (fun r : ℝ ↦
        (∑ j : Fin (m + 1), proximity (fun z ↦ a j z * (f (z + c j) / f z)) ⊤ r) +
          Real.log (m + 1)) =O[atTop] fun r : ℝ ↦ r ^ γ :=
      ((IsBigO.sum (s := Finset.univ) fun j _ ↦ hterm_O j).congr_left fun r ↦ by simp).add
        (isBigO_const_rpow_atTop (Real.log (m + 1)) hγ_pos)
    refine isBigO_of_eventually_nonneg_le
      (Eventually.of_forall fun r ↦ proximity_nonneg (f := H) (a := ⊤) r)
      (Eventually.of_forall fun r ↦ ?_) hsum_O
    have hsum_fn : (∑ j : Fin (m + 1), fun z ↦ a j z * (f (z + c j) / f z)) = H := by
      ext z
      simp [H, Finset.sum_apply]
    have hps := proximity_sum_top_le Finset.univ
      (fun j z ↦ a j z * (f (z + c j) / f z))
      (fun j _ ↦ (ha j).mul
        ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div hf)) r
    rw [hsum_fn] at hps
    simpa using hps
  have hf0_prox : proximity f 0 =O[atTop] fun r : ℝ ↦ r ^ γ := by
    refine isBigO_of_eventually_nonneg_le
      (Eventually.of_forall fun r ↦ proximity_nonneg (f := f) (a := 0) r) ?_
      (hFinv_prox.add hH_prox)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [← proximity_inv, proximity_congr_codiscrete hinv_eq (by linarith)]
    exact proximity_mul_top_le hF.inv hH_mero r
  have hfmt_O : (fun r : ℝ ↦ characteristic f ⊤ r - characteristic f⁻¹ ⊤ r) =O[atTop]
      fun r : ℝ ↦ r ^ γ :=
    (isBigO_characteristic_sub_characteristic_inv hf).trans
      (isBigO_const_rpow_atTop 1 hγ_pos)
  refine (hfmt_O.add hf0_prox).congr_left fun r ↦ ?_
  have hchar_inv : characteristic f⁻¹ ⊤ r = proximity f 0 r + logCounting f 0 r := by
    change proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r = proximity f 0 r + logCounting f 0 r
    rw [proximity_inv, logCounting_inv]
  change (characteristic f ⊤ r - characteristic f⁻¹ ⊤ r) + proximity f 0 r =
    characteristic f ⊤ r - logCounting f 0 r
  linarith

/-- Specialization of `characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq` when `F` is
in global meromorphic normal form on `ℂ` (`MeromorphicNFOn F univ`) with `F ≠ 0`. -/
theorem characteristic_sub_logCounting_zero_isBigO_of_meromorphicNFOn
    {m : ℕ} {a : Fin (m + 1) → ℂ → ℂ} {F : ℂ → ℂ} {c : Fin (m + 1) → ℂ} {f : ℂ → ℂ}
    (ha : ∀ j, Meromorphic (a j)) (hF : MeromorphicNFOn F univ) (hF0 : F ≠ 0)
    (hf : Meromorphic f)
    (heq : (fun z ↦ ∑ j : Fin (m + 1), a j z * f (z + c j)) =ᶠ[codiscrete ℂ] F)
    {β : ℝ} (hβ : 0 ≤ β) (ha_ord : ∀ j, HasOrderLE (a j) β) (hF_ord : HasOrderLE F β)
    {σ : ℝ} (hσ : 0 ≤ σ) (hf_ord : HasOrderLE f σ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ characteristic f ⊤ r - logCounting f 0 r) =O[atTop]
      fun r : ℝ ↦ r ^ (max β (σ - 1) + ε) :=
  characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq ha
    (meromorphicOn_univ.mp hF.meromorphicOn)
    (not_eventuallyEq_codiscrete_zero_of_meromorphicNFOn hF hF0) hf heq hβ ha_ord hF_ord hσ
    hf_ord hε

/-- Specialization of `characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq` when `F` is
entire (`Differentiable ℂ F`) with `F ≠ 0`. -/
theorem characteristic_sub_logCounting_zero_isBigO_of_differentiable
    {m : ℕ} {a : Fin (m + 1) → ℂ → ℂ} {F : ℂ → ℂ} {c : Fin (m + 1) → ℂ} {f : ℂ → ℂ}
    (ha : ∀ j, Meromorphic (a j)) (hF : Differentiable ℂ F) (hF0 : F ≠ 0)
    (hf : Meromorphic f)
    (heq : (fun z ↦ ∑ j : Fin (m + 1), a j z * f (z + c j)) =ᶠ[codiscrete ℂ] F)
    {β : ℝ} (hβ : 0 ≤ β) (ha_ord : ∀ j, HasOrderLE (a j) β) (hF_ord : HasOrderLE F β)
    {σ : ℝ} (hσ : 0 ≤ σ) (hf_ord : HasOrderLE f σ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ characteristic f ⊤ r - logCounting f 0 r) =O[atTop]
      fun r : ℝ ↦ r ^ (max β (σ - 1) + ε) :=
  characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq ha
    (fun z ↦ (hF.differentiableOn.analyticOnNhd isOpen_univ z trivial).meromorphicAt)
    (not_eventuallyEq_codiscrete_zero_of_differentiable hF hF0) hf heq hβ ha_ord hF_ord hσ
    hf_ord hε

end LinearDifferenceDeficiency

end ValueDistribution
