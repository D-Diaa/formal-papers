module

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Zeros of the Real Cosine Integral and MacLeod Asymptotics

This module establishes the oscillatory sign structure, half-period monotonicity, canonical
enumeration $(c_k)_{k \in \mathbb{N}}$ of the positive real zeros of `Real.cosineIntegral`,
infinitude, non-periodicity of consecutive zero gaps, the asymptotic equivalence
$c_k \sim k\pi$, MacLeod's seventh-order asymptotic expansion with $\mathcal{O}((k\pi)^{-9})$
error, and the Euler--Mascheroni limit $\mathrm{Cin}(k\pi) - \log(k\pi) \to \gamma$.

## Main declarations

* `Real.strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf`,
  `Real.strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf_Icc`,
  `Real.strictAntiOn_neg_one_pow_mul_cosineIntegral_secondHalf`: strict monotonicity of
  $(-1)^k \mathrm{Ci}(x)$ on each half-period $(k\pi, (k + \tfrac{1}{2})\pi]$ and
  $[(k + \tfrac{1}{2})\pi, (k + 1)\pi]$.
* `Real.neg_one_pow_succ_mul_cosineIntegral_mul_pi_pos`,
  `Real.neg_one_pow_mul_cosineIntegral_add_pi_div_two_pos`,
  `Real.cosineIntegral_ne_zero_on_secondHalf`: exact signs at integer and half-integer multiples
  of $\pi$, and absence of zeros on $[k\pi + \tfrac{\pi}{2}, (k + 1)\pi]$.
* `Real.existsUnique_cosineIntegral_eq_zero_mem_Ioo`: unique zero of `Real.cosineIntegral` in
  $(k\pi, k\pi + \tfrac{\pi}{2})$ for every $k \in \mathbb{N}$.
* `Real.cosineIntegralZero`, `Real.cosineIntegral_cosineIntegralZero`,
  `Real.cosineIntegralZero_mem_Ioo`, `Real.cosineIntegralZero_eq_of_mem_Ioo`,
  `Real.cosineIntegralZero_pos`, `Real.strictMono_cosineIntegralZero`,
  `Real.cosineIntegral_eq_zero_iff_exists_cosineIntegralZero`,
  `Real.infinite_posZeros_cosineIntegral`, `Real.tendsto_cosineIntegralZero_atTop`,
  `Real.not_periodic_cosineIntegralZero_gaps`: canonical enumeration $(c_k)_{k \in \mathbb{N}}$
  of all positive real zeros, strict monotonicity, completeness, infinitude, divergence, and
  non-periodicity of consecutive gaps.
* `Real.macLeodApprox`, `Real.macLeodApprox_def`,
  `Real.isEquivalent_cosineIntegralZero_mul_pi`,
  `Real.isBigO_cosineIntegralZero_sub_macLeodApprox`: MacLeod's seventh-order asymptotic expansion
  and $\mathcal{O}((k\pi)^{-9})$ error estimate.
* `Real.tendsto_modifiedCosineIntegral_mul_pi_sub_log`: Euler--Mascheroni limit
  $\lim_{k \to \infty} (\mathrm{Cin}(k\pi) - \log(k\pi)) = \gamma$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology intervalIntegral

namespace Real

/-! ### Half-period monotonicity and endpoint signs -/

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul]
  exact Even.neg_one_pow ⟨k, two_mul k⟩

private lemma neg_one_pow_mul_cos_pos_of_mem_Ioo (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * π) ((k : ℝ) * π + π / 2)) :
    0 < (-1 : ℝ) ^ k * cos x := by
  have ht : x - (k : ℝ) * π ∈ Ioo 0 (π / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos : cos x = (-1 : ℝ) ^ k * cos (x - (k : ℝ) * π) := by
    have heq : x = (x - (k : ℝ) * π) + (k : ℝ) * π := by ring
    conv_lhs => rw [heq, cos_add_nat_mul_pi]
  rw [hcos, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  exact cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩

private lemma neg_one_pow_mul_cos_neg_of_mem_Ioo (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * π + π / 2) (((k : ℝ) + 1) * π)) :
    (-1 : ℝ) ^ k * cos x < 0 := by
  have ht : ((k : ℝ) + 1) * π - x ∈ Ioo 0 (π / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcos : cos x = (-1 : ℝ) ^ (k + 1) * cos (((k : ℝ) + 1) * π - x) := by
    have heq : x = -(((k : ℝ) + 1) * π - x) + ((k + 1 : ℕ) : ℝ) * π := by push_cast; ring
    conv_lhs => rw [heq, cos_add_nat_mul_pi, cos_neg]
  rw [hcos, pow_succ, ← mul_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul, neg_one_mul]
  exact neg_lt_zero.mpr (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩)

/-- For every `k : ℕ`, the signed cosine integral `(-1) ^ k * Ci x` is strictly increasing on
`(k * π, k * π + π / 2]`. -/
theorem strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf (k : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (-1 : ℝ) ^ k * cosineIntegral x)
      (Ioc ((k : ℝ) * π) ((k : ℝ) * π + π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) pi_pos.le) hx.1
    exact ((hasDerivAt_cosineIntegral hx0.ne').const_mul ((-1 : ℝ) ^ k)).continuousAt
      |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) pi_pos.le) hx.1
    rw [((hasDerivAt_cosineIntegral hx0.ne').const_mul ((-1 : ℝ) ^ k)).deriv, ← mul_div_assoc]
    exact div_pos (neg_one_pow_mul_cos_pos_of_mem_Ioo k hx) hx0

/-- For `1 ≤ k`, `(-1) ^ k * Ci x` is strictly increasing on the closed half-period
`[k * π, k * π + π / 2]`. -/
theorem strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf_Icc {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun x : ℝ ↦ (-1 : ℝ) ^ k * cosineIntegral x)
      (Icc ((k : ℝ) * π) ((k : ℝ) * π + π / 2)) := by
  have hkpos : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_cosineIntegral (hkpos.trans_le hx.1).ne').const_mul
      ((-1 : ℝ) ^ k)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hkpos.trans hx.1
    rw [((hasDerivAt_cosineIntegral hx0.ne').const_mul ((-1 : ℝ) ^ k)).deriv, ← mul_div_assoc]
    exact div_pos (neg_one_pow_mul_cos_pos_of_mem_Ioo k hx) hx0

/-- For every `k : ℕ`, the signed cosine integral `(-1) ^ k * Ci x` is strictly decreasing on
`[k * π + π / 2, (k + 1) * π]`. -/
theorem strictAntiOn_neg_one_pow_mul_cosineIntegral_secondHalf (k : ℕ) :
    StrictAntiOn (fun x : ℝ ↦ (-1 : ℝ) ^ k * cosineIntegral x)
      (Icc ((k : ℝ) * π + π / 2) (((k : ℝ) + 1) * π)) := by
  have hpos : 0 < (k : ℝ) * π + π / 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) pi_pos.le) pi_div_two_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_cosineIntegral (hpos.trans_le hx.1).ne').const_mul
      ((-1 : ℝ) ^ k)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hpos.trans hx.1
    rw [((hasDerivAt_cosineIntegral hx0.ne').const_mul ((-1 : ℝ) ^ k)).deriv, ← mul_div_assoc]
    exact div_neg_of_neg_of_pos (neg_one_pow_mul_cos_neg_of_mem_Ioo k hx) hx0

private lemma integral_sin_div_pow_pair_pos {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    0 < ∫ t in (0 : ℝ)..π, sin t * (1 / (a + t) ^ p - 1 / (a + π + t) ^ p) := by
  refine intervalIntegral.integral_pos pi_pos ?_ ?_
    ⟨π / 2, ⟨pi_div_two_pos.le, by linarith [pi_pos]⟩, ?_⟩
  · have hpos1 : ∀ t ∈ Icc (0 : ℝ) π, (a + t) ^ p ≠ 0 := fun t ht ↦
      pow_ne_zero p (by linarith [ht.1])
    have hpos2 : ∀ t ∈ Icc (0 : ℝ) π, (a + π + t) ^ p ≠ 0 := fun t ht ↦
      pow_ne_zero p (by linarith [ht.1, pi_pos])
    refine continuous_sin.continuousOn.mul ((continuousOn_const.div
      ((continuous_const.add continuous_id).pow p).continuousOn hpos1).sub
      (continuousOn_const.div ((continuous_const.add continuous_id).pow p).continuousOn hpos2))
  · intro t ht
    refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) (sub_nonneg.mpr ?_)
    have h1 : 0 < a + t := by linarith [ht.1]
    exact one_div_le_one_div_of_le (pow_pos h1 p)
      (pow_le_pow_left₀ h1.le (by linarith [pi_pos]) p)
  · rw [sin_pi_div_two, one_mul, sub_pos]
    have h1 : 0 < a + π / 2 := by linarith [pi_div_two_pos]
    exact one_div_lt_one_div_of_lt (pow_pos h1 p)
      (pow_lt_pow_left₀ (by linarith [pi_pos]) h1.le (by omega))

private lemma integral_sin_div_pow_two_periods_eq {a : ℝ} (ha : 0 < a) {p : ℕ} :
    ∫ u in a..(a + 2 * π), sin (u - a) / u ^ p =
      ∫ t in (0 : ℝ)..π, sin t * (1 / (a + t) ^ p - 1 / (a + π + t) ^ p) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ sin (u - a) / u ^ p) (Icc a (a + 2 * π)) :=
    (continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.div
      (continuous_pow p).continuousOn fun u hu ↦ pow_ne_zero p (by linarith [hu.1])
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a)
    (b := a + π) (c := a + 2 * π)
    ((hcont.mono (Icc_subset_Icc_right (by linarith [pi_pos]))).intervalIntegrable_of_Icc
      (by linarith [pi_pos]))
    ((hcont.mono (Icc_subset_Icc_left (by linarith [pi_pos]))).intervalIntegrable_of_Icc
      (by linarith [pi_pos]))).symm
  rw [hsplit]
  have h1 : ∫ u in a..(a + π), sin (u - a) / u ^ p = ∫ t in (0 : ℝ)..π, sin t / (a + t) ^ p := by
    have h := intervalIntegral.integral_comp_add_left (fun u ↦ sin (u - a) / u ^ p) a
      (a := 0) (b := π)
    simpa only [add_zero, add_sub_cancel_left] using h.symm
  have h2 : ∫ u in (a + π)..(a + 2 * π), sin (u - a) / u ^ p =
      -∫ t in (0 : ℝ)..π, sin t / (a + π + t) ^ p := by
    have h := intervalIntegral.integral_comp_add_left (fun u ↦ sin (u - a) / u ^ p) (a + π)
      (a := 0) (b := π)
    rw [add_zero, show a + π + π = a + 2 * π by ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show a + π + t - a = t + π by ring, sin_add_pi, neg_div]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ sin t / (a + t) ^ p) volume 0 π :=
    (continuous_sin.continuousOn.div
      ((continuous_const.add continuous_id).pow p).continuousOn fun t ht ↦ by
        have ht0 : 0 ≤ t := (uIcc_of_le pi_pos.le ▸ ht).1
        exact pow_ne_zero p (by dsimp; linarith)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ sin t / (a + π + t) ^ p) volume 0 π :=
    (continuous_sin.continuousOn.div
      ((continuous_const.add continuous_id).pow p).continuousOn fun t ht ↦ by
        have ht0 : 0 ≤ t := (uIcc_of_le pi_pos.le ▸ ht).1
        exact pow_ne_zero p (by dsimp; linarith [pi_pos])).intervalIntegrable
  rw [h1, h2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma integral_sin_div_pow_two_mul_pos {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..π, sin t * (1 / (a + t) ^ p - 1 / (a + π + t) ^ p) ≤
      ∫ u in a..(a + (2 * n : ℕ) * π), sin (u - a) / u ^ p := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [mul_one, Nat.cast_ofNat]
    exact (integral_sin_div_pow_two_periods_eq ha).ge
  | succ m hm ih =>
    have hstep : ∫ u in a..(a + (2 * (m + 1) : ℕ) * π), sin (u - a) / u ^ p =
        (∫ u in a..(a + (2 * m : ℕ) * π), sin (u - a) / u ^ p) +
          ∫ u in (a + (2 * m : ℕ) * π)..(a + (2 * m : ℕ) * π + 2 * π), sin (u - a) / u ^ p := by
      have hend : a + (2 * (m + 1) : ℕ) * π = a + (2 * m : ℕ) * π + 2 * π := by push_cast; ring
      rw [hend]
      have hcont : ContinuousOn (fun u : ℝ ↦ sin (u - a) / u ^ p)
          (Icc a (a + (2 * m : ℕ) * π + 2 * π)) :=
        (continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.div
          (continuous_pow p).continuousOn fun u hu ↦ pow_ne_zero p (by linarith [hu.1])
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont.mono (Icc_subset_Icc_right (by linarith [pi_pos]))).intervalIntegrable_of_Icc
          (by linarith [mul_nonneg (Nat.cast_nonneg (2 * m)) pi_pos.le]))
        ((hcont.mono (Icc_subset_Icc_left
          (by linarith [mul_nonneg (Nat.cast_nonneg (2 * m)) pi_pos.le]))).intervalIntegrable_of_Icc
          (by linarith [pi_pos]))).symm
    have hpair_pos : 0 < ∫ u in (a + (2 * m : ℕ) * π)..(a + (2 * m : ℕ) * π + 2 * π),
        sin (u - a) / u ^ p := by
      have ha' : 0 < a + (2 * m : ℕ) * π := by positivity
      have hcongr : ∫ u in (a + (2 * m : ℕ) * π)..(a + (2 * m : ℕ) * π + 2 * π),
          sin (u - a) / u ^ p =
            ∫ u in (a + (2 * m : ℕ) * π)..(a + (2 * m : ℕ) * π + 2 * π),
              sin (u - (a + (2 * m : ℕ) * π)) / u ^ p := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        congr 1
        have heq : u - a = (u - (a + (2 * m : ℕ) * π)) + (m : ℝ) * (2 * π) := by push_cast; ring
        rw [heq, sin_add_nat_mul_two_pi]
      rw [hcongr, integral_sin_div_pow_two_periods_eq ha']
      exact integral_sin_div_pow_pair_pos ha' hp
    linarith

private lemma tendsto_add_two_mul_nat_pi (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a + (2 * n : ℕ) * π) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ) * π) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos).const_mul_atTop two_pos
    exact h.congr fun n ↦ by push_cast; ring
  exact tendsto_atTop_add_const_left _ _ h2

/-- Sign of the cosine integral at positive integer multiples of $\pi$:
for every `k ≥ 1`, `0 < (-1) ^ (k + 1) * Ci (k * π)`. -/
theorem neg_one_pow_succ_mul_cosineIntegral_mul_pi_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (-1 : ℝ) ^ (k + 1) * cosineIntegral ((k : ℝ) * π) := by
  have hkpos : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
  have hci := cosineIntegral_eq_sin_div_sub_integral hkpos
  rw [sin_nat_mul_pi, zero_div, zero_sub] at hci
  rw [hci, pow_succ, mul_neg_one, neg_mul, mul_neg, neg_neg]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ u in ((k : ℝ) * π)..((k : ℝ) * π + (2 * n : ℕ) * π),
      sin (u - (k : ℝ) * π) / u ^ 2) atTop
      (𝓝 ((-1 : ℝ) ^ k * ∫ u in Ioi ((k : ℝ) * π), sin u / u ^ 2)) := by
    have hint : IntegrableOn (fun u : ℝ ↦ sin u / u ^ 2) (Ioi ((k : ℝ) * π)) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Ioi ((k : ℝ) * π)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hkpos).congr_fun
          (fun u hu ↦ ?_) measurableSet_Ioi
        dsimp; rw [rpow_neg (hkpos.trans hu).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          rpow_natCast, one_div]
      refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hkpos.trans hu) 2)]
      exact div_le_div_of_nonneg_right (abs_sin_le_one u) (pow_nonneg (hkpos.trans hu).le 2)
    have hbase := (intervalIntegral_tendsto_integral_Ioi ((k : ℝ) * π) hint
      (tendsto_add_two_mul_nat_pi ((k : ℝ) * π))).const_mul ((-1 : ℝ) ^ k)
    refine hbase.congr fun n ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hsin : sin (u - (k : ℝ) * π) = (-1 : ℝ) ^ k * sin u := by
      have heq : u = (u - (k : ℝ) * π) + (k : ℝ) * π := by ring
      conv_rhs => rw [heq, sin_add_nat_mul_pi]
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    rw [hsin, mul_div_assoc]
  have hpair := integral_sin_div_pow_pair_pos hkpos (p := 2) (by omega)
  refine hpair.trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact integral_sin_div_pow_two_mul_pos hkpos (by omega) n hn

/-- Sign of the cosine integral at half-integer multiples of $\pi$:
for every `k : ℕ`, `0 < (-1) ^ k * Ci (k * π + π / 2)`. -/
theorem neg_one_pow_mul_cosineIntegral_add_pi_div_two_pos (k : ℕ) :
    0 < (-1 : ℝ) ^ k * cosineIntegral ((k : ℝ) * π + π / 2) := by
  set a : ℝ := (k : ℝ) * π + π / 2
  have ha : 0 < a := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) pi_pos.le)
    pi_div_two_pos
  have hlim : Tendsto (fun n : ℕ ↦ ∫ u in a..(a + (2 * n : ℕ) * π), sin (u - a) / u ^ 1)
      atTop (𝓝 ((-1 : ℝ) ^ k * cosineIntegral a)) := by
    have hbase := ((tendsto_neg_integral_cos_div_eq_cosineIntegral ha).comp
      (tendsto_add_two_mul_nat_pi a)).const_mul ((-1 : ℝ) ^ k)
    refine hbase.congr fun n ↦ ?_
    dsimp [Function.comp_def]
    rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hcos : cos u = -((-1 : ℝ) ^ k * sin (u - a)) := by
      have heq : u = (u - a) + π / 2 + (k : ℝ) * π := by dsimp [a]; ring
      conv_lhs => rw [heq, cos_add_nat_mul_pi, cos_add_pi_div_two]
      ring
    rw [pow_one, hcos, neg_div, mul_neg, neg_neg, ← mul_div_assoc, ← mul_assoc,
      neg_one_pow_mul_self, one_mul]
  have hpair := integral_sin_div_pow_pair_pos ha (p := 1) le_rfl
  refine hpair.trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact integral_sin_div_pow_two_mul_pos ha le_rfl n hn

/-- `Real.cosineIntegral` has no zeros on the second half-period
`[k * π + π / 2, (k + 1) * π]` for any `k : ℕ`. -/
theorem cosineIntegral_ne_zero_on_secondHalf (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * π + π / 2) (((k : ℝ) + 1) * π)) :
    cosineIntegral x ≠ 0 := by
  have hright : 0 < (-1 : ℝ) ^ k * cosineIntegral (((k : ℝ) + 1) * π) := by
    have h := neg_one_pow_succ_mul_cosineIntegral_mul_pi_pos (k := k + 1) (by omega)
    have heq : (-1 : ℝ) ^ (k + 1 + 1) * cosineIntegral (((k + 1 : ℕ) : ℝ) * π) =
        (-1 : ℝ) ^ k * cosineIntegral (((k : ℝ) + 1) * π) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]; ring
    rwa [heq] at h
  have hmono := (strictAntiOn_neg_one_pow_mul_cosineIntegral_secondHalf k).antitoneOn
    hx ⟨by linarith [pi_pos], le_rfl⟩ hx.2
  have hpos : 0 < (-1 : ℝ) ^ k * cosineIntegral x := hright.trans_le hmono
  intro hz
  rw [hz, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Canonical enumeration of positive real zeros -/

/-- For every `k : ℕ`, `Real.cosineIntegral` has a unique zero in `(k * π, k * π + π / 2)`. -/
theorem existsUnique_cosineIntegral_eq_zero_mem_Ioo (k : ℕ) :
    ∃! x : ℝ, x ∈ Ioo ((k : ℝ) * π) ((k : ℝ) * π + π / 2) ∧ cosineIntegral x = 0 := by
  have hright : 0 < (-1 : ℝ) ^ k * cosineIntegral ((k : ℝ) * π + π / 2) :=
    neg_one_pow_mul_cosineIntegral_add_pi_div_two_pos k
  obtain ⟨a, ha_mem, ha_neg⟩ : ∃ a ∈ Ioo ((k : ℝ) * π) ((k : ℝ) * π + π / 2),
      (-1 : ℝ) ^ k * cosineIntegral a < 0 := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
      have hev := (tendsto_cosineIntegral_nhdsGT_zero.eventually (eventually_lt_atBot (0 : ℝ))).and
        (Ioo_mem_nhdsGT pi_div_two_pos)
      exact hev.exists.imp fun a ⟨hneg, hmem⟩ ↦ ⟨hmem, hneg⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hleft_neg : (-1 : ℝ) ^ (m + 1) * cosineIntegral (((m + 1 : ℕ) : ℝ) * π) < 0 := by
        have h := neg_one_pow_succ_mul_cosineIntegral_mul_pi_pos hm1
        rw [pow_succ, mul_neg_one, neg_mul] at h
        linarith
      have hpos : 0 < ((m + 1 : ℕ) : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
      have hcont : ContinuousAt (fun x ↦ (-1 : ℝ) ^ (m + 1) * cosineIntegral x)
          (((m + 1 : ℕ) : ℝ) * π) :=
        ((hasDerivAt_cosineIntegral hpos.ne').const_mul _).continuousAt
      have hev1 : ∀ᶠ x in 𝓝[>] (((m + 1 : ℕ) : ℝ) * π),
          (-1 : ℝ) ^ (m + 1) * cosineIntegral x < 0 :=
        (hcont.tendsto.eventually (gt_mem_nhds hleft_neg)).filter_mono nhdsWithin_le_nhds
      have hlt : ((m + 1 : ℕ) : ℝ) * π < ((m + 1 : ℕ) : ℝ) * π + π / 2 := by
        linarith [pi_div_two_pos]
      have hev := hev1.and (Ioo_mem_nhdsGT hlt)
      exact hev.exists.imp fun a ⟨hneg, hmem⟩ ↦ ⟨hmem, hneg⟩
  have hcont_on : ContinuousOn (fun x ↦ (-1 : ℝ) ^ k * cosineIntegral x)
      (Icc a ((k : ℝ) * π + π / 2)) := fun x hx ↦
    let hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) pi_pos.le)
      (ha_mem.1.trans_le hx.1)
    ((hasDerivAt_cosineIntegral hx0.ne').const_mul _).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Ioo ((-1 : ℝ) ^ k * cosineIntegral a)
      ((-1 : ℝ) ^ k * cosineIntegral ((k : ℝ) * π + π / 2)) := ⟨ha_neg, hright⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo ha_mem.2.le hcont_on hzero_mem
  have hc_ci : cosineIntegral c = 0 :=
    (mul_eq_zero.mp hc_eq).resolve_left (pow_ne_zero k (by norm_num))
  refine ⟨c, ⟨⟨ha_mem.1.trans hc_mem.1, hc_mem.2⟩, hc_ci⟩, ?_⟩
  intro y ⟨hy_mem, hy_ci⟩
  have hmono := strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf k
  exact hmono.injOn ⟨hy_mem.1, hy_mem.2.le⟩ ⟨ha_mem.1.trans hc_mem.1, hc_mem.2.le⟩
    (by rw [hy_ci, hc_ci])

/-- Canonical enumeration of the positive real zeros of `Real.cosineIntegral`:
`cosineIntegralZero k` is the unique zero of `Real.cosineIntegral` in `(k * π, k * π + π / 2)`. -/
noncomputable def cosineIntegralZero (k : ℕ) : ℝ :=
  (existsUnique_cosineIntegral_eq_zero_mem_Ioo k).exists.choose

/-- `Real.cosineIntegral` vanishes at `Real.cosineIntegralZero k`. -/
@[simp, grind =]
theorem cosineIntegral_cosineIntegralZero (k : ℕ) :
    cosineIntegral (cosineIntegralZero k) = 0 :=
  (existsUnique_cosineIntegral_eq_zero_mem_Ioo k).exists.choose_spec.2

/-- The `k`-th positive zero of `Real.cosineIntegral` lies in `(k * π, k * π + π / 2)`. -/
theorem cosineIntegralZero_mem_Ioo (k : ℕ) :
    cosineIntegralZero k ∈ Ioo ((k : ℝ) * π) ((k : ℝ) * π + π / 2) :=
  (existsUnique_cosineIntegral_eq_zero_mem_Ioo k).exists.choose_spec.1

/-- Uniqueness characterization of `Real.cosineIntegralZero k`. -/
theorem cosineIntegralZero_eq_of_mem_Ioo {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo ((k : ℝ) * π) ((k : ℝ) * π + π / 2)) (h0 : cosineIntegral x = 0) :
    x = cosineIntegralZero k :=
  (existsUnique_cosineIntegral_eq_zero_mem_Ioo k).unique ⟨hx, h0⟩
    ⟨cosineIntegralZero_mem_Ioo k, cosineIntegral_cosineIntegralZero k⟩

/-- Every `Real.cosineIntegralZero k` is strictly positive. -/
theorem cosineIntegralZero_pos (k : ℕ) : 0 < cosineIntegralZero k :=
  lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) pi_pos.le) (cosineIntegralZero_mem_Ioo k).1

/-- The sequence of positive zeros of `Real.cosineIntegral` is strictly increasing. -/
theorem strictMono_cosineIntegralZero : StrictMono cosineIntegralZero := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := (cosineIntegralZero_mem_Ioo k).2
  have h2 := (cosineIntegralZero_mem_Ioo (k + 1)).1
  push_cast at h2
  linarith [pi_pos]

/-- Complete classification of positive zeros of `Real.cosineIntegral`:
for `x > 0`, `Ci x = 0` if and only if `x = cosineIntegralZero k` for some `k : ℕ`. -/
theorem cosineIntegral_eq_zero_iff_exists_cosineIntegralZero {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = 0 ↔ ∃ k : ℕ, x = cosineIntegralZero k := by
  constructor
  · intro h0
    set k : ℕ := ⌊x / π⌋₊
    have hlo : (k : ℝ) * π ≤ x :=
      (le_div_iff₀ pi_pos).mp (Nat.floor_le (div_nonneg hx.le pi_pos.le))
    have hhi : x < ((k : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one (x / π))
    have hlt_lo : (k : ℝ) * π < x := by
      rcases hlo.eq_or_lt with heq | hlt
      · exfalso
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, Nat.cast_zero, zero_mul] at heq; linarith
        · have hpos := neg_one_pow_succ_mul_cosineIntegral_mul_pi_pos (k := k) hkpos
          rw [heq, h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      · exact hlt
    have hlt_mid : x < (k : ℝ) * π + π / 2 := by
      by_contra hge
      push Not at hge
      exact cosineIntegral_ne_zero_on_secondHalf k ⟨hge, hhi.le⟩ h0
    exact ⟨k, cosineIntegralZero_eq_of_mem_Ioo ⟨hlt_lo, hlt_mid⟩ h0⟩
  · rintro ⟨k, rfl⟩
    exact cosineIntegral_cosineIntegralZero k

/-- The set of positive real zeros of `Real.cosineIntegral` is infinite. -/
theorem infinite_posZeros_cosineIntegral :
    {x : ℝ | 0 < x ∧ cosineIntegral x = 0}.Infinite := by
  have heq : {x : ℝ | 0 < x ∧ cosineIntegral x = 0} = Set.range cosineIntegralZero := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨k, rfl⟩ := (cosineIntegral_eq_zero_iff_exists_cosineIntegralZero hx).mp h0
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨cosineIntegralZero_pos k, cosineIntegral_cosineIntegralZero k⟩
  rw [heq]
  exact Set.infinite_range_of_injective strictMono_cosineIntegralZero.injective

/-- The positive zeros `Real.cosineIntegralZero k` diverge to `+∞`. -/
theorem tendsto_cosineIntegralZero_atTop : Tendsto cosineIntegralZero atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (cosineIntegralZero_mem_Ioo k).1.le)
    (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)

/-! ### MacLeod seventh-order asymptotic expansion -/

/-- MacLeod's seventh-order asymptotic approximation to the `k`-th positive zero of
`Real.cosineIntegral` (with `t = k * π`):
$t + \frac{1}{t} - \frac{16}{3 t^3} + \frac{1673}{15 t^5} - \frac{507746}{105 t^7}$. -/
noncomputable def macLeodApprox (k : ℕ) : ℝ :=
  let t := (k : ℝ) * π
  t + 1 / t - 16 / (3 * t ^ 3) + 1673 / (15 * t ^ 5) - 507746 / (105 * t ^ 7)

/-- Definitional expansion of `Real.macLeodApprox`. -/
theorem macLeodApprox_def (k : ℕ) :
    macLeodApprox k =
      let t := (k : ℝ) * π
      t + 1 / t - 16 / (3 * t ^ 3) + 1673 / (15 * t ^ 5) - 507746 / (105 * t ^ 7) :=
  rfl

/-- Leading asymptotic equivalence for the positive zeros of `Real.cosineIntegral`:
$c_k \sim k\pi$ as $k \to \infty$. -/
theorem isEquivalent_cosineIntegralZero_mul_pi :
    (fun k : ℕ ↦ cosineIntegralZero k) ~[atTop] (fun k : ℕ ↦ (k : ℝ) * π) := by
  change (fun k : ℕ ↦ cosineIntegralZero k - (k : ℝ) * π) =o[atTop] (fun k : ℕ ↦ (k : ℝ) * π)
  have hbdd : (fun k : ℕ ↦ cosineIntegralZero k - (k : ℝ) * π) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (π / 2) ?_
    filter_upwards with k
    have hmem := cosineIntegralZero_mem_Ioo k
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hmem.1), Real.norm_eq_abs, abs_one, mul_one]
    linarith [hmem.2]
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) * π) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
    · filter_upwards [eventually_gt_atTop 0] with k hk h0
      exact absurd h0 (mul_pos (Nat.cast_pos.mpr hk) pi_pos).ne'
  exact hbdd.trans_isLittleO h1

private lemma abs_le_of_deriv_le_nonneg {f f' : ℝ → ℝ} {n : ℕ} {C : ℝ} (hf0 : f 0 = 0)
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hfb : ∀ t, |f' t| ≤ C * |t| ^ n) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ C / (n + 1 : ℝ) * x ^ (n + 1) := by
  have hmono : ∀ s : ℝ, |s| = 1 →
      MonotoneOn (fun u : ℝ ↦ C / (n + 1 : ℝ) * u ^ (n + 1) + s * f u) (Ici 0) := by
    intro s hs
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (((hasDerivAt_pow (n + 1) u).const_mul _).fun_add
        ((hfd u).const_mul s)).continuousAt.continuousWithinAt)
      (fun u _ ↦ (((hasDerivAt_pow (n + 1) u).const_mul _).fun_add
        ((hfd u).const_mul s)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hd := ((hasDerivAt_pow (n + 1) u).const_mul (C / (n + 1 : ℝ))).fun_add
      ((hfd u).const_mul s)
    rw [hd.deriv]
    have h1 : C / (n + 1 : ℝ) * (((n + 1 : ℕ) : ℝ) * u ^ n) = C * u ^ n := by
      push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    rw [show n + 1 - 1 = n by omega, h1]
    have hb : |s * f' u| ≤ C * u ^ n := by
      rw [abs_mul, hs, one_mul]
      simpa [abs_of_pos hu] using hfb u
    linarith [(abs_le.mp hb).1]
  have h1 := hmono (-1) (by norm_num) (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  have h2 := hmono 1 (by norm_num) (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, hf0, add_zero, neg_one_mul, one_mul] at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_le_of_deriv_le {f f' : ℝ → ℝ} {n : ℕ} {C : ℝ} (hf0 : f 0 = 0)
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hfb : ∀ t, |f' t| ≤ C * |t| ^ n) (t : ℝ) :
    |f t| ≤ C / (n + 1 : ℝ) * |t| ^ (n + 1) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact abs_le_of_deriv_le_nonneg hf0 hfd hfb ht
  · have hfd' : ∀ u, HasDerivAt (fun r ↦ f (-r)) (-f' (-u)) u := fun u ↦ by
      have hc := (hfd (-u)).comp u (hasDerivAt_neg u)
      rw [mul_neg_one] at hc
      exact hc
    have h := abs_le_of_deriv_le_nonneg (f := fun u ↦ f (-u)) (f' := fun u ↦ -f' (-u))
      (by simp [hf0]) hfd' (fun u ↦ by rw [abs_neg, ← abs_neg u]; exact hfb (-u))
      (neg_nonneg.mpr ht)
    simpa [abs_of_nonpos ht] using h

private lemma abs_cos_sub_poly_six_le (y : ℝ) :
    |cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)| ≤ |y| ^ 8 / 40320 := by
  have h1 : ∀ t, |sin t| ≤ 1 * |t| ^ 1 := fun t ↦ by rw [one_mul, pow_one]; exact abs_sin_le_abs
  have h2 : ∀ t, |1 - cos t| ≤ (1 / 2 : ℝ) * |t| ^ 2 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ 1 - cos r) (sin u) u := fun u ↦
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_cos u)).congr_deriv (by ring)
    have hb := abs_le_of_deriv_le (by norm_num) hd h1 t
    norm_num at hb ⊢; exact hb
  have h3 : ∀ t, |t - sin t| ≤ (1 / 6 : ℝ) * |t| ^ 3 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ r - sin r) (1 - cos u) u := fun u ↦
      (hasDerivAt_id u).fun_sub (hasDerivAt_sin u)
    have hb := abs_le_of_deriv_le (by norm_num) hd h2 t
    norm_num at hb ⊢; exact hb
  have h4 : ∀ t, |cos t - (1 - t ^ 2 / 2)| ≤ (1 / 24 : ℝ) * |t| ^ 4 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ cos r - (1 - r ^ 2 / 2)) (u - sin u) u := fun u ↦
      ((hasDerivAt_cos u).fun_sub
        ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
        (by norm_num; ring)
    have hb := abs_le_of_deriv_le (by norm_num) hd h3 t
    norm_num at hb ⊢; exact hb
  have h5 : ∀ t, |sin t - (t - t ^ 3 / 6)| ≤ (1 / 120 : ℝ) * |t| ^ 5 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ sin r - (r - r ^ 3 / 6)) (cos u - (1 - u ^ 2 / 2)) u :=
      fun u ↦ ((hasDerivAt_sin u).fun_sub
        ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv
        (by norm_num; ring)
    have hb := abs_le_of_deriv_le (by norm_num) hd h4 t
    norm_num at hb ⊢; exact hb
  have h6 : ∀ t, |1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t| ≤ (1 / 720 : ℝ) * |t| ^ 6 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ 1 - r ^ 2 / 2 + r ^ 4 / 24 - cos r)
        (sin u - (u - u ^ 3 / 6)) u := fun u ↦
      ((((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2)).fun_add
        ((hasDerivAt_pow 4 u).div_const 24)).fun_sub (hasDerivAt_cos u)).congr_deriv
        (by norm_num; ring)
    have hb := abs_le_of_deriv_le (by norm_num) hd h5 t
    norm_num at hb ⊢; exact hb
  have h7 : ∀ t, |t - t ^ 3 / 6 + t ^ 5 / 120 - sin t| ≤ (1 / 5040 : ℝ) * |t| ^ 7 := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun r ↦ r - r ^ 3 / 6 + r ^ 5 / 120 - sin r)
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u) u := fun u ↦
      ((((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
        ((hasDerivAt_pow 5 u).div_const 120)).fun_sub (hasDerivAt_sin u)).congr_deriv
        (by norm_num; ring)
    have hb := abs_le_of_deriv_le (by norm_num) hd h6 t
    norm_num at hb ⊢; exact hb
  have hd : ∀ u, HasDerivAt (fun r ↦ cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720))
      (u - u ^ 3 / 6 + u ^ 5 / 120 - sin u) u := fun u ↦
    ((hasDerivAt_cos u).fun_sub
      ((((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2)).fun_add
        ((hasDerivAt_pow 4 u).div_const 24)).fun_sub
        ((hasDerivAt_pow 6 u).div_const 720))).congr_deriv (by norm_num; ring)
  have hb := abs_le_of_deriv_le (by norm_num) hd h7 y
  norm_num at hb ⊢
  linarith

private lemma abs_sin_sub_poly_seven_le (y : ℝ) :
    |sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)| ≤ |y| ^ 9 / 362880 := by
  have hd : ∀ u, HasDerivAt (fun r ↦ sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040))
      (cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) u := fun u ↦
    ((hasDerivAt_sin u).fun_sub
      ((((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
        ((hasDerivAt_pow 5 u).div_const 120)).fun_sub
        ((hasDerivAt_pow 7 u).div_const 5040))).congr_deriv (by norm_num; ring)
  have hb := abs_le_of_deriv_le (by norm_num) hd
    (fun u ↦ by simpa [div_eq_inv_mul] using abs_cos_sub_poly_six_le u) y
  norm_num at hb ⊢
  linarith

private lemma isBigO_inv_pi_pow_of_le {m j : ℕ} (h : m ≤ j) :
    (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ j) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hs0 : 0 ≤ ((k : ℝ) * π)⁻¹ := inv_nonneg.mpr (by positivity)
  have hs1 : ((k : ℝ) * π)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [pi_gt_three]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 j), Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hs0 m), one_mul]
  exact pow_le_pow_of_le_one hs0 hs1 h

private lemma isBigO_inv_pi_poly_ten (c0 c1 c2 c3 c4 : ℝ) (r : ℕ) :
    (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10 *
      (c0 * ((k : ℝ) * π)⁻¹ ^ r + c1 * ((k : ℝ) * π)⁻¹ ^ (r + 2) +
        c2 * ((k : ℝ) * π)⁻¹ ^ (r + 4) + c3 * ((k : ℝ) * π)⁻¹ ^ (r + 6) +
        c4 * ((k : ℝ) * π)⁻¹ ^ (r + 8))) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10) := by
  have hterm : ∀ (c : ℝ) (j : ℕ),
      (fun k : ℕ ↦ c * ((k : ℝ) * π)⁻¹ ^ j) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := fun c j ↦
    ((isBigO_inv_pi_pow_of_le (Nat.zero_le j)).const_mul_left c).congr_right fun k ↦
      pow_zero ((k : ℝ) * π)⁻¹
  have hsum := (((hterm c0 r).add (hterm c1 (r + 2))).add (hterm c2 (r + 4))).add
    ((hterm c3 (r + 6)).add (hterm c4 (r + 8)))
  have hmul := (Asymptotics.isBigO_refl (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10) atTop).mul hsum
  simp only [mul_one] at hmul
  exact hmul.congr_left fun k ↦ by ring

private noncomputable def macD (s : ℝ) : ℝ :=
  s - 16 / 3 * s ^ 3 + 1673 / 15 * s ^ 5 - 507746 / 105 * s ^ 7

private noncomputable def macU (s : ℝ) : ℝ :=
  s - s ^ 3 + 19 / 3 * s ^ 5 - 616 / 5 * s ^ 7 + 1607819 / 315 * s ^ 9

private noncomputable def macP (s : ℝ) : ℝ :=
  s - 3 * s ^ 3 + 109 / 3 * s ^ 5 - 5036 / 5 * s ^ 7 + 3767837 / 315 * s ^ 9

private noncomputable def macQ (s : ℝ) : ℝ :=
  s ^ 2 - 8 * s ^ 4 + 473 / 3 * s ^ 6 - 93106 / 15 * s ^ 8

private noncomputable def macS (s : ℝ) : ℝ :=
  s - 11 / 2 * s ^ 3 + 2741 / 24 * s ^ 5 - 392471 / 80 * s ^ 7 + 69060407 / 22680 * s ^ 9

private noncomputable def macC (s : ℝ) : ℝ :=
  1 - 1 / 2 * s ^ 2 + 43 / 8 * s ^ 4 - 6079 / 48 * s ^ 6 + 3437447 / 630 * s ^ 8

private lemma macD_O :
    (fun k : ℕ ↦ macD ((k : ℝ) * π)⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) := by
  have h1 : (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) =O[atTop] _ := Asymptotics.isBigO_refl _ _
  have h3 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 3)).const_mul_left (16 / 3)).congr_right
    fun k ↦ pow_one _
  have h5 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 5)).const_mul_left (1673 / 15)).congr_right
    fun k ↦ pow_one _
  have h7 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 7)).const_mul_left (507746 / 105))
    |>.congr_right fun k ↦ pow_one _
  exact ((h1.sub h3).add h5).sub h7

private lemma macU_O :
    (fun k : ℕ ↦ macU ((k : ℝ) * π)⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) := by
  have h1 : (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) =O[atTop] _ := Asymptotics.isBigO_refl _ _
  have h3 := (isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 3)).congr_right fun k ↦ pow_one _
  have h5 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 5)).const_mul_left (19 / 3)).congr_right
    fun k ↦ pow_one _
  have h7 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 7)).const_mul_left (616 / 5)).congr_right
    fun k ↦ pow_one _
  have h9 := ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 9)).const_mul_left (1607819 / 315))
    |>.congr_right fun k ↦ pow_one _
  exact (((h1.sub h3).add h5).sub h7).add h9

private lemma macLeodApprox_eq_add_macD {k : ℕ} (hk : 1 ≤ k) :
    macLeodApprox k = (k : ℝ) * π + macD ((k : ℝ) * π)⁻¹ := by
  have ht : (k : ℝ) * π ≠ 0 := (mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos).ne'
  rw [macLeodApprox_def, macD]
  field_simp [ht]
  ring

private lemma isBigO_inv_macLeod_sub_macU :
    (fun k : ℕ ↦ (macLeodApprox k)⁻¹ - macU ((k : ℝ) * π)⁻¹) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 11) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hsd_0 : Tendsto (fun k ↦ s k * macD (s k)) atTop (𝓝 0) := by
    have hO : (fun k ↦ s k * macD (s k)) =O[atTop] (fun k ↦ s k ^ 2) := by
      simpa only [sq] using (Asymptotics.isBigO_refl s atTop).mul macD_O
    exact hO.trans_tendsto (by simpa only [zero_pow two_ne_zero] using hs0.pow 2)
  have hden : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 + s k * macD (s k) := by
    filter_upwards [hsd_0.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with k hk
    linarith
  have hpoly : ∀ x : ℝ, (1 + x * macD x) * macU x - x =
      x ^ 11 * (3560542 / 315 - 48322702 / 675 * x ^ 2 +
        786403573 / 675 * x ^ 4 - 816363665974 / 33075 * x ^ 6) := fun x ↦ by
    dsimp only [macD, macU]; ring
  have hq_O : (fun k ↦ 3560542 / 315 - 48322702 / 675 * s k ^ 2 +
      786403573 / 675 * s k ^ 4 - 816363665974 / 33075 * s k ^ 6) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h0 : (fun _ : ℕ ↦ (3560542 / 315 : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using
        (Asymptotics.isBigO_refl (fun _ : ℕ ↦ (1 : ℝ)) atTop).const_mul_left (3560542 / 315 : ℝ)
    have h2 := ((isBigO_inv_pi_pow_of_le (by omega : 0 ≤ 2)).const_mul_left (48322702 / 675))
      |>.congr_right fun k ↦ pow_zero _
    have h4 := ((isBigO_inv_pi_pow_of_le (by omega : 0 ≤ 4)).const_mul_left (786403573 / 675))
      |>.congr_right fun k ↦ pow_zero _
    have h6 := ((isBigO_inv_pi_pow_of_le (by omega : 0 ≤ 6)).const_mul_left (816363665974 / 33075))
      |>.congr_right fun k ↦ pow_zero _
    exact ((h0.sub h2).add h4).sub h6
  have hnum_O : (fun k ↦ (1 + s k * macD (s k)) * macU (s k) - s k) =O[atTop]
      (fun k ↦ s k ^ 11) := by
    simpa only [hpoly, mul_one] using (Asymptotics.isBigO_refl (fun k ↦ s k ^ 11) atTop).mul hq_O
  have hinv_O : (fun k ↦ (1 + s k * macD (s k))⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hden] with k hk
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), Real.norm_eq_abs, abs_one, mul_one]
    exact (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
  have hprod := (hinv_O.mul hnum_O).neg_left
  simp only [one_mul] at hprod
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hden, eventually_ge_atTop 1] with k hk hk1
  have ht : (k : ℝ) * π ≠ 0 := (mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos).ne'
  have hne : 1 + s k * macD (s k) ≠ 0 := by linarith
  have hmac : macLeodApprox k = (k : ℝ) * π * (1 + s k * macD (s k)) := by
    rw [macLeodApprox_eq_add_macD hk1]; dsimp only [s]; field_simp [ht]
  rw [hmac, mul_inv]
  change -((1 + s k * macD (s k))⁻¹ * ((1 + s k * macD (s k)) * macU (s k) - s k)) =
    s k * (1 + s k * macD (s k))⁻¹ - macU (s k)
  field_simp [hne]; ring

private lemma isBigO_macP_and_macQ :
    (fun k : ℕ ↦ (macLeodApprox k)⁻¹ - 2 * (macLeodApprox k)⁻¹ ^ 3 +
        24 * (macLeodApprox k)⁻¹ ^ 5 - 720 * (macLeodApprox k)⁻¹ ^ 7 -
        macP ((k : ℝ) * π)⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10) ∧
    (fun k : ℕ ↦ (macLeodApprox k)⁻¹ ^ 2 - 6 * (macLeodApprox k)⁻¹ ^ 4 +
        120 * (macLeodApprox k)⁻¹ ^ 6 - 5040 * (macLeodApprox k)⁻¹ ^ 8 -
        macQ ((k : ℝ) * π)⁻¹) =O[atTop] (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  let u : ℕ → ℝ := fun k ↦ (macLeodApprox k)⁻¹
  have hu_O : u =O[atTop] s := by
    have h11 := isBigO_inv_macLeod_sub_macU.trans
      ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 11)).congr_right fun k ↦ pow_one _)
    simpa only [sub_add_cancel] using h11.add macU_O
  have hpow_diff : ∀ m : ℕ, 1 ≤ m →
      (fun k ↦ u k ^ m - macU (s k) ^ m) =O[atTop] (fun k ↦ s k ^ 10) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simpa only [pow_one] using isBigO_inv_macLeod_sub_macU.trans
        (isBigO_inv_pi_pow_of_le (by omega : 10 ≤ 11))
    | succ r hr ih =>
      have h1 : (fun k ↦ u k * (u k ^ r - macU (s k) ^ r)) =O[atTop] (fun k ↦ s k ^ 10) :=
        (hu_O.mul ih).trans ((isBigO_inv_pi_pow_of_le (by omega : 10 ≤ 11)).congr_left
          fun k ↦ pow_succ' (s k) 10)
      have h2 : (fun k ↦ (u k - macU (s k)) * macU (s k) ^ r) =O[atTop] (fun k ↦ s k ^ 10) :=
        (isBigO_inv_macLeod_sub_macU.mul (macU_O.pow r)).trans
          ((isBigO_inv_pi_pow_of_le (by omega : 10 ≤ 11 + r)).congr_left
            fun k ↦ pow_add (s k) 11 r)
      exact (h1.add h2).congr_left fun k ↦ by rw [pow_succ', pow_succ']; ring
  have hbdd : ∀ (f : ℕ → ℝ) (m : ℕ), f =O[atTop] (fun k ↦ s k ^ m) →
      f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := fun f m hf ↦
    hf.trans ((isBigO_inv_pi_pow_of_le (Nat.zero_le m)).congr_right fun k ↦ pow_zero _)
  let u2 : ℝ → ℝ := fun x ↦ x ^ 2 - 2 * x ^ 4 + 41 / 3 * x ^ 6 - 3886 / 15 * x ^ 8
  let u3 : ℝ → ℝ := fun x ↦ x ^ 3 - 3 * x ^ 5 + 22 * x ^ 7 - 2043 / 5 * x ^ 9
  let u4 : ℝ → ℝ := fun x ↦ x ^ 4 - 4 * x ^ 6 + 94 / 3 * x ^ 8
  let u5 : ℝ → ℝ := fun x ↦ x ^ 5 - 5 * x ^ 7 + 125 / 3 * x ^ 9
  let u6 : ℝ → ℝ := fun x ↦ x ^ 6 - 6 * x ^ 8
  let u7 : ℝ → ℝ := fun x ↦ x ^ 7 - 7 * x ^ 9
  let u8 : ℝ → ℝ := fun x ↦ x ^ 8
  have hu2 : (fun k ↦ macU (s k) ^ 2 - u2 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
    (isBigO_inv_pi_poly_ten (367321 / 35) (-3707206 / 315) (377202794 / 4725)
      (-282976144 / 225) (2585081936761 / 99225) 0).congr_left fun k ↦ by
        dsimp only [macU, u2]; ring
  have hu3 : (fun k ↦ macU (s k) ^ 3 - u3 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have ha := hu2.mul (hbdd (fun k ↦ macU (s k)) 1 (macU_O.congr_right fun k ↦ (pow_one _).symm))
    simp only [mul_one] at ha
    have hb : (fun k ↦ u2 (s k) * macU (s k) - u3 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (598102 / 105) (-4262852 / 315) (480410783 / 4725)
        (-6247984634 / 4725) 0 1).congr_left fun k ↦ by dsimp only [s, u2, macU, u3]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hu4 : (fun k ↦ macU (s k) ^ 4 - u4 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hu2_b : (fun k ↦ u2 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 2 (macU_O.pow 2)).sub (hbdd _ 10 hu2)).congr_left fun k ↦ by ring
    have ha := hu2.mul ((hbdd _ 2 (macU_O.pow 2)).add hu2_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ u2 (s k) ^ 2 - u4 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (-2864 / 5) (55037 / 45) (-318652 / 45)
        (15100996 / 225) 0 0).congr_left fun k ↦ by dsimp only [s, u2, u4]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hu5 : (fun k ↦ macU (s k) ^ 5 - u5 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hu3_b : (fun k ↦ u3 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 3 (macU_O.pow 3)).sub (hbdd _ 10 hu3)).congr_left fun k ↦ by ring
    have ha := (hu3.mul (hbdd _ 2 (macU_O.pow 2))).add (hu2.mul hu3_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ u3 (s k) * u2 (s k) - u5 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (-2258 / 3) (28426 / 15) (-33851 / 3)
        (2646366 / 25) 0 1).congr_left fun k ↦ by dsimp only [s, u3, u2, u5]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hu6 : (fun k ↦ macU (s k) ^ 6 - u6 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hu3_b : (fun k ↦ u3 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 3 (macU_O.pow 3)).sub (hbdd _ 10 hu3)).congr_left fun k ↦ by ring
    have ha := hu3.mul ((hbdd _ 3 (macU_O.pow 3)).add hu3_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ u3 (s k) ^ 2 - u6 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten 53 (-4746 / 5) (14678 / 5) (-89892 / 5)
        (4173849 / 25) 0).congr_left fun k ↦ by dsimp only [s, u3, u6]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hu7 : (fun k ↦ macU (s k) ^ 7 - u7 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hu4_b : (fun k ↦ u4 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 4 (macU_O.pow 4)).sub (hbdd _ 10 hu4)).congr_left fun k ↦ by ring
    have ha := (hu4.mul (hbdd _ 3 (macU_O.pow 3))).add (hu3.mul hu4_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ u4 (s k) * u3 (s k) - u7 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (196 / 3) (-2953 / 5) (34856 / 15) (-64014 / 5) 0 1)
        |>.congr_left fun k ↦ by dsimp only [s, u4, u3, u7]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hu8 : (fun k ↦ macU (s k) ^ 8 - u8 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hu4_b : (fun k ↦ u4 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 4 (macU_O.pow 4)).sub (hbdd _ 10 hu4)).congr_left fun k ↦ by ring
    have ha := hu4.mul ((hbdd _ 4 (macU_O.pow 4)).add hu4_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ u4 (s k) ^ 2 - u8 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (-8) (236 / 3) (-752 / 3) (8836 / 9) 0 0)
        |>.congr_left fun k ↦ by dsimp only [s, u4, u8]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  constructor
  · have h1 := hpow_diff 1 (by omega)
    have h3 := ((hpow_diff 3 (by omega)).add hu3).const_mul_left (2 : ℝ)
    have h5 := ((hpow_diff 5 (by omega)).add hu5).const_mul_left (24 : ℝ)
    have h7 := ((hpow_diff 7 (by omega)).add hu7).const_mul_left (720 : ℝ)
    refine (((h1.sub h3).add h5).sub h7).congr_left fun k ↦ ?_
    dsimp only [macP, macU, u3, u5, u7]; ring
  · have h2 := (hpow_diff 2 (by omega)).add hu2
    have h4 := ((hpow_diff 4 (by omega)).add hu4).const_mul_left (6 : ℝ)
    have h6 := ((hpow_diff 6 (by omega)).add hu6).const_mul_left (120 : ℝ)
    have h8 := ((hpow_diff 8 (by omega)).add hu8).const_mul_left (5040 : ℝ)
    refine (((h2.sub h4).add h6).sub h8).congr_left fun k ↦ ?_
    dsimp only [macQ, u2, u4, u6, u8]; ring

private lemma isBigO_macS_and_macC :
    (fun k : ℕ ↦ sin (macD ((k : ℝ) * π)⁻¹) - macS ((k : ℝ) * π)⁻¹) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 9) ∧
    (fun k : ℕ ↦ cos (macD ((k : ℝ) * π)⁻¹) - macC ((k : ℝ) * π)⁻¹) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 8) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  have hbdd : ∀ (f : ℕ → ℝ) (m : ℕ), f =O[atTop] (fun k ↦ s k ^ m) →
      f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := fun f m hf ↦
    hf.trans ((isBigO_inv_pi_pow_of_le (Nat.zero_le m)).congr_right fun k ↦ pow_zero _)
  let d2 : ℝ → ℝ := fun x ↦ x ^ 2 - 32 / 3 * x ^ 4 + 11318 / 45 * x ^ 6 - 3421228 / 315 * x ^ 8
  let d3 : ℝ → ℝ := fun x ↦ x ^ 3 - 16 * x ^ 5 + 6299 / 15 * x ^ 7 - 3445054 / 189 * x ^ 9
  let d4 : ℝ → ℝ := fun x ↦ x ^ 4 - 64 / 3 * x ^ 6 + 3084 / 5 * x ^ 8
  let d5 : ℝ → ℝ := fun x ↦ x ^ 5 - 80 / 3 * x ^ 7 + 7579 / 9 * x ^ 9
  let d6 : ℝ → ℝ := fun x ↦ x ^ 6 - 32 * x ^ 8
  let d7 : ℝ → ℝ := fun x ↦ x ^ 7 - 112 / 3 * x ^ 9
  have hd2 : (fun k ↦ macD (s k) ^ 2 - d2 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
    (isBigO_inv_pi_poly_ten (33610621 / 525) (-242702588 / 225) (257806000516 / 11025) 0 0 0)
      |>.congr_left fun k ↦ by dsimp only [s, macD, d2]; ring
  have hd3 : (fun k ↦ macD (s k) ^ 3 - d3 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have ha := hd2.mul (hbdd (fun k ↦ macD (s k)) 1 (macD_O.congr_right fun k ↦ (pow_one _).symm))
    simp only [mul_one] at ha
    have hb : (fun k ↦ d2 (s k) * macD (s k) - d3 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (216653806 / 1575) (-3823461224 / 1575)
        (1737114832088 / 33075) 0 0 1).congr_left fun k ↦ by dsimp only [s, d2, macD, d3]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hd4 : (fun k ↦ macD (s k) ^ 4 - d4 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hd2_b : (fun k ↦ d2 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 2 (macD_O.pow 2)).sub (hbdd _ 10 hd2)).congr_left fun k ↦ by ring
    have ha := hd2.mul ((hbdd _ 2 (macD_O.pow 2)).add hd2_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ d2 (s k) ^ 2 - d4 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (-25597832 / 945) (4181058748 / 14175)
        (-77442917008 / 14175) (11704801027984 / 99225) 0 0).congr_left fun k ↦ by
          dsimp only [s, d2, d4]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hd5 : (fun k ↦ macD (s k) ^ 5 - d5 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hd3_b : (fun k ↦ d3 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 3 (macD_O.pow 3)).sub (hbdd _ 10 hd3)).congr_left fun k ↦ by ring
    have ha := (hd3.mul (hbdd _ 2 (macD_O.pow 2))).add (hd2.mul hd3_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ d3 (s k) * d2 (s k) - d5 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (-7104946 / 189) (6716461082 / 14175)
        (-388908442408 / 42525) (11786315206312 / 59535) 0 1).congr_left fun k ↦ by
          dsimp only [s, d3, d2, d5]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hd6 : (fun k ↦ macD (s k) ^ 6 - d6 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hd3_b : (fun k ↦ d3 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 3 (macD_O.pow 3)).sub (hbdd _ 10 hd3)).congr_left fun k ↦ by ring
    have ha := hd3.mul ((hbdd _ 3 (macD_O.pow 3)).add hd3_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ d3 (s k) ^ 2 - d6 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (16438 / 15) (-47149324 / 945) (3589268621 / 4725)
        (-43400790292 / 2835) (11868397062916 / 35721) 0).congr_left fun k ↦ by
          dsimp only [s, d3, d6]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  have hd7 : (fun k ↦ macD (s k) ^ 7 - d7 (s k)) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hd4_b : (fun k ↦ d4 (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      ((hbdd _ 4 (macD_O.pow 4)).sub (hbdd _ 10 hd4)).congr_left fun k ↦ by ring
    have ha := (hd4.mul (hbdd _ 3 (macD_O.pow 3))).add (hd3.mul hd4_b)
    simp only [mul_one] at ha
    have hb : (fun k ↦ d4 (s k) * d3 (s k) - d7 (s k)) =O[atTop] (fun k ↦ s k ^ 10) :=
      (isBigO_inv_pi_poly_ten (20671 / 15) (-35017142 / 945) (9183622324 / 14175)
        (-3541515512 / 315) 0 1).congr_left fun k ↦ by dsimp only [s, d4, d3, d7]; ring
    exact (ha.add hb).congr_left fun k ↦ by ring
  constructor
  · have htay : (fun k ↦ sin (macD (s k)) -
        (macD (s k) - macD (s k) ^ 3 / 6 + macD (s k) ^ 5 / 120 - macD (s k) ^ 7 / 5040))
        =O[atTop] (fun k ↦ s k ^ 9) :=
      (Asymptotics.IsBigO.of_bound (1 / 362880) (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_div, ← div_eq_inv_mul]
        exact abs_sin_sub_poly_seven_le (macD (s k)))).trans (macD_O.pow 9)
    have hpoly : (fun k ↦
        (macD (s k) - macD (s k) ^ 3 / 6 + macD (s k) ^ 5 / 120 - macD (s k) ^ 7 / 5040) -
          macS (s k)) =O[atTop] (fun k ↦ s k ^ 9) := by
      have h3 := (hd3.const_mul_left (1 / 6 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 9 ≤ 10))
      have h5 := (hd5.const_mul_left (1 / 120 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 9 ≤ 10))
      have h7 := (hd7.const_mul_left (1 / 5040 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 9 ≤ 10))
      exact ((h3.neg_left.add h5).sub h7).congr_left fun k ↦ by
        dsimp only [macD, d3, d5, d7, macS]; ring
    simpa only [sub_add_sub_cancel] using htay.add hpoly
  · have htay : (fun k ↦ cos (macD (s k)) -
        (1 - macD (s k) ^ 2 / 2 + macD (s k) ^ 4 / 24 - macD (s k) ^ 6 / 720))
        =O[atTop] (fun k ↦ s k ^ 8) :=
      (Asymptotics.IsBigO.of_bound (1 / 40320) (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_div, ← div_eq_inv_mul]
        exact abs_cos_sub_poly_six_le (macD (s k)))).trans (macD_O.pow 8)
    have hpoly : (fun k ↦
        (1 - macD (s k) ^ 2 / 2 + macD (s k) ^ 4 / 24 - macD (s k) ^ 6 / 720) -
          macC (s k)) =O[atTop] (fun k ↦ s k ^ 8) := by
      have h2 := (hd2.const_mul_left (1 / 2 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 8 ≤ 10))
      have h4 := (hd4.const_mul_left (1 / 24 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 8 ≤ 10))
      have h6 := (hd6.const_mul_left (1 / 720 : ℝ)).trans
        (isBigO_inv_pi_pow_of_le (by omega : 8 ≤ 10))
      exact ((h2.neg_left.add h4).sub h6).congr_left fun k ↦ by
        dsimp only [d2, d4, d6, macC]; ring
    simpa only [sub_add_sub_cancel] using htay.add hpoly

private lemma isBigO_macLeod_residual :
    (fun k : ℕ ↦ cosineIntegral (macLeodApprox k)) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 10) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  let u : ℕ → ℝ := fun k ↦ (macLeodApprox k)⁻¹
  let P_u : ℕ → ℝ := fun k ↦ u k - 2 * u k ^ 3 + 24 * u k ^ 5 - 720 * u k ^ 7
  let Q_u : ℕ → ℝ := fun k ↦ u k ^ 2 - 6 * u k ^ 4 + 120 * u k ^ 6 - 5040 * u k ^ 8
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hu_O : u =O[atTop] s := by
    have h11 := isBigO_inv_macLeod_sub_macU.trans
      ((isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 11)).congr_right fun k ↦ pow_one _)
    simpa only [sub_add_cancel] using h11.add macU_O
  have hmac_pos : ∀ᶠ k : ℕ in atTop, 0 < macLeodApprox k := by
    have hsd_0 : Tendsto (fun k ↦ s k * macD (s k)) atTop (𝓝 0) := by
      have hO : (fun k ↦ s k * macD (s k)) =O[atTop] (fun k ↦ s k ^ 2) := by
        simpa only [sq] using (Asymptotics.isBigO_refl s atTop).mul macD_O
      exact hO.trans_tendsto (by simpa only [zero_pow two_ne_zero] using hs0.pow 2)
    filter_upwards [hsd_0.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)),
      eventually_ge_atTop 1] with k hk hk1
    have ht : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
    have hmul : macLeodApprox k = (k : ℝ) * π * (1 + s k * macD (s k)) := by
      rw [macLeodApprox_eq_add_macD hk1]; dsimp only [s]; field_simp [ht.ne']
    rw [hmul]; nlinarith
  obtain ⟨hP_O, hQ_O⟩ := isBigO_macP_and_macQ
  obtain ⟨hsin_O, hcos_O⟩ := isBigO_macS_and_macC
  have hSP_CQ : (fun k ↦ macS (s k) * macP (s k) - macC (s k) * macQ (s k)) =O[atTop]
      (fun k ↦ s k ^ 10) :=
    (isBigO_inv_pi_poly_ten (1315112833 / 45360) (-256302478 / 945) (1623286219363 / 340200)
      (-6323350647179 / 226800) (260208356729659 / 7144200) 0).congr_left fun k ↦ by
        dsimp only [macS, macP, macC, macQ]; ring
  have hPu_O : P_u =O[atTop] s := by
    have h3 := ((hu_O.pow 3).trans (isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 3))).const_mul_left 2
      |>.congr_right fun _ ↦ pow_one _
    have h5 := ((hu_O.pow 5).trans (isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 5))).const_mul_left 24
      |>.congr_right fun _ ↦ pow_one _
    have h7 := ((hu_O.pow 7).trans (isBigO_inv_pi_pow_of_le (by omega : 1 ≤ 7))).const_mul_left 720
      |>.congr_right fun _ ↦ pow_one _
    exact ((hu_O.sub h3).add h5).sub h7
  have hQu_O : Q_u =O[atTop] (fun k ↦ s k ^ 2) := by
    have h4 := ((hu_O.pow 4).trans (isBigO_inv_pi_pow_of_le (by omega : 2 ≤ 4))).const_mul_left 6
    have h6 := ((hu_O.pow 6).trans (isBigO_inv_pi_pow_of_le (by omega : 2 ≤ 6))).const_mul_left 120
    have h8 := ((hu_O.pow 8).trans (isBigO_inv_pi_pow_of_le (by omega : 2 ≤ 8))).const_mul_left 5040
    exact (((hu_O.pow 2).sub h4).add h6).sub h8
  have hS_b : (fun k ↦ macS (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hsin_b : (fun k ↦ sin (macD (s k))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by simpa using abs_sin_le_one _)
    have herr_b := hsin_O.trans
      ((isBigO_inv_pi_pow_of_le (by omega : 0 ≤ 9)).congr_right fun k ↦ pow_zero _)
    exact (hsin_b.sub herr_b).congr_left fun k ↦ by ring
  have hC_b : (fun k ↦ macC (s k)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hcos_b : (fun k ↦ cos (macD (s k))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by simpa using abs_cos_le_one _)
    have herr_b := hcos_O.trans
      ((isBigO_inv_pi_pow_of_le (by omega : 0 ≤ 8)).congr_right fun k ↦ pow_zero _)
    exact (hcos_b.sub herr_b).congr_left fun k ↦ by ring
  have hmain_O : (fun k ↦ sin (macD (s k)) * P_u k - cos (macD (s k)) * Q_u k) =O[atTop]
      (fun k ↦ s k ^ 10) := by
    have ha : (fun k ↦ (sin (macD (s k)) - macS (s k)) * P_u k) =O[atTop] (fun k ↦ s k ^ 10) :=
      (hsin_O.mul hPu_O).congr_right fun k ↦ by dsimp only [s]; ring
    have hb : (fun k ↦ macS (s k) * (P_u k - macP (s k))) =O[atTop] (fun k ↦ s k ^ 10) := by
      simpa only [one_mul] using hS_b.mul hP_O
    have hc : (fun k ↦ (cos (macD (s k)) - macC (s k)) * Q_u k) =O[atTop] (fun k ↦ s k ^ 10) :=
      (hcos_O.mul hQu_O).congr_right fun k ↦ by dsimp only [s]; ring
    have hd' : (fun k ↦ macC (s k) * (Q_u k - macQ (s k))) =O[atTop] (fun k ↦ s k ^ 10) := by
      simpa only [one_mul] using hC_b.mul hQ_O
    exact ((((ha.add hb).sub hc).sub hd').add hSP_CQ).congr_left fun k ↦ by ring
  have hrem_O : (fun k ↦ ((8 : ℕ).factorial : ℝ) *
      ∫ v in Ioi (macLeodApprox k), cos v / v ^ 9) =O[atTop] (fun k ↦ s k ^ 10) := by
    have hsin_d_O : (fun k ↦ sin (macD (s k))) =O[atTop] s :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]; exact abs_sin_le_abs)).trans macD_O
    have ht1 : (fun k ↦ ((8 : ℕ).factorial : ℝ) * (|sin (macD (s k))| * u k ^ 9)) =O[atTop]
        (fun k ↦ s k ^ 10) :=
      ((hsin_d_O.abs_left.mul (hu_O.pow 9)).const_mul_left
        ((8 : ℕ).factorial : ℝ)).congr_right fun k ↦ by dsimp only [s]; ring
    have ht2 := (hu_O.pow 10).const_mul_left (2 * ((9 : ℕ).factorial : ℝ))
    refine Asymptotics.IsBigO.trans ?_ (ht1.add ht2)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hmac_pos, eventually_ge_atTop 1] with k hpos hk1
    have hsin_eq : |sin (macLeodApprox k)| = |sin (macD (s k))| := by
      rw [macLeodApprox_eq_add_macD hk1, add_comm, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
    have hb := abs_cosineIntegral_asymptotic_remainder_nine_le hpos
    rw [hsin_eq] at hb
    rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs]
    have hnn : 0 ≤ ((8 : ℕ).factorial : ℝ) * (|sin (macD (s k))| * u k ^ 9) +
        2 * ((9 : ℕ).factorial : ℝ) * u k ^ 10 := by
      have hu0 : 0 ≤ u k := inv_nonneg.mpr hpos.le
      positivity
    rw [abs_of_nonneg hnn]
    simpa only [u, div_eq_mul_inv, inv_pow, mul_assoc] using hb
  have hsigned : (fun k ↦ (-1 : ℝ) ^ k * (sin (macD (s k)) * P_u k - cos (macD (s k)) * Q_u k))
      =O[atTop] (fun k ↦ s k ^ 10) := by
    have h1 : (fun k : ℕ ↦ (-1 : ℝ) ^ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by simp)
    simpa only [one_mul] using h1.mul hmain_O
  refine (hsigned.sub hrem_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [hmac_pos, eventually_ge_atTop 1] with k hpos hk1
  rw [cosineIntegral_asymptotic_order_eight hpos]
  have hsin_eq : sin (macLeodApprox k) = (-1 : ℝ) ^ k * sin (macD (s k)) := by
    rw [macLeodApprox_eq_add_macD hk1, add_comm, sin_add_nat_mul_pi]
  have hcos_eq : cos (macLeodApprox k) = (-1 : ℝ) ^ k * cos (macD (s k)) := by
    rw [macLeodApprox_eq_add_macD hk1, add_comm, cos_add_nat_mul_pi]
  rw [hsin_eq, hcos_eq]
  dsimp only [P_u, Q_u, u]
  norm_num [Nat.factorial]
  simp only [div_eq_mul_inv]
  ring

private lemma tendsto_macLeodApprox_sub_mul_pi :
    Tendsto (fun k : ℕ ↦ macLeodApprox k - (k : ℝ) * π) atTop (𝓝 0) := by
  have hs0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hlim : Tendsto (fun k : ℕ ↦ macD ((k : ℝ) * π)⁻¹) atTop (𝓝 0) := macD_O.trans_tendsto hs0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  linarith [macLeodApprox_eq_add_macD hk]

private lemma eventually_cosineIntegralZero_le_add_pi_div_three :
    ∀ᶠ k : ℕ in atTop, cosineIntegralZero k ≤ (k : ℝ) * π + π / 3 := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hbound : ∀ᶠ k : ℕ in atTop,
      2 / ((k : ℝ) * π) ^ 2 < 1 / ((k : ℝ) * π + π / 3) * (√3 / 2) := by
    have hlim : Tendsto (fun k : ℕ ↦
        2 / ((k : ℝ) * π) ^ 2 * ((k : ℝ) * π + π / 3)) atTop (𝓝 0) := by
      have hev : ∀ᶠ k : ℕ in atTop,
          2 / ((k : ℝ) * π) ^ 2 * ((k : ℝ) * π + π / 3) = 2 * s k + (2 * π / 3) * s k ^ 2 := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have ht : (k : ℝ) * π ≠ 0 := (mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos).ne'
        dsimp only [s]; field_simp [ht]
      have h2 : Tendsto (fun k ↦ 2 * s k + (2 * π / 3) * s k ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
          (hs0.const_mul 2).add ((hs0.pow 2).const_mul (2 * π / 3))
      exact h2.congr' (hev.mono fun _ h ↦ h.symm)
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < √3 / 2)),
      eventually_ge_atTop 1] with k hk hk1
    have hpos : 0 < (k : ℝ) * π + π / 3 := by positivity
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpos]
    exact hk
  filter_upwards [hbound, eventually_ge_atTop 1] with k hk hk1
  have hxp : 0 < (k : ℝ) * π + π / 3 := by positivity
  have hsin : (-1 : ℝ) ^ k * sin ((k : ℝ) * π + π / 3) = √3 / 2 := by
    rw [add_comm, sin_add_nat_mul_pi, sin_pi_div_three, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have habs := abs_cosineIntegral_sub_sin_div_le hxp
  have hci_pos : 0 < (-1 : ℝ) ^ k * cosineIntegral ((k : ℝ) * π + π / 3) := by
    have hdiff_le : |(-1 : ℝ) ^ k * cosineIntegral ((k : ℝ) * π + π / 3) -
        (√3 / 2) / ((k : ℝ) * π + π / 3)| ≤ 2 / ((k : ℝ) * π + π / 3) ^ 2 := by
      rw [← hsin, mul_div_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact habs
    have hsq_le : 2 / ((k : ℝ) * π + π / 3) ^ 2 ≤ 2 / ((k : ℝ) * π) ^ 2 := by
      have hkpos : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
      gcongr; linarith [pi_pos]
    have hlo := (abs_le.mp hdiff_le).1
    rw [one_div, inv_mul_eq_div] at hk
    linarith
  by_contra hgt
  push Not at hgt
  have hc_mem := cosineIntegralZero_mem_Ioo k
  have hmono := (strictMonoOn_neg_one_pow_mul_cosineIntegral_firstHalf k).monotoneOn
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨hc_mem.1, hc_mem.2.le⟩ hgt.le
  rw [cosineIntegral_cosineIntegralZero, mul_zero] at hmono
  linarith

/-- MacLeod's seventh-order asymptotic expansion for the positive zeros of `Real.cosineIntegral`:
$c_k - \left(t + \frac{1}{t} - \frac{16}{3 t^3} + \frac{1673}{15 t^5} -
\frac{507746}{105 t^7}\right) = \mathcal{O}(t^{-9})$ where $t = k\pi$. -/
theorem isBigO_cosineIntegralZero_sub_macLeodApprox :
    (fun k : ℕ ↦ cosineIntegralZero k - macLeodApprox k) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹ ^ 9) := by
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) * π)⁻¹
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hzero_close := eventually_cosineIntegralZero_le_add_pi_div_three
  have hmac_in : ∀ᶠ k : ℕ in atTop,
      macLeodApprox k ∈ Icc ((k : ℝ) * π) ((k : ℝ) * π + π / 3) := by
    have hpos : ∀ᶠ k : ℕ in atTop, 0 ≤ macLeodApprox k - (k : ℝ) * π := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - 16 / 3 * s k ^ 2 + 1673 / 15 * s k ^ 4 -
          507746 / 105 * s k ^ 6) atTop (𝓝 1) := by
        have h2 : Tendsto (fun k ↦ 16 / 3 * s k ^ 2) atTop (𝓝 0) := by
          simpa only [zero_pow two_ne_zero, mul_zero] using (hs0.pow 2).const_mul (16 / 3)
        have h4 : Tendsto (fun k ↦ 1673 / 15 * s k ^ 4) atTop (𝓝 0) := by
          simpa only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] using
            (hs0.pow 4).const_mul (1673 / 15)
        have h6 : Tendsto (fun k ↦ 507746 / 105 * s k ^ 6) atTop (𝓝 0) := by
          simpa only [zero_pow (by norm_num : 6 ≠ 0), mul_zero] using
            (hs0.pow 6).const_mul (507746 / 105)
        simpa only [sub_zero, add_zero] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).add h4).sub h6
      filter_upwards [h1.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with k hk hk1
      have hspos : 0 < s k := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos)
      have heq : macLeodApprox k - (k : ℝ) * π =
          s k * (1 - 16 / 3 * s k ^ 2 + 1673 / 15 * s k ^ 4 - 507746 / 105 * s k ^ 6) := by
        rw [macLeodApprox_eq_add_macD hk1, add_sub_cancel_left, macD]; ring
      rw [heq]; exact (mul_pos hspos hk).le
    filter_upwards [hpos,
      tendsto_macLeodApprox_sub_mul_pi.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < π / 3))]
      with k hlo hhi
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C, hC_ev⟩ := isBigO_macLeod_residual.bound
  let C' : ℝ := max C 0
  refine Asymptotics.IsBigO.of_bound (4 * C') ?_
  filter_upwards [hC_ev, hzero_close, hmac_in, eventually_ge_atTop 1] with k hres hzc hmac hk1
  have hkpos : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
  have hc_mem := cosineIntegralZero_mem_Ioo k
  have ha_le : (k : ℝ) * π ≤ min (macLeodApprox k) (cosineIntegralZero k) :=
    le_min hmac.1 hc_mem.1.le
  have hb_le : max (macLeodApprox k) (cosineIntegralZero k) ≤ (k : ℝ) * π + π / 3 :=
    max_le hmac.2 hzc
  have hderiv_lb : ∀ ξ ∈ Icc (min (macLeodApprox k) (cosineIntegralZero k))
      (max (macLeodApprox k) (cosineIntegralZero k)),
      1 / (4 * ((k : ℝ) * π)) ≤ |cos ξ / ξ| := by
    intro ξ hξ
    have hξ_lo : (k : ℝ) * π ≤ ξ := ha_le.trans hξ.1
    have hξ_hi : ξ ≤ (k : ℝ) * π + π / 3 := hξ.2.trans hb_le
    have hξ_pos : 0 < ξ := hkpos.trans_le hξ_lo
    have hξ_le : ξ ≤ 2 * ((k : ℝ) * π) := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [pi_pos]
    have hcos_lb : (1 / 2 : ℝ) ≤ |cos ξ| := by
      have heq : ξ = (ξ - (k : ℝ) * π) + (k : ℝ) * π := by ring
      rw [heq, cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hge : cos (π / 3) ≤ cos (ξ - (k : ℝ) * π) :=
        strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [pi_pos]⟩
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith)
      rw [cos_pi_div_three] at hge
      rw [abs_of_nonneg (by linarith)]
      exact hge
    rw [abs_div, abs_of_pos hξ_pos]
    calc 1 / (4 * ((k : ℝ) * π))
        = (1 / 2) / (2 * ((k : ℝ) * π)) := by ring
      _ ≤ |cos ξ| / ξ := div_le_div₀ (by linarith) hcos_lb hξ_pos hξ_le
  have hmvt : 1 / (4 * ((k : ℝ) * π)) * |cosineIntegralZero k - macLeodApprox k| ≤
      |cosineIntegral (macLeodApprox k)| := by
    by_cases heq : cosineIntegralZero k = macLeodApprox k
    · rw [heq, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope cosineIntegral
          (fun u ↦ cos u / u) hlt
          (continuousOn_cosineIntegral_Ioi.mono fun u hu ↦ hkpos.trans_le
            (ha_le.trans ((min_eq_right hlt.le).symm ▸ hu.1)))
          (fun u hu ↦ hasDerivAt_cosineIntegral (hkpos.trans_le
            (ha_le.trans ((min_eq_right hlt.le).symm ▸ hu.1.le))).ne')
        have hlb := hderiv_lb ξ (by
          rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact ⟨hξ.1.le, hξ.2.le⟩)
        rw [cosineIntegral_cosineIntegralZero, sub_zero] at hd
        have hmul : cos ξ / ξ * (macLeodApprox k - cosineIntegralZero k) =
            cosineIntegral (macLeodApprox k) := by
          rw [hd, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [← hmul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hlb (abs_nonneg _)
      · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope cosineIntegral
          (fun u ↦ cos u / u) hgt
          (continuousOn_cosineIntegral_Ioi.mono fun u hu ↦ hkpos.trans_le
            (ha_le.trans ((min_eq_left hgt.le).symm ▸ hu.1)))
          (fun u hu ↦ hasDerivAt_cosineIntegral (hkpos.trans_le
            (ha_le.trans ((min_eq_left hgt.le).symm ▸ hu.1.le))).ne')
        have hlb := hderiv_lb ξ (by
          rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact ⟨hξ.1.le, hξ.2.le⟩)
        rw [cosineIntegral_cosineIntegralZero, zero_sub] at hd
        have hmul : cos ξ / ξ * (cosineIntegralZero k - macLeodApprox k) =
            -cosineIntegral (macLeodApprox k) := by
          rw [hd, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        rw [← abs_neg (cosineIntegral (macLeodApprox k)), ← hmul, abs_mul]
        exact mul_le_mul_of_nonneg_right hlb (abs_nonneg _)
  have hres' : |cosineIntegral (macLeodApprox k)| ≤ C' * ((k : ℝ) * π)⁻¹ ^ 10 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hkpos.le) 10)] at hres
    exact hres.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (pow_nonneg (inv_nonneg.mpr hkpos.le) 10))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hkpos.le) 9)]
  have h4pos : 0 < 4 * ((k : ℝ) * π) := by positivity
  have hstep : |cosineIntegralZero k - macLeodApprox k| ≤
      (4 * ((k : ℝ) * π)) * |cosineIntegral (macLeodApprox k)| := by
    have h1 := mul_le_mul_of_nonneg_left hmvt h4pos.le
    rw [← mul_assoc, mul_one_div_cancel h4pos.ne', one_mul] at h1
    exact h1
  calc |cosineIntegralZero k - macLeodApprox k|
      ≤ (4 * ((k : ℝ) * π)) * (C' * ((k : ℝ) * π)⁻¹ ^ 10) :=
        hstep.trans (mul_le_mul_of_nonneg_left hres' h4pos.le)
    _ = 4 * C' * ((k : ℝ) * π)⁻¹ ^ 9 := by
        rw [pow_succ']
        field_simp [hkpos.ne']

/-! ### Non-periodicity of zero gaps and Euler--Mascheroni limit -/

/-- The consecutive gaps `c_{k+1} - c_k` between positive zeros of `Real.cosineIntegral` are not
constant: there is no `d : ℝ` such that `c_{k+1} - c_k = d` for all `k : ℕ`. -/
theorem not_periodic_cosineIntegralZero_gaps :
    ¬ ∃ d : ℝ, ∀ k : ℕ, cosineIntegralZero (k + 1) - cosineIntegralZero k = d := by
  rintro ⟨d, hd⟩
  have hlin : ∀ k : ℕ, cosineIntegralZero k = cosineIntegralZero 0 + (k : ℝ) * d := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => push_cast; linarith [hd m]
  have hsub_0 : Tendsto (fun k : ℕ ↦ cosineIntegralZero k - (k : ℝ) * π) atTop (𝓝 0) := by
    have hs0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) * π)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
    have h1 : Tendsto (fun k : ℕ ↦ cosineIntegralZero k - macLeodApprox k) atTop (𝓝 0) :=
      isBigO_cosineIntegralZero_sub_macLeodApprox.trans_tendsto
        (by simpa only [zero_pow (by norm_num : 9 ≠ 0)] using hs0.pow 9)
    simpa only [add_zero, sub_add_sub_cancel] using h1.add tendsto_macLeodApprox_sub_mul_pi
  have hd_eq_pi : d = π := by
    have hdiv : Tendsto (fun k : ℕ ↦ (cosineIntegralZero k - (k : ℝ) * π) / (k : ℝ)) atTop (𝓝 0) :=
      hsub_0.div_atTop tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun k : ℕ ↦ cosineIntegralZero 0 / (k : ℝ) + (d - π)) atTop
        (𝓝 (d - π)) := by
      simpa only [zero_add] using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const (d - π)
    have hcongr : Tendsto (fun k : ℕ ↦ (cosineIntegralZero k - (k : ℝ) * π) / (k : ℝ)) atTop
        (𝓝 (d - π)) := by
      refine hconst.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hlin k]; field_simp [hk0]; ring
    exact sub_eq_zero.mp (tendsto_nhds_unique hcongr hdiv)
  have hc0_eq : cosineIntegralZero 0 = 0 := by
    have hconst : Tendsto (fun k : ℕ ↦ cosineIntegralZero k - (k : ℝ) * π) atTop
        (𝓝 (cosineIntegralZero 0)) :=
      tendsto_const_nhds.congr fun k ↦ by rw [hlin k, hd_eq_pi]; ring
    exact tendsto_nhds_unique hconst hsub_0
  exact (cosineIntegralZero_pos 0).ne' hc0_eq

/-- Asymptotic Euler--Mascheroni limit along integer multiples of $\pi$:
$\lim_{k \to \infty} (\mathrm{Cin}(k\pi) - \log(k\pi)) = \gamma$. -/
theorem tendsto_modifiedCosineIntegral_mul_pi_sub_log :
    Tendsto (fun k : ℕ ↦ modifiedCosineIntegral ((k : ℝ) * π) - log ((k : ℝ) * π))
      atTop (𝓝 eulerMascheroniConstant) := by
  have hci : Tendsto (fun k : ℕ ↦ cosineIntegral ((k : ℝ) * π)) atTop (𝓝 0) :=
    tendsto_cosineIntegral_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  have hsub : Tendsto (fun k : ℕ ↦ eulerMascheroniConstant - cosineIntegral ((k : ℝ) * π))
      atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [sub_zero] using hci.const_sub eulerMascheroniConstant
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : 0 < (k : ℝ) * π := mul_pos (Nat.cast_pos.mpr (by omega)) pi_pos
  rw [cosineIntegral_of_pos hkpos]
  ring

end Real
