/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concave Moment Inequalities and Integration-by-Parts Identities

This module develops reusable real-analysis inequalities for bounded concave functions on
half-open intervals `[0, b)` together with one-dimensional volume integration-by-parts and
power-law sharpness identities:

1. **Piecewise linear concave tent function**: `Real.concaveTent a b x`, its `@[simp]` evaluation
   API, global continuity for `a < b`, concavity on `[0, b)` for `0 < a < b`, and exact first and
   weighted quadratic integrals `a * b / 2` and `a * b ^ 2 / 3`.
2. **Weighted zero-anchored concave integral inequality**:
   `ConcaveOn.integral_three_mul_sub_two_mul_le_zero`, proving
   `∫ x in 0..c, (3 * x - 2 * c) * f x ≤ 0` for any bounded concave `f` on `[0, c)` with `f 0 = 0`.
3. **Abban–Zhuang point-center concave moment inequality**:
   `ConcaveOn.three_mul_integral_mul_sub_le_four_mul_sq`, its exact equality characterization
   `ConcaveOn.three_mul_integral_mul_sub_eq_iff` (either `a = b` or `g = Real.concaveTent a b` on
   `[0, b)`), and the equality integral formula `ConcaveOn.integral_eq_half_mul_of_three_mul_eq`.
4. **Abban–Zhuang divisor-center concave moment inequality**:
   `ConcaveOn.mul_integral_mul_pow_le_sq` and its exact equality characterization
   `ConcaveOn.mul_integral_mul_pow_eq_iff` (either `n = 1` or `g x = (1 - x / a) * g 0` on
   `[0, a)`), allowing a possible upward jump `g 0 ≤ lim_{x → 0⁺} g x`.
5. **Volume integration-by-parts and power-law sharpness identities**:
   `MeasureTheory.integral_eq_mul_integral_deriv_of_hasDerivAt`,
   `MeasureTheory.integral_one_sub_div_pow`, `MeasureTheory.integral_iterated_power_slice`, and
   `Real.not_forall_one_sub_mul_pow_add_eq_mul_sub_pow`.
6. **Domain-authentic witnesses and counterexamples**: equality attainment on
   `Real.concaveTent 1 2`, strict inequality for the constant profile `g ≡ 1` on `[0, 2)` at
   `n = 2`, and non-concave counterexamples violating both moment inequalities.

## Main declarations

* `Real.concaveTent`, `Real.concaveTent_def`, `Real.concaveTent_of_le`, `Real.concaveTent_of_gt`,
  `Real.concaveTent_zero`, `Real.concaveTent_self_left`, `Real.concaveTent_self_right`,
  `Real.concaveTent_eq_min`, `Real.continuous_concaveTent`, `Real.concaveOn_concaveTent`,
  `Real.integral_concaveTent`, `Real.integral_two_mul_sub_mul_concaveTent`.
* `ConcaveOn.integral_three_mul_sub_two_mul_le_zero`.
* `ConcaveOn.three_mul_integral_mul_sub_le_four_mul_sq`,
  `ConcaveOn.three_mul_integral_mul_sub_eq_iff`,
  `ConcaveOn.integral_eq_half_mul_of_three_mul_eq`.
* `ConcaveOn.mul_integral_mul_pow_le_sq`, `ConcaveOn.mul_integral_mul_pow_eq_iff`.
* `MeasureTheory.integral_eq_mul_integral_deriv_of_hasDerivAt`,
  `MeasureTheory.integral_one_sub_div_pow`, `MeasureTheory.integral_iterated_power_slice`,
  `Real.not_forall_one_sub_mul_pow_add_eq_mul_sub_pow`.
* `ConcaveOn.three_mul_integral_mul_sub_eq_witness_concaveTent`,
  `ConcaveOn.mul_integral_mul_pow_strict_witness_const`,
  `ConcaveOn.exists_not_concaveOn_mul_integral_mul_pow_gt`,
  `ConcaveOn.exists_not_concaveOn_three_mul_integral_mul_sub_gt`.
-/

public section

open Filter MeasureTheory Set Topology

/-! ### Private analytic helpers -/

section PrivateHelpers

private lemma continuousOn_Ioo_of_concaveOn_Ico {c : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 c) f) : ContinuousOn f (Ioo 0 c) := by
  simpa [interior_Ico] using hconc.continuousOn_interior

private lemma intervalIntegrable_pow_of_concaveOn_Ico {c : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 c) f) (hc : 0 ≤ c) (hbdd : Bornology.IsBounded (f '' Ico 0 c))
    (m : ℕ) : IntervalIntegrable (fun x ↦ f x ^ m) volume 0 c := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · exact IntervalIntegrable.refl
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ m) (volume.restrict (Ioc 0 c)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ((continuousOn_Ioo_of_concaveOn_Ico hconc).pow m).aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 c), ‖f x ^ m‖ ≤ M ^ m := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    have hfx : ‖f x‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hfx m
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcpos.le).mpr
    (Integrable.of_bound hmeas (M ^ m) hbound)

private lemma intervalIntegrable_of_concaveOn_Ico {c : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 c) f) (hc : 0 ≤ c) (hbdd : Bornology.IsBounded (f '' Ico 0 c)) :
    IntervalIntegrable f volume 0 c := by
  simpa only [pow_one] using intervalIntegrable_pow_of_concaveOn_Ico hconc hc hbdd 1

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hfg : EqOn f g (Ioo a b)) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hxb hx
  exact hfg ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma intervalIntegrable_of_eqOn_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hfg : EqOn f g (Ioo a b)) :
    IntervalIntegrable g volume a b := by
  refine hf.congr_ae ?_
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hfg

private lemma eq_zero_on_Ioo_of_integral_eq_zero {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Ioo a b)) (hnn : ∀ x ∈ Ioo a b, 0 ≤ φ x)
    (hint : IntervalIntegrable φ volume a b) (hzero : ∫ x in a..b, φ x = 0) :
    ∀ x ∈ Ioo a b, φ x = 0 := by
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc a b)] φ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo hnn
  have hae_zero : φ =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hae_nn hint).mp hzero
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_zero
  exact fun x hx ↦ Measure.eqOn_open_of_ae_eq hae_zero isOpen_Ioo hcont continuousOn_const hx

private lemma ray_ineq_of_concaveOn_Ico {c : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 c) f) (hf0 : f 0 = 0)
    {x t : ℝ} (ht : t ∈ Ioo 0 c) (hx : x ∈ Icc 0 t) : (x / t) * f t ≤ f x := by
  have hcomb : (1 - x / t) • (0 : ℝ) + (x / t) • t = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x ht.1.ne'
  have hle := hconc.2 ⟨le_rfl, lt_trans ht.1 ht.2⟩ ⟨ht.1.le, ht.2⟩
    (sub_nonneg.mpr ((div_le_one ht.1).mpr hx.2)) (div_nonneg hx.1 ht.1.le)
    (sub_add_cancel 1 (x / t))
  rw [hcomb, smul_eq_mul, smul_eq_mul, hf0, mul_zero, zero_add] at hle
  exact hle

private lemma integral_one_sub_div_pow_right {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ x in (0 : ℝ)..b, (1 - x / b) ^ m = b / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_div (f := fun u : ℝ ↦ u ^ m) hb.ne' 1, div_self hb.ne',
    sub_self, zero_div, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
    sub_zero, smul_eq_mul]
  ring

private lemma integral_mul_one_sub_div_pow_right {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ x in (0 : ℝ)..b, x * (1 - x / b) ^ m = b ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have hrew : (fun x : ℝ ↦ x * (1 - x / b) ^ m) =
      fun x ↦ b * ((1 - x / b) ^ m - (1 - x / b) ^ (m + 1)) := by
    funext x; rw [pow_succ]; field_simp [hb.ne']; ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x / b) ^ m) volume 0 b :=
    ((continuous_const.sub (continuous_id'.div_const b)).pow m).intervalIntegrable 0 b
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 - x / b) ^ (m + 1)) volume 0 b :=
    ((continuous_const.sub (continuous_id'.div_const b)).pow (m + 1)).intervalIntegrable 0 b
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
    integral_one_sub_div_pow_right hb m, integral_one_sub_div_pow_right hb (m + 1)]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm1, hm2]; ring

end PrivateHelpers

/-! ### Piecewise linear concave tent function -/

namespace Real

/-- The piecewise linear tent function on `[0, b]` with vertex `(a, a)`: equal to `x` for `x ≤ a`
and descending linearly from `(a, a)` to `(b, 0)` for `x > a`. -/
noncomputable def concaveTent (a b x : ℝ) : ℝ :=
  if x ≤ a then x else a * (b - x) / (b - a)

/-- Definitional unfolding of `Real.concaveTent`. -/
theorem concaveTent_def (a b x : ℝ) :
    concaveTent a b x = if x ≤ a then x else a * (b - x) / (b - a) := by
  rfl

@[simp]
theorem concaveTent_of_le {a b x : ℝ} (h : x ≤ a) : concaveTent a b x = x := by
  simp only [concaveTent_def, h, ↓reduceIte]

@[simp]
theorem concaveTent_of_gt {a b x : ℝ} (h : a < x) :
    concaveTent a b x = a * (b - x) / (b - a) := by
  simp only [concaveTent_def, h.not_ge, ↓reduceIte]

/-- Evaluation of `Real.concaveTent a b` at `0` when `0 ≤ a`. -/
theorem concaveTent_zero {a b : ℝ} (ha : 0 ≤ a) : concaveTent a b 0 = 0 :=
  concaveTent_of_le ha

/-- Evaluation of `Real.concaveTent a b` at the vertex `a`. -/
theorem concaveTent_self_left (a b : ℝ) : concaveTent a b a = a :=
  concaveTent_of_le le_rfl

/-- Evaluation of `Real.concaveTent a b` at the right endpoint `b` when `a < b`. -/
theorem concaveTent_self_right {a b : ℝ} (hab : a < b) : concaveTent a b b = 0 := by
  rw [concaveTent_of_gt hab, sub_self, mul_zero, zero_div]

/-- For `0 ≤ a < b`, the tent function `Real.concaveTent a b` equals the pointwise minimum of the
two affine branches `x ↦ x` and `x ↦ a * (b - x) / (b - a)`. -/
theorem concaveTent_eq_min {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    concaveTent a b x = min x (a * (b - x) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hdiff : a * (b - x) / (b - a) - x = b * (a - x) / (b - a) := by
    field_simp [hba.ne']; ring
  by_cases hxa : x ≤ a
  · rw [concaveTent_of_le hxa, min_eq_left]
    have hnn : 0 ≤ b * (a - x) / (b - a) :=
      div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hxa)) hba.le
    linarith
  · push Not at hxa
    rw [concaveTent_of_gt hxa, min_eq_right]
    have hnp : b * (a - x) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hxa.le))
        hba.le
    linarith

/-- For `a < b`, the tent function `Real.concaveTent a b` is continuous on `ℝ`. -/
theorem continuous_concaveTent {a b : ℝ} (hab : a < b) : Continuous (concaveTent a b) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hright : Continuous fun x : ℝ ↦ a * (b - x) / (b - a) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).div_const (b - a)
  refine Continuous.if_le continuous_id' hright continuous_id' continuous_const fun x hx ↦ ?_
  subst hx; field_simp [hba]

/-- For `0 < a < b`, the tent function `Real.concaveTent a b` is concave on `[0, b)`. -/
theorem concaveOn_concaveTent {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ConcaveOn ℝ (Ico 0 b) (concaveTent a b) := by
  have hright : ConcaveOn ℝ univ (fun x : ℝ ↦ a * (b - x) / (b - a)) := by
    refine ⟨convex_univ, fun x _ y _ p q _ _ hpq ↦ ?_⟩
    simp only [smul_eq_mul]
    have heq : a * (b - (p * x + q * y)) / (b - a) =
        p * (a * (b - x) / (b - a)) + q * (a * (b - y) / (b - a)) := by
      calc a * (b - (p * x + q * y)) / (b - a)
          = a * ((p + q) * b - (p * x + q * y)) / (b - a) := by rw [hpq, one_mul]
        _ = p * (a * (b - x) / (b - a)) + q * (a * (b - y) / (b - a)) := by ring
    exact heq.ge
  have hmin : ConcaveOn ℝ univ (fun x ↦ min x (a * (b - x) / (b - a))) := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, le_min_iff]
    refine ⟨?_, le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hq)) (hright.2 trivial trivial hp hq hpq)⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hq)
  rw [show concaveTent a b = fun x ↦ min x (a * (b - x) / (b - a)) from
    funext fun x ↦ concaveTent_eq_min ha.le hab]
  exact hmin.subset (subset_univ _) (convex_Ico 0 b)

/-- Exact first integral of the concave tent function: for `0 < a ≤ b`,
`∫ x in 0..b, Real.concaveTent a b x = a * b / 2`. -/
theorem integral_concaveTent {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in (0 : ℝ)..b, concaveTent a b x = a * b / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral_congr_Ioo ha.le (fun _ hx ↦ concaveTent_of_le hx.2.le), integral_id]; ring
  · have hcont : Continuous (concaveTent a b) := continuous_concaveTent hlt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b),
      intervalIntegral_congr_Ioo ha.le (fun _ hx ↦ concaveTent_of_le hx.2.le),
      intervalIntegral_congr_Ioo hlt.le (fun _ hx ↦ concaveTent_of_gt hx.1), integral_id]
    have hrew : (fun x : ℝ ↦ a * (b - x) / (b - a)) =
        fun x ↦ (a * b / (b - a)) - (a / (b - a)) * x := funext fun _ ↦ by ring
    have hintx : IntervalIntegrable (fun x : ℝ ↦ (a / (b - a)) * x) volume a b :=
      (continuous_const.mul continuous_id').intervalIntegrable a b
    rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hintx,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, smul_eq_mul]
    field_simp [(sub_pos.mpr hlt).ne']; ring

/-- Exact weighted quadratic integral of the concave tent function: for `0 < a ≤ b`,
`∫ x in 0..b, (2 * x - Real.concaveTent a b x) * Real.concaveTent a b x = a * b ^ 2 / 3`. -/
theorem integral_two_mul_sub_mul_concaveTent {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in (0 : ℝ)..b, (2 * x - concaveTent a b x) * concaveTent a b x = a * b ^ 2 / 3 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hcongr : ∫ x in (0 : ℝ)..a, (2 * x - concaveTent a a x) * concaveTent a a x =
        ∫ x in (0 : ℝ)..a, x ^ 2 :=
      intervalIntegral_congr_Ioo ha.le fun x hx ↦ by rw [concaveTent_of_le hx.2.le]; ring
    rw [hcongr, integral_pow]; norm_num; ring
  · have hcont : Continuous fun x : ℝ ↦ (2 * x - concaveTent a b x) * concaveTent a b x :=
      ((continuous_const.mul continuous_id').sub (continuous_concaveTent hlt)).mul
        (continuous_concaveTent hlt)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)]
    have h1 : ∫ x in (0 : ℝ)..a, (2 * x - concaveTent a b x) * concaveTent a b x =
        ∫ x in (0 : ℝ)..a, x ^ 2 :=
      intervalIntegral_congr_Ioo ha.le fun x hx ↦ by rw [concaveTent_of_le hx.2.le]; ring
    have h2 : ∫ x in a..b, (2 * x - concaveTent a b x) * concaveTent a b x =
        ∫ x in a..b, (2 * x - a * (b - x) / (b - a)) * (a * (b - x) / (b - a)) :=
      intervalIntegral_congr_Ioo hlt.le fun _ hx ↦ by rw [concaveTent_of_gt hx.1]
    rw [h1, h2, integral_pow]
    have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    let c₂ : ℝ := -(a * (2 * b - a)) / (b - a) ^ 2
    let c₁ : ℝ := 2 * a * b ^ 2 / (b - a) ^ 2
    let c₀ : ℝ := -(a ^ 2 * b ^ 2) / (b - a) ^ 2
    have hpoly : (fun x : ℝ ↦ (2 * x - a * (b - x) / (b - a)) * (a * (b - x) / (b - a))) =
        fun x ↦ c₂ * x ^ 2 + c₁ * x + c₀ :=
      funext fun _ ↦ by simp only [c₂, c₁, c₀]; field_simp [hba]; ring
    have h2i : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
    have h1i : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
      (continuous_const.mul continuous_id').intervalIntegrable a b
    rw [hpoly, intervalIntegral.integral_add (h2i.add h1i) intervalIntegrable_const,
      intervalIntegral.integral_add h2i h1i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [c₂, c₁, c₀]; norm_num; field_simp [hba]; ring

end Real

/-! ### Weighted zero-anchored concave integral lemma and Abban–Zhuang moment inequalities -/

namespace ConcaveOn

/-- Weighted zero-anchored concave integral inequality: if `f : ℝ → ℝ` is bounded and concave on
`[0, c)` with `c > 0` and `f 0 = 0`, then `∫ x in 0..c, (3 * x - 2 * c) * f x ≤ 0`. -/
theorem integral_three_mul_sub_two_mul_le_zero {c : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 c) f) (hc : 0 < c)
    (hbdd : Bornology.IsBounded (f '' Ico 0 c)) (hf0 : f 0 = 0) :
    ∫ x in (0 : ℝ)..c, (3 * x - 2 * c) * f x ≤ 0 := by
  have hf_int : IntervalIntegrable f volume 0 c :=
    intervalIntegrable_of_concaveOn_Ico hconc hc.le hbdd
  have hxf_int : IntervalIntegrable (fun x ↦ x * f x) volume 0 c :=
    hf_int.continuousOn_mul continuousOn_id
  have hf_cont : ContinuousOn f (Ioo 0 c) := continuousOn_Ioo_of_concaveOn_Ico hconc
  let I₀ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, f x
  let I₁ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, x * f x
  let F : ℝ → ℝ := fun t ↦ 3 * I₁ t - 2 * t * I₀ t
  have hI₀_cont : ContinuousOn I₀ (Icc 0 c) := by
    have h : IntegrableOn f (uIcc 0 c) volume := by
      rw [uIcc_of_le hc.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp hf_int
    simpa [I₀, uIcc_of_le hc.le] using intervalIntegral.continuousOn_primitive_interval (a := 0) h
  have hI₁_cont : ContinuousOn I₁ (Icc 0 c) := by
    have h : IntegrableOn (fun x ↦ x * f x) (uIcc 0 c) volume := by
      rw [uIcc_of_le hc.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp hxf_int
    simpa [I₁, uIcc_of_le hc.le] using intervalIntegral.continuousOn_primitive_interval (a := 0) h
  have hF_cont : ContinuousOn F (Icc 0 c) :=
    (continuousOn_const.mul hI₁_cont).sub ((continuousOn_const.mul continuousOn_id).mul hI₀_cont)
  have hF_deriv : ∀ t ∈ Ioo 0 c, HasDerivAt F (t * f t - 2 * I₀ t) t := by
    intro t ht
    have hft_cont : ContinuousAt f t := (hf_cont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hI₀_d : HasDerivAt I₀ (f t) t := intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1.le ht.2.le)))
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hft_cont
    have hI₁_d : HasDerivAt I₁ (t * f t) t := intervalIntegral.integral_hasDerivAt_right
      (hxf_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1.le ht.2.le)))
      ((continuousOn_id.mul hf_cont).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (continuousAt_id.mul hft_cont)
    have h2t_d : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert (hI₁_d.const_mul 3).sub (h2t_d.mul hI₀_d) using 1; ring
  have hF_nonpos : ∀ t ∈ interior (Icc 0 c), deriv F t ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hF_deriv t ht).deriv]
    have hlin_int : IntervalIntegrable (fun x ↦ (x / t) * f t) volume 0 t :=
      ((continuous_id'.div_const t).mul continuous_const).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht.1.le hlin_int
      (hf_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1.le ht.2.le)))
      (fun _ hx ↦ ray_ineq_of_concaveOn_Ico hconc hf0 ht hx)
    have hlin_val : ∫ x in (0 : ℝ)..t, (x / t) * f t = t * f t / 2 := by
      have hrew : (fun x : ℝ ↦ (x / t) * f t) = fun x ↦ (f t / t) * x := funext fun _ ↦ by ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_id]
      field_simp [ht.1.ne']; ring
    change t * f t - 2 * ∫ x in (0 : ℝ)..t, f x ≤ 0
    linarith
  have hanti : AntitoneOn F (Icc 0 c) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 c) hF_cont
      (fun t ht ↦
        (hF_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      hF_nonpos
  have hFc : F c ≤ F 0 := hanti ⟨le_rfl, hc.le⟩ ⟨hc.le, le_rfl⟩ hc.le
  have hF0 : F 0 = 0 := by simp [F, I₀, I₁]
  have hFc_eq : F c = ∫ x in (0 : ℝ)..c, (3 * x - 2 * c) * f x := by
    have hrew : (fun x : ℝ ↦ (3 * x - 2 * c) * f x) =
        fun x ↦ 3 * (x * f x) - (2 * c) * f x := funext fun _ ↦ by ring
    rw [hrew, intervalIntegral.integral_sub (hxf_int.const_mul 3) (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

section PointCenter

private lemma shifted_tent_diff_props {a b : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 b) g) (ha : 0 < a) (hlt : a < b)
    (hbdd : Bornology.IsBounded (g '' Ico 0 b)) (hg_id : ∀ x ∈ Ico 0 a, g x = x) :
    let c := b - a
    let f : ℝ → ℝ := fun t ↦ g (t + a) - Real.concaveTent a b (t + a)
    (∀ t ∈ Ico 0 c, Real.concaveTent a b (t + a) = a * (c - t) / c) ∧
      ConcaveOn ℝ (Ico 0 c) f ∧ Bornology.IsBounded (f '' Ico 0 c) ∧ f 0 = 0 := by
  intro c f
  have hc : 0 < c := sub_pos.mpr hlt
  have hga : g a = a := by
    have hg_cont : ContinuousAt g a :=
      (continuousOn_Ioo_of_concaveOn_Ico hconc a ⟨ha, hlt⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨ha, hlt⟩)
    have hev : g =ᶠ[𝓝[<] a] fun x : ℝ ↦ x := by
      filter_upwards [Ioo_mem_nhdsLT ha] with x hx
      exact hg_id x ⟨hx.1.le, hx.2⟩
    exact tendsto_nhds_unique (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  have htent_shift : ∀ t ∈ Ico 0 c, Real.concaveTent a b (t + a) = a * (c - t) / c := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp only [zero_add, Real.concaveTent_self_left, sub_zero]; field_simp [hc.ne']
    · rw [Real.concaveTent_of_gt (by linarith), show b - (t + a) = c - t by simp only [c]; ring]
  have hf_conc : ConcaveOn ℝ (Ico 0 c) f := by
    refine ⟨convex_Ico 0 c, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    have hxy_mem : p * x + q * y ∈ Ico 0 c := by
      simpa [smul_eq_mul] using convex_Ico 0 c hx hy hp hq hpq
    have hshift : p • (x + a) + q • (y + a) = (p * x + q * y) + a := by
      simp only [smul_eq_mul]; linear_combination a * hpq
    have hx' : x + a ∈ Ico 0 b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y + a ∈ Ico 0 b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hg_ineq := hconc.2 hx' hy' hp hq hpq
    rw [hshift] at hg_ineq
    simp only [smul_eq_mul] at hg_ineq ⊢
    simp only [f, htent_shift x hx, htent_shift y hy, htent_shift _ hxy_mem]
    have hlin : p * (a * (c - x) / c) + q * (a * (c - y) / c) = a * (c - (p * x + q * y)) / c := by
      calc p * (a * (c - x) / c) + q * (a * (c - y) / c)
          = a * ((p + q) * c - (p * x + q * y)) / c := by ring
        _ = a * (c - (p * x + q * y)) / c := by rw [hpq, one_mul]
    linarith
  have hf_bdd : Bornology.IsBounded (f '' Ico 0 c) := by
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨M + a, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hgM : ‖g (t + a)‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hM ⟨t + a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    have htnorm : ‖Real.concaveTent a b (t + a)‖ ≤ a := by
      rw [htent_shift t ht, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ht.2.le)) hc.le),
        div_le_iff₀ hc]
      nlinarith [ht.1]
    exact (norm_sub_le _ _).trans (add_le_add hgM htnorm)
  exact ⟨htent_shift, hf_conc, hf_bdd, by simp [f, hga]⟩

private lemma three_mul_integral_mul_sub_gap {a b : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 b) g) (ha : 0 < a) (hlt : a < b)
    (hbdd : Bornology.IsBounded (g '' Ico 0 b)) (hg_id : ∀ x ∈ Ico 0 a, g x = x) :
    let c := b - a
    let f : ℝ → ℝ := fun t ↦ g (t + a) - Real.concaveTent a b (t + a)
    ConcaveOn ℝ (Ico 0 c) f ∧ Bornology.IsBounded (f '' Ico 0 c) ∧ f 0 = 0 ∧
      3 * a * (∫ x in (0 : ℝ)..b, (2 * x - g x) * g x) - 4 * (∫ x in (0 : ℝ)..b, g x) ^ 2 =
        (2 * a * b / c) * (∫ t in (0 : ℝ)..c, (3 * t - 2 * c) * f t) -
          3 * a * (∫ t in (0 : ℝ)..c, f t ^ 2) - 4 * (∫ t in (0 : ℝ)..c, f t) ^ 2 := by
  intro c f
  have hc : 0 < c := sub_pos.mpr hlt
  have hb : 0 < b := lt_trans ha hlt
  obtain ⟨htent_shift, hf_conc, hf_bdd, hf0⟩ :=
    shifted_tent_diff_props hconc ha hlt hbdd hg_id
  have hg_int := intervalIntegrable_of_concaveOn_Ico hconc hb.le hbdd
  have h2xg_int : IntervalIntegrable (fun x ↦ (2 * x - g x) * g x) volume 0 b := by
    rw [show (fun x : ℝ ↦ (2 * x - g x) * g x) = fun x ↦ 2 * (x * g x) - g x ^ 2 from
      funext fun _ ↦ by ring]
    exact ((hg_int.continuousOn_mul continuousOn_id).const_mul 2).sub
      (intervalIntegrable_pow_of_concaveOn_Ico hconc hb.le hbdd 2)
  have hf_int := intervalIntegrable_of_concaveOn_Ico hf_conc hc.le hf_bdd
  have htf_int : IntervalIntegrable (fun t ↦ t * f t) volume 0 c :=
    hf_int.continuousOn_mul continuousOn_id
  have hf2_int := intervalIntegrable_pow_of_concaveOn_Ico hf_conc hc.le hf_bdd 2
  have hh_cont : Continuous (Real.concaveTent a b) := Real.continuous_concaveTent hlt
  have hI_g : ∫ x in (0 : ℝ)..b, g x = a * b / 2 + ∫ t in (0 : ℝ)..c, f t := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ha.le hlt.le)))
      (hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha.le hlt.le)))).symm
    have htent_split := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh_cont.intervalIntegrable 0 a) (hh_cont.intervalIntegrable a b)).symm
    have hleft_eq : ∫ x in (0 : ℝ)..a, g x = ∫ x in (0 : ℝ)..a, Real.concaveTent a b x :=
      intervalIntegral_congr_Ioo ha.le fun x hx ↦ by
        rw [hg_id x ⟨hx.1.le, hx.2⟩, Real.concaveTent_of_le hx.2.le]
    have hright_eq : (∫ x in a..b, g x) - ∫ x in a..b, Real.concaveTent a b x =
        ∫ t in (0 : ℝ)..c, f t := by
      rw [← intervalIntegral.integral_sub
        (hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha.le hlt.le)))
        (hh_cont.intervalIntegrable a b)]
      have hcb : c + a = b := sub_add_cancel b a
      simpa [f, zero_add, hcb] using (intervalIntegral.integral_comp_add_right
        (f := fun x ↦ g x - Real.concaveTent a b x) (a := (0 : ℝ)) (b := c) a).symm
    linarith [Real.integral_concaveTent ha hlt.le]
  have hI_q : ∫ x in (0 : ℝ)..b, (2 * x - g x) * g x =
      a * b ^ 2 / 3 + (2 * b / c) * (∫ t in (0 : ℝ)..c, t * f t) -
        ∫ t in (0 : ℝ)..c, f t ^ 2 := by
    let Q : ℝ → ℝ := fun x ↦ (2 * x - g x) * g x
    let Qh : ℝ → ℝ := fun x ↦ (2 * x - Real.concaveTent a b x) * Real.concaveTent a b x
    have hQh_cont : Continuous Qh :=
      ((continuous_const.mul continuous_id').sub hh_cont).mul hh_cont
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (h2xg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ha.le hlt.le)))
      (h2xg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha.le hlt.le)))).symm
    have hQh_split := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hQh_cont.intervalIntegrable 0 a) (hQh_cont.intervalIntegrable a b)).symm
    have hleft_eq : ∫ x in (0 : ℝ)..a, Q x = ∫ x in (0 : ℝ)..a, Qh x :=
      intervalIntegral_congr_Ioo ha.le fun x hx ↦ by
        simp only [Q, Qh, hg_id x ⟨hx.1.le, hx.2⟩, Real.concaveTent_of_le hx.2.le]
    have hright_diff : (∫ x in a..b, Q x) - ∫ x in a..b, Qh x =
        (2 * b / c) * (∫ t in (0 : ℝ)..c, t * f t) - ∫ t in (0 : ℝ)..c, f t ^ 2 := by
      rw [← intervalIntegral.integral_sub
        (h2xg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha.le hlt.le)))
        (hQh_cont.intervalIntegrable a b)]
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := fun x ↦ Q x - Qh x) (a := (0 : ℝ)) (b := c) a
      rw [zero_add, sub_add_cancel] at hcomp
      rw [← hcomp, intervalIntegral_congr_Ioo hc.le fun t ht ↦ ?_,
        intervalIntegral.integral_sub (htf_int.const_mul (2 * b / c)) hf2_int,
        intervalIntegral.integral_const_mul]
      have hgt : g (t + a) = Real.concaveTent a b (t + a) + f t := by simp only [f]; ring
      simp only [Q, Qh, hgt, htent_shift t ⟨ht.1.le, ht.2⟩]
      rw [show b = c + a by simp only [c]; ring]; field_simp [hc.ne']; ring
    linarith [Real.integral_two_mul_sub_mul_concaveTent ha hlt.le]
  have hcomb_int : ∫ t in (0 : ℝ)..c, (3 * t - 2 * c) * f t =
      3 * (∫ t in (0 : ℝ)..c, t * f t) - 2 * c * (∫ t in (0 : ℝ)..c, f t) := by
    rw [show (fun t : ℝ ↦ (3 * t - 2 * c) * f t) = fun t ↦ 3 * (t * f t) - (2 * c) * f t from
      funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (htf_int.const_mul 3) (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨hf_conc, hf_bdd, hf0, ?_⟩
  rw [hI_g, hI_q, hcomb_int]; field_simp [hc.ne']; ring

/-- Abban–Zhuang point-center concave moment inequality: if `0 < a ≤ b` and `g : ℝ → ℝ` is bounded
and concave on `[0, b)` with `g x = x` for all `x ∈ [0, a)`, then
`3 * a * ∫ x in 0..b, (2 * x - g x) * g x ≤ 4 * (∫ x in 0..b, g x) ^ 2`. -/
theorem three_mul_integral_mul_sub_le_four_mul_sq {a b : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 b) g) (ha : 0 < a) (hab : a ≤ b)
    (hbdd : Bornology.IsBounded (g '' Ico 0 b)) (hg_id : ∀ x ∈ Ico 0 a, g x = x) :
    3 * a * ∫ x in (0 : ℝ)..b, (2 * x - g x) * g x ≤ 4 * (∫ x in (0 : ℝ)..b, g x) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h1 : ∫ x in (0 : ℝ)..a, g x = a ^ 2 / 2 := by
      rw [intervalIntegral_congr_Ioo ha.le (fun x hx ↦ hg_id x ⟨hx.1.le, hx.2⟩), integral_id]; ring
    have h2 : ∫ x in (0 : ℝ)..a, (2 * x - g x) * g x = a ^ 3 / 3 := by
      have hcongr : ∫ x in (0 : ℝ)..a, (2 * x - g x) * g x = ∫ x in (0 : ℝ)..a, x ^ 2 :=
        intervalIntegral_congr_Ioo ha.le fun x hx ↦ by rw [hg_id x ⟨hx.1.le, hx.2⟩]; ring
      rw [hcongr, integral_pow]; norm_num
    rw [h1, h2]; linarith [sq_nonneg (a ^ 2)]
  · obtain ⟨hf_conc, hf_bdd, hf0, hgap⟩ :=
      three_mul_integral_mul_sub_gap hconc ha hlt hbdd hg_id
    dsimp only at hgap
    have hc : 0 < b - a := sub_pos.mpr hlt
    have hb : 0 < b := lt_trans ha hlt
    have h1 := hf_conc.integral_three_mul_sub_two_mul_le_zero hc hf_bdd hf0
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..(b - a), (g (t + a) - Real.concaveTent a b (t + a)) ^ 2 :=
      intervalIntegral.integral_nonneg hc.le fun _ _ ↦ sq_nonneg _
    have hterm1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * a * b / (b - a) by positivity) h1
    nlinarith [sq_nonneg (∫ t in (0 : ℝ)..(b - a), (g (t + a) - Real.concaveTent a b (t + a)))]

/-- Exact equality characterization for the Abban–Zhuang point-center concave moment inequality:
equality holds if and only if `a = b` or `g` coincides with `Real.concaveTent a b` on `[0, b)`. -/
theorem three_mul_integral_mul_sub_eq_iff {a b : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 b) g) (ha : 0 < a) (hab : a ≤ b)
    (hbdd : Bornology.IsBounded (g '' Ico 0 b)) (hg_id : ∀ x ∈ Ico 0 a, g x = x) :
    3 * a * ∫ x in (0 : ℝ)..b, (2 * x - g x) * g x = 4 * (∫ x in (0 : ℝ)..b, g x) ^ 2 ↔
      a = b ∨ ∀ x ∈ Ico 0 b, g x = Real.concaveTent a b x := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Or.inl rfl
    · right
      obtain ⟨hf_conc, hf_bdd, hf0, hgap⟩ :=
        three_mul_integral_mul_sub_gap hconc ha hlt hbdd hg_id
      set c := b - a
      let f : ℝ → ℝ := fun t ↦ g (t + a) - Real.concaveTent a b (t + a)
      dsimp only at hgap
      have hc : 0 < c := sub_pos.mpr hlt
      have hb : 0 < b := lt_trans ha hlt
      have h1 := hf_conc.integral_three_mul_sub_two_mul_le_zero hc hf_bdd hf0
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..c, f t ^ 2 :=
        intervalIntegral.integral_nonneg hc.le fun _ _ ↦ sq_nonneg _
      have hterm1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * a * b / c by positivity) h1
      have hf2_zero : ∫ t in (0 : ℝ)..c, f t ^ 2 = 0 := by
        nlinarith [sq_nonneg (∫ t in (0 : ℝ)..c, f t)]
      have hf_zero_Ioo : ∀ t ∈ Ioo 0 c, f t = 0 := fun t ht ↦
        sq_eq_zero_iff.mp (eq_zero_on_Ioo_of_integral_eq_zero hc.le
          ((continuousOn_Ioo_of_concaveOn_Ico hf_conc).pow 2) (fun _ _ ↦ sq_nonneg _)
          (intervalIntegrable_pow_of_concaveOn_Ico hf_conc hc.le hf_bdd 2) hf2_zero t ht)
      intro x hx
      by_cases hxa : x < a
      · rw [hg_id x ⟨hx.1, hxa⟩, Real.concaveTent_of_le hxa.le]
      · push Not at hxa
        rcases eq_or_lt_of_le hxa with rfl | hax
        · simpa [f] using sub_eq_zero.mp hf0
        · simpa [f, sub_add_cancel] using sub_eq_zero.mp
            (hf_zero_Ioo (x - a) ⟨sub_pos.mpr hax, sub_lt_sub_right hx.2 a⟩)
  · rintro (rfl | htent)
    · have h1 : ∫ x in (0 : ℝ)..a, g x = a ^ 2 / 2 := by
        rw [intervalIntegral_congr_Ioo ha.le (fun x hx ↦ hg_id x ⟨hx.1.le, hx.2⟩), integral_id]
        ring
      have h2 : ∫ x in (0 : ℝ)..a, (2 * x - g x) * g x = a ^ 3 / 3 := by
        have hcongr : ∫ x in (0 : ℝ)..a, (2 * x - g x) * g x = ∫ x in (0 : ℝ)..a, x ^ 2 :=
          intervalIntegral_congr_Ioo ha.le fun x hx ↦ by rw [hg_id x ⟨hx.1.le, hx.2⟩]; ring
        rw [hcongr, integral_pow]; norm_num
      rw [h1, h2]; ring
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [intervalIntegral_congr_Ioo hb.le (fun x hx ↦ htent x ⟨hx.1.le, hx.2⟩),
        intervalIntegral_congr_Ioo hb.le (fun x hx ↦ by rw [htent x ⟨hx.1.le, hx.2⟩]),
        Real.integral_concaveTent ha hab, Real.integral_two_mul_sub_mul_concaveTent ha hab]
      ring

/-- Whenever equality holds in the Abban–Zhuang point-center concave moment inequality, the
integral of `g` on `[0, b]` equals `a * b / 2`. -/
theorem integral_eq_half_mul_of_three_mul_eq {a b : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 b) g) (ha : 0 < a) (hab : a ≤ b)
    (hbdd : Bornology.IsBounded (g '' Ico 0 b)) (hg_id : ∀ x ∈ Ico 0 a, g x = x)
    (heq : 3 * a * ∫ x in (0 : ℝ)..b, (2 * x - g x) * g x = 4 * (∫ x in (0 : ℝ)..b, g x) ^ 2) :
    ∫ x in (0 : ℝ)..b, g x = a * b / 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases (three_mul_integral_mul_sub_eq_iff hconc ha hab hbdd hg_id).mp heq with rfl | htent
  · rw [intervalIntegral_congr_Ioo ha.le (fun x hx ↦ hg_id x ⟨hx.1.le, hx.2⟩), integral_id]; ring
  · rw [intervalIntegral_congr_Ioo hb.le (fun x hx ↦ htent x ⟨hx.1.le, hx.2⟩),
      Real.integral_concaveTent ha hab]

end PointCenter

section DivisorCenter

private lemma one_sub_div_le_of_concaveOn_Ico {a : ℝ} {G : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 a) G) (ha : 0 < a)
    (hnonneg : ∀ x ∈ Ico 0 a, 0 ≤ G x) (hG0 : G 0 = 1) :
    ∀ x ∈ Ico 0 a, 1 - x / a ≤ G x := by
  intro x hx
  have htend : Tendsto (fun y : ℝ ↦ 1 - x / y) (𝓝[<] a) (𝓝 (1 - x / a)) :=
    (continuousAt_const.sub (continuousAt_const.div continuousAt_id ha.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
  have hy0 : 0 < y := lt_of_le_of_lt hx.1 hy.1
  have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ x hy0.ne'
  have hstep := hconc.2 ⟨le_rfl, ha⟩ ⟨hy0.le, hy.2⟩
    (sub_nonneg.mpr ((div_le_one hy0).mpr hy.1.le)) (div_nonneg hx.1 hy0.le)
    (sub_add_cancel 1 (x / y))
  rw [hcomb, smul_eq_mul, smul_eq_mul, hG0, mul_one] at hstep
  linarith [mul_nonneg (div_nonneg hx.1 hy0.le) (hnonneg y ⟨hy0.le, hy.2⟩)]

private lemma divisor_center_barycenter_decomp {a : ℝ} {m : ℕ} {G : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 a) G) (ha : 0 < a)
    (hbdd : Bornology.IsBounded (G '' Ico 0 a))
    (hnonneg : ∀ x ∈ Ico 0 a, 0 ≤ G x) (hG0 : G 0 = 1) :
    let b : ℝ := ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..a, G x ^ m
    let f : ℝ → ℝ := fun x ↦ 1 - x / b
    ∃ c ∈ Icc 0 a, a ≤ b ∧
      (0 ≤ ∫ x in (0 : ℝ)..c, (x - c) * (f x ^ m - G x ^ m)) ∧
      (0 ≤ ∫ x in c..a, (x - c) * (f x ^ m - G x ^ m)) ∧
      (0 ≤ ∫ x in a..b, (x - c) * f x ^ m) ∧
      ((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, G x ^ m) ^ 2 -
          ∫ x in (0 : ℝ)..a, x * G x ^ m =
        (∫ x in (0 : ℝ)..c, (x - c) * (f x ^ m - G x ^ m)) +
          (∫ x in c..a, (x - c) * (f x ^ m - G x ^ m)) +
          (∫ x in a..b, (x - c) * f x ^ m) := by
  intro b f
  have hG_lb := one_sub_div_le_of_concaveOn_Ico hconc ha hnonneg hG0
  have hGm_int := intervalIntegrable_pow_of_concaveOn_Ico hconc ha.le hbdd m
  have hxGm_int : IntervalIntegrable (fun x ↦ x * G x ^ m) volume 0 a :=
    hGm_int.continuousOn_mul continuousOn_id
  have h1a_int : IntervalIntegrable (fun x ↦ (1 - x / a) ^ m) volume 0 a :=
    ((continuous_const.sub (continuous_id'.div_const a)).pow m).intervalIntegrable 0 a
  have hI_lb : a / ((m : ℝ) + 1) ≤ ∫ x in (0 : ℝ)..a, G x ^ m := by
    rw [← integral_one_sub_div_pow_right ha m, intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_of_le ha.le]
    refine integral_mono_ae h1a_int.1 hGm_int.1 ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one ha).mpr hx.2.le)) (hG_lb x ⟨hx.1.le, hx.2⟩) m
  have hab : a ≤ b := by
    have := (div_le_iff₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity)).mp hI_lb
    simpa [b, mul_comm] using this
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let d : ℝ → ℝ := fun x ↦ G x - f x
  have hd_conc : ConcaveOn ℝ (Ico 0 a) d := by
    refine ⟨convex_Ico 0 a, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    have hg_ineq := hconc.2 hx hy hp hq hpq
    simp only [d, f, smul_eq_mul] at hg_ineq ⊢
    have hlin : p * (1 - x / b) + q * (1 - y / b) = 1 - (p * x + q * y) / b := by
      calc p * (1 - x / b) + q * (1 - y / b) = (p + q) - (p * x + q * y) / b := by ring
        _ = 1 - (p * x + q * y) / b := by rw [hpq]
    linarith
  let T : Set ℝ := {0} ∪ {x ∈ Ioo 0 a | 0 ≤ d x}
  have hT_ne : T.Nonempty := ⟨0, Or.inl rfl⟩
  have hT_bdd : BddAbove T := ⟨a, by rintro x (rfl | ⟨hx, _⟩); exacts [ha.le, hx.2.le]⟩
  let c : ℝ := sSup T
  have hc0 : 0 ≤ c := le_csSup hT_bdd (Or.inl rfl)
  have hca : c ≤ a := csSup_le hT_ne fun x hx ↦ by
    rcases hx with rfl | ⟨hx', _⟩; exacts [ha.le, hx'.2.le]
  have hI1_nn : 0 ≤ ∫ x in (0 : ℝ)..c, (x - c) * (f x ^ m - G x ^ m) := by
    rw [intervalIntegral.integral_of_le hc0]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    obtain ⟨y, hyT, hxy⟩ := exists_lt_of_lt_csSup hT_ne hx.2
    have hy_mem : y ∈ Ioo 0 a ∧ 0 ≤ d y := by
      rcases hyT with rfl | hy'
      · linarith [hx.1]
      · exact hy'
    have hdx : 0 ≤ d x := le_trans (mul_nonneg (div_nonneg hx.1.le hy_mem.1.1.le) hy_mem.2)
      (ray_ineq_of_concaveOn_Ico hd_conc (by simp [d, f, hG0]) hy_mem.1 ⟨hx.1.le, hxy.le⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2.le) (sub_nonpos.mpr
      (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hb).mpr (hx.2.le.trans (hca.trans hab))))
        (sub_nonneg.mp hdx) m))
  have hI2_nn : 0 ≤ ∫ x in c..a, (x - c) * (f x ^ m - G x ^ m) := by
    rw [intervalIntegral.integral_of_le hca]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    have hdx_neg : d x < 0 := by
      by_contra hge; push Not at hge
      exact (le_csSup hT_bdd (Or.inr ⟨⟨lt_of_le_of_lt hc0 hx.1, hx.2⟩, hge⟩)).not_gt hx.1
    exact mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr
      (pow_le_pow_left₀ (hnonneg x ⟨hc0.trans hx.1.le, hx.2⟩) (sub_neg.mp hdx_neg).le m))
  have hI3_nn : 0 ≤ ∫ x in a..b, (x - c) * f x ^ m := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      mul_nonneg (sub_nonneg.mpr (hca.trans hx.1.le))
        (pow_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hx.2.le)) m)
  have hf_cont : Continuous fun x : ℝ ↦ f x ^ m :=
    (continuous_const.sub (continuous_id'.div_const b)).pow m
  have hxf_cont : Continuous fun x : ℝ ↦ (x - c) * f x ^ m :=
    (continuous_id'.sub continuous_const).mul hf_cont
  have hxcG : IntervalIntegrable (fun x : ℝ ↦ (x - c) * G x ^ m) volume 0 a :=
    hGm_int.continuousOn_mul (continuous_id'.sub continuous_const).continuousOn
  have hdiff_rew : (fun x : ℝ ↦ (x - c) * (f x ^ m - G x ^ m)) =
      fun x ↦ (x - c) * f x ^ m - (x - c) * G x ^ m := funext fun _ ↦ by ring
  have hdiff_int : IntervalIntegrable (fun x ↦ (x - c) * (f x ^ m - G x ^ m)) volume 0 a := by
    rw [hdiff_rew]; exact (hxf_cont.intervalIntegrable 0 a).sub hxcG
  have hsum_eq : (∫ x in (0 : ℝ)..c, (x - c) * (f x ^ m - G x ^ m)) +
      (∫ x in c..a, (x - c) * (f x ^ m - G x ^ m)) + (∫ x in a..b, (x - c) * f x ^ m) =
      (∫ x in (0 : ℝ)..b, (x - c) * f x ^ m) - ∫ x in (0 : ℝ)..a, (x - c) * G x ^ m := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hdiff_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hc0 hca)))
      (hdiff_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hc0 hca))),
      hdiff_rew, intervalIntegral.integral_sub (hxf_cont.intervalIntegrable 0 a) hxcG]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hxf_cont.intervalIntegrable 0 a) (hxf_cont.intervalIntegrable a b)]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hfb_int : ∫ x in (0 : ℝ)..b, f x ^ m = ∫ x in (0 : ℝ)..a, G x ^ m := by
    rw [integral_one_sub_div_pow_right hb m]; simp only [b]; field_simp [hm1]
  have hxfb_int : ∫ x in (0 : ℝ)..b, x * f x ^ m =
      ((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, G x ^ m) ^ 2 := by
    rw [integral_mul_one_sub_div_pow_right hb m]; simp only [b]; field_simp [hm1, hm2]
  have hexp_f : ∫ x in (0 : ℝ)..b, (x - c) * f x ^ m =
      (∫ x in (0 : ℝ)..b, x * f x ^ m) - c * ∫ x in (0 : ℝ)..b, f x ^ m := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ x * f x ^ m) volume 0 b :=
      (continuous_id'.mul hf_cont).intervalIntegrable 0 b
    have h2 : IntervalIntegrable (fun x : ℝ ↦ c * f x ^ m) volume 0 b :=
      (continuous_const.mul hf_cont).intervalIntegrable 0 b
    rw [show (fun x : ℝ ↦ (x - c) * f x ^ m) = fun x ↦ x * f x ^ m - c * f x ^ m from
      funext fun _ ↦ by ring,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hexp_G : ∫ x in (0 : ℝ)..a, (x - c) * G x ^ m =
      (∫ x in (0 : ℝ)..a, x * G x ^ m) - c * ∫ x in (0 : ℝ)..a, G x ^ m := by
    rw [show (fun x : ℝ ↦ (x - c) * G x ^ m) = fun x ↦ x * G x ^ m - c * G x ^ m from
      funext fun _ ↦ by ring,
      intervalIntegral.integral_sub hxGm_int (hGm_int.const_mul c),
      intervalIntegral.integral_const_mul]
  refine ⟨c, ⟨hc0, hca⟩, hab, hI1_nn, hI2_nn, hI3_nn, ?_⟩
  rw [hsum_eq, hexp_f, hexp_G, hfb_int, hxfb_int]; ring

private lemma divisor_center_rescale {a : ℝ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 a) g) (hbdd : Bornology.IsBounded (g '' Ico 0 a))
    (hnonneg : ∀ x ∈ Ico 0 a, 0 ≤ g x) (hg0 : 0 < g 0) (m : ℕ) :
    let G : ℝ → ℝ := fun x ↦ g x / g 0
    ConcaveOn ℝ (Ico 0 a) G ∧ Bornology.IsBounded (G '' Ico 0 a) ∧
      (∀ x ∈ Ico 0 a, 0 ≤ G x) ∧ G 0 = 1 ∧
      (∫ x in (0 : ℝ)..a, g x ^ m = g 0 ^ m * ∫ x in (0 : ℝ)..a, G x ^ m) ∧
      (∫ x in (0 : ℝ)..a, x * g x ^ m = g 0 ^ m * ∫ x in (0 : ℝ)..a, x * G x ^ m) := by
  intro G
  have hG_conc : ConcaveOn ℝ (Ico 0 a) G := by
    rw [show G = (g 0)⁻¹ • g from funext fun x ↦ by simp [G, div_eq_inv_mul]]
    exact hconc.smul (inv_nonneg.mpr hg0.le)
  have hG_bdd : Bornology.IsBounded (G '' Ico 0 a) := by
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨M / g 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hgx : ‖g x‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨x, hx, rfl⟩
    simp only [G, norm_div, Real.norm_of_nonneg hg0.le]
    exact div_le_div_of_nonneg_right hgx hg0.le
  have hpow : ∀ x, g x ^ m = g 0 ^ m * G x ^ m := fun x ↦ by
    simp only [G, div_pow]; field_simp [pow_ne_zero m hg0.ne']
  refine ⟨hG_conc, hG_bdd, fun x hx ↦ div_nonneg (hnonneg x hx) hg0.le, div_self hg0.ne', ?_, ?_⟩
  · rw [show (fun x : ℝ ↦ g x ^ m) = fun x ↦ g 0 ^ m * G x ^ m from funext hpow,
      intervalIntegral.integral_const_mul]
  · rw [show (fun x : ℝ ↦ x * g x ^ m) = fun x ↦ g 0 ^ m * (x * G x ^ m) from
      funext fun x ↦ by rw [hpow]; ring, intervalIntegral.integral_const_mul]

/-- Abban–Zhuang divisor-center concave moment inequality: if `a > 0`, `n ≥ 1`, and `g : ℝ → ℝ`
is bounded, nonnegative, and concave on `[0, a)` with `g 0 > 0`, then
`g 0 ^ (n - 1) * ∫ x in 0..a, x * g x ^ (n - 1) ≤ (n / (n + 1)) * (∫ x in 0..a, g x ^ (n - 1)) ^ 2`.
-/
theorem mul_integral_mul_pow_le_sq {a : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 a) g) (ha : 0 < a) (hn : 1 ≤ n)
    (hbdd : Bornology.IsBounded (g '' Ico 0 a))
    (hnonneg : ∀ x ∈ Ico 0 a, 0 ≤ g x) (hg0 : 0 < g 0) :
    g 0 ^ (n - 1) * ∫ x in (0 : ℝ)..a, x * g x ^ (n - 1) ≤
      ((n : ℝ) / ((n : ℝ) + 1)) * (∫ x in (0 : ℝ)..a, g x ^ (n - 1)) ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.cast_one, integral_id,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith [sq_nonneg a]
  · set m := n - 1
    have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (show n = m + 1 by omega)
    obtain ⟨hG_conc, hG_bdd, hG_nn, hG0, hI0, hI1'⟩ :=
      divisor_center_rescale hconc hbdd hnonneg hg0 m
    obtain ⟨_, _, _, hI1, hI2, hI3, hdecomp⟩ :=
      divisor_center_barycenter_decomp (m := m) hG_conc ha hG_bdd hG_nn hG0
    have hnorm_ineq : ∫ x in (0 : ℝ)..a, x * (g x / g 0) ^ m ≤
        ((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, (g x / g 0) ^ m) ^ 2 := by linarith
    rw [hI0, hI1', hnm, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    calc g 0 ^ m * (g 0 ^ m * ∫ x in (0 : ℝ)..a, x * (g x / g 0) ^ m)
        = (g 0 ^ m) ^ 2 * ∫ x in (0 : ℝ)..a, x * (g x / g 0) ^ m := by ring
      _ ≤ (g 0 ^ m) ^ 2 *
            (((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, (g x / g 0) ^ m) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_ineq (sq_nonneg _)
      _ = ((m : ℝ) + 1) / ((m : ℝ) + 2) *
            (g 0 ^ m * ∫ x in (0 : ℝ)..a, (g x / g 0) ^ m) ^ 2 := by ring

/-- Exact equality characterization for the Abban–Zhuang divisor-center concave moment inequality:
equality holds if and only if `n = 1` or `g x = (1 - x / a) * g 0` for all `x ∈ [0, a)`. -/
theorem mul_integral_mul_pow_eq_iff {a : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ico 0 a) g) (ha : 0 < a) (hn : 1 ≤ n)
    (hbdd : Bornology.IsBounded (g '' Ico 0 a))
    (hnonneg : ∀ x ∈ Ico 0 a, 0 ≤ g x) (hg0 : 0 < g 0) :
    g 0 ^ (n - 1) * ∫ x in (0 : ℝ)..a, x * g x ^ (n - 1) =
        ((n : ℝ) / ((n : ℝ) + 1)) * (∫ x in (0 : ℝ)..a, g x ^ (n - 1)) ^ 2 ↔
      n = 1 ∨ ∀ x ∈ Ico 0 a, g x = (1 - x / a) * g 0 := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact Or.inl rfl
    · right
      set m := n - 1
      have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (show n = m + 1 by omega)
      let G : ℝ → ℝ := fun x ↦ g x / g 0
      obtain ⟨hG_conc, hG_bdd, hG_nn, hG0, hI0, hI1'⟩ :=
        divisor_center_rescale hconc hbdd hnonneg hg0 m
      obtain ⟨c, hc_mem, hab, hI1, hI2, hI3, hdecomp⟩ :=
        divisor_center_barycenter_decomp (m := m) hG_conc ha hG_bdd hG_nn hG0
      set b : ℝ := ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..a, G x ^ m
      have hG_eq : ((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, G x ^ m) ^ 2 -
          ∫ x in (0 : ℝ)..a, x * G x ^ m = 0 := by
        rw [hI0, hI1', hnm, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at heq
        have hmul : (g 0 ^ m) ^ 2 *
            (((m : ℝ) + 1) / ((m : ℝ) + 2) * (∫ x in (0 : ℝ)..a, G x ^ m) ^ 2 -
              ∫ x in (0 : ℝ)..a, x * G x ^ m) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
      have hI3_zero : ∫ x in a..b, (x - c) * (1 - x / b) ^ m = 0 := by linarith
      have hba : b = a := by
        by_contra hne
        have hlt : a < b := lt_of_le_of_ne hab (Ne.symm hne)
        have hb : 0 < b := lt_trans ha hlt
        have hcont : ContinuousOn (fun x : ℝ ↦ (x - c) * (1 - x / b) ^ m) (Icc a b) :=
          ((continuous_id'.sub continuous_const).mul
            ((continuous_const.sub (continuous_id'.div_const b)).pow m)).continuousOn
        refine (intervalIntegral.integral_pos hlt hcont
          (fun x hx ↦ mul_nonneg (sub_nonneg.mpr (hc_mem.2.trans hx.1.le))
            (pow_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hx.2)) m))
          ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
            mul_pos (by linarith [hc_mem.2])
              (pow_pos (sub_pos.mpr ((div_lt_one hb).mpr (by linarith))) m)⟩).ne' hI3_zero
      have hG_lb := one_sub_div_le_of_concaveOn_Ico hG_conc ha hG_nn hG0
      have h1a_int : IntervalIntegrable (fun x : ℝ ↦ (1 - x / a) ^ m) volume 0 a :=
        ((continuous_const.sub (continuous_id'.div_const a)).pow m).intervalIntegrable 0 a
      have hGm_int := intervalIntegrable_pow_of_concaveOn_Ico hG_conc ha.le hG_bdd m
      have hdiff_zero : ∫ x in (0 : ℝ)..a, (G x ^ m - (1 - x / a) ^ m) = 0 := by
        rw [intervalIntegral.integral_sub hGm_int h1a_int, integral_one_sub_div_pow_right ha m]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hI_val : ∫ x in (0 : ℝ)..a, G x ^ m = a / ((m : ℝ) + 1) := by
          rw [eq_div_iff hm1, mul_comm]; exact hba
        rw [hI_val, sub_self]
      have hG_Ioo : ∀ x ∈ Ioo 0 a, G x = 1 - x / a := fun x hx ↦
        (pow_left_inj₀ (hG_nn x ⟨hx.1.le, hx.2⟩)
          (sub_nonneg.mpr ((div_le_one ha).mpr hx.2.le)) (by omega : m ≠ 0)).mp
          (sub_eq_zero.mp (eq_zero_on_Ioo_of_integral_eq_zero ha.le
            (((continuousOn_Ioo_of_concaveOn_Ico hG_conc).pow m).sub
              ((continuous_const.sub (continuous_id'.div_const a)).pow m).continuousOn)
            (fun y hy ↦ sub_nonneg.mpr (pow_le_pow_left₀
              (sub_nonneg.mpr ((div_le_one ha).mpr hy.2.le)) (hG_lb y ⟨hy.1.le, hy.2⟩) m))
            (hGm_int.sub h1a_int) hdiff_zero x hx))
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp
      · exact (div_eq_iff hg0.ne').mp (hG_Ioo x ⟨hxpos, hx.2⟩)
  · rintro (rfl | hlin)
    · simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.cast_one, integral_id,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    · set m := n - 1
      have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (show n = m + 1 by omega)
      have hI0 : ∫ x in (0 : ℝ)..a, g x ^ m = g 0 ^ m * (a / ((m : ℝ) + 1)) := by
        have hcongr : ∫ x in (0 : ℝ)..a, g x ^ m =
            ∫ x in (0 : ℝ)..a, g 0 ^ m * (1 - x / a) ^ m :=
          intervalIntegral_congr_Ioo ha.le fun x hx ↦ by
            rw [hlin x ⟨hx.1.le, hx.2⟩, mul_pow, mul_comm]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_one_sub_div_pow_right ha m]
      have hI1 : ∫ x in (0 : ℝ)..a, x * g x ^ m =
          g 0 ^ m * (a ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
        have hcongr : ∫ x in (0 : ℝ)..a, x * g x ^ m =
            ∫ x in (0 : ℝ)..a, g 0 ^ m * (x * (1 - x / a) ^ m) :=
          intervalIntegral_congr_Ioo ha.le fun x hx ↦ by
            rw [hlin x ⟨hx.1.le, hx.2⟩, mul_pow]; ring
        rw [hcongr, intervalIntegral.integral_const_mul, integral_mul_one_sub_div_pow_right ha m]
      rw [hI0, hI1, hnm, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hm1, hm2]

end DivisorCenter

end ConcaveOn

/-! ### Volume integration-by-parts and power-law sharpness identities -/

namespace MeasureTheory

/-- One-dimensional volume integration-by-parts identities: if `V` is continuous on `[0, T]`
with `T > 0`, `V T = 0`, and `HasDerivAt V (-(n : ℝ) * ρ t) t` on `(0, T)` for an
`IntervalIntegrable` density `ρ`, then `V 0 = n * ∫ t in 0..T, ρ t` and
`∫ t in 0..T, V t = n * ∫ t in 0..T, t * ρ t`. -/
theorem integral_eq_mul_integral_deriv_of_hasDerivAt {T : ℝ} {n : ℕ} {V ρ : ℝ → ℝ}
    (hT : 0 < T) (hV_cont : ContinuousOn V (Icc 0 T)) (hVT : V T = 0)
    (hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (-(n : ℝ) * ρ t) t)
    (hρ : IntervalIntegrable ρ volume 0 T) :
    V 0 = (n : ℝ) * ∫ t in (0 : ℝ)..T, ρ t ∧
      ∫ t in (0 : ℝ)..T, V t = (n : ℝ) * ∫ t in (0 : ℝ)..T, t * ρ t := by
  have hρ_neg : IntervalIntegrable (fun t ↦ -(n : ℝ) * ρ t) volume 0 T := hρ.const_mul (-(n : ℝ))
  refine ⟨?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hV_cont hV_deriv hρ_neg
    rw [intervalIntegral.integral_const_mul, hVT, zero_sub] at hftc
    linarith
  · have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := T) (u := fun t ↦ t) (u' := fun _ ↦ 1)
      (v := V) (v' := fun t ↦ -(n : ℝ) * ρ t)
      continuousOn_id (by simpa [uIcc_of_le hT.le] using hV_cont)
      (fun t _ ↦ hasDerivAt_id' t)
      (fun t ht ↦ hV_deriv t (by simpa [min_eq_left hT.le, max_eq_right hT.le] using ht))
      intervalIntegrable_const hρ_neg
    rw [show (fun t : ℝ ↦ t * (-(n : ℝ) * ρ t)) = fun t ↦ -(n : ℝ) * (t * ρ t) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, hVT] at hibp
    simp only [mul_zero, zero_mul, sub_self, one_mul, zero_sub] at hibp
    linarith

/-- Exact integral of `1 - (t / T) ^ n` over `[0, T]` for `0 < T`:
`∫ t in 0..T, (1 - (t / T) ^ n) = (n / (n + 1)) * T`. -/
theorem integral_one_sub_div_pow {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∫ t in (0 : ℝ)..T, (1 - (t / T) ^ n) = ((n : ℝ) / ((n : ℝ) + 1)) * T := by
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ (t / T) ^ n) volume 0 T :=
    ((continuous_id'.div_const T).pow n).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub intervalIntegrable_const hpow_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    show (fun t : ℝ ↦ (t / T) ^ n) = fun t ↦ (T ^ n)⁻¹ * t ^ n from
      funext fun t ↦ by rw [div_pow, div_eq_inv_mul],
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  have hTn : T ^ n ≠ 0 := pow_ne_zero n hT.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hTn, hn1]; ring

/-- Exact iterated power-slice integral: for `1 ≤ n` and any `t T : ℝ` (in particular for
`0 < T` and `0 ≤ t ≤ T`),
`∫ γ in 0..(1 - t / T), n * ((1 - γ) ^ (n - 1) - (t / T) ^ (n - 1)) =
  1 - n * (t / T) ^ (n - 1) + (n - 1) * (t / T) ^ n`. -/
theorem integral_iterated_power_slice {n : ℕ} (hn : 1 ≤ n) (t T : ℝ) :
    ∫ γ in (0 : ℝ)..(1 - t / T), (n : ℝ) * ((1 - γ) ^ (n - 1) - (t / T) ^ (n - 1)) =
      1 - (n : ℝ) * (t / T) ^ (n - 1) + ((n : ℝ) - 1) * (t / T) ^ n := by
  let F : ℝ → ℝ := fun γ ↦ -(1 - γ) ^ n - (n : ℝ) * (t / T) ^ (n - 1) * γ
  have hderiv : ∀ γ ∈ uIcc (0 : ℝ) (1 - t / T),
      HasDerivAt F ((n : ℝ) * ((1 - γ) ^ (n - 1) - (t / T) ^ (n - 1))) γ := by
    intro γ _
    have hpow := (((hasDerivAt_id' γ).const_sub (1 : ℝ)).pow n).neg
    have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * (t / T) ^ (n - 1) * x)
        ((n : ℝ) * (t / T) ^ (n - 1)) γ := by
      simpa using (hasDerivAt_id' γ).const_mul ((n : ℝ) * (t / T) ^ (n - 1))
    convert hpow.sub hlin using 1; ring
  have hint : IntervalIntegrable
      (fun γ : ℝ ↦ (n : ℝ) * ((1 - γ) ^ (n - 1) - (t / T) ^ (n - 1))) volume 0 (1 - t / T) :=
    (continuous_const.mul
      (((continuous_const.sub continuous_id').pow (n - 1)).sub continuous_const)).intervalIntegrable
      0 (1 - t / T)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpow_succ : (t / T) ^ (n - 1) * (t / T) = (t / T) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [F, sub_sub_cancel, sub_zero, one_pow, mul_zero]
  linear_combination (n : ℝ) * hpow_succ

end MeasureTheory

namespace Real

/-- Polynomial non-coincidence obstruction: for `3 ≤ n`, `η < T`, and any constant `c : ℝ`,
the power-slice profile `t ↦ 1 - n * (t / T) ^ (n - 1) + (n - 1) * (t / T) ^ n` cannot agree with
`t ↦ c * (T - t) ^ n` on the open interval `(η, T)`. -/
theorem not_forall_one_sub_mul_pow_add_eq_mul_sub_pow {n : ℕ} {η T : ℝ}
    (hn : 3 ≤ n) (hηT : η < T) (c : ℝ) :
    ¬ ∀ t ∈ Ioo η T,
      1 - (n : ℝ) * (t / T) ^ (n - 1) + ((n : ℝ) - 1) * (t / T) ^ n = c * (T - t) ^ n := by
  intro hall
  let p : Polynomial ℝ :=
    1 - Polynomial.C (n : ℝ) * (Polynomial.C T⁻¹ * Polynomial.X) ^ (n - 1) +
      Polynomial.C ((n : ℝ) - 1) * (Polynomial.C T⁻¹ * Polynomial.X) ^ n
  let q : Polynomial ℝ := Polynomial.C c * (Polynomial.C T - Polynomial.X) ^ n
  have hpq : p = q := sub_eq_zero.mp <| by
    by_contra hne
    have hsub : Ioo η T ⊆ (p - q).roots.toFinset := fun t ht ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr <| by
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, p, q, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero]
        simpa [div_eq_inv_mul] using hall t ht)
    exact (Set.Ioo_infinite hηT) ((p - q).roots.toFinset.finite_toSet.subset hsub)
  have heval0 : c * T ^ n = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hpq
    simp only [p, q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_zero, sub_zero, zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0),
      add_zero] at h0
    exact h0.symm
  have hderiv0 : -(c * (n : ℝ) * T ^ (n - 1)) = 0 := by
    have hd := congrArg (fun r : Polynomial ℝ ↦ Polynomial.eval 0 (Polynomial.derivative r)) hpq
    have hp_d : Polynomial.eval 0 (Polynomial.derivative p) = 0 := by
      simp only [p, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, mul_zero,
        zero_pow (by omega : n - 1 - 1 ≠ 0), zero_pow (by omega : n - 1 ≠ 0), sub_zero, add_zero]
    have hq_d : Polynomial.eval 0 (Polynomial.derivative q) = -(c * (n : ℝ) * T ^ (n - 1)) := by
      simp only [q, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one, sub_zero]
      ring
    rw [hp_d, hq_d] at hd; exact hd.symm
  have hTn : T ^ (n - 1) * T = T ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hn_zero : (n : ℝ) = 0 := by
    have h1 : (n : ℝ) * (c * T ^ n) = 0 := by
      calc (n : ℝ) * (c * T ^ n) = (n : ℝ) * (c * (T ^ (n - 1) * T)) := by rw [hTn]
        _ = -(-(c * (n : ℝ) * T ^ (n - 1)) * T) := by ring
        _ = 0 := by rw [hderiv0, zero_mul, neg_zero]
    rwa [heval0, mul_one] at h1
  exact (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0) hn_zero

end Real

/-! ### Domain-authentic witnesses and non-concave sharpness counterexamples -/

namespace ConcaveOn

/-- Positive equality witness for the point-center concave moment inequality: `Real.concaveTent 1 2`
satisfies all hypotheses on `[0, 2)` with `a = 1`, attains exact equality, and has integral `1`. -/
theorem three_mul_integral_mul_sub_eq_witness_concaveTent :
    ConcaveOn ℝ (Ico 0 2) (Real.concaveTent 1 2) ∧
      Bornology.IsBounded ((Real.concaveTent 1 2) '' Ico 0 2) ∧
      (∀ x ∈ Ico 0 1, Real.concaveTent 1 2 x = x) ∧
      3 * 1 * ∫ x in (0 : ℝ)..2, (2 * x - Real.concaveTent 1 2 x) * Real.concaveTent 1 2 x =
        4 * (∫ x in (0 : ℝ)..2, Real.concaveTent 1 2 x) ^ 2 ∧
      ∫ x in (0 : ℝ)..2, Real.concaveTent 1 2 x = 1 := by
  have hconc := Real.concaveOn_concaveTent zero_lt_one one_lt_two
  have hbdd : Bornology.IsBounded ((Real.concaveTent 1 2) '' Ico 0 2) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).image
      (Real.continuous_concaveTent one_lt_two)).isBounded.subset (image_mono Ico_subset_Icc_self)
  have hid : ∀ x ∈ Ico 0 1, Real.concaveTent 1 2 x = x := fun _ hx ↦ Real.concaveTent_of_le hx.2.le
  refine ⟨hconc, hbdd, hid,
    (three_mul_integral_mul_sub_eq_iff hconc zero_lt_one one_le_two hbdd hid).mpr
      (Or.inr fun _ _ ↦ rfl), ?_⟩
  rw [Real.integral_concaveTent zero_lt_one one_le_two]; norm_num

/-- Strict inequality witness for the divisor-center concave moment inequality: the constant profile
`g ≡ 1` on `[0, 2)` at `n = 2` satisfies all hypotheses with strict inequality `2 < 8 / 3`. -/
theorem mul_integral_mul_pow_strict_witness_const :
    ConcaveOn ℝ (Ico 0 2) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (1 : ℝ) ^ (2 - 1) * ∫ x in (0 : ℝ)..2, x * (1 : ℝ) ^ (2 - 1) <
        ((2 : ℝ) / ((2 : ℝ) + 1)) * (∫ _ in (0 : ℝ)..2, (1 : ℝ) ^ (2 - 1)) ^ 2 := by
  refine ⟨concaveOn_const 1 (convex_Ico 0 2), ?_⟩
  simp only [Nat.reduceSub, pow_one, mul_one, one_mul, integral_id,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num

/-- Sharpness counterexample for the divisor-center concave moment inequality: dropping concavity
allows `g(x) = (2 * x - 1) ^ 2` on `[0, 1)` at `n = 2` to satisfy boundedness, nonnegativity, and
`g 0 = 1 > 0` while strictly violating the moment bound (`1 / 6 > 2 / 27`). -/
theorem exists_not_concaveOn_mul_integral_mul_pow_gt :
    ∃ g : ℝ → ℝ, Bornology.IsBounded (g '' Ico 0 1) ∧ (∀ x ∈ Ico 0 1, 0 ≤ g x) ∧
      0 < g 0 ∧ ¬ ConcaveOn ℝ (Ico 0 1) g ∧
      ((2 : ℝ) / ((2 : ℝ) + 1)) * (∫ x in (0 : ℝ)..1, g x ^ (2 - 1)) ^ 2 <
        g 0 ^ (2 - 1) * ∫ x in (0 : ℝ)..1, x * g x ^ (2 - 1) := by
  refine ⟨fun x ↦ (2 * x - 1) ^ 2, ?_, fun _ _ ↦ sq_nonneg _, by norm_num, ?_, ?_⟩
  · have hcont : Continuous fun x : ℝ ↦ (2 * x - 1) ^ 2 :=
      ((continuous_const.mul continuous_id').sub continuous_const).pow 2
    exact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcont).isBounded.subset
      (image_mono Ico_subset_Icc_self)
  · intro hconc
    have hmid := hconc.2 ⟨le_rfl, zero_lt_one⟩
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid; norm_num at hmid
  · have h2 : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    have h1 : IntervalIntegrable (fun x : ℝ ↦ 4 * x) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
    have hI0 : ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2 = 1 / 3 := by
      rw [show (fun x : ℝ ↦ (2 * x - 1) ^ 2) = fun x ↦ 4 * x ^ 2 - 4 * x + 1 from
          funext fun _ ↦ by ring,
        intervalIntegral.integral_add (h2.sub h1) intervalIntegrable_const,
        intervalIntegral.integral_sub h2 h1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id,
        intervalIntegral.integral_const]
      norm_num
    have hI1 : ∫ x in (0 : ℝ)..1, x * (2 * x - 1) ^ 2 = 1 / 6 := by
      rw [show (fun x : ℝ ↦ x * (2 * x - 1) ^ 2) = fun x ↦ 4 * x ^ 3 - 4 * x ^ 2 + x from
          funext fun _ ↦ by ring,
        intervalIntegral.integral_add (h3.sub h2) (continuous_id'.intervalIntegrable 0 1),
        intervalIntegral.integral_sub h3 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id]
      norm_num
    simp only [Nat.reduceSub, pow_one, mul_zero, zero_sub, even_two, Even.neg_pow, one_pow,
      one_mul, hI0, hI1]
    norm_num

/-- Sharpness counterexample for the point-center concave moment inequality: dropping concavity
allows `g(x) = if x < 1 then x else x - 1` on `[0, 2)` with `a = 1`, `b = 2` to satisfy boundedness
and `g x = x` on `[0, 1)` while strictly violating the moment bound (`5 > 4`). -/
theorem exists_not_concaveOn_three_mul_integral_mul_sub_gt :
    ∃ g : ℝ → ℝ, Bornology.IsBounded (g '' Ico 0 2) ∧ (∀ x ∈ Ico 0 1, g x = x) ∧
      ¬ ConcaveOn ℝ (Ico 0 2) g ∧
      4 * (∫ x in (0 : ℝ)..2, g x) ^ 2 < 3 * 1 * ∫ x in (0 : ℝ)..2, (2 * x - g x) * g x := by
  let g : ℝ → ℝ := fun x ↦ if x < 1 then x else x - 1
  refine ⟨g, ?_, fun x hx ↦ by simp only [g, hx.2, ↓reduceIte], ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [g, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg hx.1]; linarith
    · push Not at h; rw [abs_of_nonneg (by linarith)]; linarith [hx.2]
  · intro hconc
    have hmid := hconc.2
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) < 2)⟩
      ⟨(by norm_num : (0 : ℝ) ≤ 3 / 2), (by norm_num : (3 / 2 : ℝ) < 2)⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [g, smul_eq_mul] at hmid; norm_num at hmid
  · have hg1 : IntervalIntegrable g volume 0 1 := intervalIntegrable_of_eqOn_Ioo zero_le_one
      (continuous_id'.intervalIntegrable 0 1) fun x hx ↦ by simp only [g, hx.2, ↓reduceIte]
    have hg2 : IntervalIntegrable g volume 1 2 := intervalIntegrable_of_eqOn_Ioo one_le_two
      ((continuous_id'.sub (continuous_const (y := (1 : ℝ)))).intervalIntegrable 1 2)
      fun x hx ↦ by simp only [g, hx.1.not_gt, ↓reduceIte]; rfl
    have hq1 : IntervalIntegrable (fun x ↦ (2 * x - g x) * g x) volume 0 1 :=
      intervalIntegrable_of_eqOn_Ioo zero_le_one ((continuous_pow 2).intervalIntegrable 0 1)
        fun x hx ↦ by simp only [g, hx.2, ↓reduceIte]; ring
    have hq2 : IntervalIntegrable (fun x ↦ (2 * x - g x) * g x) volume 1 2 :=
      intervalIntegrable_of_eqOn_Ioo one_le_two
        (((continuous_pow 2).sub (continuous_const (y := (1 : ℝ)))).intervalIntegrable 1 2)
        fun x hx ↦ by
          change x ^ 2 - 1 = (2 * x - g x) * g x
          simp only [g, hx.1.not_gt, ↓reduceIte]; ring
    have hI0 : ∫ x in (0 : ℝ)..2, g x = 1 := by
      have h1 : ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, x :=
        intervalIntegral_congr_Ioo zero_le_one fun x hx ↦ by simp only [g, hx.2, ↓reduceIte]
      have h2 : ∫ x in (1 : ℝ)..2, g x = ∫ x in (1 : ℝ)..2, (x - 1) :=
        intervalIntegral_congr_Ioo one_le_two fun x hx ↦ by simp only [g, hx.1.not_gt, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2, h1, h2,
        intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 1 2)
          intervalIntegrable_const, integral_id, integral_id, intervalIntegral.integral_const]
      norm_num
    have hI1 : ∫ x in (0 : ℝ)..2, (2 * x - g x) * g x = 5 / 3 := by
      have h1 : ∫ x in (0 : ℝ)..1, (2 * x - g x) * g x = ∫ x in (0 : ℝ)..1, x ^ 2 :=
        intervalIntegral_congr_Ioo zero_le_one fun x hx ↦ by
          simp only [g, hx.2, ↓reduceIte]; ring
      have h2 : ∫ x in (1 : ℝ)..2, (2 * x - g x) * g x = ∫ x in (1 : ℝ)..2, (x ^ 2 - 1) :=
        intervalIntegral_congr_Ioo one_le_two fun x hx ↦ by
          simp only [g, hx.1.not_gt, ↓reduceIte]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals hq1 hq2, h1, h2,
        intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 1 2)
          intervalIntegrable_const, integral_pow, integral_pow, intervalIntegral.integral_const]
      norm_num
    rw [hI0, hI1]; norm_num

end ConcaveOn
