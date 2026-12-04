module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Upper Incomplete Gamma Functions and Shifted Laplace Integrals

This module develops the real upper incomplete Gamma function `Real.upperIncompleteGamma`
($\Gamma(s, x)$), its regularized form `Real.regularizedUpperGamma` ($Q(s, x)$), and its scaled
Laplace-tail form `Real.scaledUpperGamma` ($\Psi(s, y) = y^{-s}\Gamma(s, y)$) on top of
`TauCeti.lowerIncompleteGamma` and `TauCeti.regularizedGamma`.

## Main declarations

* `Real.upperIncompleteGamma`, `Real.regularizedUpperGamma`, `Real.scaledUpperGamma`:
  core definitions with untagged `_def` lemmas.
* `Real.integrableOn_rpow_mul_exp_neg_Ioi`, `Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos`,
  `Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero`: sharp integrability on $(x, \infty)$.
* `Real.upperIncompleteGamma_eq_integral`, `Real.lowerIncompleteGamma_add_upperIncompleteGamma`,
  `Real.upperIncompleteGamma_eq_gamma_sub`, `Real.regularizedGamma_add_regularizedUpperGamma`,
  `Real.regularizedUpperGamma_eq_one_sub`: integral form and complement relations.
* `Real.upperIncompleteGamma_nonneg`, `Real.upperIncompleteGamma_pos`,
  `Real.upperIncompleteGamma_pos_of_pos_right`, `Real.upperIncompleteGamma_of_nonpos`,
  `Real.upperIncompleteGamma_zero_right`, `Real.upperIncompleteGamma_le_gamma`,
  `Real.upperIncompleteGamma_lt_gamma`, `Real.regularizedUpperGamma_nonneg`,
  `Real.regularizedUpperGamma_pos`, `Real.regularizedUpperGamma_le_one`,
  `Real.regularizedUpperGamma_lt_one`, `Real.scaledUpperGamma_nonneg`,
  `Real.scaledUpperGamma_pos`: positivity, clamping, and range bounds.
* `Real.upperIncompleteGamma_one_left`, `Real.regularizedUpperGamma_one_left`,
  `Real.upperIncompleteGamma_add_one`, `Real.upperIncompleteGamma_add_one_of_pos_right`,
  `Real.regularizedUpperGamma_add_one`, `Real.upperIncompleteGamma_nat_add_one`,
  `Real.regularizedUpperGamma_natCast`: exponential evaluation, recurrences, and Erlang series.
* `Real.continuous_upperIncompleteGamma`, `Real.continuousOn_upperIncompleteGamma_Ioi`,
  `Real.continuous_regularizedUpperGamma`, `Real.hasDerivAt_upperIncompleteGamma`,
  `Real.deriv_upperIncompleteGamma`, `Real.hasDerivAt_regularizedUpperGamma`,
  `Real.deriv_regularizedUpperGamma`, `Real.antitone_upperIncompleteGamma`,
  `Real.antitone_regularizedUpperGamma`, `Real.strictAntiOn_upperIncompleteGamma`,
  `Real.strictAntiOn_upperIncompleteGamma_Ioi`, `Real.strictAntiOn_regularizedUpperGamma`,
  `Real.tendsto_upperIncompleteGamma_atTop`, `Real.tendsto_regularizedUpperGamma_atTop`:
  regularity, derivatives (for all $s \in \mathbb{R}$ when $x > 0$), antitonicity, and limits.
* `Real.integrableOn_rpow_mul_exp_neg_mul_Ioi`,
  `Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos`,
  `Real.integral_Ioi_rpow_mul_exp_neg_mul`, `Real.integral_Ioi_one_rpow_mul_exp_neg_mul`,
  `Real.integral_Ioi_zero_rpow_mul_exp_neg_mul`,
  `Real.integrableOn_one_add_rpow_mul_pow_exp_neg`,
  `Real.integral_Ioi_one_add_rpow_mul_pow_exp_neg`:
  scaled Laplace tail and shifted binomial integrals (Gradshteyn–Ryzhik 3.381.3).
* `Real.regularizedGamma_add_one_mul_lt`,
  `Real.regularizedGamma_add_one_mul_lt_of_exp_mul_le_one`,
  `Real.regularizedGamma_nat_succ_mul_lt`,
  `Real.regularizedGamma_nat_succ_mul_lt_of_mul_le_one`,
  `Real.strictAntiOn_regularizedGamma_nat_mul`,
  `Real.regularizedUpperGamma_add_one_mul_gt`,
  `Real.regularizedUpperGamma_nat_lt_succ_mul`,
  `Real.strictMonoOn_regularizedUpperGamma_nat_mul`: stepwise shape comparisons.
* `Real.upperIncompleteGamma_one_zero`, `Real.upperIncompleteGamma_one_one`,
  `Real.upperIncompleteGamma_two_one`, `Real.upperIncompleteGamma_one_one_lt_zero`,
  `Real.regularizedUpperGamma_one_zero`, `Real.scaledUpperGamma_one_one`,
  `Real.upperIncompleteGamma_zero_zero`, `Real.upperIncompleteGamma_zero_one_pos`,
  `Real.regularizedUpperGamma_zero_one`: concrete witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Core definitions -/

/-- The upper incomplete Gamma function
`Γ(s, x) = ∫ t in Set.Ioi (max x 0), t ^ (s - 1) * Real.exp (-t)`.
Convergent on `(x, ∞)` for every `s : ℝ` whenever `0 < x`, and satisfies
`TauCeti.lowerIncompleteGamma s x + upperIncompleteGamma s x = Real.Gamma s` for `0 < s`. -/
def upperIncompleteGamma (s x : ℝ) : ℝ :=
  ∫ t in Ioi (max x 0), t ^ (s - 1) * Real.exp (-t)

/-- Unfolding lemma for `Real.upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s x : ℝ) :
    upperIncompleteGamma s x = ∫ t in Ioi (max x 0), t ^ (s - 1) * Real.exp (-t) := by rfl

/-- The regularized upper incomplete Gamma function `Q(s, x) = Γ(s, x) / Γ(s)` for `0 < s`,
extended by `0` for `s ≤ 0`. -/
def regularizedUpperGamma (s x : ℝ) : ℝ :=
  if 0 < s then upperIncompleteGamma s x / Real.Gamma s else 0

/-- Unfolding lemma for `Real.regularizedUpperGamma`. -/
theorem regularizedUpperGamma_def (s x : ℝ) :
    regularizedUpperGamma s x = if 0 < s then upperIncompleteGamma s x / Real.Gamma s else 0 := by
  rfl

/-- The scaled upper incomplete Gamma function `Ψ(s, y) = y ^ (-s) * Γ(s, y)`.
For `0 < y` and all `s : ℝ`, `scaledUpperGamma s y` equals
`∫ t in Set.Ioi (1 : ℝ), t ^ (s - 1) * Real.exp (-(y * t))`. -/
def scaledUpperGamma (s y : ℝ) : ℝ :=
  y ^ (-s) * upperIncompleteGamma s y

/-- Unfolding lemma for `Real.scaledUpperGamma`. -/
theorem scaledUpperGamma_def (s y : ℝ) :
    scaledUpperGamma s y = y ^ (-s) * upperIncompleteGamma s y := by rfl

/-! ### Integrability, complement identities, and basic properties -/

private lemma continuousOn_rpow_mul_exp_neg (s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
  fun t ht ↦ ((continuousAt_rpow_const t (s - 1) (Or.inl (ne_of_gt ht))).mul
    (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt

private lemma integrableOn_rpow_mul_exp_neg_Ioi_zero {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
  (GammaIntegral_convergent hs).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

private lemma integral_rpow_mul_exp_neg_Ioi_zero {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) = Gamma s := by
  rw [Gamma_eq_integral hs]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- For every `s : ℝ` and every `0 < x`, `t ↦ t ^ (s - 1) * exp (-t)` is integrable on `(x, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi {s x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) := by
  let s' : ℝ := max s 1
  have hs' : 0 < s' := lt_of_lt_of_le zero_lt_one (le_max_right s 1)
  have htail : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi 1) := by
    refine ((integrableOn_rpow_mul_exp_neg_Ioi_zero hs').mono_set
      (Ioi_subset_Ioi zero_le_one)).mono'
      (((continuousOn_rpow_mul_exp_neg s).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (1 : ℝ) < t)
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le ht.le (sub_le_sub_right (le_max_left s 1) 1)) (exp_nonneg _)
  have hcomp : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Icc x 1) :=
    ((continuousOn_rpow_mul_exp_neg s).mono
      fun t (ht : t ∈ Icc x 1) ↦ hx.trans_le ht.1).integrableOn_Icc
  refine (hcomp.union htail).mono_set fun t (ht : x < t) ↦ ?_
  exact (le_or_gt t 1).elim (fun h ↦ Or.inl ⟨ht.le, h⟩) Or.inr

/-- For `0 < s` and `0 ≤ x`, `t ↦ t ^ (s - 1) * exp (-t)` is integrable on `(x, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi_of_pos {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) :=
  (integrableOn_rpow_mul_exp_neg_Ioi_zero hs).mono_set (Ioi_subset_Ioi hx)

/-- Converse integrability guard: for `s ≤ 0`, `t ^ (s - 1) * exp (-t)` is not integrable on
`(0, ∞)`. -/
theorem not_integrableOn_rpow_mul_exp_neg_Ioi_zero {s : ℝ} (hs : s ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi 0) := fun h ↦
  TauCeti.not_intervalIntegrable_rpow_mul_exp_neg (by linarith) zero_lt_one <|
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (h.mono_set Ioc_subset_Ioi_self)

/-- For `0 ≤ x` and arbitrary `s : ℝ`, `upperIncompleteGamma s x` is the tail integral over
`Set.Ioi x`. (When `x = 0` and `s ≤ 0`, both sides equal the Bochner default `0`.) -/
theorem upperIncompleteGamma_eq_integral {s x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma s x = ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t) := by
  rw [upperIncompleteGamma_def, max_eq_left hx]

/-- Outside the positive shape domain, `regularizedUpperGamma s x = 0`. -/
@[simp, grind =]
theorem regularizedUpperGamma_of_nonpos_left {s : ℝ} (hs : s ≤ 0) (x : ℝ) :
    regularizedUpperGamma s x = 0 := by
  rw [regularizedUpperGamma_def, ite_eq_right (not_lt.2 hs)]

/-- Inside the positive shape domain, `regularizedUpperGamma s x = Γ(s, x) / Γ(s)`. -/
theorem regularizedUpperGamma_of_pos_left {s : ℝ} (hs : 0 < s) (x : ℝ) :
    regularizedUpperGamma s x = upperIncompleteGamma s x / Gamma s := by
  rw [regularizedUpperGamma_def, ite_eq_left hs]

/-- When `s ≤ 0` and `x ≤ 0`, `upperIncompleteGamma s x = 0` by divergence at the origin. -/
theorem upperIncompleteGamma_eq_zero_of_nonpos {s x : ℝ} (hs : s ≤ 0) (hx : x ≤ 0) :
    upperIncompleteGamma s x = 0 := by
  rw [upperIncompleteGamma_def, max_eq_right hx]
  exact integral_undef (not_integrableOn_rpow_mul_exp_neg_Ioi_zero hs)

/-- For `0 < s` and `x ≤ 0`, `upperIncompleteGamma s x = Real.Gamma s`. -/
@[simp, grind =]
theorem upperIncompleteGamma_of_nonpos {s x : ℝ} (hs : 0 < s) (hx : x ≤ 0) :
    upperIncompleteGamma s x = Gamma s := by
  rw [upperIncompleteGamma_def, max_eq_right hx, integral_rpow_mul_exp_neg_Ioi_zero hs]

/-- For `0 < s`, `upperIncompleteGamma s 0 = Real.Gamma s`. -/
@[grind =]
theorem upperIncompleteGamma_zero_right {s : ℝ} (hs : 0 < s) :
    upperIncompleteGamma s 0 = Gamma s :=
  upperIncompleteGamma_of_nonpos hs le_rfl

/-- Complement identity: for `0 < s` and all `x : ℝ`, `γ(s, x) + Γ(s, x) = Γ(s)`. -/
theorem lowerIncompleteGamma_add_upperIncompleteGamma {s : ℝ} (hs : 0 < s) (x : ℝ) :
    TauCeti.lowerIncompleteGamma s x + upperIncompleteGamma s x = Gamma s := by
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right s hx, zero_add,
      upperIncompleteGamma_of_nonpos hs hx]
  · rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le, upperIncompleteGamma_eq_integral hx.le,
      intervalIntegral.integral_of_le hx.le, ← integral_rpow_mul_exp_neg_Ioi_zero hs]
    have hint := integrableOn_rpow_mul_exp_neg_Ioi_zero hs
    rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le))]

/-- Complement form: for `0 < s` and all `x : ℝ`, `Γ(s, x) = Γ(s) - γ(s, x)`. -/
theorem upperIncompleteGamma_eq_gamma_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    upperIncompleteGamma s x = Gamma s - TauCeti.lowerIncompleteGamma s x :=
  eq_sub_of_add_eq' (lowerIncompleteGamma_add_upperIncompleteGamma hs x)

/-- Regularized complement identity: for `0 < s` and all `x : ℝ`, `P(s, x) + Q(s, x) = 1`. -/
theorem regularizedGamma_add_regularizedUpperGamma {s : ℝ} (hs : 0 < s) (x : ℝ) :
    TauCeti.regularizedGamma s x + regularizedUpperGamma s x = 1 := by
  rw [TauCeti.regularizedGamma_eq_div, regularizedUpperGamma_of_pos_left hs, ← add_div,
    lowerIncompleteGamma_add_upperIncompleteGamma hs x, div_self (Gamma_pos_of_pos hs).ne']

/-- Regularized complement form: for `0 < s` and all `x : ℝ`, `Q(s, x) = 1 - P(s, x)`. -/
theorem regularizedUpperGamma_eq_one_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    regularizedUpperGamma s x = 1 - TauCeti.regularizedGamma s x :=
  eq_sub_of_add_eq' (regularizedGamma_add_regularizedUpperGamma hs x)

/-- For `0 < s` and `x ≤ 0`, `regularizedUpperGamma s x = 1`. -/
@[simp, grind =]
theorem regularizedUpperGamma_of_nonpos_right {s x : ℝ} (hs : 0 < s) (hx : x ≤ 0) :
    regularizedUpperGamma s x = 1 := by
  rw [regularizedUpperGamma_eq_one_sub hs,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right s hx, sub_zero]

/-- For `0 < s`, `regularizedUpperGamma s 0 = 1`. -/
@[grind =]
theorem regularizedUpperGamma_zero_right {s : ℝ} (hs : 0 < s) : regularizedUpperGamma s 0 = 1 :=
  regularizedUpperGamma_of_nonpos_right hs le_rfl

/-- `upperIncompleteGamma s x` is nonnegative for all `s, x : ℝ`. -/
theorem upperIncompleteGamma_nonneg (s x : ℝ) : 0 ≤ upperIncompleteGamma s x := by
  rw [upperIncompleteGamma_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (rpow_nonneg (lt_of_le_of_lt (le_max_right x 0) ht).le _) (exp_nonneg _)

/-- `upperIncompleteGamma s x` is strictly positive whenever `0 < x`, for EVERY real `s : ℝ`. -/
theorem upperIncompleteGamma_pos_of_pos_right {s x : ℝ} (hx : 0 < x) :
    0 < upperIncompleteGamma s x := by
  rw [upperIncompleteGamma_eq_integral hx.le]
  have hf : ∀ t ∈ Ioi x, 0 < t ^ (s - 1) * Real.exp (-t) := fun t ht ↦
    mul_pos (rpow_pos_of_pos (hx.trans ht) _) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_rpow_mul_exp_neg_Ioi hx)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf t ht).le
  · have hsup : Function.support (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) ∩ Ioi x = Ioi x :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- For `0 < s` and all `x : ℝ`, `upperIncompleteGamma s x` is strictly positive. -/
theorem upperIncompleteGamma_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < upperIncompleteGamma s x :=
  (le_or_gt x 0).elim
    (fun hx ↦ by rw [upperIncompleteGamma_of_nonpos hs hx]; exact Gamma_pos_of_pos hs)
    upperIncompleteGamma_pos_of_pos_right

/-- `regularizedUpperGamma s x` is nonnegative for all `s, x : ℝ`. -/
theorem regularizedUpperGamma_nonneg (s x : ℝ) : 0 ≤ regularizedUpperGamma s x := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedUpperGamma_of_nonpos_left hs]
  · rw [regularizedUpperGamma_of_pos_left hs]
    exact div_nonneg (upperIncompleteGamma_nonneg s x) (Gamma_pos_of_pos hs).le

/-- For `0 < s` and all `x : ℝ`, `regularizedUpperGamma s x` is strictly positive. -/
theorem regularizedUpperGamma_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < regularizedUpperGamma s x := by
  rw [regularizedUpperGamma_of_pos_left hs]
  exact div_pos (upperIncompleteGamma_pos hs x) (Gamma_pos_of_pos hs)

/-- For `0 < s` and all `x : ℝ`, `upperIncompleteGamma s x ≤ Real.Gamma s`. -/
theorem upperIncompleteGamma_le_gamma {s : ℝ} (hs : 0 < s) (x : ℝ) :
    upperIncompleteGamma s x ≤ Gamma s := by
  rw [upperIncompleteGamma_eq_gamma_sub hs]
  linarith [TauCeti.lowerIncompleteGamma_nonneg s x]

/-- For `0 < s` and `0 < x`, `upperIncompleteGamma s x < Real.Gamma s`. -/
theorem upperIncompleteGamma_lt_gamma {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    upperIncompleteGamma s x < Gamma s := by
  rw [upperIncompleteGamma_eq_gamma_sub hs]
  have hp := TauCeti.regularizedGamma_pos hs hx
  rw [TauCeti.regularizedGamma_eq_div] at hp
  linarith [(div_pos_iff_of_pos_right (Gamma_pos_of_pos hs)).1 hp]

/-- `regularizedUpperGamma s x ≤ 1` for all `s, x : ℝ`. -/
theorem regularizedUpperGamma_le_one (s x : ℝ) : regularizedUpperGamma s x ≤ 1 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedUpperGamma_of_nonpos_left hs]; exact zero_le_one
  · rw [regularizedUpperGamma_eq_one_sub hs]; linarith [TauCeti.regularizedGamma_nonneg s x]

/-- For `0 < s` and `0 < x`, `regularizedUpperGamma s x < 1`. -/
theorem regularizedUpperGamma_lt_one {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    regularizedUpperGamma s x < 1 := by
  rw [regularizedUpperGamma_eq_one_sub hs]; linarith [TauCeti.regularizedGamma_pos hs hx]

/-- For `0 ≤ y` and all `s : ℝ`, `scaledUpperGamma s y` is nonnegative. -/
theorem scaledUpperGamma_nonneg (s : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ scaledUpperGamma s y :=
  mul_nonneg (rpow_nonneg hy _) (upperIncompleteGamma_nonneg s y)

/-- For `0 < y` and EVERY `s : ℝ`, `scaledUpperGamma s y` is strictly positive. -/
theorem scaledUpperGamma_pos (s : ℝ) {y : ℝ} (hy : 0 < y) : 0 < scaledUpperGamma s y :=
  mul_pos (rpow_pos_of_pos hy _) (upperIncompleteGamma_pos_of_pos_right hy)

/-- For `0 < y` and all `s : ℝ`, `upperIncompleteGamma s y = y ^ s * scaledUpperGamma s y`. -/
theorem upperIncompleteGamma_eq_rpow_mul_scaledUpperGamma (s : ℝ) {y : ℝ} (hy : 0 < y) :
    upperIncompleteGamma s y = y ^ s * scaledUpperGamma s y := by
  rw [scaledUpperGamma_def, ← mul_assoc, ← rpow_add hy, add_neg_cancel, rpow_zero, one_mul]

/-! ### Closed-form special values, recurrences, and Erlang tail series -/

/-- For `0 ≤ x`, `upperIncompleteGamma 1 x = exp (-x)`. -/
@[simp, grind =]
theorem upperIncompleteGamma_one_left {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma 1 x = Real.exp (-x) := by
  rw [upperIncompleteGamma_eq_gamma_sub zero_lt_one, Gamma_one, TauCeti.lowerIncompleteGamma_one hx]
  ring

/-- For `0 ≤ x`, `regularizedUpperGamma 1 x = exp (-x)`. -/
@[simp, grind =]
theorem regularizedUpperGamma_one_left {x : ℝ} (hx : 0 ≤ x) :
    regularizedUpperGamma 1 x = Real.exp (-x) := by
  rw [regularizedUpperGamma_of_pos_left zero_lt_one, upperIncompleteGamma_one_left hx,
    Gamma_one, div_one]

/-- Recurrence for `0 < s` and `0 ≤ x`: `Γ(s + 1, x) = s * Γ(s, x) + x ^ s * exp (-x)`. -/
theorem upperIncompleteGamma_add_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    upperIncompleteGamma (s + 1) x = s * upperIncompleteGamma s x + x ^ s * Real.exp (-x) := by
  rw [upperIncompleteGamma_eq_gamma_sub (by linarith : 0 < s + 1),
    upperIncompleteGamma_eq_gamma_sub hs, Gamma_add_one hs.ne',
    TauCeti.lowerIncompleteGamma_add_one hs hx]
  ring

/-- Recurrence for arbitrary real `s : ℝ` and `0 < x`:
`Γ(s + 1, x) = s * Γ(s, x) + x ^ s * exp (-x)`. -/
theorem upperIncompleteGamma_add_one_of_pos_right (s : ℝ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (s + 1) x = s * upperIncompleteGamma s x + x ^ s * Real.exp (-x) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-t)) (Ioi x) := by
    simpa [add_sub_cancel_right] using integrableOn_rpow_mul_exp_neg_Ioi (s := s + 1) hx
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi hx
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -(u ^ s * Real.exp (-u)))
      (t ^ s * Real.exp (-t) - s * (t ^ (s - 1) * Real.exp (-t))) t := fun t ht ↦ by
    have h1 := hasDerivAt_rpow_const (p := s) (Or.inl (hx.trans_le ht).ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert (h1.mul h2).neg using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ -(u ^ s * Real.exp (-u))) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one
    simpa only [one_mul, neg_mul, neg_zero] using h0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul s)) htend
  rw [integral_sub hint1 (hint0.const_mul s), integral_const_mul, zero_sub, neg_neg] at hftc
  rw [upperIncompleteGamma_eq_integral hx.le, upperIncompleteGamma_eq_integral hx.le]
  have hshift : ∫ t in Ioi x, t ^ (s + 1 - 1) * Real.exp (-t) =
      ∫ t in Ioi x, t ^ s * Real.exp (-t) := by simp only [add_sub_cancel_right]
  rw [hshift]
  linarith

/-- Regularized recurrence for `0 < s` and `0 ≤ x`:
`Q(s + 1, x) = Q(s, x) + x ^ s * exp (-x) / Γ(s + 1)`. -/
theorem regularizedUpperGamma_add_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    regularizedUpperGamma (s + 1) x =
      regularizedUpperGamma s x + x ^ s * Real.exp (-x) / Gamma (s + 1) := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s + 1),
    regularizedUpperGamma_eq_one_sub hs, TauCeti.regularizedGamma_add_one hs hx]
  ring

/-- Regularized Erlang tail series: for `n ≠ 0` and `0 ≤ x`,
`Q(n, x) = exp (-x) * ∑ k ∈ Finset.range n, x ^ k / k!`. -/
theorem regularizedUpperGamma_natCast {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    regularizedUpperGamma n x =
      Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [regularizedUpperGamma_eq_one_sub hn_pos, TauCeti.regularizedGamma_natCast hn hx]
  ring

/-- Unnormalized Erlang tail series: for every `n : ℕ` and `0 ≤ x`,
`Γ(n + 1, x) = n! * exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / k!`. -/
theorem upperIncompleteGamma_nat_add_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (n + 1 : ℕ) x =
      (n.factorial : ℝ) * Real.exp (-x) *
        ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  have hreg := regularizedUpperGamma_natCast (Nat.succ_ne_zero n) hx
  rw [regularizedUpperGamma_of_pos_left hpos, Nat.cast_succ, Gamma_nat_eq_factorial] at hreg
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [div_eq_iff hfac] at hreg
  push_cast
  linarith

/-! ### Regularity, derivatives, strict antitonicity, and tail limits -/

/-- For `0 < s`, `upperIncompleteGamma s` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_upperIncompleteGamma {s : ℝ} (hs : 0 < s) :
    Continuous (upperIncompleteGamma s) := by
  rw [funext (upperIncompleteGamma_eq_gamma_sub hs)]
  exact continuous_const.sub (TauCeti.continuous_lowerIncompleteGamma s)

/-- `regularizedUpperGamma s` is continuous on all of `ℝ` for every `s : ℝ`. -/
@[fun_prop]
theorem continuous_regularizedUpperGamma (s : ℝ) : Continuous (regularizedUpperGamma s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [funext (regularizedUpperGamma_of_nonpos_left hs)]; exact continuous_const
  · rw [funext (regularizedUpperGamma_eq_one_sub hs)]
    exact continuous_const.sub (TauCeti.continuous_regularizedGamma s)

private lemma upperIncompleteGamma_sub_of_pos {s a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    upperIncompleteGamma s y =
      upperIncompleteGamma s a - ∫ t in a..y, t ^ (s - 1) * Real.exp (-t) := by
  rw [upperIncompleteGamma_eq_integral (ha.le.trans hay), upperIncompleteGamma_eq_integral ha.le,
    intervalIntegral.integral_of_le hay]
  have hint := integrableOn_rpow_mul_exp_neg_Ioi (s := s) ha
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hay))
  rw [Ioc_union_Ioi_eq_Ioi hay] at hu
  linarith

/-- For EVERY real `s : ℝ` (including `s ≤ 0`) and every `0 < x`, `upperIncompleteGamma s` is
differentiable at `x` with derivative `-(x ^ (s - 1) * exp (-x))`. -/
theorem hasDerivAt_upperIncompleteGamma (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (upperIncompleteGamma s) (-(x ^ (s - 1) * Real.exp (-x))) x := by
  let a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  have hcont := continuousOn_rpow_mul_exp_neg s
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume a x :=
    (hcont.mono (by rw [uIcc_of_le hax.le]; exact fun t ht ↦ ha.trans_le ht.1)).intervalIntegrable
  have hderiv : HasDerivAt (fun y : ℝ ↦ ∫ t in a..y, t ^ (s - 1) * Real.exp (-t))
      (x ^ (s - 1) * Real.exp (-x)) x :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      ((continuousAt_rpow_const x (s - 1) (Or.inl hx.ne')).mul
        (continuous_exp.comp continuous_neg).continuousAt)
  refine (hderiv.const_sub (upperIncompleteGamma s a)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hax] with y hy
  exact upperIncompleteGamma_sub_of_pos ha hy.le

/-- Derivative formula `deriv (upperIncompleteGamma s) x = -(x ^ (s - 1) * exp (-x))` for every
`s : ℝ` and `0 < x`. -/
theorem deriv_upperIncompleteGamma (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (upperIncompleteGamma s) x = -(x ^ (s - 1) * Real.exp (-x)) :=
  (hasDerivAt_upperIncompleteGamma s hx).deriv

/-- For every `s : ℝ` (including `s ≤ 0`), `upperIncompleteGamma s` is continuous on `(0, ∞)`. -/
theorem continuousOn_upperIncompleteGamma_Ioi (s : ℝ) :
    ContinuousOn (upperIncompleteGamma s) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_upperIncompleteGamma s hx).continuousAt.continuousWithinAt

/-- For `0 < s` and `0 < x`, `regularizedUpperGamma s` has derivative
`-(x ^ (s - 1) * exp (-x) / Gamma s)` at `x`. -/
theorem hasDerivAt_regularizedUpperGamma {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (regularizedUpperGamma s) (-(x ^ (s - 1) * Real.exp (-x) / Gamma s)) x := by
  rw [funext (regularizedUpperGamma_of_pos_left hs)]
  simpa only [neg_div] using (hasDerivAt_upperIncompleteGamma s hx).div_const (Gamma s)

/-- Derivative formula for `regularizedUpperGamma s` at `0 < x` when `0 < s`. -/
theorem deriv_regularizedUpperGamma {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    deriv (regularizedUpperGamma s) x = -(x ^ (s - 1) * Real.exp (-x) / Gamma s) :=
  (hasDerivAt_regularizedUpperGamma hs hx).deriv

/-- For `0 < s`, `upperIncompleteGamma s` is antitone on `ℝ`. -/
theorem antitone_upperIncompleteGamma {s : ℝ} (hs : 0 < s) : Antitone (upperIncompleteGamma s) :=
  fun u v huv ↦ by
    rw [upperIncompleteGamma_eq_gamma_sub hs u, upperIncompleteGamma_eq_gamma_sub hs v]
    linarith [TauCeti.lowerIncompleteGamma_monotone s huv]

/-- `regularizedUpperGamma s` is antitone on `ℝ` for every `s : ℝ`. -/
theorem antitone_regularizedUpperGamma (s : ℝ) : Antitone (regularizedUpperGamma s) := by
  rcases le_or_gt s 0 with hs | hs
  · intro u v _
    rw [regularizedUpperGamma_of_nonpos_left hs, regularizedUpperGamma_of_nonpos_left hs]
  · intro u v huv
    rw [regularizedUpperGamma_eq_one_sub hs u, regularizedUpperGamma_eq_one_sub hs v]
    linarith [TauCeti.regularizedGamma_monotone s huv]

/-- For `0 < s`, `upperIncompleteGamma s` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_upperIncompleteGamma {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (upperIncompleteGamma s) (Ici 0) := fun u hu v hv huv ↦ by
  rw [upperIncompleteGamma_eq_gamma_sub hs u, upperIncompleteGamma_eq_gamma_sub hs v]
  linarith [TauCeti.strictMonoOn_lowerIncompleteGamma hs hu hv huv]

/-- For EVERY real `s : ℝ` (including `s ≤ 0`), `upperIncompleteGamma s` is strictly antitone on
`(0, ∞)`. -/
theorem strictAntiOn_upperIncompleteGamma_Ioi (s : ℝ) :
    StrictAntiOn (upperIncompleteGamma s) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_upperIncompleteGamma_Ioi s) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_upperIncompleteGamma s hx]
  exact neg_lt_zero.2 (mul_pos (rpow_pos_of_pos hx _) (exp_pos _))

/-- For `0 < s`, `regularizedUpperGamma s` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_regularizedUpperGamma {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (regularizedUpperGamma s) (Ici 0) := fun u hu v hv huv ↦ by
  rw [regularizedUpperGamma_eq_one_sub hs u, regularizedUpperGamma_eq_one_sub hs v]
  linarith [TauCeti.strictMonoOn_regularizedGamma hs hu hv huv]

/-- Tail limit at `+∞`: for EVERY real `s : ℝ`, `upperIncompleteGamma s x → 0` as `x → ∞`. -/
theorem tendsto_upperIncompleteGamma_atTop (s : ℝ) :
    Tendsto (upperIncompleteGamma s) atTop (𝓝 0) := by
  have htend : Tendsto (fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, t ^ (s - 1) * Real.exp (-t))
      atTop (𝓝 (upperIncompleteGamma s 1)) := by
    rw [upperIncompleteGamma_eq_integral zero_le_one]
    exact intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one) tendsto_id
  have hsub : Tendsto
      (fun x : ℝ ↦ upperIncompleteGamma s 1 - ∫ t in (1 : ℝ)..x, t ^ (s - 1) * Real.exp (-t))
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := upperIncompleteGamma s 1)).sub htend
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (upperIncompleteGamma_sub_of_pos zero_lt_one hx).symm

/-- Tail limit at `+∞`: for every real `s : ℝ`, `regularizedUpperGamma s x → 0` as `x → ∞`. -/
theorem tendsto_regularizedUpperGamma_atTop (s : ℝ) :
    Tendsto (regularizedUpperGamma s) atTop (𝓝 0) := by
  rcases le_or_gt s 0 with hs | hs
  · exact tendsto_const_nhds.congr (fun x ↦ (regularizedUpperGamma_of_nonpos_left hs x).symm)
  · rw [funext (regularizedUpperGamma_of_pos_left hs)]
    simpa only [zero_div] using (tendsto_upperIncompleteGamma_atTop s).div_const (Gamma s)

/-! ### Scaled Laplace tail and shifted binomial integrals -/

private lemma scaled_integrand_eq {s c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    c ^ (1 - s) * ((c * t) ^ (s - 1) * Real.exp (-(c * t))) =
      t ^ (s - 1) * Real.exp (-(c * t)) := by
  rw [mul_rpow hc.le ht.le, ← mul_assoc, ← mul_assoc, ← rpow_add hc,
    show (1 - s) + (s - 1) = 0 by ring, rpow_zero, one_mul]

/-- For every `s : ℝ`, `0 < c`, and `0 < a`, `t ^ (s - 1) * exp (-(c * t))` is integrable on
`(a, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {s c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(c * t))) (Ioi a) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ (c * t) ^ (s - 1) * Real.exp (-(c * t))) (Ioi a) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) a hc).2
      (integrableOn_rpow_mul_exp_neg_Ioi (mul_pos hc ha))
  exact IntegrableOn.congr_fun (Integrable.const_mul hcomp (c ^ (1 - s)))
    (fun t (ht : a < t) ↦ scaled_integrand_eq hc (ha.trans ht)) measurableSet_Ioi

/-- For `0 < s`, `0 < c`, and `0 ≤ a`, `t ^ (s - 1) * exp (-(c * t))` is integrable on
`(a, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos {s c a : ℝ} (hs : 0 < s) (hc : 0 < c)
    (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(c * t))) (Ioi a) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ (c * t) ^ (s - 1) * Real.exp (-(c * t))) (Ioi a) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) a hc).2
      (integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs (mul_nonneg hc.le ha))
  exact IntegrableOn.congr_fun (Integrable.const_mul hcomp (c ^ (1 - s)))
    (fun t (ht : a < t) ↦ scaled_integrand_eq hc (ha.trans_lt ht)) measurableSet_Ioi

/-- Scaled Laplace tail integral (Gradshteyn–Ryzhik 3.381.3): for every `s : ℝ`, `0 < c`, and
`0 ≤ a`,
`∫ t in Set.Ioi a, t ^ (s - 1) * exp (-(c * t)) = c ^ (-s) * upperIncompleteGamma s (c * a)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul (s : ℝ) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ t in Ioi a, t ^ (s - 1) * Real.exp (-(c * t)) =
      c ^ (-s) * upperIncompleteGamma s (c * a) := by
  have hcongr : ∫ t in Ioi a, t ^ (s - 1) * Real.exp (-(c * t)) =
      ∫ t in Ioi a, c ^ (1 - s) * ((c * t) ^ (s - 1) * Real.exp (-(c * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦
      (scaled_integrand_eq hc (ha.trans_lt ht)).symm
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) a hc,
    smul_eq_mul, ← mul_assoc, ← upperIncompleteGamma_eq_integral (mul_nonneg hc.le ha)]
  congr 1
  rw [← rpow_neg_one c, ← rpow_add hc]
  congr 1
  ring

/-- Scaled upper incomplete Gamma integral: for every `s : ℝ` and `0 < c`,
`∫ t in Set.Ioi (1 : ℝ), t ^ (s - 1) * exp (-(c * t)) = scaledUpperGamma s c`. -/
theorem integral_Ioi_one_rpow_mul_exp_neg_mul (s : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (1 : ℝ), t ^ (s - 1) * Real.exp (-(c * t)) = scaledUpperGamma s c := by
  rw [integral_Ioi_rpow_mul_exp_neg_mul s hc zero_le_one, mul_one, scaledUpperGamma_def]

/-- Classical Laplace transform of a power: for `0 < s` and `0 < c`,
`∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * exp (-(c * t)) = c ^ (-s) * Real.Gamma s`. -/
theorem integral_Ioi_zero_rpow_mul_exp_neg_mul {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(c * t)) = c ^ (-s) * Gamma s := by
  rw [integral_Ioi_rpow_mul_exp_neg_mul s hc le_rfl, mul_zero, upperIncompleteGamma_zero_right hs]

private lemma indicator_Ioi_zero_comp_add_one (g : ℝ → ℝ) :
    (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ g (x + 1)) =
      fun x : ℝ ↦ (Ioi (1 : ℝ)).indicator g (x + 1) := by
  ext x
  by_cases hx : (0 : ℝ) < x
  · have hx1 : (1 : ℝ) < x + 1 := by linarith
    rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 hx1)]
  · have hx1 : ¬ (1 : ℝ) < x + 1 := by linarith
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show x + 1 ∉ Ioi (1 : ℝ) from hx1)]

private lemma integrableOn_Ioi_comp_add_one_iff (g : ℝ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ g (x + 1)) (Ioi 0) ↔ IntegrableOn g (Ioi 1) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_one]
  exact (measurePreserving_add_right volume (1 : ℝ)).integrable_comp_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (g := (Ioi (1 : ℝ)).indicator g)

private lemma integral_Ioi_comp_add_one (g : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), g (x + 1) = ∫ t in Ioi (1 : ℝ), g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_one]
  exact integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator g) 1

private lemma shifted_kernel_eq_sum (n : ℕ) (α c t : ℝ) (ht : 0 < t) :
    t ^ α * (t - 1) ^ n * Real.exp (-(c * (t - 1))) =
      Real.exp c * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) *
          (t ^ (α + (k : ℝ) + 1 - 1) * Real.exp (-(c * t))) := by
  have hexp : Real.exp (-(c * (t - 1))) = Real.exp c * Real.exp (-(c * t)) := by
    rw [← exp_add]; congr 1; ring
  have hpow : (t - 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), t ^ k * (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
    simpa [sub_eq_add_neg] using add_pow t (-1 : ℝ) n
  rw [hexp, hpow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrpow : t ^ (α + (k : ℝ) + 1 - 1) = t ^ α * t ^ k := by
    rw [add_sub_cancel_right, rpow_add ht, rpow_natCast]
  rw [hrpow]
  ring

/-- Integrability of `(1 + x) ^ α * x ^ n * exp (-(c * x))` on `(0, ∞)` for every `n : ℕ`,
`α : ℝ`, and `0 < c`. -/
theorem integrableOn_one_add_rpow_mul_pow_exp_neg (n : ℕ) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ α * x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ t ^ α * (t - 1) ^ n * Real.exp (-(c * (t - 1)))
  have hcongr : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ α * x ^ n * Real.exp (-(c * x))) (Ioi 0) ↔
      IntegrableOn (fun x : ℝ ↦ g (x + 1)) (Ioi 0) :=
    integrableOn_congr_fun (fun x _ ↦ by dsimp [g]; rw [add_sub_cancel_right, add_comm 1 x])
      measurableSet_Ioi
  rw [hcongr, integrableOn_Ioi_comp_add_one_iff]
  have hsum : IntegrableOn
      (fun t : ℝ ↦ Real.exp c * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) *
          (t ^ (α + (k : ℝ) + 1 - 1) * Real.exp (-(c * t)))) (Ioi 1) := by
    refine Integrable.const_mul ?_ (Real.exp c)
    exact integrable_finsetSum _ fun k _ ↦
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α + (k : ℝ) + 1) hc zero_lt_one).const_mul _
  exact hsum.congr_fun (fun t ht ↦ (shifted_kernel_eq_sum n α c t (zero_lt_one.trans ht)).symm)
    measurableSet_Ioi

/-- Shifted binomial Laplace integral (Gradshteyn–Ryzhik 3.381.3): for every `n : ℕ`, `α : ℝ`,
and `0 < c`,
`∫ x in Set.Ioi 0, (1 + x) ^ α * x ^ n * exp (-(c * x)) =`
`exp c * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ (n - k) * Ψ(α + k + 1, c)`. -/
theorem integral_Ioi_one_add_rpow_mul_pow_exp_neg (n : ℕ) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ α * x ^ n * Real.exp (-(c * x)) =
      Real.exp c * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * scaledUpperGamma (α + k + 1) c := by
  let g : ℝ → ℝ := fun t ↦ t ^ α * (t - 1) ^ n * Real.exp (-(c * (t - 1)))
  have h1 : ∫ x in Ioi (0 : ℝ), (1 + x) ^ α * x ^ n * Real.exp (-(c * x)) =
      ∫ x in Ioi (0 : ℝ), g (x + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp [g]; rw [add_sub_cancel_right, add_comm 1 x]
  rw [h1, integral_Ioi_comp_add_one g]
  have h2 : ∫ t in Ioi (1 : ℝ), g t =
      ∫ t in Ioi (1 : ℝ), Real.exp c * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) *
          (t ^ (α + (k : ℝ) + 1 - 1) * Real.exp (-(c * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      shifted_kernel_eq_sum n α c t (zero_lt_one.trans ht)
  rw [h2, integral_const_mul]
  congr 1
  have hsum := integral_finsetSum (Finset.range (n + 1))
    (f := fun k t ↦ (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) *
      (t ^ (α + (k : ℝ) + 1 - 1) * Real.exp (-(c * t))))
    (μ := volume.restrict (Ioi (1 : ℝ))) fun k _ ↦
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (s := α + (k : ℝ) + 1) hc zero_lt_one).const_mul _
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_one_rpow_mul_exp_neg_mul (α + (k : ℝ) + 1) hc]

/-! ### Stepwise shape-parameter comparisons -/

private lemma one_add_one_div_rpow_lt_exp_one {s : ℝ} (hs : 0 < s) :
    (1 + 1 / s) ^ s < Real.exp 1 := by
  calc
    (1 + 1 / s) ^ s < (Real.exp (1 / s)) ^ s :=
      rpow_lt_rpow (by positivity) (by linarith [add_one_lt_exp (one_div_pos.2 hs).ne']) hs
    _ = Real.exp ((1 / s) * s) := (exp_mul _ _).symm
    _ = Real.exp 1 := by rw [one_div_mul_cancel hs.ne']

/-- Stepwise decrease of scaled regularized lower Gamma integrals for arbitrary real shape `s > 0`:
if `0 < s`, `0 < u`, and `(1 + 1 / s) ^ s * u ≤ 1`, then
`P(s + 1, (s + 1) * u) < P(s, s * u)`. -/
theorem regularizedGamma_add_one_mul_lt {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hle : (1 + 1 / s) ^ s * u ≤ 1) :
    TauCeti.regularizedGamma (s + 1) ((s + 1) * u) < TauCeti.regularizedGamma s (s * u) := by
  have hsu : 0 < s * u := mul_pos hs hu
  have hs1u : 0 < (s + 1) * u := mul_pos (by linarith) hu
  have hG : 0 < Gamma s := Gamma_pos_of_pos hs
  rw [TauCeti.regularizedGamma_add_one hs hs1u.le, TauCeti.regularizedGamma_eq_div,
    TauCeti.regularizedGamma_eq_div, Gamma_add_one hs.ne', ← sub_neg]
  have hsplit :
      TauCeti.lowerIncompleteGamma s ((s + 1) * u) / Gamma s -
          ((s + 1) * u) ^ s * Real.exp (-((s + 1) * u)) / (s * Gamma s) -
        TauCeti.lowerIncompleteGamma s (s * u) / Gamma s =
      (s * (TauCeti.lowerIncompleteGamma s ((s + 1) * u) -
          TauCeti.lowerIncompleteGamma s (s * u)) -
        ((s + 1) * u) ^ s * Real.exp (-((s + 1) * u))) / (s * Gamma s) := by
    field_simp [hs.ne', hG.ne']; ring
  rw [hsplit]
  refine div_neg_of_neg_of_pos ?_ (mul_pos hs hG)
  have hdiff :
      TauCeti.lowerIncompleteGamma s ((s + 1) * u) - TauCeti.lowerIncompleteGamma s (s * u) =
        ∫ t in (s * u)..((s + 1) * u), t ^ (s - 1) * Real.exp (-t) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hs1u.le,
      TauCeti.lowerIncompleteGamma_eq_integral hsu.le]
    exact intervalIntegral.integral_interval_sub_left
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 _)
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 _)
  rw [hdiff]
  have hmono :
      ∫ t in (s * u)..((s + 1) * u), t ^ (s - 1) * Real.exp (-t) ≤
        ∫ t in (s * u)..((s + 1) * u), t ^ (s - 1) * Real.exp (-(s * u)) :=
    intervalIntegral.integral_mono_on (by linarith)
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) _ _)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _) fun t ht ↦
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ht.1)) (rpow_nonneg (hsu.le.trans ht.1) _)
  rw [intervalIntegral.integral_mul_const,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)), sub_add_cancel] at hmono
  have hstep : s * ∫ t in (s * u)..((s + 1) * u), t ^ (s - 1) * Real.exp (-t) ≤
      (((s + 1) * u) ^ s - (s * u) ^ s) * Real.exp (-(s * u)) :=
    (mul_le_mul_of_nonneg_left hmono hs.le).trans_eq (by field_simp [hs.ne'])
  have hexp : Real.exp (-((s + 1) * u)) = Real.exp (-(s * u)) * Real.exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have hpow_fac : ((s + 1) * u) ^ s = (s * u) ^ s * (1 + 1 / s) ^ s := by
    rw [← mul_rpow hsu.le (by positivity : (0 : ℝ) ≤ 1 + 1 / s)]; congr 1; field_simp [hs.ne']
  have hpow_le : ((s + 1) * u) ^ s * u ≤ (s * u) ^ s := by
    calc ((s + 1) * u) ^ s * u = (s * u) ^ s * ((1 + 1 / s) ^ s * u) := by rw [hpow_fac]; ring
      _ ≤ (s * u) ^ s * 1 := mul_le_mul_of_nonneg_left hle (rpow_nonneg hsu.le _)
      _ = (s * u) ^ s := mul_one _
  have hstrict :
      (((s + 1) * u) ^ s * (1 - Real.exp (-u)) - (s * u) ^ s) * Real.exp (-(s * u)) <
        (((s + 1) * u) ^ s * u - (s * u) ^ s) * Real.exp (-(s * u)) :=
    mul_lt_mul_of_pos_right
      (sub_lt_sub_right (mul_lt_mul_of_pos_left
        (by linarith [add_one_lt_exp (neg_ne_zero.2 hu.ne')]) (rpow_pos_of_pos hs1u s)) _)
      (exp_pos _)
  have hnonpos : (((s + 1) * u) ^ s * u - (s * u) ^ s) * Real.exp (-(s * u)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hpow_le) (exp_nonneg _)
  have hrew :
      (((s + 1) * u) ^ s - (s * u) ^ s) * Real.exp (-(s * u)) -
          ((s + 1) * u) ^ s * Real.exp (-((s + 1) * u)) =
        (((s + 1) * u) ^ s * (1 - Real.exp (-u)) - (s * u) ^ s) * Real.exp (-(s * u)) := by
    rw [hexp]; ring
  linarith

/-- Uniform-in-shape stepwise decrease under `exp 1 * u ≤ 1`: for every `0 < s` and `0 < u` with
`Real.exp 1 * u ≤ 1`, `P(s + 1, (s + 1) * u) < P(s, s * u)`. -/
theorem regularizedGamma_add_one_mul_lt_of_exp_mul_le_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hle : Real.exp 1 * u ≤ 1) :
    TauCeti.regularizedGamma (s + 1) ((s + 1) * u) < TauCeti.regularizedGamma s (s * u) :=
  regularizedGamma_add_one_mul_lt hs hu
    ((mul_le_mul_of_nonneg_right (one_add_one_div_rpow_lt_exp_one hs).le hu.le).trans hle)

/-- Stepwise integer-shape comparison for `TauCeti.regularizedGamma`: for `1 ≤ n`, `0 < u`, and
`(1 + 1 / n) ^ n * u ≤ 1`, `P(n + 1, (n + 1) * u) < P(n, n * u)`. -/
theorem regularizedGamma_nat_succ_mul_lt {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    (hle : (1 + 1 / (n : ℝ)) ^ n * u ≤ 1) :
    TauCeti.regularizedGamma (n + 1 : ℕ) ((n + 1 : ℕ) * u) <
      TauCeti.regularizedGamma n (n * u) := by
  simpa only [Nat.cast_succ] using
    regularizedGamma_add_one_mul_lt (Nat.cast_pos.2 hn) hu (by rwa [rpow_natCast])

/-- Corollary under the coarser threshold `(n + 1 : ℝ) * u ≤ 1`. -/
theorem regularizedGamma_nat_succ_mul_lt_of_mul_le_one {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    (hle : ((n : ℝ) + 1) * u ≤ 1) :
    TauCeti.regularizedGamma (n + 1 : ℕ) ((n + 1 : ℕ) * u) <
      TauCeti.regularizedGamma n (n * u) := by
  refine regularizedGamma_nat_succ_mul_lt hn hu ?_
  have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ (n : ℝ) + 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have hlt : (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 := by
        simpa only [rpow_natCast] using one_add_one_div_rpow_lt_exp_one (Nat.cast_pos.2 hn)
      have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn2
      linarith [exp_one_lt_d9]
  exact (mul_le_mul_of_nonneg_right hpow hu.le).trans hle

/-- In the regime `0 < u` and `Real.exp 1 * u ≤ 1`, `n ↦ TauCeti.regularizedGamma n (n * u)` is
strictly decreasing on `Set.Ici 1`. -/
theorem strictAntiOn_regularizedGamma_nat_mul {u : ℝ} (hu : 0 < u) (hle : Real.exp 1 * u ≤ 1) :
    StrictAntiOn (fun n : ℕ ↦ TauCeti.regularizedGamma n (n * u)) (Ici 1) := by
  intro m hm n _ hmn
  induction hmn with
  | refl =>
    simpa only [Nat.cast_succ] using
      regularizedGamma_add_one_mul_lt_of_exp_mul_le_one (Nat.cast_pos.2 hm) hu hle
  | @step k hmk ih =>
    have hstep : TauCeti.regularizedGamma (k + 1 : ℕ) ((k + 1 : ℕ) * u) <
        TauCeti.regularizedGamma k (k * u) := by
      simpa only [Nat.cast_succ] using regularizedGamma_add_one_mul_lt_of_exp_mul_le_one
        (Nat.cast_pos.2 (hm.trans (Nat.le_of_succ_le hmk))) hu hle
    exact hstep.trans (ih (hm.trans (Nat.le_of_succ_le hmk)))

/-- Dual stepwise increase for `regularizedUpperGamma`: if `0 < s`, `0 < u`, and
`(1 + 1 / s) ^ s * u ≤ 1`, then `Q(s, s * u) < Q(s + 1, (s + 1) * u)`. -/
theorem regularizedUpperGamma_add_one_mul_gt {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hle : (1 + 1 / s) ^ s * u ≤ 1) :
    regularizedUpperGamma s (s * u) < regularizedUpperGamma (s + 1) ((s + 1) * u) := by
  rw [regularizedUpperGamma_eq_one_sub hs,
    regularizedUpperGamma_eq_one_sub (by linarith : 0 < s + 1)]
  linarith [regularizedGamma_add_one_mul_lt hs hu hle]

/-- Dual stepwise integer-shape increase for `regularizedUpperGamma`: for `1 ≤ n`, `0 < u`, and
`(1 + 1 / n) ^ n * u ≤ 1`, `Q(n, n * u) < Q(n + 1, (n + 1) * u)`. -/
theorem regularizedUpperGamma_nat_lt_succ_mul {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    (hle : (1 + 1 / (n : ℝ)) ^ n * u ≤ 1) :
    regularizedUpperGamma n (n * u) <
      regularizedUpperGamma (n + 1 : ℕ) ((n + 1 : ℕ) * u) := by
  rw [regularizedUpperGamma_eq_one_sub (Nat.cast_pos.2 hn),
    regularizedUpperGamma_eq_one_sub (Nat.cast_pos.2 (Nat.succ_pos n))]
  linarith [regularizedGamma_nat_succ_mul_lt hn hu hle]

/-- In the regime `0 < u` and `Real.exp 1 * u ≤ 1`, `n ↦ Real.regularizedUpperGamma n (n * u)` is
strictly increasing on `Set.Ici 1`. -/
theorem strictMonoOn_regularizedUpperGamma_nat_mul {u : ℝ} (hu : 0 < u)
    (hle : Real.exp 1 * u ≤ 1) :
    StrictMonoOn (fun n : ℕ ↦ regularizedUpperGamma n (n * u)) (Ici 1) := by
  intro m hm n hn hmn
  dsimp only
  rw [regularizedUpperGamma_eq_one_sub (Nat.cast_pos.2 hm),
    regularizedUpperGamma_eq_one_sub (Nat.cast_pos.2 hn)]
  linarith [strictAntiOn_regularizedGamma_nat_mul hu hle hm hn hmn]

/-! ### Concrete evaluation and non-vacuity witnesses -/

/-- Concrete evaluation `upperIncompleteGamma 1 0 = 1`. -/
theorem upperIncompleteGamma_one_zero : upperIncompleteGamma 1 0 = 1 := by
  rw [upperIncompleteGamma_one_left le_rfl, neg_zero, exp_zero]

/-- Concrete evaluation `upperIncompleteGamma 1 1 = exp (-1)`. -/
theorem upperIncompleteGamma_one_one : upperIncompleteGamma 1 1 = Real.exp (-1) :=
  upperIncompleteGamma_one_left zero_le_one

/-- Concrete evaluation `upperIncompleteGamma 2 1 = 2 * exp (-1)`. -/
theorem upperIncompleteGamma_two_one : upperIncompleteGamma 2 1 = 2 * Real.exp (-1) := by
  have h := upperIncompleteGamma_add_one zero_lt_one zero_le_one
  norm_num [upperIncompleteGamma_one_one] at h
  linarith

/-- Strict antitonicity witness: `upperIncompleteGamma 1 1 < upperIncompleteGamma 1 0`. -/
theorem upperIncompleteGamma_one_one_lt_zero :
    upperIncompleteGamma 1 1 < upperIncompleteGamma 1 0 :=
  strictAntiOn_upperIncompleteGamma zero_lt_one (mem_Ici.2 le_rfl)
    (mem_Ici.2 zero_le_one) zero_lt_one

/-- Concrete evaluation `regularizedUpperGamma 1 0 = 1`. -/
theorem regularizedUpperGamma_one_zero : regularizedUpperGamma 1 0 = 1 :=
  regularizedUpperGamma_zero_right zero_lt_one

/-- Concrete evaluation `scaledUpperGamma 1 1 = exp (-1)`. -/
theorem scaledUpperGamma_one_one : scaledUpperGamma 1 1 = Real.exp (-1) := by
  rw [scaledUpperGamma_def, one_rpow, one_mul, upperIncompleteGamma_one_one]

/-- Boundary non-integrability witness: `upperIncompleteGamma 0 0 = 0`. -/
theorem upperIncompleteGamma_zero_zero : upperIncompleteGamma 0 0 = 0 :=
  upperIncompleteGamma_eq_zero_of_nonpos le_rfl le_rfl

/-- Non-positive-shape positivity witness: `0 < upperIncompleteGamma 0 1` (`E₁(1)`). -/
theorem upperIncompleteGamma_zero_one_pos : 0 < upperIncompleteGamma 0 1 :=
  upperIncompleteGamma_pos_of_pos_right zero_lt_one

/-- Non-positive-shape clamping witness: `regularizedUpperGamma 0 1 = 0`. -/
theorem regularizedUpperGamma_zero_one : regularizedUpperGamma 0 1 = 0 :=
  regularizedUpperGamma_of_nonpos_left le_rfl 1

end Real

end
