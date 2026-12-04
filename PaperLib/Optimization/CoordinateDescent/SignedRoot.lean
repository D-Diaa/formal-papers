module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signed Exponential Coordinate Slices and Quadratic-Root Scaling

Exact one-dimensional calculus, strict convexity, and closed-form quadratic-root global
minimization for signed exponential coordinate slices
`t ↦ a * Real.exp (-t) + b * Real.exp t + p * t` arising in coordinate descent for composite
exponential objectives, Sinkhorn-type scaling with opposing-sign linear couplings, and
quadratic-root dual updates.

## Main declarations

* `Optimization.signedExpSlice`: the one-dimensional signed exponential slice
  `signedExpSlice a b p t = a * Real.exp (-t) + b * Real.exp t + p * t`, with unfolding theorem
  `Optimization.signedExpSlice_def` and evaluation lemmas `Optimization.signedExpSlice_zero`,
  `Optimization.signedExpSlice_zero_zero_zero`, and `Optimization.signedExpSlice_neg`.
* `Optimization.signedExpRoot`: the positive quadratic root
  `(p + √(p ^ 2 + 4 * a * b)) / (2 * a)`, with unfolding theorem `Optimization.signedExpRoot_def`,
  boundary specialization `Optimization.signedExpRoot_zero_mid`, positivity
  `Optimization.signedExpRoot_pos`, quadratic identity `Optimization.sq_signedExpRoot`, exact
  rational-root equation `Optimization.mul_signedExpRoot_sub_div_eq`, and uniqueness of the
  positive solution `Optimization.eq_signedExpRoot_of_pos_of_eq`.
* `Optimization.hasDerivAt_signedExpSlice`, `Optimization.deriv_signedExpSlice`,
  `Optimization.convexOn_signedExpSlice`, `Optimization.strictConvexOn_signedExpSlice`:
  exact derivative and global convexity and strict convexity of `Optimization.signedExpSlice`.
* `Optimization.signedExpMinimizer`: the log-root global minimizer
  `-Real.log (signedExpRoot a b p)`, together with `Optimization.exp_neg_signedExpMinimizer`,
  `Optimization.exp_signedExpMinimizer`, `Optimization.deriv_signedExpSlice_signedExpMinimizer`,
  `Optimization.isMinOn_signedExpSlice_signedExpMinimizer`,
  `Optimization.eq_signedExpMinimizer_of_le`, and `Optimization.isMinOn_univ_signedExpSlice_iff`.
* `Optimization.signedExpRoot_two_three_one`,
  `Optimization.isMinOn_signedExpSlice_two_three_one`,
  `Optimization.not_exists_pos_root_zero_one_one`,
  `Optimization.not_exists_isMinOn_signedExpSlice_zero_one_one`,
  `Optimization.not_exists_isMinOn_signedExpSlice_one_zero_zero`:
  explicit rational minimizer witness and hypothesis-sharpness counterexamples.
-/

@[expose] public section

namespace Optimization

/-! ### Signed exponential coordinate slices -/

/-- One-dimensional signed exponential coordinate slice
`t ↦ a * Real.exp (-t) + b * Real.exp t + p * t`. -/
noncomputable def signedExpSlice (a b p t : ℝ) : ℝ :=
  a * Real.exp (-t) + b * Real.exp t + p * t

/-- Unfolding identity for `Optimization.signedExpSlice`. -/
theorem signedExpSlice_def (a b p t : ℝ) :
    signedExpSlice a b p t = a * Real.exp (-t) + b * Real.exp t + p * t := rfl

/-- Functional unfolding identity for `Optimization.signedExpSlice`. -/
theorem signedExpSlice_eq_fun (a b p : ℝ) :
    signedExpSlice a b p = fun t ↦ a * Real.exp (-t) + b * Real.exp t + p * t := rfl

@[simp, grind =]
theorem signedExpSlice_zero (a b p : ℝ) :
    signedExpSlice a b p 0 = a + b := by
  simp [signedExpSlice_def]

@[simp, grind =]
theorem signedExpSlice_zero_zero_zero (t : ℝ) :
    signedExpSlice 0 0 0 t = 0 := by
  simp [signedExpSlice_def]

/-- Sign-reversal symmetry of `Optimization.signedExpSlice` under `t ↦ -t`. -/
theorem signedExpSlice_neg (a b p t : ℝ) :
    signedExpSlice a b p (-t) = signedExpSlice b a (-p) t := by
  simp only [signedExpSlice_def, neg_neg]
  ring

/-! ### Positive quadratic root and algebraic characterization -/

/-- Positive quadratic root `(p + √(p ^ 2 + 4 * a * b)) / (2 * a)` solving `a * x - b / x = p`
for `0 < a`, `0 ≤ b`, and `0 < b ∨ 0 < p`. -/
noncomputable def signedExpRoot (a b p : ℝ) : ℝ :=
  (p + √(p ^ 2 + 4 * a * b)) / (2 * a)

/-- Unfolding identity for `Optimization.signedExpRoot`. -/
theorem signedExpRoot_def (a b p : ℝ) :
    signedExpRoot a b p = (p + √(p ^ 2 + 4 * a * b)) / (2 * a) := rfl

@[simp, grind =]
theorem signedExpRoot_zero_left (b p : ℝ) :
    signedExpRoot 0 b p = 0 := by
  simp [signedExpRoot_def]

/-- When `b = 0`, `0 < a`, and `0 ≤ p`, the signed quadratic root reduces to the classical
multiplicative scaling ratio `p / a`. -/
theorem signedExpRoot_zero_mid {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    signedExpRoot a 0 p = p / a := by
  rw [signedExpRoot_def]
  have hsq : √(p ^ 2 + 4 * a * 0) = p := by
    rw [mul_zero, add_zero]
    exact Real.sqrt_sq hp
  rw [hsq]
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- Strict positivity of the quadratic discriminant `p ^ 2 + 4 * a * b` when `0 < a`, `0 ≤ b`,
and `0 < b ∨ 0 < p`. -/
theorem signedExpRoot_discriminant_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    0 < p ^ 2 + 4 * a * b := by
  rcases hbp with hb' | hp'
  · have hmul : 0 < 4 * a * b := by positivity
    nlinarith [sq_nonneg p]
  · have hmul : 0 ≤ 4 * a * b := mul_nonneg (by positivity) hb
    nlinarith [sq_pos_of_pos hp']

/-- Strict positivity of `Optimization.signedExpRoot a b p` when `0 < a`, `0 ≤ b`, and
`0 < b ∨ 0 < p`. -/
theorem signedExpRoot_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hbp : 0 < b ∨ 0 < p) :
    0 < signedExpRoot a b p := by
  have hdisc : 0 < p ^ 2 + 4 * a * b := signedExpRoot_discriminant_pos ha hb hbp
  rw [signedExpRoot_def]
  have hden : 0 < 2 * a := by positivity
  refine div_pos ?_ hden
  rcases hbp with hb' | hp'
  · have hlt : p ^ 2 < p ^ 2 + 4 * a * b := by
      have hmul : 0 < 4 * a * b := by positivity
      linarith
    have hsqrt : |p| < √(p ^ 2 + 4 * a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg p) hlt
    linarith [neg_le_abs p]
  · linarith [Real.sqrt_pos.mpr hdisc]

/-- Whenever `a ≠ 0` and the discriminant `p ^ 2 + 4 * a * b` is nonnegative,
`Optimization.signedExpRoot a b p` satisfies `a * r ^ 2 - p * r - b = 0`. -/
theorem sq_signedExpRoot {a b p : ℝ} (ha : a ≠ 0) (hdisc : 0 ≤ p ^ 2 + 4 * a * b) :
    a * (signedExpRoot a b p) ^ 2 - p * signedExpRoot a b p - b = 0 := by
  rw [signedExpRoot_def]
  set s : ℝ := √(p ^ 2 + 4 * a * b)
  have hs : s ^ 2 = p ^ 2 + 4 * a * b := Real.sq_sqrt hdisc
  have h2a : (2 * a : ℝ) ≠ 0 := mul_ne_zero two_ne_zero ha
  apply mul_left_cancel₀ (pow_ne_zero 2 h2a)
  calc
    (2 * a) ^ 2 * (a * ((p + s) / (2 * a)) ^ 2 - p * ((p + s) / (2 * a)) - b)
        = a * (p + s) ^ 2 - 2 * a * p * (p + s) - 4 * a ^ 2 * b := by
          field_simp [ha]
          ring
    _ = a * (s ^ 2 - (p ^ 2 + 4 * a * b)) := by ring
    _ = 0 := by rw [hs, sub_self, mul_zero]
    _ = (2 * a) ^ 2 * 0 := by ring

/-- Exact rational-root identity `a * r - b / r = p` for `r = Optimization.signedExpRoot a b p`
under `0 < a`, `0 ≤ b`, and `0 < b ∨ 0 < p`. -/
theorem mul_signedExpRoot_sub_div_eq {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    a * signedExpRoot a b p - b / signedExpRoot a b p = p := by
  set r : ℝ := signedExpRoot a b p
  have hr : 0 < r := signedExpRoot_pos ha hb hbp
  have hdisc : 0 ≤ p ^ 2 + 4 * a * b := (signedExpRoot_discriminant_pos ha hb hbp).le
  have hsq : a * r ^ 2 - p * r - b = 0 := sq_signedExpRoot ha.ne' hdisc
  have hr_ne : r ≠ 0 := hr.ne'
  apply mul_left_cancel₀ hr_ne
  calc
    r * (a * r - b / r) = a * r ^ 2 - b := by
      field_simp [hr_ne]
    _ = r * p := by linear_combination hsq

/-- Uniqueness of the positive root: any `x > 0` solving `a * x - b / x = p` with `0 < a` and
`0 ≤ b` equals `Optimization.signedExpRoot a b p`. -/
theorem eq_signedExpRoot_of_pos_of_eq {a b p x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 < x)
    (heq : a * x - b / x = p) :
    x = signedExpRoot a b p := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hquad : a * x ^ 2 - p * x - b = 0 := by
    have hmul : x * (a * x - b / x) = x * p := congrArg (x * ·) heq
    have lhs_eq : x * (a * x - b / x) = a * x ^ 2 - b := by
      field_simp [hx_ne]
    linarith
  have hsq : (2 * a * x - p) ^ 2 = p ^ 2 + 4 * a * b := by
    linear_combination 4 * a * hquad
  have hnonneg : 0 ≤ 2 * a * x - p := by
    have hdiv : 0 ≤ b / x := div_nonneg hb hx.le
    have hax : 0 < a * x := mul_pos ha hx
    linarith
  have hsqrt : √(p ^ 2 + 4 * a * b) = 2 * a * x - p := by
    rw [← hsq, Real.sqrt_sq hnonneg]
  rw [signedExpRoot_def, hsqrt]
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp [ha_ne]
  ring

/-! ### Exact derivative, strict convexity, and unique global minimizer -/

/-- Exact derivative of `Optimization.signedExpSlice a b p` at any `t : ℝ`. -/
theorem hasDerivAt_signedExpSlice (a b p t : ℝ) :
    HasDerivAt (signedExpSlice a b p) (-a * Real.exp (-t) + b * Real.exp t + p) t := by
  rw [signedExpSlice_eq_fun]
  have h1 : HasDerivAt (fun s : ℝ ↦ a * Real.exp (-s)) (-a * Real.exp (-t)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ b * Real.exp s) (b * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul b
  have h3 : HasDerivAt (fun s : ℝ ↦ p * s) p t := by
    simpa using (hasDerivAt_id t).const_mul p
  exact (h1.add h2).add h3

/-- Global differentiability of `Optimization.signedExpSlice a b p`. -/
theorem differentiable_signedExpSlice (a b p : ℝ) :
    Differentiable ℝ (signedExpSlice a b p) :=
  fun t ↦ (hasDerivAt_signedExpSlice a b p t).differentiableAt

/-- Continuity of `Optimization.signedExpSlice a b p`. -/
theorem continuous_signedExpSlice (a b p : ℝ) :
    Continuous (signedExpSlice a b p) :=
  (differentiable_signedExpSlice a b p).continuous

@[simp, grind =]
theorem deriv_signedExpSlice (a b p t : ℝ) :
    deriv (signedExpSlice a b p) t = -a * Real.exp (-t) + b * Real.exp t + p :=
  (hasDerivAt_signedExpSlice a b p t).deriv

/-- Global convexity of `Optimization.signedExpSlice a b p` on `Set.univ` for `0 ≤ a` and
`0 ≤ b`. -/
theorem convexOn_signedExpSlice {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℝ) :
    ConvexOn ℝ Set.univ (signedExpSlice a b p) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_signedExpSlice a b p).continuousOn
    (differentiable_signedExpSlice a b p).differentiableOn ?_
  intro x _ y _ hxy
  simp only [deriv_signedExpSlice]
  have hexp1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hexp2 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have hterm1 : -a * Real.exp (-x) ≤ -a * Real.exp (-y) := by nlinarith
  have hterm2 : b * Real.exp x ≤ b * Real.exp y := mul_le_mul_of_nonneg_left hexp2 hb
  linarith

/-- Global strict convexity of `Optimization.signedExpSlice a b p` on `Set.univ` when `0 ≤ a`,
`0 ≤ b`, and at least one of `a, b` is strictly positive. -/
theorem strictConvexOn_signedExpSlice {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) (p : ℝ) :
    StrictConvexOn ℝ Set.univ (signedExpSlice a b p) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (continuous_signedExpSlice a b p).continuousOn ?_
  intro x _ y _ hxy
  simp only [deriv_signedExpSlice]
  have hexp1 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  have hexp2 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  rcases hab with ha' | hb'
  · have hterm1 : -a * Real.exp (-x) < -a * Real.exp (-y) := by nlinarith
    have hterm2 : b * Real.exp x ≤ b * Real.exp y := mul_le_mul_of_nonneg_left hexp2.le hb
    linarith
  · have hterm1 : -a * Real.exp (-x) ≤ -a * Real.exp (-y) := by nlinarith
    have hterm2 : b * Real.exp x < b * Real.exp y := mul_lt_mul_of_pos_left hexp2 hb'
    linarith

/-- Closed-form log-root minimizer `-Real.log (signedExpRoot a b p)` of
`Optimization.signedExpSlice a b p`. -/
noncomputable def signedExpMinimizer (a b p : ℝ) : ℝ :=
  -Real.log (signedExpRoot a b p)

/-- Unfolding identity for `Optimization.signedExpMinimizer`. -/
theorem signedExpMinimizer_def (a b p : ℝ) :
    signedExpMinimizer a b p = -Real.log (signedExpRoot a b p) := rfl

/-- Evaluating `Real.exp (-t_*)` at `t_* = Optimization.signedExpMinimizer a b p` recovers
`Optimization.signedExpRoot a b p`. -/
theorem exp_neg_signedExpMinimizer {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    Real.exp (-signedExpMinimizer a b p) = signedExpRoot a b p := by
  rw [signedExpMinimizer_def, neg_neg]
  exact Real.exp_log (signedExpRoot_pos ha hb hbp)

/-- Evaluating `Real.exp t_*` at `t_* = Optimization.signedExpMinimizer a b p` yields
`(Optimization.signedExpRoot a b p)⁻¹`. -/
theorem exp_signedExpMinimizer {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    Real.exp (signedExpMinimizer a b p) = (signedExpRoot a b p)⁻¹ := by
  rw [signedExpMinimizer_def, Real.exp_neg, Real.exp_log (signedExpRoot_pos ha hb hbp)]

/-- When `b = 0`, `0 < a`, and `0 ≤ p`, the signed exponential minimizer reduces to
`-Real.log (p / a)`. -/
theorem signedExpMinimizer_zero_mid {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    signedExpMinimizer a 0 p = -Real.log (p / a) := by
  rw [signedExpMinimizer_def, signedExpRoot_zero_mid ha hp]

/-- Closed-form minimum value of `Optimization.signedExpSlice a b p` at
`Optimization.signedExpMinimizer a b p`. -/
theorem signedExpSlice_signedExpMinimizer {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    signedExpSlice a b p (signedExpMinimizer a b p) =
      a * signedExpRoot a b p + b / signedExpRoot a b p -
        p * Real.log (signedExpRoot a b p) := by
  rw [signedExpSlice_def, exp_neg_signedExpMinimizer ha hb hbp,
    exp_signedExpMinimizer ha hb hbp, signedExpMinimizer_def, div_eq_mul_inv]
  ring

/-- First-order stationarity of `Optimization.signedExpSlice a b p` at
`Optimization.signedExpMinimizer a b p`. -/
theorem deriv_signedExpSlice_signedExpMinimizer {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    deriv (signedExpSlice a b p) (signedExpMinimizer a b p) = 0 := by
  rw [deriv_signedExpSlice, exp_neg_signedExpMinimizer ha hb hbp,
    exp_signedExpMinimizer ha hb hbp]
  have hroot := mul_signedExpRoot_sub_div_eq ha hb hbp
  rw [div_eq_mul_inv] at hroot
  linarith

private lemma strict_min_signedExpSlice_of_ne {a b p t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) (hne : t ≠ signedExpMinimizer a b p) :
    signedExpSlice a b p (signedExpMinimizer a b p) < signedExpSlice a b p t := by
  set tStar : ℝ := signedExpMinimizer a b p
  have hsc : StrictConvexOn ℝ Set.univ (signedExpSlice a b p) :=
    strictConvexOn_signedExpSlice ha.le hb (Or.inl ha) p
  have hderiv : HasDerivAt (signedExpSlice a b p) 0 tStar := by
    have hd := hasDerivAt_signedExpSlice a b p tStar
    rwa [← deriv_signedExpSlice a b p tStar,
      deriv_signedExpSlice_signedExpMinimizer ha hb hbp] at hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope : slope (signedExpSlice a b p) t tStar < 0 :=
      hsc.slope_lt_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ tStar) hlt hderiv
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hslope
    exact hslope
  · have hslope : 0 < slope (signedExpSlice a b p) tStar t :=
      hsc.lt_slope_of_hasDerivAt (Set.mem_univ tStar) (Set.mem_univ t) hgt hderiv
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hslope
    exact hslope

/-- `Optimization.signedExpMinimizer a b p` is a global minimizer of
`Optimization.signedExpSlice a b p` on `Set.univ` when `0 < a`, `0 ≤ b`, and `0 < b ∨ 0 < p`. -/
theorem isMinOn_signedExpSlice_signedExpMinimizer {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    IsMinOn (signedExpSlice a b p) Set.univ (signedExpMinimizer a b p) := by
  rw [isMinOn_iff]
  intro t _
  by_cases hne : t = signedExpMinimizer a b p
  · rw [hne]
  · exact (strict_min_signedExpSlice_of_ne ha hb hbp hne).le

/-- Any point achieving an objective value no larger than that at
`Optimization.signedExpMinimizer a b p` coincides with `Optimization.signedExpMinimizer a b p`. -/
theorem eq_signedExpMinimizer_of_le {a b p t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p)
    (hle : signedExpSlice a b p t ≤ signedExpSlice a b p (signedExpMinimizer a b p)) :
    t = signedExpMinimizer a b p := by
  by_contra hne
  exact (not_lt_of_ge hle) (strict_min_signedExpSlice_of_ne ha hb hbp hne)

/-- Exact characterization of global minimizers of `Optimization.signedExpSlice a b p` on
`Set.univ` when `0 < a`, `0 ≤ b`, and `0 < b ∨ 0 < p`. -/
theorem isMinOn_univ_signedExpSlice_iff {a b p t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbp : 0 < b ∨ 0 < p) :
    IsMinOn (signedExpSlice a b p) Set.univ t ↔ t = signedExpMinimizer a b p := by
  constructor
  · intro hmin
    exact eq_signedExpMinimizer_of_le ha hb hbp (hmin (Set.mem_univ _))
  · rintro rfl
    exact isMinOn_signedExpSlice_signedExpMinimizer ha hb hbp

/-! ### Explicit rational witness and hypothesis-sharpness counterexamples -/

/-- Explicit rational witness: `signedExpRoot 2 3 1 = 3 / 2` since `1 ^ 2 + 4 * 2 * 3 = 25`. -/
theorem signedExpRoot_two_three_one :
    signedExpRoot 2 3 1 = 3 / 2 := by
  rw [signedExpRoot_def]
  have h25 : (1 : ℝ) ^ 2 + 4 * 2 * 3 = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by positivity)]
  norm_num

/-- Explicit global minimizer witness: `-Real.log (3 / 2)` minimizes
`Optimization.signedExpSlice 2 3 1` over `Set.univ`. -/
theorem isMinOn_signedExpSlice_two_three_one :
    IsMinOn (signedExpSlice 2 3 1) Set.univ (-Real.log (3 / 2)) := by
  have hmin : IsMinOn (signedExpSlice 2 3 1) Set.univ (signedExpMinimizer 2 3 1) :=
    isMinOn_signedExpSlice_signedExpMinimizer (by norm_num) (by norm_num) (Or.inl (by norm_num))
  rwa [signedExpMinimizer_def, signedExpRoot_two_three_one] at hmin

/-- Sharpness of `0 < a` in the root equation: when `a = 0`, `b = 1`, `p = 1`, no `x > 0` solves
`0 * x - 1 / x = 1`. -/
theorem not_exists_pos_root_zero_one_one :
    ¬ ∃ x > 0, (0 : ℝ) * x - 1 / x = 1 := by
  rintro ⟨x, hx, heq⟩
  have hdiv : 0 < (1 : ℝ) / x := one_div_pos.mpr hx
  linarith

/-- Sharpness of `0 < a` for slice minimization: when `a = 0`, `b = 1`, `p = 1`, the strictly
increasing slice `t ↦ Real.exp t + t` has no global minimizer on `Set.univ`. -/
theorem not_exists_isMinOn_signedExpSlice_zero_one_one :
    ¬ ∃ t : ℝ, IsMinOn (signedExpSlice 0 1 1) Set.univ t := by
  rintro ⟨t, hmin⟩
  have hle : signedExpSlice 0 1 1 t ≤ signedExpSlice 0 1 1 (t - 1) :=
    hmin (Set.mem_univ (t - 1))
  simp only [signedExpSlice_def, zero_mul, zero_add, one_mul] at hle
  have hexp : Real.exp (t - 1) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Sharpness of `0 < b ∨ 0 < p` for slice minimization: when `a = 1`, `b = 0`, `p = 0`, the
strictly decreasing slice `t ↦ Real.exp (-t)` has no global minimizer on `Set.univ`. -/
theorem not_exists_isMinOn_signedExpSlice_one_zero_zero :
    ¬ ∃ t : ℝ, IsMinOn (signedExpSlice 1 0 0) Set.univ t := by
  rintro ⟨t, hmin⟩
  have hle : signedExpSlice 1 0 0 t ≤ signedExpSlice 1 0 0 (t + 1) :=
    hmin (Set.mem_univ (t + 1))
  simp only [signedExpSlice_def, one_mul, zero_mul, add_zero] at hle
  have hexp : Real.exp (-(t + 1)) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
  linarith

end Optimization
