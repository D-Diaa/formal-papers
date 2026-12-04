/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.DissipativeExponential

/-!
# Cubic Hermite Smoothstep and Scaled Softplus Approximations

This module develops two canonical smooth transition and rectifier approximations on `ℝ`:

1. **Cubic Hermite smoothstep (`Real.smoothstep`)**: the piecewise cubic transition
   $S(x) = 3 x^2 - 2 x^3$ clamped to $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$, together with
   its explicit derivative $S'(x) = 6 x (1 - x)$ on $(0, 1)$ (`Real.smoothstepDeriv`). We prove
   branch and midpoint evaluations, reflection symmetry, range bounds, global monotonicity and
   strict monotonicity on $[0, 1]$, global $C^1$ regularity, the sharp $3/2$-Lipschitz constant,
   and failure of $C^2$ regularity at both endpoints $0$ and $1$.
2. **Scaled softplus (`Real.scaledSoftplus`)**: the one-parameter smooth approximation
   $\sigma_\beta(x) = \mathrm{softplus}(\beta x) / \beta$ to $x \mapsto \max(0, x)$, built on
   `Real.softplus` from `PaperLib.Analysis.Matrix.DissipativeExponential`. We prove positivity,
   the sharp uniform approximation bound $0 < \sigma_\beta(x) - \max(0, x) \le (\log 2)/\beta$
   attained at $x = 0$, pointwise convergence to $\max(0, x)$ as $\beta \to \infty$, first and
   second derivatives, global $C^\infty$ smoothness, strict monotonicity, convexity, the
   $1$-Lipschitz bound, and non-differentiability of $x \mapsto \max(0, x)$ at $0$.

## Main declarations

- `Real.smoothstep`, `Real.smoothstepDeriv`: cubic Hermite smoothstep and its continuous
  derivative, with `_def`, branch, and special-value lemmas (`smoothstep_of_le_zero`,
  `smoothstep_of_one_le`, `smoothstep_of_mem_Icc`, `smoothstep_zero`, `smoothstep_one`,
  `smoothstep_one_half`, and `smoothstepDeriv_*` counterparts).
- `Real.smoothstep_one_sub`, `Real.smoothstepDeriv_one_sub`, `Real.smoothstep_nonneg`,
  `Real.smoothstep_le_one`, `Real.smoothstep_pos_of_pos`, `Real.smoothstep_lt_one_of_lt_one`,
  `Real.smoothstepDeriv_nonneg`, `Real.smoothstepDeriv_le_three_div_two`,
  `Real.monotone_smoothstep`, `Real.strictMonoOn_smoothstep_Icc`: symmetry, range, derivative
  bounds, and monotonicity.
- `Real.hasDerivAt_smoothstep`, `Real.differentiable_smoothstep`, `Real.deriv_smoothstep`,
  `Real.continuous_smoothstep`, `Real.continuous_smoothstepDeriv`,
  `Real.contDiff_one_smoothstep`, `Real.lipschitzWith_smoothstep`: global $C^1$ regularity and
  sharp $3/2$-Lipschitz constant.
- `Real.not_differentiableAt_smoothstepDeriv_zero`,
  `Real.not_differentiableAt_smoothstepDeriv_one`, `Real.not_contDiff_two_smoothstep`: sharpness
  witnesses for failure of $C^2$ regularity at the clamping knots.
- `Real.scaledSoftplus`, `Real.scaledSoftplus_def`, `Real.scaledSoftplus_one`,
  `Real.scaledSoftplus_zero`, `Real.scaledSoftplus_pos`, `Real.scaledSoftplus_nonneg`:
  scaled softplus definition and basic evaluations.
- `Real.max_zero_lt_scaledSoftplus`, `Real.scaledSoftplus_le_max_zero_add`,
  `Real.abs_scaledSoftplus_sub_max_zero_le`, `Real.scaledSoftplus_zero_sub_max_zero`,
  `Real.abs_scaledSoftplus_zero_sub_max_zero`, `Real.tendsto_scaledSoftplus_atTop`:
  sharp uniform approximation of $x \mapsto \max(0, x)$ and $\beta \to \infty$ limit.
- `Real.hasDerivAt_scaledSoftplus`, `Real.deriv_scaledSoftplus`,
  `Real.hasDerivAt_deriv_scaledSoftplus`, `Real.contDiff_scaledSoftplus`,
  `Real.continuous_scaledSoftplus`, `Real.differentiable_scaledSoftplus`,
  `Real.strictMono_scaledSoftplus`, `Real.convexOn_scaledSoftplus`,
  `Real.lipschitzWith_scaledSoftplus`, `Real.not_differentiableAt_max_zero`:
  calculus, smoothness, convexity, Lipschitz constant, and non-differentiability contrast.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Cubic Hermite Smoothstep -/

/-- The cubic Hermite smoothstep function on `ℝ`, equal to `0` for `x ≤ 0`, `3 * x ^ 2 - 2 * x ^ 3`
for `0 < x < 1`, and `1` for `1 ≤ x`. -/
def smoothstep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < 1 then 3 * x ^ 2 - 2 * x ^ 3 else 1

/-- The continuous derivative of `Real.smoothstep`, equal to `6 * x * (1 - x)` on `(0, 1)` and `0`
elsewhere. -/
def smoothstepDeriv (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 6 * x * (1 - x) else 0

theorem smoothstep_def (x : ℝ) :
    smoothstep x = if x ≤ 0 then 0 else if x < 1 then 3 * x ^ 2 - 2 * x ^ 3 else 1 := by rfl

theorem smoothstepDeriv_def (x : ℝ) :
    smoothstepDeriv x = if 0 < x ∧ x < 1 then 6 * x * (1 - x) else 0 := by rfl

/-- `Real.smoothstep` vanishes on `(-∞, 0]`. -/
@[grind =]
theorem smoothstep_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothstep x = 0 := by
  rw [smoothstep_def, ite_eq_left hx]

/-- `Real.smoothstep` equals `1` on `[1, ∞)`. -/
@[grind =]
theorem smoothstep_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothstep x = 1 := by
  rw [smoothstep_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- On `[0, 1]`, `Real.smoothstep x = 3 * x ^ 2 - 2 * x ^ 3`. -/
@[grind =]
theorem smoothstep_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothstep x = 3 * x ^ 2 - 2 * x ^ 3 := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [smoothstep_of_le_zero le_rfl]; norm_num
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [smoothstep_of_one_le le_rfl]; norm_num
    · rw [smoothstep_def, ite_eq_right (not_le.mpr hpos), ite_eq_left hlt]

@[simp, grind =]
theorem smoothstep_zero : smoothstep 0 = 0 :=
  smoothstep_of_le_zero le_rfl

@[simp, grind =]
theorem smoothstep_one : smoothstep 1 = 1 :=
  smoothstep_of_one_le le_rfl

/-- Midpoint evaluation `Real.smoothstep (1 / 2) = 1 / 2`. -/
@[grind =]
theorem smoothstep_one_half : smoothstep (1 / 2) = 1 / 2 := by
  rw [smoothstep_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

/-- `Real.smoothstepDeriv` vanishes on `(-∞, 0]`. -/
@[grind =]
theorem smoothstepDeriv_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothstepDeriv x = 0 := by
  rw [smoothstepDeriv_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.1)]

/-- `Real.smoothstepDeriv` vanishes on `[1, ∞)`. -/
@[grind =]
theorem smoothstepDeriv_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothstepDeriv x = 0 := by
  rw [smoothstepDeriv_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.2)]

/-- On `[0, 1]`, `Real.smoothstepDeriv x = 6 * x * (1 - x)`. -/
@[grind =]
theorem smoothstepDeriv_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothstepDeriv x = 6 * x * (1 - x) := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [smoothstepDeriv_of_le_zero le_rfl]; norm_num
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [smoothstepDeriv_of_one_le le_rfl]; norm_num
    · rw [smoothstepDeriv_def, ite_eq_left ⟨hpos, hlt⟩]

@[simp, grind =]
theorem smoothstepDeriv_zero : smoothstepDeriv 0 = 0 :=
  smoothstepDeriv_of_le_zero le_rfl

@[simp, grind =]
theorem smoothstepDeriv_one : smoothstepDeriv 1 = 0 :=
  smoothstepDeriv_of_one_le le_rfl

/-- Midpoint derivative evaluation `Real.smoothstepDeriv (1 / 2) = 3 / 2`. -/
@[grind =]
theorem smoothstepDeriv_one_half : smoothstepDeriv (1 / 2) = 3 / 2 := by
  rw [smoothstepDeriv_of_mem_Icc (by norm_num) (by norm_num)]
  norm_num

/-- Reflection symmetry of `Real.smoothstep` around `(1 / 2, 1 / 2)`. -/
theorem smoothstep_one_sub (x : ℝ) : smoothstep (1 - x) = 1 - smoothstep x := by
  by_cases h0 : x ≤ 0
  · rw [smoothstep_of_le_zero h0, smoothstep_of_one_le (by linarith), sub_zero]
  · by_cases h1 : 1 ≤ x
    · rw [smoothstep_of_one_le h1, smoothstep_of_le_zero (by linarith), sub_self]
    · push Not at h0 h1
      rw [smoothstep_of_mem_Icc (by linarith) (by linarith),
        smoothstep_of_mem_Icc h0.le h1.le]
      ring

/-- Even reflection symmetry of `Real.smoothstepDeriv` around `1 / 2`. -/
theorem smoothstepDeriv_one_sub (x : ℝ) : smoothstepDeriv (1 - x) = smoothstepDeriv x := by
  by_cases h0 : x ≤ 0
  · rw [smoothstepDeriv_of_le_zero h0, smoothstepDeriv_of_one_le (by linarith)]
  · by_cases h1 : 1 ≤ x
    · rw [smoothstepDeriv_of_one_le h1, smoothstepDeriv_of_le_zero (by linarith)]
    · push Not at h0 h1
      rw [smoothstepDeriv_of_mem_Icc (by linarith) (by linarith),
        smoothstepDeriv_of_mem_Icc h0.le h1.le]
      ring

/-- `Real.smoothstep` is nonnegative everywhere on `ℝ`. -/
theorem smoothstep_nonneg (x : ℝ) : 0 ≤ smoothstep x := by
  by_cases h0 : x ≤ 0
  · rw [smoothstep_of_le_zero h0]
  · by_cases h1 : 1 ≤ x
    · rw [smoothstep_of_one_le h1]; norm_num
    · push Not at h0 h1
      rw [smoothstep_of_mem_Icc h0.le h1.le]
      have : 3 * x ^ 2 - 2 * x ^ 3 = x ^ 2 * (3 - 2 * x) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg x) (by linarith)

/-- `Real.smoothstep` is bounded above by `1` everywhere on `ℝ`. -/
theorem smoothstep_le_one (x : ℝ) : smoothstep x ≤ 1 := by
  linarith [smoothstep_one_sub x, smoothstep_nonneg (1 - x)]

/-- `Real.smoothstep x` is strictly positive whenever `0 < x`. -/
theorem smoothstep_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < smoothstep x := by
  by_cases h1 : 1 ≤ x
  · rw [smoothstep_of_one_le h1]; norm_num
  · push Not at h1
    rw [smoothstep_of_mem_Icc hx.le h1.le]
    have : 3 * x ^ 2 - 2 * x ^ 3 = x ^ 2 * (3 - 2 * x) := by ring
    rw [this]
    exact mul_pos (sq_pos_of_pos hx) (by linarith)

/-- `Real.smoothstep x` is strictly less than `1` whenever `x < 1`. -/
theorem smoothstep_lt_one_of_lt_one {x : ℝ} (hx : x < 1) : smoothstep x < 1 := by
  linarith [smoothstep_one_sub x, smoothstep_pos_of_pos (sub_pos.mpr hx)]

/-- `Real.smoothstepDeriv` is nonnegative everywhere on `ℝ`. -/
theorem smoothstepDeriv_nonneg (x : ℝ) : 0 ≤ smoothstepDeriv x := by
  rw [smoothstepDeriv_def]
  split_ifs with h
  · nlinarith [h.1, h.2]
  · rfl

/-- `Real.smoothstepDeriv` is bounded above by `3 / 2` everywhere on `ℝ`. -/
theorem smoothstepDeriv_le_three_div_two (x : ℝ) : smoothstepDeriv x ≤ 3 / 2 := by
  rw [smoothstepDeriv_def]
  split_ifs with h
  · nlinarith [sq_nonneg (x - 1 / 2)]
  · norm_num

/-- `Real.smoothstep` is strictly increasing on the transition interval `[0, 1]`. -/
theorem strictMonoOn_smoothstep_Icc : StrictMonoOn smoothstep (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [smoothstep_of_mem_Icc ha.1 ha.2, smoothstep_of_mem_Icc hb.1 hb.2]
  have hdiff :
      (3 * b ^ 2 - 2 * b ^ 3) - (3 * a ^ 2 - 2 * a ^ 3) =
        (b - a) * (2 * a * (1 - a) + 2 * b * (1 - b) + a * (1 - b) + b * (1 - a)) := by
    ring
  have h1 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have h2 : 0 ≤ b * (1 - b) := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  have h3 : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
  have h4 : 0 < b * (1 - a) :=
    mul_pos (lt_of_le_of_lt ha.1 hab) (sub_pos.mpr (lt_of_lt_of_le hab hb.2))
  have hpos : 0 < (b - a) * (2 * a * (1 - a) + 2 * b * (1 - b) + a * (1 - b) + b * (1 - a)) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

/-- `Real.smoothstep` is globally monotone increasing on `ℝ`. -/
theorem monotone_smoothstep : Monotone smoothstep := by
  intro a b hab
  by_cases ha0 : a ≤ 0
  · rw [smoothstep_of_le_zero ha0]; exact smoothstep_nonneg b
  · by_cases hb1 : 1 ≤ b
    · rw [smoothstep_of_one_le hb1]; exact smoothstep_le_one a
    · push Not at ha0 hb1
      exact strictMonoOn_smoothstep_Icc.monotoneOn
        ⟨ha0.le, (hab.trans hb1.le)⟩ ⟨ha0.le.trans hab, hb1.le⟩ hab

private lemma hasDerivAt_smoothstep_poly (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul 2
  convert h1.sub h2 using 1
  ring

private lemma hasDerivAt_smoothstep_zero : HasDerivAt smoothstep 0 0 := by
  have hleft : HasDerivWithinAt smoothstep 0 (Set.Iic 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ smoothstep_zero
    intro t ht
    exact smoothstep_of_le_zero ht
  have hright : HasDerivWithinAt smoothstep 0 (Set.Ici 0) 0 := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) 0 0 := by
      simpa using hasDerivAt_smoothstep_poly 0
    have heq : smoothstep =ᶠ[𝓝[≥] (0 : ℝ)] fun t ↦ 3 * t ^ 2 - 2 * t ^ 3 := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      exact smoothstep_of_mem_Icc ht.1 ht.2
    exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by rw [smoothstep_zero]; norm_num)
  have hunion : HasDerivWithinAt smoothstep 0 (Set.Iic 0 ∪ Set.Ici 0) 0 :=
    hleft.union hright
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- `Real.smoothstep` is everywhere differentiable on `ℝ` with derivative `Real.smoothstepDeriv`. -/
theorem hasDerivAt_smoothstep (x : ℝ) : HasDerivAt smoothstep (smoothstepDeriv x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [smoothstepDeriv_of_le_zero hx0.le]
    have heq : smoothstep =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx0] with t ht
      exact smoothstep_of_le_zero ht.le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [smoothstepDeriv_zero]
    exact hasDerivAt_smoothstep_zero
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [smoothstepDeriv_of_mem_Icc hx0.le hx1.le]
      have heq : smoothstep =ᶠ[𝓝 x] fun t ↦ 3 * t ^ 2 - 2 * t ^ 3 := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
        exact smoothstep_of_mem_Icc ht.1.le ht.2.le
      exact (hasDerivAt_smoothstep_poly x).congr_of_eventuallyEq heq
    · rw [smoothstepDeriv_one]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
      have h0 : HasDerivAt smoothstep 0 (1 - 1) := by
        simpa [sub_self] using hasDerivAt_smoothstep_zero
      have hcomp : HasDerivAt (fun t : ℝ ↦ 1 - smoothstep (1 - t)) (-(0 * (-1))) 1 :=
        (h0.comp 1 hsub).const_sub 1
      have hfun : smoothstep = fun t : ℝ ↦ 1 - smoothstep (1 - t) := by
        funext t
        linarith [smoothstep_one_sub t]
      rw [hfun]
      simpa using hcomp
    · rw [smoothstepDeriv_of_one_le hx1.le]
      have heq : smoothstep =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with t ht
        exact smoothstep_of_one_le ht.le
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq

/-- `Real.smoothstep` is globally differentiable on `ℝ`. -/
theorem differentiable_smoothstep : Differentiable ℝ smoothstep :=
  fun x ↦ (hasDerivAt_smoothstep x).differentiableAt

@[simp, grind =]
theorem deriv_smoothstep (x : ℝ) : deriv smoothstep x = smoothstepDeriv x :=
  (hasDerivAt_smoothstep x).deriv

/-- `Real.smoothstep` is globally continuous on `ℝ`. -/
theorem continuous_smoothstep : Continuous smoothstep :=
  differentiable_smoothstep.continuous

private lemma smoothstepDeriv_eq_max (x : ℝ) : smoothstepDeriv x = max 0 (6 * x * (1 - x)) := by
  by_cases h0 : x ≤ 0
  · rw [smoothstepDeriv_of_le_zero h0, eq_comm, max_eq_left]
    nlinarith
  · by_cases h1 : 1 ≤ x
    · rw [smoothstepDeriv_of_one_le h1, eq_comm, max_eq_left]
      nlinarith
    · push Not at h0 h1
      rw [smoothstepDeriv_of_mem_Icc h0.le h1.le, eq_comm, max_eq_right]
      nlinarith

/-- `Real.smoothstepDeriv` is globally continuous on `ℝ`. -/
theorem continuous_smoothstepDeriv : Continuous smoothstepDeriv := by
  have hfun : smoothstepDeriv = fun x : ℝ ↦ max 0 (6 * x * (1 - x)) :=
    funext smoothstepDeriv_eq_max
  rw [hfun]
  fun_prop

/-- `Real.smoothstep` is globally $C^1$ on `ℝ`. -/
theorem contDiff_one_smoothstep : ContDiff ℝ 1 smoothstep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_smoothstep, ?_⟩
  simpa only [show deriv smoothstep = smoothstepDeriv from funext deriv_smoothstep] using
    continuous_smoothstepDeriv

/-- `Real.smoothstep` is globally `(3 / 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_smoothstep : LipschitzWith (3 / 2 : NNReal) smoothstep := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_smoothstep fun x ↦ ?_
  rw [deriv_smoothstep, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (smoothstepDeriv_nonneg x)]
  push_cast
  exact smoothstepDeriv_le_three_div_two x

private lemma not_differentiableAt_of_left_ne_right {f : ℝ → ℝ} {x a b : ℝ}
    (hleft : HasDerivWithinAt f a (Set.Iic x) x)
    (hright : HasDerivWithinAt f b (Set.Ici x) x) (hne : a ≠ b) :
    ¬ DifferentiableAt ℝ f x := by
  intro h
  have hd := h.hasDerivAt
  have ha : deriv f x = a :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic x))
  have hb : deriv f x = b :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici x))
  exact hne (ha.symm.trans hb)

/-- `Real.smoothstepDeriv` fails to be differentiable at the left clamping knot `0` (left
derivative `0`, right derivative `6`). -/
theorem not_differentiableAt_smoothstepDeriv_zero : ¬ DifferentiableAt ℝ smoothstepDeriv 0 := by
  have hleft : HasDerivWithinAt smoothstepDeriv 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ smoothstepDeriv_of_le_zero ht) smoothstepDeriv_zero
  have hright : HasDerivWithinAt smoothstepDeriv 6 (Set.Ici 0) 0 := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 6 * t * (1 - t)) 6 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 6
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      convert h1.mul h2 using 1
      norm_num
    have heq : smoothstepDeriv =ᶠ[𝓝[≥] (0 : ℝ)] fun t ↦ 6 * t * (1 - t) := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      exact smoothstepDeriv_of_mem_Icc ht.1 ht.2
    exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq (by rw [smoothstepDeriv_zero]; norm_num)
  exact not_differentiableAt_of_left_ne_right hleft hright (by norm_num)

/-- `Real.smoothstepDeriv` fails to be differentiable at the right clamping knot `1`. -/
theorem not_differentiableAt_smoothstepDeriv_one : ¬ DifferentiableAt ℝ smoothstepDeriv 1 := by
  intro h
  apply not_differentiableAt_smoothstepDeriv_zero
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ smoothstepDeriv (1 - t)) 0 := by
    have h1 : DifferentiableAt ℝ smoothstepDeriv (1 - 0) := by simpa using h
    exact h1.comp 0 ((differentiableAt_id).const_sub 1)
  have hfun : (fun t : ℝ ↦ smoothstepDeriv (1 - t)) = smoothstepDeriv :=
    funext smoothstepDeriv_one_sub
  rwa [hfun] at hcomp

/-- `Real.smoothstep` is not globally $C^2$ on `ℝ`. -/
theorem not_contDiff_two_smoothstep : ¬ ContDiff ℝ 2 smoothstep := by
  intro h
  have h1 : ContDiff ℝ 1 (deriv smoothstep) := by
    have hsucc : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) smoothstep := h
    exact (contDiff_succ_iff_deriv.mp hsucc).2.2
  have hdiff : Differentiable ℝ smoothstepDeriv := by
    have hd : Differentiable ℝ (deriv smoothstep) := h1.differentiable one_ne_zero
    rwa [show deriv smoothstep = smoothstepDeriv from funext deriv_smoothstep] at hd
  exact not_differentiableAt_smoothstepDeriv_zero (hdiff 0)

/-! ### Scaled Softplus Approximation to `max 0 x` -/

/-- The scaled softplus approximation `Real.scaledSoftplus β x = Real.softplus (β * x) / β` to
`max 0 x`. -/
def scaledSoftplus (β x : ℝ) : ℝ :=
  Real.softplus (β * x) / β

theorem scaledSoftplus_def (β x : ℝ) :
    scaledSoftplus β x = Real.softplus (β * x) / β := by rfl

@[simp, grind =]
theorem scaledSoftplus_one (x : ℝ) : scaledSoftplus 1 x = Real.softplus x := by
  rw [scaledSoftplus_def, one_mul, div_one]

@[simp, grind =]
theorem scaledSoftplus_zero (β : ℝ) : scaledSoftplus β 0 = Real.log 2 / β := by
  rw [scaledSoftplus_def, mul_zero, softplus_zero]

/-- For `0 < β`, `Real.scaledSoftplus β x` is strictly positive for every `x : ℝ`. -/
theorem scaledSoftplus_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 < scaledSoftplus β x := by
  rw [scaledSoftplus_def]
  exact div_pos (softplus_pos (β * x)) hβ

/-- For `0 ≤ β`, `Real.scaledSoftplus β x` is nonnegative for every `x : ℝ`. -/
theorem scaledSoftplus_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : 0 ≤ scaledSoftplus β x := by
  rw [scaledSoftplus_def]
  exact div_nonneg (softplus_nonneg (β * x)) hβ

/-- For `0 < β`, `Real.scaledSoftplus β x` strictly dominates `max 0 x`. -/
theorem max_zero_lt_scaledSoftplus {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    max 0 x < scaledSoftplus β x := by
  rw [max_lt_iff]
  refine ⟨scaledSoftplus_pos hβ x, ?_⟩
  rw [scaledSoftplus_def, lt_div_iff₀ hβ, mul_comm]
  exact lt_softplus (β * x)

/-- For `0 < β`, `Real.scaledSoftplus β x` exceeds `max 0 x` by at most `Real.log 2 / β`. -/
theorem scaledSoftplus_le_max_zero_add {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    scaledSoftplus β x ≤ max 0 x + Real.log 2 / β := by
  rw [scaledSoftplus_def, softplus_def]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, zero_add]
    refine div_le_div_of_nonneg_right ?_ hβ.le
    refine Real.log_le_log (by positivity) ?_
    have hexp : Real.exp (β * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hx)
    linarith
  · rw [max_eq_right hx]
    have hlog : Real.log (1 + Real.exp (β * x)) ≤ β * x + Real.log 2 := by
      have hexp : 1 ≤ Real.exp (β * x) :=
        Real.one_le_exp (mul_nonneg hβ.le hx)
      calc
        Real.log (1 + Real.exp (β * x))
            ≤ Real.log (2 * Real.exp (β * x)) :=
          Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (Real.exp (β * x)) :=
          Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = β * x + Real.log 2 := by rw [Real.log_exp]; ring
    calc
      Real.log (1 + Real.exp (β * x)) / β
          ≤ (β * x + Real.log 2) / β := div_le_div_of_nonneg_right hlog hβ.le
      _ = x + Real.log 2 / β := by rw [add_div, mul_div_cancel_left₀ x hβ.ne']

/-- Sharp uniform approximation bound: `|Real.scaledSoftplus β x - max 0 x| ≤ Real.log 2 / β`
for all `0 < β` and `x : ℝ`. -/
theorem abs_scaledSoftplus_sub_max_zero_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    |scaledSoftplus β x - max 0 x| ≤ Real.log 2 / β := by
  rw [abs_of_pos (sub_pos.mpr (max_zero_lt_scaledSoftplus hβ x))]
  linarith [scaledSoftplus_le_max_zero_add hβ x]

/-- Exact error evaluation at `x = 0`: `Real.scaledSoftplus β 0 - max 0 0 = Real.log 2 / β`. -/
theorem scaledSoftplus_zero_sub_max_zero (β : ℝ) :
    scaledSoftplus β 0 - max 0 0 = Real.log 2 / β := by
  rw [scaledSoftplus_zero, max_self, sub_zero]

/-- Sharpness witness at `x = 0`: the uniform bound `Real.log 2 / β` in
`Real.abs_scaledSoftplus_sub_max_zero_le` is attained with equality for every `0 < β`. -/
theorem abs_scaledSoftplus_zero_sub_max_zero {β : ℝ} (hβ : 0 < β) :
    |scaledSoftplus β 0 - max 0 0| = Real.log 2 / β := by
  rw [scaledSoftplus_zero_sub_max_zero, abs_of_pos (div_pos (Real.log_pos one_lt_two) hβ)]

/-- As `β → ∞`, `Real.scaledSoftplus β x` converges to `max 0 x` for every `x : ℝ`. -/
theorem tendsto_scaledSoftplus_atTop (x : ℝ) :
    Tendsto (fun β ↦ scaledSoftplus β x) atTop (nhds (max 0 x)) := by
  have hupper : Tendsto (fun β : ℝ ↦ max 0 x + Real.log 2 / β) atTop (nhds (max 0 x)) := by
    have hdiv : Tendsto (fun β : ℝ ↦ Real.log 2 / β) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (max_zero_lt_scaledSoftplus hβ x).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact scaledSoftplus_le_max_zero_add hβ x

/-- First derivative of `Real.scaledSoftplus β` for `0 < β`: the logistic sigmoid
`exp (β * x) / (1 + exp (β * x))`. -/
theorem hasDerivAt_scaledSoftplus {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (scaledSoftplus β) (Real.exp (β * x) / (1 + Real.exp (β * x))) x := by
  have hfun : scaledSoftplus β = fun y ↦ softplus (β * y) / β :=
    funext (scaledSoftplus_def β)
  rw [hfun]
  have hmul : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hcomp : HasDerivAt (fun y : ℝ ↦ softplus (β * y))
      ((Real.exp (β * x) / (1 + Real.exp (β * x))) * β) x :=
    (hasDerivAt_softplus (β * x)).comp x hmul
  convert hcomp.div_const β using 1
  field_simp [hβ.ne']

/-- Explicit formula for `deriv (Real.scaledSoftplus β)` when `0 < β`. -/
theorem deriv_scaledSoftplus {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    deriv (scaledSoftplus β) x = Real.exp (β * x) / (1 + Real.exp (β * x)) :=
  (hasDerivAt_scaledSoftplus hβ x).deriv

/-- Second derivative of `Real.scaledSoftplus β` for `0 < β`:
`β * exp (β * x) / (1 + exp (β * x)) ^ 2`. -/
theorem hasDerivAt_deriv_scaledSoftplus {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (deriv (scaledSoftplus β))
      (β * Real.exp (β * x) / (1 + Real.exp (β * x)) ^ 2) x := by
  have hfun : deriv (scaledSoftplus β) = fun y ↦ Real.exp (β * y) / (1 + Real.exp (β * y)) :=
    funext (deriv_scaledSoftplus hβ)
  rw [hfun]
  have hmul : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (β * y)) (Real.exp (β * x) * β) x :=
    (Real.hasDerivAt_exp (β * x)).comp x hmul
  convert hexp.div (hexp.const_add 1) (by positivity) using 1
  ring

/-- `Real.scaledSoftplus β` is globally $C^n$ on `ℝ` for every `β : ℝ` and every
`n : WithTop ℕ∞` (in particular, $C^\infty$-smooth). -/
theorem contDiff_scaledSoftplus (β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (scaledSoftplus β) := by
  have hfun : scaledSoftplus β = fun x : ℝ ↦ Real.log (1 + Real.exp (β * x)) / β := by
    funext x
    rw [scaledSoftplus_def, softplus_def]
  rw [hfun]
  have hlin : ContDiff ℝ n (fun x : ℝ ↦ β * x) := contDiff_const.mul contDiff_id
  have hadd : ContDiff ℝ n (fun x : ℝ ↦ 1 + Real.exp (β * x)) := contDiff_const.add hlin.exp
  exact (hadd.log fun x ↦ by positivity).div_const β

/-- `Real.scaledSoftplus β` is globally differentiable on `ℝ` for every `β : ℝ`. -/
theorem differentiable_scaledSoftplus (β : ℝ) : Differentiable ℝ (scaledSoftplus β) :=
  (contDiff_scaledSoftplus β 1).differentiable one_ne_zero

/-- `Real.scaledSoftplus β` is globally continuous on `ℝ` for every `β : ℝ`. -/
theorem continuous_scaledSoftplus (β : ℝ) : Continuous (scaledSoftplus β) :=
  (contDiff_scaledSoftplus β 0).continuous

/-- For `0 < β`, `Real.scaledSoftplus β` is strictly increasing on `ℝ`. -/
theorem strictMono_scaledSoftplus {β : ℝ} (hβ : 0 < β) : StrictMono (scaledSoftplus β) := by
  intro a b hab
  rw [scaledSoftplus_def, scaledSoftplus_def]
  exact div_lt_div_of_pos_right (strictMono_softplus (mul_lt_mul_of_pos_left hab hβ)) hβ

/-- For `0 < β`, `Real.scaledSoftplus β` is convex on `ℝ`. -/
theorem convexOn_scaledSoftplus {β : ℝ} (hβ : 0 < β) : ConvexOn ℝ Set.univ (scaledSoftplus β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, scaledSoftplus_def]
  have hmul : β * (a * x + b * y) = a * (β * x) + b * (β * y) := by ring
  rw [hmul]
  have hconv : softplus (a * (β * x) + b * (β * y)) ≤
      a * softplus (β * x) + b * softplus (β * y) := by
    simpa [smul_eq_mul] using convexOn_softplus.2 (mem_univ (β * x)) (mem_univ (β * y)) ha hb hab
  calc
    softplus (a * (β * x) + b * (β * y)) / β
        ≤ (a * softplus (β * x) + b * softplus (β * y)) / β :=
      div_le_div_of_nonneg_right hconv hβ.le
    _ = a * (softplus (β * x) / β) + b * (softplus (β * y) / β) := by ring

/-- For `0 < β`, `Real.scaledSoftplus β` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_scaledSoftplus {β : ℝ} (hβ : 0 < β) :
    LipschitzWith 1 (scaledSoftplus β) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_scaledSoftplus β) fun x ↦ ?_
  have hpos : 0 < 1 + Real.exp (β * x) := by positivity
  rw [deriv_scaledSoftplus hβ, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le)]
  exact (div_le_one hpos).mpr (by linarith)

/-- Sharp contrast witness: the unsmoothed positive part `fun x : ℝ ↦ max 0 x` is not
differentiable at `0`. -/
theorem not_differentiableAt_max_zero : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ max 0 x) 0 := by
  have hleft : HasDerivWithinAt (fun x : ℝ ↦ max 0 x) 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ max_eq_left ht) (max_self 0)
  have hright : HasDerivWithinAt (fun x : ℝ ↦ max 0 x) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ max_eq_right ht) (max_self 0)
  exact not_differentiableAt_of_left_ne_right hleft hright zero_ne_one

end Real

end

end
