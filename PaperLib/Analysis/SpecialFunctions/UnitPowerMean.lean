/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Order Weighted Unit Power Mean

This module develops the real-order weighted power mean `Real.unitPowerMean` ($M_p(x, w)$) of $1$
and $x > 0$ with weight $w \in [0, 1]$, defined by
$$M_p(x, w) = \begin{cases}
  x^w, & p = 0, \\
  (1 - w + w x^p)^{1 / p}, & p \ne 0.
\end{cases}$$

We establish its basic evaluation API (including reduction to the weighted harmonic, geometric,
and arithmetic means at $p = -1, 0, 1$), positivity and nonnegativity, power-scaling law
$M_p(x, w)^\alpha = M_{p / \alpha}(x^\alpha, w)$, logarithmic representation, explicit derivatives
in the argument $x$, strict monotonicity in $x$ on $(0, \infty)$ for $w \in (0, 1]$, global
strict monotonicity in the order $p \in \mathbb{R}$ (proved via strict convexity of
$p \mapsto \log(1 - w + w x^p)$), classical weighted harmonic–geometric–arithmetic mean
inequalities, right-hand and unit-argument boundary limits, and concrete evaluation and
domain-sharpness checks. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.unitPowerMean`: the real-order weighted unit power mean $M_p(x, w)$ of $1$ and $x$ with
  weight $w$.

## Main results

* `Real.unitPowerMean_def`, `Real.unitPowerMean_zero`, `Real.unitPowerMean_of_ne`,
  `Real.unitPowerMean_one`, `Real.unitPowerMean_arg_one`, `Real.unitPowerMean_weight_zero`,
  `Real.unitPowerMean_weight_one`, `Real.unitPowerMean_neg_one`: special-case evaluations.
* `Real.unitPowerMean_pos`, `Real.unitPowerMean_nonneg`, `Real.unitPowerMean_rpow`,
  `Real.log_unitPowerMean`: positivity, nonnegativity, power scaling, and logarithm identity.
* `Real.hasDerivAt_log_unitPowerMean_arg`, `Real.deriv_log_unitPowerMean_arg`,
  `Real.hasDerivAt_unitPowerMean_arg`, `Real.deriv_unitPowerMean_arg`,
  `Real.strictMonoOn_unitPowerMean_arg`, `Real.monotoneOn_unitPowerMean_arg`: differentiability
  and monotonicity with respect to the argument $x$.
* `Real.strictMono_unitPowerMean_order`, `Real.monotone_unitPowerMean_order`,
  `Real.unitPowerMean_le_rpow_of_nonpos`, `Real.rpow_le_unitPowerMean_of_nonneg`,
  `Real.unitPowerMean_le_arithMean_of_le_one`,
  `Real.harmonicMean_le_unitPowerMean_of_neg_one_le`: strict and weak monotonicity in the
  order $p$ and weighted mean comparisons.
* `Real.tendsto_unitPowerMean_arg_one`, `Real.tendsto_unitPowerMean_zero_right_of_pos`,
  `Real.tendsto_unitPowerMean_zero_right_of_nonpos`: unit-argument and right-endpoint limits.
* `Real.unitPowerMean_witness_half`, `Real.unitPowerMean_strictMono_witness`,
  `Real.unitPowerMean_outside_weight_neg_witness`: concrete evaluation, strict separation, and
  weight-domain sharpness checks.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Springer, Dordrecht, 2003,
  doi:10.1007/978-94-017-0399-4.
* D. S. Mitrinović, *Analytic Inequalities*, Springer, Berlin–Heidelberg, 1970,
  doi:10.1007/978-3-642-99970-3.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer, Berlin–Heidelberg, 1961,
  doi:10.1007/978-3-642-64971-4.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition and basic algebraic identities -/

/-- The canonical real-order weighted power mean `M_p(x, w)` of `1` and `x`, defined as `x ^ w`
at `p = 0` and `(1 - w + w * x ^ p) ^ (1 / p)` for `p ≠ 0`. -/
@[expose, pp_nodot]
def unitPowerMean (p x w : ℝ) : ℝ :=
  if p = 0 then x ^ w else (1 - w + w * x ^ p) ^ (1 / p)

/-- Definitional unfolding of `Real.unitPowerMean`. -/
theorem unitPowerMean_def (p x w : ℝ) :
    unitPowerMean p x w = if p = 0 then x ^ w else (1 - w + w * x ^ p) ^ (1 / p) :=
  rfl

/-- At order `p = 0`, `Real.unitPowerMean 0 x w` reduces to the weighted geometric mean
`x ^ w`. -/
@[simp, grind =]
theorem unitPowerMean_zero (x w : ℝ) : unitPowerMean 0 x w = x ^ w := by
  simp [unitPowerMean_def]

/-- Away from `p = 0`, `Real.unitPowerMean p x w` equals `(1 - w + w * x ^ p) ^ (1 / p)`. -/
theorem unitPowerMean_of_ne {p : ℝ} (hp : p ≠ 0) (x w : ℝ) :
    unitPowerMean p x w = (1 - w + w * x ^ p) ^ (1 / p) := by
  simp [unitPowerMean_def, hp]

/-- At order `p = 1`, `Real.unitPowerMean 1 x w` reduces to the weighted arithmetic mean
`1 - w + w * x`. -/
@[simp, grind =]
theorem unitPowerMean_one (x w : ℝ) : unitPowerMean 1 x w = 1 - w + w * x := by
  simp [unitPowerMean_of_ne one_ne_zero]

/-- At unit argument `x = 1`, `Real.unitPowerMean p 1 w` equals `1` for all `p` and `w`. -/
@[simp, grind =]
theorem unitPowerMean_arg_one (p w : ℝ) : unitPowerMean p 1 w = 1 := by
  by_cases hp : p = 0 <;> simp [unitPowerMean_def, hp]

/-- At weight `w = 0`, `Real.unitPowerMean p x 0` equals `1` for all `p` and `x`. -/
@[simp, grind =]
theorem unitPowerMean_weight_zero (p x : ℝ) : unitPowerMean p x 0 = 1 := by
  by_cases hp : p = 0 <;> simp [unitPowerMean_def, hp]

/-- At weight `w = 1`, `Real.unitPowerMean p x 1` equals `x` for all `p : ℝ` and `0 ≤ x`. -/
@[simp, grind =]
theorem unitPowerMean_weight_one {p x : ℝ} (hx : 0 ≤ x) : unitPowerMean p x 1 = x := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [unitPowerMean_of_ne hp]
    simp only [sub_self, zero_add, one_mul]
    rw [← rpow_mul hx, mul_one_div_cancel hp, rpow_one]

private lemma one_sub_add_mul_rpow_pos {p x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < 1 - w + w * x ^ p := by
  rcases hw0.eq_or_lt with rfl | hw
  · simp
  · have hxp : 0 < x ^ p := rpow_pos_of_pos hx p
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    exact add_pos_of_nonneg_of_pos h1w (mul_pos hw hxp)

private lemma one_sub_mul_add_pos {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < (1 - w) * x + w := by
  rcases hw0.eq_or_lt with rfl | hw
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw1) hx.le) hw

/-- At order `p = -1`, for `0 < x` and `0 ≤ w ≤ 1`, `Real.unitPowerMean (-1) x w` reduces to
the weighted harmonic mean `x / ((1 - w) * x + w)`. -/
theorem unitPowerMean_neg_one {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    unitPowerMean (-1) x w = x / ((1 - w) * x + w) := by
  rw [unitPowerMean_of_ne (by norm_num)]
  have hbase : 0 < 1 - w + w * x ^ (-1 : ℝ) := one_sub_add_mul_rpow_pos hx hw0 hw1
  have hden : 0 < (1 - w) * x + w := one_sub_mul_add_pos hx hw0 hw1
  rw [rpow_neg_one] at hbase
  norm_num only [one_div, inv_neg, inv_one, rpow_neg_one]
  rw [eq_div_iff hden.ne', inv_mul_eq_iff_eq_mul₀ hbase.ne']
  calc
    (1 - w) * x + w = (1 - w) * x + w * (x⁻¹ * x) := by rw [inv_mul_cancel₀ hx.ne', mul_one]
    _ = (1 - w + w * x⁻¹) * x := by ring

/-- Strict positivity of `Real.unitPowerMean p x w` for `0 < x` and `0 ≤ w ≤ 1`. -/
theorem unitPowerMean_pos {p x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < unitPowerMean p x w := by
  by_cases hp : p = 0
  · simp [hp, rpow_pos_of_pos hx w]
  · rw [unitPowerMean_of_ne hp]
    exact rpow_pos_of_pos (one_sub_add_mul_rpow_pos hx hw0 hw1) (1 / p)

/-- Nonnegativity of `Real.unitPowerMean p x w` for `0 ≤ x` and `0 ≤ w ≤ 1`. -/
theorem unitPowerMean_nonneg {p x w : ℝ} (hx : 0 ≤ x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ unitPowerMean p x w := by
  by_cases hp : p = 0
  · simp [hp, rpow_nonneg hx w]
  · rw [unitPowerMean_of_ne hp]
    exact rpow_nonneg
      (add_nonneg (sub_nonneg.mpr hw1) (mul_nonneg hw0 (rpow_nonneg hx p))) (1 / p)

/-- Power-scaling identity `unitPowerMean p x w ^ α = unitPowerMean (p / α) (x ^ α) w` for
`0 < x`, `0 ≤ w ≤ 1`, and `α ≠ 0`. -/
theorem unitPowerMean_rpow {p x w α : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hα : α ≠ 0) :
    unitPowerMean p x w ^ α = unitPowerMean (p / α) (x ^ α) w := by
  by_cases hp : p = 0
  · simp only [hp, unitPowerMean_zero, zero_div]
    rw [← rpow_mul hx.le, ← rpow_mul hx.le, mul_comm w α]
  · have hdiv : p / α ≠ 0 := div_ne_zero hp hα
    have hbase : 0 < 1 - w + w * x ^ p := one_sub_add_mul_rpow_pos hx hw0 hw1
    rw [unitPowerMean_of_ne hp, unitPowerMean_of_ne hdiv, ← rpow_mul hbase.le, ← rpow_mul hx.le,
      mul_div_cancel₀ p hα, one_div_div]
    congr 1
    ring

/-- Logarithmic formula for `Real.unitPowerMean p x w` on `0 < x` and `0 ≤ w ≤ 1`. -/
theorem log_unitPowerMean {p x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.log (unitPowerMean p x w) =
      if p = 0 then w * Real.log x else Real.log (1 - w + w * x ^ p) / p := by
  by_cases hp : p = 0
  · simp [hp, Real.log_rpow hx w]
  · simp only [hp, ↓reduceIte, unitPowerMean_of_ne hp]
    rw [Real.log_rpow (one_sub_add_mul_rpow_pos hx hw0 hw1) (1 / p), one_div_mul_eq_div]

/-! ### Differentiability and monotonicity in the argument `x` -/

/-- Differentiability of `t ↦ Real.log (unitPowerMean p t w)` at any `x > 0` for `0 ≤ w ≤ 1`,
holding uniformly for both `p = 0` and `p ≠ 0`. -/
theorem hasDerivAt_log_unitPowerMean_arg (p : ℝ) {x w : ℝ} (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasDerivAt (fun t ↦ Real.log (unitPowerMean p t w))
      (w * x ^ (p - 1) / (1 - w + w * x ^ p)) x := by
  have heq : (fun t ↦ Real.log (unitPowerMean p t w)) =ᶠ[𝓝 x]
      fun t ↦ if p = 0 then w * Real.log t else Real.log (1 - w + w * t ^ p) / p := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact log_unitPowerMean ht hw0 hw1
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, zero_sub, rpow_neg_one, rpow_zero, mul_one, sub_add_cancel, div_one]
    exact (hasDerivAt_log hx.ne').const_mul w
  · simp only [hp, ↓reduceIte]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (1 * p * x ^ (p - 1)) x :=
      (hasDerivAt_id' x).rpow_const (Or.inl hx.ne')
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - w + w * t ^ p) (w * (1 * p * x ^ (p - 1))) x :=
      (hpow.const_mul w).const_add (1 - w)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - w + w * t ^ p))
        ((w * (1 * p * x ^ (p - 1))) / (1 - w + w * x ^ p)) x :=
      hlin.log (one_sub_add_mul_rpow_pos hx hw0 hw1).ne'
    convert hlog.div_const p using 1
    field_simp [hp]

/-- Explicit derivative of `t ↦ Real.log (unitPowerMean p t w)` at `x > 0` for `0 ≤ w ≤ 1`. -/
theorem deriv_log_unitPowerMean_arg (p : ℝ) {x w : ℝ} (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    deriv (fun t ↦ Real.log (unitPowerMean p t w)) x =
      w * x ^ (p - 1) / (1 - w + w * x ^ p) :=
  (hasDerivAt_log_unitPowerMean_arg p hx hw0 hw1).deriv

/-- Differentiability of `t ↦ unitPowerMean p t w` at any `x > 0` for `0 ≤ w ≤ 1`. -/
theorem hasDerivAt_unitPowerMean_arg (p : ℝ) {x w : ℝ} (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasDerivAt (fun t ↦ unitPowerMean p t w)
      (unitPowerMean p x w * (w * x ^ (p - 1) / (1 - w + w * x ^ p))) x := by
  have heq : (fun t ↦ unitPowerMean p t w) =ᶠ[𝓝 x]
      fun t ↦ Real.exp (Real.log (unitPowerMean p t w)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (Real.exp_log (unitPowerMean_pos ht hw0 hw1)).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hexp := (hasDerivAt_log_unitPowerMean_arg p hx hw0 hw1).exp
  rwa [Real.exp_log (unitPowerMean_pos hx hw0 hw1)] at hexp

/-- Explicit derivative of `t ↦ unitPowerMean p t w` at `x > 0` for `0 ≤ w ≤ 1`. -/
theorem deriv_unitPowerMean_arg (p : ℝ) {x w : ℝ} (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    deriv (fun t ↦ unitPowerMean p t w) x =
      unitPowerMean p x w * (w * x ^ (p - 1) / (1 - w + w * x ^ p)) :=
  (hasDerivAt_unitPowerMean_arg p hx hw0 hw1).deriv

/-- For `0 < w ≤ 1`, `x ↦ unitPowerMean p x w` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_unitPowerMean_arg (p : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    StrictMonoOn (fun x ↦ unitPowerMean p x w) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (fun t ↦ unitPowerMean p t w) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_unitPowerMean_arg p hx hw0.le hw1).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [deriv_unitPowerMean_arg p hx hw0.le hw1]
  have hm : 0 < unitPowerMean p x w := unitPowerMean_pos hx hw0.le hw1
  have hxp : 0 < x ^ (p - 1) := rpow_pos_of_pos hx (p - 1)
  have hden : 0 < 1 - w + w * x ^ p := one_sub_add_mul_rpow_pos hx hw0.le hw1
  positivity

/-- For `0 ≤ w ≤ 1`, `x ↦ unitPowerMean p x w` is monotone on `(0, ∞)`. -/
theorem monotoneOn_unitPowerMean_arg (p : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    MonotoneOn (fun x ↦ unitPowerMean p x w) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hw0 with rfl | hw0'
  · intro x _ y _ _
    simp
  · exact (strictMonoOn_unitPowerMean_arg p hw0' hw1).monotoneOn

/-! ### Strict and weak monotonicity in the order `p` -/

private lemma hasDerivAt_one_sub_add_mul_rpow_order {x w : ℝ} (hx0 : 0 < x) (p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ 1 - w + w * x ^ q) (w * Real.log x * x ^ p) p := by
  have hpow : HasDerivAt (fun q : ℝ ↦ x ^ q) (Real.log x * 1 * x ^ p) p :=
    (hasDerivAt_id' p).const_rpow hx0
  convert (hpow.const_mul w).const_add (1 - w) using 1
  ring

private lemma hasDerivAt_log_one_sub_add_mul_rpow_order {x w : ℝ} (hx0 : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ Real.log (1 - w + w * x ^ q))
      ((w * Real.log x * x ^ p) / (1 - w + w * x ^ p)) p :=
  (hasDerivAt_one_sub_add_mul_rpow_order hx0 p).log
    (one_sub_add_mul_rpow_pos hx0 hw0 hw1).ne'

private lemma strictConvexOn_log_one_sub_add_mul_rpow {x w : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    StrictConvexOn ℝ univ (fun p : ℝ ↦ Real.log (1 - w + w * x ^ p)) := by
  let g : ℝ → ℝ := fun p ↦ Real.log (1 - w + w * x ^ p)
  let g' : ℝ → ℝ := fun p ↦ (w * Real.log x * x ^ p) / (1 - w + w * x ^ p)
  let g'' : ℝ → ℝ :=
    fun p ↦ (w * (1 - w) * (Real.log x) ^ 2 * x ^ p) / (1 - w + w * x ^ p) ^ 2
  have hg_deriv : ∀ p : ℝ, HasDerivAt g (g' p) p :=
    hasDerivAt_log_one_sub_add_mul_rpow_order hx0 hw0.le hw1.le
  have hg'_deriv : ∀ p : ℝ, HasDerivAt g' (g'' p) p := by
    intro p
    have hpow : HasDerivAt (fun q : ℝ ↦ x ^ q) (Real.log x * 1 * x ^ p) p :=
      (hasDerivAt_id' p).const_rpow hx0
    have hnum : HasDerivAt (fun q : ℝ ↦ w * Real.log x * x ^ q)
        ((w * Real.log x) * (Real.log x * 1 * x ^ p)) p :=
      hpow.const_mul (w * Real.log x)
    have hden := hasDerivAt_one_sub_add_mul_rpow_order (w := w) hx0 p
    have hne : 1 - w + w * x ^ p ≠ 0 := (one_sub_add_mul_rpow_pos hx0 hw0.le hw1.le).ne'
    convert hnum.div hden hne using 1
    ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun p ↦ (hg_deriv p).continuousAt
  have hg'_strictMono : StrictMono g' := by
    refine strictMono_of_deriv_pos fun p ↦ ?_
    rw [(hg'_deriv p).deriv]
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hx1
    have hxp : 0 < x ^ p := rpow_pos_of_pos hx0 p
    have hden : 0 < 1 - w + w * x ^ p := one_sub_add_mul_rpow_pos hx0 hw0.le hw1.le
    positivity
  have hderiv_eq : deriv g = g' := funext fun p ↦ (hg_deriv p).deriv
  exact StrictMono.strictConvexOn_univ_of_deriv hg_cont (hderiv_eq ▸ hg'_strictMono)

/-- For `0 < x` with `x ≠ 1` and `0 < w < 1`, the order map `p ↦ unitPowerMean p x w` is
strictly increasing on all of `ℝ`. -/
theorem strictMono_unitPowerMean_order {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    StrictMono (fun p ↦ unitPowerMean p x w) := by
  -- Step 1: Establish strict convexity of `g(p) = log(1 - w + w * x ^ p)` and its value/slope at 0.
  let g : ℝ → ℝ := fun p ↦ Real.log (1 - w + w * x ^ p)
  let s : ℝ → ℝ := fun p ↦ if p = 0 then w * Real.log x else g p / p
  have hconv : StrictConvexOn ℝ univ g :=
    strictConvexOn_log_one_sub_add_mul_rpow hx0 hx1 hw0 hw1
  have hg0_val : g 0 = 0 := by simp [g]
  have hg0_deriv : HasDerivAt g (w * Real.log x) 0 := by
    simpa [g] using hasDerivAt_log_one_sub_add_mul_rpow_order hx0 hw0.le hw1.le 0
  -- Step 2: Deduce global strict monotonicity of the divided-difference slope `s(p)`.
  have hs_strictMono : StrictMono s := by
    intro p₁ p₂ hp
    by_cases hp1 : p₁ = 0 <;> by_cases hp2 : p₂ = 0
    · subst hp1 hp2
      exact absurd hp (lt_irrefl 0)
    · subst hp1
      have hlt := hconv.lt_slope_of_hasDerivAt (mem_univ 0) (mem_univ p₂) hp hg0_deriv
      simpa [s, hp2, slope_def_field, hg0_val] using hlt
    · subst hp2
      have hlt := hconv.slope_lt_of_hasDerivAt (mem_univ p₁) (mem_univ 0) hp hg0_deriv
      simpa [s, hp1, slope_def_field, hg0_val, neg_div_neg_eq] using hlt
    · have hlt := hconv.secant_strict_mono (mem_univ 0) (mem_univ p₁) (mem_univ p₂) hp1 hp2 hp
      simpa [s, hp1, hp2, hg0_val] using hlt
  -- Step 3: Lift strict monotonicity through `Real.exp` since `unitPowerMean p x w = exp (s p)`.
  have hexp_eq : (fun p ↦ unitPowerMean p x w) = fun p ↦ Real.exp (s p) := by
    ext p
    by_cases hp : p = 0
    · subst hp
      simp [s, Real.rpow_def_of_pos hx0, mul_comm]
    · simp only [s, hp, ↓reduceIte, unitPowerMean_of_ne hp]
      rw [Real.rpow_def_of_pos (one_sub_add_mul_rpow_pos hx0 hw0.le hw1.le), mul_one_div]
  rw [hexp_eq]
  exact Real.exp_strictMono.comp hs_strictMono

/-- For `0 < x` and `0 ≤ w ≤ 1`, the order map `p ↦ unitPowerMean p x w` is monotone on `ℝ`. -/
theorem monotone_unitPowerMean_order {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Monotone (fun p ↦ unitPowerMean p x w) := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [monotone_const]
  rcases eq_or_lt_of_le hw0 with rfl | hw0'
  · simp [monotone_const]
  rcases eq_or_lt_of_le hw1 with rfl | hw1'
  · simp [hx.le, monotone_const]
  exact (strictMono_unitPowerMean_order hx hx1 hw0' hw1').monotone

/-- Weighted power mean inequality below the geometric mean for nonpositive order `p ≤ 0`. -/
theorem unitPowerMean_le_rpow_of_nonpos {p x w : ℝ} (hp : p ≤ 0) (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    unitPowerMean p x w ≤ x ^ w := by
  simpa using monotone_unitPowerMean_order hx hw0 hw1 hp

/-- Weighted power mean inequality above the geometric mean for nonnegative order `0 ≤ p`. -/
theorem rpow_le_unitPowerMean_of_nonneg {p x w : ℝ} (hp : 0 ≤ p) (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    x ^ w ≤ unitPowerMean p x w := by
  simpa using monotone_unitPowerMean_order hx hw0 hw1 hp

/-- Weighted power mean inequality below the arithmetic mean for order `p ≤ 1`. -/
theorem unitPowerMean_le_arithMean_of_le_one {p x w : ℝ} (hp : p ≤ 1) (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    unitPowerMean p x w ≤ 1 - w + w * x := by
  simpa using monotone_unitPowerMean_order hx hw0 hw1 hp

/-- Weighted power mean inequality above the harmonic mean for order `-1 ≤ p`. -/
theorem harmonicMean_le_unitPowerMean_of_neg_one_le {p x w : ℝ} (hp : -1 ≤ p) (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    x / ((1 - w) * x + w) ≤ unitPowerMean p x w := by
  rw [← unitPowerMean_neg_one hx hw0 hw1]
  exact monotone_unitPowerMean_order hx hw0 hw1 hp

/-! ### Boundary limits at `x = 1` and `x = 0⁺` -/

/-- For every `p, w : ℝ`, `unitPowerMean p x w → 1` as `x → 1`. -/
theorem tendsto_unitPowerMean_arg_one (p w : ℝ) :
    Tendsto (fun x ↦ unitPowerMean p x w) (𝓝 1) (𝓝 1) := by
  by_cases hp : p = 0
  · subst hp
    simpa [unitPowerMean_zero] using
      (continuousAt_rpow_const 1 w (Or.inl one_ne_zero)).tendsto
  · have hpow : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝 1) (𝓝 1) := by
      simpa using (continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto
    have hbase : Tendsto (fun x : ℝ ↦ 1 - w + w * x ^ p) (𝓝 1) (𝓝 (1 - w + w * 1)) :=
      (tendsto_const_nhds.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hpow)
    rw [mul_one, sub_add_cancel] at hbase
    have hrpow : Tendsto (fun x : ℝ ↦ (1 - w + w * x ^ p) ^ (1 / p))
        (𝓝 1) (𝓝 ((1 : ℝ) ^ (1 / p))) :=
      hbase.rpow_const (Or.inl one_ne_zero)
    rw [one_rpow] at hrpow
    simpa [unitPowerMean_of_ne hp] using hrpow

private lemma tendsto_rpow_zero_right {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Tendsto (fun x : ℝ ↦ x ^ a) (𝓝 0) (𝓝 ((0 : ℝ) ^ a)) :=
    (continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- For positive order `0 < p` and weight `0 ≤ w < 1`, `unitPowerMean p x w → (1 - w) ^ (1 / p)`
as `x → 0⁺`. -/
theorem tendsto_unitPowerMean_zero_right_of_pos {p w : ℝ} (hp : 0 < p)
    (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Tendsto (fun x ↦ unitPowerMean p x w) (𝓝[>] 0) (𝓝 ((1 - w) ^ (1 / p))) := by
  have heq : (fun x ↦ unitPowerMean p x w) =ᶠ[𝓝[>] 0]
      fun x ↦ Real.exp (Real.log (1 - w + w * x ^ p) / p) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← Real.exp_log (unitPowerMean_pos hx hw0 hw1.le), log_unitPowerMean hx hw0 hw1.le]
    simp [hp.ne']
  refine Tendsto.congr' heq.symm ?_
  have hpow : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := tendsto_rpow_zero_right hp
  have hbase : Tendsto (fun x : ℝ ↦ 1 - w + w * x ^ p) (𝓝[>] 0) (𝓝 (1 - w)) := by
    simpa using (tendsto_const_nhds.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hpow)
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 - w + w * x ^ p))
      (𝓝[>] 0) (𝓝 (Real.log (1 - w))) :=
    (continuousAt_log h1w.ne').tendsto.comp hbase
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log (1 - w + w * x ^ p) / p))
      (𝓝[>] 0) (𝓝 (Real.exp (Real.log (1 - w) / p))) :=
    continuous_exp.continuousAt.tendsto.comp (hlog.div_const p)
  rwa [← mul_one_div, ← Real.rpow_def_of_pos h1w] at hexp

/-- For nonpositive order `p ≤ 0` and positive weight `0 < w ≤ 1`, `unitPowerMean p x w → 0`
as `x → 0⁺`. -/
theorem tendsto_unitPowerMean_zero_right_of_nonpos {p w : ℝ} (hp : p ≤ 0)
    (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun x ↦ unitPowerMean p x w) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simpa [unitPowerMean_zero] using tendsto_rpow_zero_right hw0
  · have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ), unitPowerMean p x w ≤ w ^ (1 / p) * x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [unitPowerMean_of_ne hp'.ne]
      have hwxp : 0 < w * x ^ p := mul_pos hw0 (rpow_pos_of_pos hx p)
      have hbase : w * x ^ p ≤ 1 - w + w * x ^ p := le_add_of_nonneg_left (sub_nonneg.mpr hw1)
      have h1p : 1 / p ≤ 0 := (one_div_neg.mpr hp').le
      calc
        (1 - w + w * x ^ p) ^ (1 / p) ≤ (w * x ^ p) ^ (1 / p) :=
          rpow_le_rpow_of_nonpos hwxp hbase h1p
        _ = w ^ (1 / p) * (x ^ p) ^ (1 / p) := mul_rpow hw0.le (rpow_pos_of_pos hx p).le
        _ = w ^ (1 / p) * x := by rw [← rpow_mul hx.le, mul_one_div_cancel hp'.ne, rpow_one]
    have hnonneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ unitPowerMean p x w := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (unitPowerMean_pos hx hw0.le hw1).le
    have hlin : Tendsto (fun x : ℝ ↦ w ^ (1 / p) * x) (𝓝[>] 0) (𝓝 (w ^ (1 / p) * 0)) :=
      tendsto_const_nhds.mul ((tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hlin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin hnonneg hle

/-! ### Concrete evaluation and sharpness witnesses -/

/-- At `(x, w) = (4, 1 / 2)`, the harmonic (`p = -1`), geometric (`p = 0`), and arithmetic
(`p = 1`) unit power means evaluate to `8 / 5`, `2`, and `5 / 2`. -/
theorem unitPowerMean_witness_half :
    unitPowerMean (-1) 4 (1 / 2) = 8 / 5 ∧
      unitPowerMean 0 4 (1 / 2) = 2 ∧
      unitPowerMean 1 4 (1 / 2) = 5 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unitPowerMean_neg_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [unitPowerMean_zero, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← rpow_mul (by norm_num)]
    norm_num
  · rw [unitPowerMean_one]
    norm_num

/-- Strict separation of the harmonic, geometric, and arithmetic unit power means at
`(x, w) = (4, 1 / 2)`. -/
theorem unitPowerMean_strictMono_witness :
    unitPowerMean (-1) 4 (1 / 2) < unitPowerMean 0 4 (1 / 2) ∧
      unitPowerMean 0 4 (1 / 2) < unitPowerMean 1 4 (1 / 2) := by
  have hmono := strictMono_unitPowerMean_order (x := 4) (by norm_num) (by norm_num)
    (w := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨hmono (by norm_num), hmono (by norm_num)⟩

/-- Domain-sharpness witness for `w ≤ 1`: at `(p, x, w) = (-1, 4, 2)`, the unit power mean
becomes strictly negative (`-2 < 0`). -/
theorem unitPowerMean_outside_weight_neg_witness :
    unitPowerMean (-1) 4 2 = -2 ∧ unitPowerMean (-1) 4 2 < 0 := by
  have hval : unitPowerMean (-1) 4 2 = -2 := by
    rw [unitPowerMean_of_ne (by norm_num)]
    norm_num
  exact ⟨hval, by linarith⟩

end Real
