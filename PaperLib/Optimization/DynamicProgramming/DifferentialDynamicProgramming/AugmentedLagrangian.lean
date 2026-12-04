module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Quadratic Augmented Lagrangian Penalties and Multiplier Updates

This module develops the one-sided inequality and equality Augmented Lagrangian penalty terms,
stage-wise path Augmented Lagrangian objective, and dual/penalty update rules used in
Differential Dynamic Programming (DDP) under standard Lean axioms:

- `PaperLib.Optimization.ineqActiveIndicator`: active-set indicator `1` on
  `{0 ≤ g ∨ 0 < lam}` and `0` otherwise, with `ineqActiveIndicator_apply`.
- `PaperLib.Optimization.ineqAugTerm`: piecewise-quadratic inequality penalty term
  `lam * g + ineqActiveIndicator g lam * mu * g ^ 2`, with `ineqAugTerm_apply`,
  `ineqAugTerm_eq_of_pos_lam`, `ineqAugTerm_eq_of_zero_lam`, and `ineqAugTerm_pos_of_pos`.
- `PaperLib.Optimization.eqAugTerm` and `PaperLib.Optimization.pathAugLag`: equality penalty
  term `eta * h + kappa * h ^ 2` and finite-sum stage Augmented Lagrangian
  `L + (∑ i, ineqAugTerm (lam i) (mu i) (g i)) + ∑ j, eqAugTerm (eta j) (kappa j) (h j)`.
- `PaperLib.Optimization.hasDerivAt_ineqAugTerm`,
  `PaperLib.Optimization.contDiff_one_ineqAugTerm`,
  `PaperLib.Optimization.hasDerivAt_ineqAugTerm_deriv`, and
  `PaperLib.Optimization.not_differentiableAt_deriv_ineqAugTerm_zero`: everywhere `C¹`
  differentiability and first derivative of `g ↦ ineqAugTerm lam mu g` for `0 ≤ lam`
  (including at `g₀ = 0` when `lam = 0`), second derivative away from `(lam = 0 ∧ g₀ = 0)`,
  and non-differentiability of the first derivative at `g₀ = 0` when `lam = 0` and `0 < mu`.
- `PaperLib.Optimization.updateIneqMultiplier`, `PaperLib.Optimization.updateEqMultiplier`,
  and `PaperLib.Optimization.updatePenalty`: projected inequality multiplier update
  `max 0 (lam + mu * g)`, equality multiplier update `eta + kappa * h`, and geometric penalty
  update `gamma * mu`, with nonnegativity (`updateIneqMultiplier_nonneg`), strict penalty
  growth (`updatePenalty_gt`), and KKT complementarity fixed-point characterization
  (`updateIneqMultiplier_fixed_iff`).

## Main definitions

- `PaperLib.Optimization.ineqActiveIndicator`: active-set indicator for an inequality constraint.
- `PaperLib.Optimization.ineqAugTerm`: piecewise-quadratic inequality Augmented Lagrangian term.
- `PaperLib.Optimization.eqAugTerm`: quadratic equality Augmented Lagrangian term.
- `PaperLib.Optimization.pathAugLag`: finite-sum stage-wise path Augmented Lagrangian objective.
- `PaperLib.Optimization.updateIneqMultiplier`: projected inequality multiplier update.
- `PaperLib.Optimization.updateEqMultiplier`: equality multiplier update.
- `PaperLib.Optimization.updatePenalty`: geometric penalty parameter update.

## Main results

- `PaperLib.Optimization.ineqActiveIndicator_apply`,
  `PaperLib.Optimization.ineqActiveIndicator_of_nonneg`,
  `PaperLib.Optimization.ineqActiveIndicator_of_pos_lam`,
  `PaperLib.Optimization.ineqActiveIndicator_of_neg`.
- `PaperLib.Optimization.ineqAugTerm_apply`,
  `PaperLib.Optimization.ineqAugTerm_zero_right`,
  `PaperLib.Optimization.ineqAugTerm_eq_of_pos_lam`,
  `PaperLib.Optimization.ineqAugTerm_eq_of_zero_lam`,
  `PaperLib.Optimization.ineqAugTerm_pos_of_pos`.
- `PaperLib.Optimization.eqAugTerm_apply`, `PaperLib.Optimization.eqAugTerm_zero_right`,
  `PaperLib.Optimization.pathAugLag_apply`, `PaperLib.Optimization.pathAugLag_zero_constraints`.
- `PaperLib.Optimization.hasDerivAt_ineqAugTerm`,
  `PaperLib.Optimization.contDiff_one_ineqAugTerm`,
  `PaperLib.Optimization.hasDerivAt_ineqAugTerm_deriv`,
  `PaperLib.Optimization.not_differentiableAt_deriv_ineqAugTerm_zero`.
- `PaperLib.Optimization.updateIneqMultiplier_apply`,
  `PaperLib.Optimization.updateIneqMultiplier_nonneg`,
  `PaperLib.Optimization.updateIneqMultiplier_fixed_iff`,
  `PaperLib.Optimization.updateEqMultiplier_apply`,
  `PaperLib.Optimization.updatePenalty_apply`, `PaperLib.Optimization.updatePenalty_gt`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- D. M. Murray and S. J. Yakowitz, *Constrained differential dynamic programming and its
  application to multireservoir control*, Water Resources Research, 1979,
  doi:10.1029/wr015i005p01017.
- R. Glowinski and P. Le Tallec, *Augmented Lagrangian and Operator-Splitting Methods in
  Nonlinear Mechanics*, SIAM, 1989, doi:10.1137/1.9781611970838.
-/

public section

noncomputable section

namespace PaperLib.Optimization

/-! ### Penalty terms and path Augmented Lagrangian -/

section PenaltyTerms

/-- Active-set indicator for an inequality constraint `g ≤ 0` with Lagrange multiplier `lam`:
evaluates to `1` when `0 ≤ g ∨ 0 < lam` and `0` otherwise. -/
def ineqActiveIndicator (g lam : ℝ) : ℝ :=
  if 0 ≤ g ∨ 0 < lam then 1 else 0

/-- Pointwise evaluation of `PaperLib.Optimization.ineqActiveIndicator`. -/
lemma ineqActiveIndicator_apply (g lam : ℝ) :
    ineqActiveIndicator g lam = if 0 ≤ g ∨ 0 < lam then 1 else 0 := by
  rfl

/-- On `{0 ≤ g}`, the active-set indicator `ineqActiveIndicator g lam` equals `1`. -/
@[simp]
theorem ineqActiveIndicator_of_nonneg {g lam : ℝ} (hg : 0 ≤ g) :
    ineqActiveIndicator g lam = 1 := by
  simp [ineqActiveIndicator_apply, hg]

/-- For strictly positive multiplier `0 < lam`, `ineqActiveIndicator g lam` equals `1`. -/
@[simp]
theorem ineqActiveIndicator_of_pos_lam {g lam : ℝ} (hlam : 0 < lam) :
    ineqActiveIndicator g lam = 1 := by
  simp [ineqActiveIndicator_apply, hlam]

/-- When `g < 0` and `lam ≤ 0`, the active-set indicator `ineqActiveIndicator g lam` vanishes. -/
@[simp]
theorem ineqActiveIndicator_of_neg {g lam : ℝ} (hg : g < 0) (hlam : lam ≤ 0) :
    ineqActiveIndicator g lam = 0 := by
  simp [ineqActiveIndicator_apply, not_le.mpr hg, not_lt.mpr hlam]

/-- Piecewise-quadratic Augmented Lagrangian penalty term
`lam * g + ineqActiveIndicator g lam * mu * g ^ 2` for an inequality constraint `g ≤ 0`.
Uses the unhalved quadratic weight `mu` (so the penalty derivative has factor `2 * mu`,
whereas `updateIneqMultiplier` uses dual step `mu`). -/
def ineqAugTerm (lam mu g : ℝ) : ℝ :=
  lam * g + ineqActiveIndicator g lam * mu * g ^ 2

/-- Pointwise evaluation of `PaperLib.Optimization.ineqAugTerm`. -/
lemma ineqAugTerm_apply (lam mu g : ℝ) :
    ineqAugTerm lam mu g = lam * g + ineqActiveIndicator g lam * mu * g ^ 2 := by
  rfl

/-- At `g = 0`, the inequality Augmented Lagrangian term `ineqAugTerm lam mu 0` vanishes. -/
@[simp]
theorem ineqAugTerm_zero_right (lam mu : ℝ) :
    ineqAugTerm lam mu 0 = 0 := by
  simp [ineqAugTerm_apply]

/-- Quadratic Augmented Lagrangian penalty term `eta * h + kappa * h ^ 2` for an equality
constraint `h = 0`. Uses the unhalved quadratic weight `kappa` (whereas `updateEqMultiplier`
uses dual step `kappa`). -/
def eqAugTerm (eta kappa h : ℝ) : ℝ :=
  eta * h + kappa * h ^ 2

/-- Pointwise evaluation of `PaperLib.Optimization.eqAugTerm`. -/
lemma eqAugTerm_apply (eta kappa h : ℝ) :
    eqAugTerm eta kappa h = eta * h + kappa * h ^ 2 := by
  rfl

/-- At `h = 0`, the equality Augmented Lagrangian term `eqAugTerm eta kappa 0` vanishes. -/
@[simp]
theorem eqAugTerm_zero_right (eta kappa : ℝ) :
    eqAugTerm eta kappa 0 = 0 := by
  simp [eqAugTerm_apply]

/-- Stage-wise path Augmented Lagrangian objective combining base stage cost `L`, inequality
constraints `g ≤ 0` with multipliers `lam` and penalties `mu`, and equality constraints `h = 0`
with multipliers `eta` and penalties `kappa`. -/
def pathAugLag {p q : Type*} [Fintype p] [Fintype q]
    (L : ℝ) (g : p → ℝ) (h : q → ℝ) (lam mu : p → ℝ) (eta kappa : q → ℝ) : ℝ :=
  L + (∑ i, ineqAugTerm (lam i) (mu i) (g i)) +
    ∑ j, eqAugTerm (eta j) (kappa j) (h j)

/-- Pointwise evaluation of `PaperLib.Optimization.pathAugLag`. -/
lemma pathAugLag_apply {p q : Type*} [Fintype p] [Fintype q]
    (L : ℝ) (g : p → ℝ) (h : q → ℝ) (lam mu : p → ℝ) (eta kappa : q → ℝ) :
    pathAugLag L g h lam mu eta kappa =
      L + (∑ i, ineqAugTerm (lam i) (mu i) (g i)) +
        ∑ j, eqAugTerm (eta j) (kappa j) (h j) := by
  rfl

/-- When all inequality and equality path constraints vanish, `pathAugLag` reduces to `L`. -/
@[simp]
theorem pathAugLag_zero_constraints {p q : Type*} [Fintype p] [Fintype q]
    (L : ℝ) (lam mu : p → ℝ) (eta kappa : q → ℝ) :
    pathAugLag L 0 0 lam mu eta kappa = L := by
  simp [pathAugLag_apply]

/-- When the multiplier `lam` is strictly positive, `ineqAugTerm lam mu g` reduces to the
everywhere-quadratic expression `lam * g + mu * g ^ 2`. -/
@[simp]
theorem ineqAugTerm_eq_of_pos_lam {lam mu g : ℝ} (hlam : 0 < lam) :
    ineqAugTerm lam mu g = lam * g + mu * g ^ 2 := by
  simp [ineqAugTerm_apply, hlam]

/-- When the multiplier `lam = 0`, `ineqAugTerm 0 mu g` vanishes on `{g < 0}` and equals
`mu * g ^ 2` on `{0 ≤ g}`. -/
@[simp]
theorem ineqAugTerm_eq_of_zero_lam (mu g : ℝ) :
    ineqAugTerm 0 mu g = if 0 ≤ g then mu * g ^ 2 else 0 := by
  simp only [ineqAugTerm_apply, ineqActiveIndicator_apply, zero_mul, zero_add,
    lt_irrefl, or_false]
  split_ifs <;> ring

/-- For nonnegative multiplier `0 ≤ lam`, strictly positive penalty `0 < mu`, and violated
constraint `0 < g`, the inequality penalty term `ineqAugTerm lam mu g` is strictly positive. -/
theorem ineqAugTerm_pos_of_pos {lam mu g : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hg : 0 < g) :
    0 < ineqAugTerm lam mu g := by
  simp only [ineqAugTerm_apply, ineqActiveIndicator_apply]
  split_ifs with h
  · have hlin : 0 ≤ lam * g := mul_nonneg hlam hg.le
    have hquad : 0 < 1 * mu * g ^ 2 := by positivity
    linarith
  · exact absurd (Or.inl hg.le) h

end PenaltyTerms

/-! ### First and second derivatives of `ineqAugTerm` -/

section Derivatives

open Filter in
open scoped Topology in
/-- For every `0 ≤ lam` and every `g₀ : ℝ` (including the switching boundary `g₀ = 0` when
`lam = 0`), `g ↦ ineqAugTerm lam mu g` is differentiable at `g₀` with derivative
`lam + 2 * ineqActiveIndicator g₀ lam * mu * g₀`. -/
theorem hasDerivAt_ineqAugTerm {lam : ℝ} (hlam : 0 ≤ lam) (mu g₀ : ℝ) :
    HasDerivAt (fun g ↦ ineqAugTerm lam mu g)
      (lam + 2 * ineqActiveIndicator g₀ lam * mu * g₀) g₀ := by
  rcases lt_or_eq_of_le hlam with hpos | rfl
  · have hfun : (fun g ↦ ineqAugTerm lam mu g) = fun g ↦ lam * g + mu * g ^ 2 :=
      funext fun g ↦ ineqAugTerm_eq_of_pos_lam hpos
    rw [hfun]
    have hind : ineqActiveIndicator g₀ lam = 1 := by simp [hpos]
    rw [hind]
    have hd : HasDerivAt (fun g : ℝ ↦ lam * g + mu * g ^ 2)
        (lam * 1 + mu * (2 * g₀ ^ (2 - 1))) g₀ :=
      ((hasDerivAt_id g₀).const_mul lam).add ((hasDerivAt_pow 2 g₀).const_mul mu)
    convert hd using 1
    ring
  · have hfun : (fun g ↦ ineqAugTerm 0 mu g) = fun g ↦ if 0 ≤ g then mu * g ^ 2 else 0 :=
      funext fun g ↦ ineqAugTerm_eq_of_zero_lam mu g
    rw [hfun]
    rcases lt_trichotomy g₀ 0 with hg₀ | rfl | hg₀
    · have hev : (fun g ↦ if 0 ≤ g then mu * g ^ 2 else 0) =ᶠ[𝓝 g₀] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hg₀] with g hg
        simp [not_le.mpr hg]
      have hd : 0 + 2 * ineqActiveIndicator g₀ 0 * mu * g₀ = 0 := by
        simp [ineqActiveIndicator_of_neg hg₀ le_rfl]
      rw [hd]
      exact (hasDerivAt_const g₀ (0 : ℝ)).congr_of_eventuallyEq hev
    · have hd : (0 : ℝ) + 2 * ineqActiveIndicator 0 0 * mu * 0 = 0 := by ring
      rw [hd, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hden : 0 < |mu| + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hden)] with g hg
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hg
      have hmu_g : |mu| * |g| ≤ ε := by
        have hmul : |g| * (|mu| + 1) < ε := (lt_div_iff₀ hden).mp hg
        nlinarith [abs_nonneg g]
      simp only [le_rfl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, smul_zero, Real.norm_eq_abs]
      split_ifs with hge
      · rw [abs_mul, abs_pow, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmu_g (abs_nonneg g)
      · rw [abs_zero]
        exact mul_nonneg hε.le (abs_nonneg g)
    · have hev : (fun g ↦ if 0 ≤ g then mu * g ^ 2 else 0) =ᶠ[𝓝 g₀] fun g ↦ mu * g ^ 2 := by
        filter_upwards [eventually_gt_nhds hg₀] with g hg
        simp [hg.le]
      have hd : 0 + 2 * ineqActiveIndicator g₀ 0 * mu * g₀ = 2 * mu * g₀ := by
        simp [hg₀.le]
      rw [hd]
      have hpow : HasDerivAt (fun g ↦ mu * g ^ 2) (2 * mu * g₀) g₀ := by
        convert (hasDerivAt_pow 2 g₀).const_mul mu using 1
        ring
      exact hpow.congr_of_eventuallyEq hev

private lemma deriv_ineqAugTerm_zero_lam (mu : ℝ) :
    deriv (fun g ↦ ineqAugTerm 0 mu g) = fun g : ℝ ↦ 2 * mu * max g 0 := by
  ext g
  rw [(hasDerivAt_ineqAugTerm le_rfl mu g).deriv]
  simp only [ineqActiveIndicator_apply, zero_add, lt_irrefl, or_false]
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (not_le.mp h).le]; ring

/-- For every nonnegative multiplier `0 ≤ lam` and penalty `mu`, the inequality penalty
function `g ↦ ineqAugTerm lam mu g` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_ineqAugTerm {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) :
    ContDiff ℝ 1 (fun g ↦ ineqAugTerm lam mu g) := by
  rcases lt_or_eq_of_le hlam with hpos | rfl
  · have hfun : (fun g ↦ ineqAugTerm lam mu g) = fun g ↦ lam * g + mu * g ^ 2 :=
      funext fun g ↦ ineqAugTerm_eq_of_pos_lam hpos
    rw [hfun]
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun g ↦ (hasDerivAt_ineqAugTerm le_rfl mu g).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun g ↦ ineqAugTerm 0 mu g) =
        fun g ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * mu * max g 0) := by
      ext g
      rw [(hasDerivAt_ineqAugTerm le_rfl mu g).hasFDerivAt.fderiv]
      have hg_eq : (0 : ℝ) + 2 * ineqActiveIndicator g 0 * mu * g = 2 * mu * max g 0 :=
        (hasDerivAt_ineqAugTerm le_rfl mu g).deriv.symm.trans
          (congr_fun (deriv_ineqAugTerm_zero_lam mu) g)
      rw [hg_eq]
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (continuous_const.mul (continuous_id.max continuous_const))

open Filter in
open scoped Topology in
/-- Away from the nonsmooth switching point `(lam = 0 ∧ g₀ = 0)`, the first derivative
`g ↦ lam + 2 * ineqActiveIndicator g lam * mu * g` is differentiable at `g₀` with second
derivative `2 * ineqActiveIndicator g₀ lam * mu`. -/
theorem hasDerivAt_ineqAugTerm_deriv {lam : ℝ} (hlam : 0 ≤ lam) (mu g₀ : ℝ)
    (hne : lam = 0 → g₀ ≠ 0) :
    HasDerivAt (fun g ↦ lam + 2 * ineqActiveIndicator g lam * mu * g)
      (2 * ineqActiveIndicator g₀ lam * mu) g₀ := by
  rcases lt_or_eq_of_le hlam with hpos | rfl
  · have hfun : (fun g ↦ lam + 2 * ineqActiveIndicator g lam * mu * g) =
        fun g ↦ lam + 2 * mu * g := by
      ext g
      simp [hpos]
    have hind : 2 * ineqActiveIndicator g₀ lam * mu = 2 * mu := by
      simp [hpos]
    rw [hfun, hind]
    have hd : HasDerivAt (fun g : ℝ ↦ lam + 2 * mu * g) (0 + 2 * mu * 1) g₀ :=
      (hasDerivAt_const g₀ lam).add ((hasDerivAt_id g₀).const_mul (2 * mu))
    convert hd using 1
    ring
  · rcases lt_or_gt_of_ne (hne rfl) with hg₀ | hg₀
    · have hev : (fun g ↦ (0 : ℝ) + 2 * ineqActiveIndicator g 0 * mu * g) =ᶠ[𝓝 g₀]
          fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hg₀] with g hg
        simp [ineqActiveIndicator_of_neg hg le_rfl]
      have hd : 2 * ineqActiveIndicator g₀ 0 * mu = 0 := by
        simp [ineqActiveIndicator_of_neg hg₀ le_rfl]
      rw [hd]
      exact (hasDerivAt_const g₀ (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun g ↦ (0 : ℝ) + 2 * ineqActiveIndicator g 0 * mu * g) =ᶠ[𝓝 g₀]
          fun g ↦ 2 * mu * g := by
        filter_upwards [eventually_gt_nhds hg₀] with g hg
        simp [hg.le]
      have hd : 2 * ineqActiveIndicator g₀ 0 * mu = 2 * mu := by
        simp [hg₀.le]
      rw [hd]
      have hid : HasDerivAt (fun g ↦ 2 * mu * g) (2 * mu) g₀ := by
        simpa using (hasDerivAt_id g₀).const_mul (2 * mu)
      exact hid.congr_of_eventuallyEq hev

/-- At the switching point `lam = 0` and `g₀ = 0` with strictly positive penalty `0 < mu`, the
first derivative `g ↦ deriv (fun x ↦ ineqAugTerm 0 mu x) g` has left derivative `0` and right
derivative `2 * mu`, hence is not differentiable at `0`. -/
theorem not_differentiableAt_deriv_ineqAugTerm_zero {mu : ℝ} (hmu : 0 < mu) :
    ¬ DifferentiableAt ℝ (deriv (fun g ↦ ineqAugTerm 0 mu g)) 0 := by
  rw [deriv_ineqAugTerm_zero_lam mu]
  intro hdiff
  have hleft : HasDerivWithinAt (fun g : ℝ ↦ 2 * mu * max g 0) 0 (Set.Iic (0 : ℝ)) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ ?_) (by simp)
    rw [max_eq_right hx, mul_zero]
  have hright :
      HasDerivWithinAt (fun g : ℝ ↦ 2 * mu * max g 0) (2 * mu) (Set.Ici (0 : ℝ)) 0 := by
    have hmul :
        HasDerivWithinAt (fun g : ℝ ↦ (2 * mu) * g) ((2 * mu) * 1) (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).const_mul (2 * mu)
    rw [mul_one] at hmul
    refine hmul.congr (fun x hx ↦ ?_) (by simp)
    rw [max_eq_left hx]
  have huL : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) 0 := uniqueDiffWithinAt_Iic 0
  have huR : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have hdL := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huL).symm.trans
    (hleft.derivWithin huL)
  have hdR := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huR).symm.trans
    (hright.derivWithin huR)
  linarith

end Derivatives

/-! ### Multiplier and penalty update rules -/

section Updates

/-- Projected dual multiplier update `max 0 (lam + mu * g)` for an inequality constraint
`g ≤ 0`, using dual step size `mu` (distinct from the `2 * mu` derivative factor of the
unhalved quadratic term `ineqAugTerm`). -/
def updateIneqMultiplier (lam mu g : ℝ) : ℝ :=
  max 0 (lam + mu * g)

/-- Pointwise evaluation of `PaperLib.Optimization.updateIneqMultiplier`. -/
lemma updateIneqMultiplier_apply (lam mu g : ℝ) :
    updateIneqMultiplier lam mu g = max 0 (lam + mu * g) := by
  rfl

/-- Dual multiplier update `eta + kappa * h` for an equality constraint `h = 0`, using dual
step size `kappa` (distinct from the `2 * kappa` derivative factor of the unhalved quadratic
term `eqAugTerm`). -/
def updateEqMultiplier (eta kappa h : ℝ) : ℝ :=
  eta + kappa * h

/-- Pointwise evaluation of `PaperLib.Optimization.updateEqMultiplier`. -/
lemma updateEqMultiplier_apply (eta kappa h : ℝ) :
    updateEqMultiplier eta kappa h = eta + kappa * h := by
  rfl

/-- Geometric penalty parameter update `gamma * mu`. -/
def updatePenalty (gamma mu : ℝ) : ℝ :=
  gamma * mu

/-- Pointwise evaluation of `PaperLib.Optimization.updatePenalty`. -/
lemma updatePenalty_apply (gamma mu : ℝ) :
    updatePenalty gamma mu = gamma * mu := by
  rfl

/-- The projected inequality multiplier update is always nonnegative. -/
theorem updateIneqMultiplier_nonneg (lam mu g : ℝ) :
    0 ≤ updateIneqMultiplier lam mu g :=
  le_max_left 0 _

/-- When `1 < gamma` and `0 < mu`, the geometric penalty update strictly increases `mu`. -/
theorem updatePenalty_gt {gamma mu : ℝ} (hgamma : 1 < gamma) (hmu : 0 < mu) :
    mu < updatePenalty gamma mu := by
  rw [updatePenalty_apply]
  exact lt_mul_of_one_lt_left hmu hgamma

/-- For `0 ≤ lam` and `0 < mu`, `lam` is a fixed point of `updateIneqMultiplier lam mu g` if and
only if primal feasibility `g ≤ 0` and complementarity `lam * g = 0` hold. -/
theorem updateIneqMultiplier_fixed_iff {lam mu g : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    updateIneqMultiplier lam mu g = lam ↔ g ≤ 0 ∧ lam * g = 0 := by
  rw [updateIneqMultiplier_apply]
  constructor
  · intro hmax
    rcases max_cases (0 : ℝ) (lam + mu * g) with ⟨h0, hle⟩ | ⟨h0, _⟩
    · have hlam0 : lam = 0 := hmax.symm.trans h0
      rw [hlam0, zero_add] at hle
      exact ⟨nonpos_of_mul_nonpos_right hle hmu, by simp [hlam0]⟩
    · have hmul : mu * g = 0 := by linarith [h0.symm.trans hmax]
      have hg0 : g = 0 := (mul_eq_zero.mp hmul).resolve_left hmu.ne'
      simp [hg0]
  · rintro ⟨hg, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | rfl
    · rw [zero_add]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hmu.le hg)
    · rw [mul_zero, add_zero]
      exact max_eq_right hlam

end Updates

end PaperLib.Optimization
