/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.RichardsonExtrapolation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.NumericalAnalysis.FiniteDifference.UniformStencil
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fornberg Stencils, Richardson Extrapolation, Optimal Step Size, and Complex-Step Differentiation

Unified analytical foundations for high-order numerical differentiation under standard Lean axioms:
arbitrary-node Fornberg finite-difference stencils
(`PaperLib.NumericalDifferentiation.fornbergStencilWeights`,
`PaperLib.NumericalDifferentiation.fornbergStencilEval`) with polynomial exactness and uniqueness;
general `O(h ^ (n + 1 - m))` Taylor truncation bounds together with sharp Peano constants for
centered 3-point (`1/6`, `1/12`) and 5-point (`1/30`, `1/90`) stencils; general `k`-level
recursive Richardson extrapolation (`PaperLib.NumericalDifferentiation.richardsonTableau`)
eliminating `k` asymptotic error orders and bridging to `NumericalAnalysis.richardsonTableau`;
global minimization and uniqueness of the truncation–roundoff step size
(`PaperLib.NumericalDifferentiation.optimalStepSize`); and Squire–Trapp holomorphic complex-step
differentiation (`PaperLib.NumericalDifferentiation.complexStepDeriv`) at second and fourth order
with sharpness witnesses and a non-holomorphic counterexample.

## Main definitions

* `PaperLib.NumericalDifferentiation.fornbergStencilWeights`
* `PaperLib.NumericalDifferentiation.fornbergStencilEval`
* `PaperLib.NumericalDifferentiation.richardsonTableau`
* `PaperLib.NumericalDifferentiation.totalDifferentiationError`
* `PaperLib.NumericalDifferentiation.optimalStepSize`
* `PaperLib.NumericalDifferentiation.complexStepDeriv`

## Main results

* `PaperLib.NumericalDifferentiation.fornbergStencil_exact_on_polyDegLt`
* `PaperLib.NumericalDifferentiation.fornbergStencil_exact_on_polyNatDegreeLe`
* `PaperLib.NumericalDifferentiation.eq_fornbergStencilWeights_of_exact_polyDegLt`
* `PaperLib.NumericalDifferentiation.fornbergStencil_taylorError_bound`
* `PaperLib.NumericalDifferentiation.fornbergStencil_centered3_deriv1_error`
* `PaperLib.NumericalDifferentiation.fornbergStencil_centered3_deriv2_error`
* `PaperLib.NumericalDifferentiation.fornbergStencil_centered5_deriv1_error`
* `PaperLib.NumericalDifferentiation.fornbergStencil_centered5_deriv2_error`
* `PaperLib.NumericalDifferentiation.richardsonTableau_orderElimination`
* `PaperLib.NumericalDifferentiation.norm_richardsonTableau_sub_le_asymptotic`
* `PaperLib.NumericalDifferentiation.richardsonTableau_centered3_eq_centered5_deriv1`
* `PaperLib.NumericalDifferentiation.richardsonTableau_centered3_eq_centered5_deriv2`
* `PaperLib.NumericalDifferentiation.totalDifferentiationError_optimalStepSize`
* `PaperLib.NumericalDifferentiation.optimalStepSize_truncationRoundoff`
* `PaperLib.NumericalDifferentiation.optimalStepSize_strict_unique`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_secondOrder_error`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_fourthOrder_expansion`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_poly_exact_of_natDegree_le_two`
* `PaperLib.NumericalDifferentiation.complexStepDeriv_nonholomorphic_counterexample`

## References

* B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*,
  Mathematics of Computation 51(184) (1988), 699–706.
* J. N. Lyness and C. B. Moler, *Numerical differentiation of analytic functions*,
  SIAM Journal on Numerical Analysis 4(2) (1967), 202–210.
* W. Squire and G. Trapp, *Using complex variables to estimate derivatives of real functions*,
  SIAM Review 40(1) (1998), 110–112.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002.

## Tags

numerical differentiation, Fornberg stencils, Richardson extrapolation, optimal step size,
complex-step differentiation
-/

open scoped Polynomial Topology

namespace PaperLib.NumericalDifferentiation

public section

/-! ### 1. Arbitrary-Node Fornberg Finite-Difference Stencils -/

section FornbergStencil

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Arbitrary-node `m`-th derivative Fornberg finite-difference weights at `x₀` on `x : ι → K`. -/
noncomputable def fornbergStencilWeights (x : ι → K) (m : ℕ) (x₀ : K) (j : ι) : K :=
  NumericalAnalysis.fornbergWeight x m x₀ j

/-- Unapplied definitional characterization of `fornbergStencilWeights`. -/
theorem fornbergStencilWeights_def (x : ι → K) (m : ℕ) (x₀ : K) :
    fornbergStencilWeights x m x₀ =
      fun j ↦ (Polynomial.derivative^[m] (Lagrange.basis Finset.univ x j)).eval x₀ := by
  funext j; exact NumericalAnalysis.fornbergWeight_def x m x₀ j

/-- Pointwise evaluation formula for `fornbergStencilWeights`. -/
@[simp] theorem fornbergStencilWeights_apply (x : ι → K) (m : ℕ) (x₀ : K) (j : ι) :
    fornbergStencilWeights x m x₀ j =
      (Polynomial.derivative^[m] (Lagrange.basis Finset.univ x j)).eval x₀ :=
  NumericalAnalysis.fornbergWeight_apply x m x₀ j

/-- Evaluation of the `m`-th derivative Fornberg stencil on `x : ι → K` at `x₀` on `u : ι → E`. -/
noncomputable def fornbergStencilEval {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) (u : ι → E) : E :=
  NumericalAnalysis.fornbergEval x m x₀ u

/-- Unapplied definitional characterization of `fornbergStencilEval`. -/
theorem fornbergStencilEval_def {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) :
    fornbergStencilEval (E := E) x m x₀ =
      fun u ↦ ∑ j : ι, fornbergStencilWeights x m x₀ j • u j := by
  funext u; exact NumericalAnalysis.fornbergEval_def x m x₀ u

/-- Pointwise sum expansion of `fornbergStencilEval`. -/
@[simp] theorem fornbergStencilEval_apply {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) (u : ι → E) :
    fornbergStencilEval x m x₀ u = ∑ j : ι, fornbergStencilWeights x m x₀ j • u j :=
  NumericalAnalysis.fornbergEval_apply x m x₀ u

/-- Zero-order Fornberg weights coincide with Lagrange basis evaluations. -/
theorem fornbergStencilWeights_zero (x : ι → K) (x₀ : K) (j : ι) :
    fornbergStencilWeights x 0 x₀ j = (Lagrange.basis Finset.univ x j).eval x₀ :=
  NumericalAnalysis.fornbergWeight_zero x x₀ j

/-- Zero-order Fornberg weights at a stencil node satisfy the Kronecker delta relation. -/
theorem fornbergStencilWeights_zero_node {x : ι → K} (hx : Function.Injective x) (i j : ι) :
    fornbergStencilWeights x 0 (x i) j = if i = j then 1 else 0 :=
  NumericalAnalysis.fornbergWeight_zero_node hx i j

/-- Row-sum identity for `m = 0`: Fornberg interpolation weights sum to `1`. -/
theorem sum_fornbergStencilWeights_zero [Nonempty ι] {x : ι → K} (hx : Function.Injective x)
    (x₀ : K) : ∑ j : ι, fornbergStencilWeights x 0 x₀ j = 1 :=
  NumericalAnalysis.sum_fornbergWeight_zero hx x₀

/-- Row-sum identity for `m > 0`: Fornberg derivative weights sum to `0`. -/
theorem sum_fornbergStencilWeights_pos [Nonempty ι] {x : ι → K} (hx : Function.Injective x)
    {m : ℕ} (hm : 0 < m) (x₀ : K) : ∑ j : ι, fornbergStencilWeights x m x₀ j = 0 :=
  NumericalAnalysis.sum_fornbergWeight_pos hx hm x₀

/-- Evaluating a Fornberg stencil on the zero vector yields `0`. -/
theorem fornbergStencilEval_zero {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) : fornbergStencilEval x m x₀ (0 : ι → E) = 0 :=
  NumericalAnalysis.fornbergEval_zero_vec x m x₀

/-- Additivity of `fornbergStencilEval` in the sample vector. -/
theorem fornbergStencilEval_add {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) (u v : ι → E) :
    fornbergStencilEval x m x₀ (u + v) =
      fornbergStencilEval x m x₀ u + fornbergStencilEval x m x₀ v :=
  NumericalAnalysis.fornbergEval_add x m x₀ u v

/-- Subtractivity of `fornbergStencilEval` in the sample vector. -/
theorem fornbergStencilEval_sub {E : Type*} [AddCommGroup E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) (u v : ι → E) :
    fornbergStencilEval x m x₀ (u - v) =
      fornbergStencilEval x m x₀ u - fornbergStencilEval x m x₀ v :=
  NumericalAnalysis.fornbergEval_sub x m x₀ u v

/-- Scalar homogeneity of `fornbergStencilEval` in the sample vector. -/
theorem fornbergStencilEval_smul {E : Type*} [AddCommMonoid E] [Module K E]
    (x : ι → K) (m : ℕ) (x₀ : K) (c : K) (u : ι → E) :
    fornbergStencilEval x m x₀ (c • u) = c • fornbergStencilEval x m x₀ u :=
  NumericalAnalysis.fornbergEval_smul x m x₀ c u

/-- Commutation of `fornbergStencilEval` with `K`-linear maps. -/
theorem fornbergStencilEval_linearMap {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module K E] [Module K F] (L : E →ₗ[K] F) (x : ι → K) (m : ℕ) (x₀ : K) (u : ι → E) :
    L (fornbergStencilEval x m x₀ u) = fornbergStencilEval x m x₀ (fun j ↦ L (u j)) :=
  NumericalAnalysis.fornbergEval_linearMap L x m x₀ u

/-- Affine covariance of Fornberg weights under `c j ↦ x₀ + h * c j` (`h ≠ 0`). -/
theorem fornbergStencilWeights_affine (c : ι → K) (x₀ : K) {h : K} (hh : h ≠ 0) (m : ℕ) (j : ι) :
    fornbergStencilWeights (fun i ↦ x₀ + h * c i) m x₀ j =
      h⁻¹ ^ m * fornbergStencilWeights c m 0 j := by
  simpa using NumericalAnalysis.fornbergWeight_affine c x₀ hh m 0 j

/-- Affine covariance of `fornbergStencilEval` under `c j ↦ x₀ + h * c j` (`h ≠ 0`). -/
theorem fornbergStencilEval_affine {E : Type*} [AddCommMonoid E] [Module K E]
    (c : ι → K) (x₀ : K) {h : K} (hh : h ≠ 0) (m : ℕ) (u : ι → E) :
    fornbergStencilEval (fun i ↦ x₀ + h * c i) m x₀ u =
      (h⁻¹ ^ m) • fornbergStencilEval c m 0 u := by
  simpa using NumericalAnalysis.fornbergEval_affine c x₀ hh m 0 u

/-- Polynomial exactness of Fornberg stencils on all `p : K[X]` with `p.degree < Fintype.card ι`. -/
theorem fornbergStencil_exact_on_polyDegLt {x : ι → K} (hx : Function.Injective x)
    (m : ℕ) (x₀ : K) {p : K[X]} (hp : p.degree < Fintype.card ι) :
    fornbergStencilEval x m x₀ (fun j ↦ p.eval (x j)) = (Polynomial.derivative^[m] p).eval x₀ :=
  NumericalAnalysis.fornbergEval_poly hx m x₀ hp

/-- Companion `Fin (n + 1)` polynomial exactness for all `p : K[X]` with `p.natDegree ≤ n`. -/
theorem fornbergStencil_exact_on_polyNatDegreeLe {n : ℕ} {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (m : ℕ) (x₀ : K) {p : K[X]} (hp : p.natDegree ≤ n) :
    fornbergStencilEval x m x₀ (fun j ↦ p.eval (x j)) = (Polynomial.derivative^[m] p).eval x₀ := by
  refine fornbergStencil_exact_on_polyDegLt hx m x₀ ?_
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)

/-- Uniqueness of Fornberg weights from exactness on polynomials of degree `< Fintype.card ι`. -/
theorem eq_fornbergStencilWeights_of_exact_polyDegLt {x : ι → K} (hx : Function.Injective x)
    {m : ℕ} {x₀ : K} {w : ι → K}
    (hw : ∀ p : K[X], p.degree < Fintype.card ι →
      ∑ j : ι, w j * p.eval (x j) = (Polynomial.derivative^[m] p).eval x₀) :
    w = fornbergStencilWeights x m x₀ :=
  NumericalAnalysis.eq_fornbergWeight_of_eval_poly hx hw

end FornbergStencil

/-! ### 2. Taylor and Peano Truncation Error Bounds and Classical Centered Stencils -/

private lemma iterate_derivative_sum {K α : Type*} [CommRing K] (r : ℕ) (s : Finset α)
    (g : α → K[X]) :
    Polynomial.derivative^[r] (∑ k ∈ s, g k) = ∑ k ∈ s, Polynomial.derivative^[r] (g k) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Function.iterate_succ_apply' _ _ _).symm

private lemma iterate_derivative_C_mul {K : Type*} [CommRing K] (r : ℕ) (a : K) (q : K[X]) :
    Polynomial.derivative^[r] (Polynomial.C a * q) =
      Polynomial.C a * Polynomial.derivative^[r] q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

private lemma eval_sum_poly {K α : Type*} [CommRing K] (x : K) (s : Finset α) (g : α → K[X]) :
    (∑ k ∈ s, g k).eval x = ∑ k ∈ s, (g k).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

private lemma eval_iterate_derivative_X_sub_C_pow {K : Type*} [CommRing K] (m : ℕ) :
    ∀ (k : ℕ) (x₀ : K), (Polynomial.derivative^[m] ((Polynomial.X - Polynomial.C x₀) ^ k)).eval x₀ =
      if m = k then (k.factorial : K) else 0 := by
  induction m with
  | zero => intro k x₀; cases k <;> simp
  | succ m ih =>
    intro k x₀; rw [Function.iterate_succ_apply]
    cases k with
    | zero => simp
    | succ k =>
      have hderiv : Polynomial.derivative ((Polynomial.X - Polynomial.C x₀) ^ (k + 1)) =
          Polynomial.C ((k + 1 : ℕ) : K) * (Polynomial.X - Polynomial.C x₀) ^ k := by
        rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]; simp
      rw [hderiv, iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ih k x₀]
      split_ifs with h1 h2
      · subst h1; simp [Nat.factorial_succ]
      · omega
      · omega
      · simp

private lemma eq_fornbergStencilWeights_zero_of_monomials {K : Type*} [Field K] {n : ℕ}
    {c : Fin (n + 1) → K} (hc : Function.Injective c) {m : ℕ} {w : Fin (n + 1) → K}
    (hw : ∀ k : Fin (n + 1), ∑ j : Fin (n + 1), w j * (c j) ^ (k : ℕ) =
        if m = (k : ℕ) then ((k : ℕ).factorial : K) else 0) :
    fornbergStencilWeights c m 0 = w := by
  symm; refine eq_fornbergStencilWeights_of_exact_polyDegLt hc fun p hp ↦ ?_
  rw [Fintype.card_fin] at hp
  have hlt : p.natDegree < n + 1 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hp; exact_mod_cast hp
  have hp_eq := Polynomial.as_sum_range_C_mul_X_pow' p hlt
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  rw [iterate_derivative_sum, eval_sum_poly]
  simp only [eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    show (Polynomial.derivative^[m] (Polynomial.X ^ k : K[X])).eval 0 =
      if m = k then (k.factorial : K) else 0 by
      simpa using eval_iterate_derivative_X_sub_C_pow (K := K) m k 0,
    ← hw ⟨k, Finset.mem_range.mp hk⟩, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iteratedDerivWithin_uIcc_eq_Icc {f : ℝ → ℝ} {a b x₀ y : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n : ℕ) f (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hyx₀ : y ≠ x₀) :
    ∀ k ≤ n, ∀ t ∈ Set.uIcc x₀ y,
      iteratedDerivWithin k f (Set.uIcc x₀ y) t = iteratedDerivWithin k f (Set.Icc a b) t := by
  have hsub := Set.uIcc_subset_Icc hx₀ hy
  have hab : a < b := (lt_or_gt_of_ne hyx₀).elim
    (fun h ↦ lt_of_le_of_lt hy.1 (h.trans_le hx₀.2))
    (fun h ↦ lt_of_le_of_lt hx₀.1 (h.trans_le hy.2))
  intro k; induction k with
  | zero => intro _ t _; simp
  | succ k ih =>
    intro hk t ht
    have hhd : HasDerivWithinAt (iteratedDerivWithin k f (Set.Icc a b))
        (iteratedDerivWithin (k + 1) f (Set.Icc a b) t) (Set.uIcc x₀ y) t := by
      rw [iteratedDerivWithin_succ]
      exact (hf.differentiableOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc hab)
        t (hsub ht)).hasDerivWithinAt.mono hsub
    have hcongr : Set.EqOn (iteratedDerivWithin k f (Set.uIcc x₀ y))
        (iteratedDerivWithin k f (Set.Icc a b)) (Set.uIcc x₀ y) := fun s hs ↦ ih (by omega) s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr ht)]
    exact hhd.derivWithin (uniqueDiffOn_uIcc (Ne.symm hyx₀) t ht)

private lemma taylor_rem_Icc_eq {f : ℝ → ℝ} {a b x₀ y : ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hyx₀ : y ≠ x₀) :
    f y - taylorWithinEval f k (Set.Icc a b) x₀ y =
      ∫ t in x₀..y, ((y - t) ^ k / (k.factorial : ℝ)) *
        iteratedDerivWithin (k + 1) f (Set.Icc a b) t := by
  have htaylor := taylor_integral_remainder (f := f) (x₀ := x₀) (x := y) (n := k)
    (hf.mono (Set.uIcc_subset_Icc hx₀ hy))
  have hteq : taylorWithinEval f k (Set.uIcc x₀ y) x₀ y =
      taylorWithinEval f k (Set.Icc a b) x₀ y := by
    simp only [taylor_within_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [iteratedDerivWithin_uIcc_eq_Icc hf hx₀ hy hyx₀ j
        (by have := Finset.mem_range.mp hj; omega) x₀ Set.left_mem_uIcc]
  rw [hteq] at htaylor; rw [htaylor]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [iteratedDerivWithin_uIcc_eq_Icc hf hx₀ hy hyx₀ (k + 1) le_rfl t ht, smul_eq_mul]

private lemma abs_integral_sub_pow_eq (x₀ y : ℝ) (n : ℕ) :
    |∫ t in x₀..y, |y - t| ^ n| = |y - x₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rcases le_or_gt x₀ y with hle | hlt
  · have hcongr : ∫ t in x₀..y, |y - t| ^ n = ∫ t in x₀..y, (y - t) ^ n :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hle] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) y,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (by positivity)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
  · have hcongr : ∫ t in x₀..y, |y - t| ^ n = ∫ t in x₀..y, (t - y) ^ n :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_ge hlt.le] at ht; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [hcongr, intervalIntegral.integral_symm, abs_neg,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ n) y,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hlt.le) _) (by positivity)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]

private lemma abs_sub_taylorWithinEval_le {f : ℝ → ℝ} {a b x₀ y M : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (n + 1) f (Set.Icc a b) t| ≤ M) :
    |f y - taylorWithinEval f n (Set.Icc a b) x₀ y| ≤
      (M / ((n + 1).factorial : ℝ)) * |y - x₀| ^ (n + 1) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  by_cases hyx₀ : y = x₀
  · subst hyx₀
    rw [show taylorWithinEval f n (Set.Icc a b) y y = f y by
      rw [taylor_within_apply, Finset.sum_range_succ']; simp, sub_self, abs_zero]; positivity
  · rw [taylor_rem_Icc_eq hf hx₀ hy hyx₀]
    have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := MeasureTheory.volume)
      (f := fun t ↦ ((y - t) ^ n / (n.factorial : ℝ)) *
        iteratedDerivWithin (n + 1) f (Set.Icc a b) t)
      (g := fun t ↦ (|y - t| ^ n / (n.factorial : ℝ)) * M) ?_
      ((by fun_prop : Continuous fun t : ℝ ↦
        |y - t| ^ n / (n.factorial : ℝ) * M).intervalIntegrable x₀ y)
    · have hconst : (∫ t in x₀..y, (|y - t| ^ n / (n.factorial : ℝ)) * M) =
          (M / (n.factorial : ℝ)) * ∫ t in x₀..y, |y - t| ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [Real.norm_eq_abs, hconst, abs_mul,
        abs_of_nonneg (div_nonneg hM_nn (by positivity)), abs_integral_sub_pow_eq] at hnorm
      exact hnorm.trans_eq (by rw [Nat.factorial_succ, Nat.cast_mul]; ring)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (hM t (Set.uIcc_subset_Icc hx₀ hy (Set.uIoc_subset_uIcc ht))) (by positivity)

private lemma degree_sum_lt {K α : Type*} [CommRing K] {s : Finset α} {g : α → K[X]} {d : ℕ}
    (hg : ∀ k ∈ s, (g k).degree < (d : WithBot ℕ)) :
    (∑ k ∈ s, g k).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (hg a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)))

/-- General Taylor truncation error bound for arbitrary-node Fornberg finite-difference stencils:
for `m ≤ n`, injective offsets `c : Fin (n + 1) → ℝ`, `h > 0`, and `f ∈ C^{n + 1}([a, b])` with
`|f^{(n + 1)}| ≤ M` on `[a, b]`, the truncation error is bounded by
`(M / (n + 1)!) * (∑ j, |w_j| * |c j| ^ (n + 1)) * h ^ (n + 1 - m)`. -/
theorem fornbergStencil_taylorError_bound {n m : ℕ} (hm : m ≤ n)
    {c : Fin (n + 1) → ℝ} (hc : Function.Injective c)
    {f : ℝ → ℝ} {a b x₀ h M : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b)
    (hnodes : ∀ j : Fin (n + 1), x₀ + h * c j ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin (n + 1) f (Set.Icc a b) t| ≤ M) :
    |fornbergStencilEval (fun j ↦ x₀ + h * c j) m x₀ (fun j ↦ f (x₀ + h * c j)) -
        iteratedDerivWithin m f (Set.Icc a b) x₀| ≤
      (M / ((n + 1).factorial : ℝ)) *
        (∑ j : Fin (n + 1), |fornbergStencilWeights c m 0 j| * |c j| ^ (n + 1)) *
        h ^ (n + 1 - m) := by
  let p : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ k
  have hp_eval : ∀ y : ℝ, p.eval y = taylorWithinEval f n (Set.Icc a b) x₀ y := fun y ↦ by
    simp only [p, taylor_within_apply, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp_deg : p.degree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    refine degree_sum_lt fun k hk ↦ ?_
    calc (Polynomial.C (iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ)) *
            (Polynomial.X - Polynomial.C x₀) ^ k).degree
        ≤ (Polynomial.C _).degree + ((Polynomial.X - Polynomial.C x₀) ^ k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      _ < (n + 1 : WithBot ℕ) := by rw [zero_add]; exact_mod_cast Finset.mem_range.mp hk
  have hderiv_p : (Polynomial.derivative^[m] p).eval x₀ =
      iteratedDerivWithin m f (Set.Icc a b) x₀ := by
    simp only [p, iterate_derivative_sum, eval_sum_poly]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Polynomial.derivative^[m]
          (Polynomial.C (iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ)) *
            (Polynomial.X - Polynomial.C x₀) ^ k)).eval x₀ =
          if m = k then iteratedDerivWithin m f (Set.Icc a b) x₀ else 0 := fun k _ ↦ by
      rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_iterate_derivative_X_sub_C_pow]
      split_ifs with hmk
      · subst hmk; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  have hnodes_inj : Function.Injective (fun j : Fin (n + 1) ↦ x₀ + h * c j) := fun _ _ hij ↦
    hc (mul_left_cancel₀ hh.ne' (add_left_cancel hij))
  have hdiff : fornbergStencilEval (fun j ↦ x₀ + h * c j) m x₀ (fun j ↦ f (x₀ + h * c j)) -
        iteratedDerivWithin m f (Set.Icc a b) x₀ =
      h⁻¹ ^ m * ∑ j : Fin (n + 1), fornbergStencilWeights c m 0 j *
        (f (x₀ + h * c j) - taylorWithinEval f n (Set.Icc a b) x₀ (x₀ + h * c j)) := by
    rw [← hderiv_p, ← fornbergStencil_exact_on_polyDegLt hnodes_inj m x₀ hp_deg,
      ← fornbergStencilEval_sub, fornbergStencilEval_affine c x₀ hh.ne' m,
      fornbergStencilEval_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.sub_apply, hp_eval]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h⁻¹ ^ m)]
  have hsum_le : |∑ j : Fin (n + 1), fornbergStencilWeights c m 0 j *
        (f (x₀ + h * c j) - taylorWithinEval f n (Set.Icc a b) x₀ (x₀ + h * c j))| ≤
      ∑ j : Fin (n + 1), |fornbergStencilWeights c m 0 j| *
        ((M / ((n + 1).factorial : ℝ)) * (h * |c j|) ^ (n + 1)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa [add_sub_cancel_left, abs_mul, abs_of_pos hh] using
        abs_sub_taylorWithinEval_le hf hx₀ (hnodes j) hM)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  have hpow : h⁻¹ ^ m * h ^ (n + 1) = h ^ (n + 1 - m) := by
    conv_lhs => rw [show n + 1 = m + (n + 1 - m) by omega, pow_add]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
  rw [← hpow]; simp only [mul_pow]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma injective_centered3 {K : Type*} [Field K] [CharZero K] :
    Function.Injective ![(-1 : K), 0, 1] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

private lemma injective_centered5 {K : Type*} [Field K] [CharZero K] :
    Function.Injective ![(-2 : K), -1, 0, 1, 2] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Closed-form Fornberg weights for the centered 3-point first derivative (`[-1, 0, 1]`). -/
theorem fornbergStencilWeights_centered3_deriv1 {K : Type*} [Field K] [CharZero K] :
    fornbergStencilWeights ![(-1 : K), 0, 1] 1 0 = ![-(1 / 2 : K), 0, 1 / 2] :=
  eq_fornbergStencilWeights_zero_of_monomials injective_centered3 fun k ↦ by
    fin_cases k <;> simp [Fin.sum_univ_three]; ring

/-- Closed-form Fornberg weights for the centered 3-point second derivative (`[-1, 0, 1]`). -/
theorem fornbergStencilWeights_centered3_deriv2 {K : Type*} [Field K] [CharZero K] :
    fornbergStencilWeights ![(-1 : K), 0, 1] 2 0 = ![(1 : K), -2, 1] :=
  eq_fornbergStencilWeights_zero_of_monomials injective_centered3 fun k ↦ by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

/-- Closed-form Fornberg weights for the centered 5-point first derivative (`[-2, -1, 0, 1, 2]`). -/
theorem fornbergStencilWeights_centered5_deriv1 {K : Type*} [Field K] [CharZero K] :
    fornbergStencilWeights ![(-2 : K), -1, 0, 1, 2] 1 0 =
      ![(1 / 12 : K), -(2 / 3), 0, 2 / 3, -(1 / 12)] :=
  eq_fornbergStencilWeights_zero_of_monomials injective_centered5 fun k ↦ by
    fin_cases k <;> simp [Fin.sum_univ_five] <;> ring

/-- Closed-form Fornberg weights for the centered 5-point second derivative
(`[-2, -1, 0, 1, 2]`). -/
theorem fornbergStencilWeights_centered5_deriv2 {K : Type*} [Field K] [CharZero K] :
    fornbergStencilWeights ![(-2 : K), -1, 0, 1, 2] 2 0 =
      ![-(1 / 12 : K), 4 / 3, -(5 / 2), 4 / 3, -(1 / 12)] :=
  eq_fornbergStencilWeights_zero_of_monomials injective_centered5 fun k ↦ by
    fin_cases k <;> simp [Fin.sum_univ_five] <;> ring

/-- Explicit algebraic formula for the centered 3-point first-derivative Fornberg operator. -/
theorem fornbergStencilEval_centered3_deriv1 {K : Type*} [Field K] [CharZero K]
    (f : K → K) (x₀ : K) {h : K} (hh : h ≠ 0) :
    fornbergStencilEval (fun j : Fin 3 ↦ x₀ + h * ![(-1 : K), 0, 1] j) 1 x₀
        (fun j ↦ f (x₀ + h * ![(-1 : K), 0, 1] j)) =
      (f (x₀ + h) - f (x₀ - h)) / (2 * h) := by
  rw [fornbergStencilEval_affine _ x₀ hh, fornbergStencilEval_apply,
    fornbergStencilWeights_centered3_deriv1]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul, pow_one, mul_neg, mul_one, mul_zero, add_zero, zero_mul,
    ← sub_eq_add_neg]
  field_simp [hh]; ring

/-- Explicit algebraic formula for the centered 3-point second-derivative Fornberg operator. -/
theorem fornbergStencilEval_centered3_deriv2 {K : Type*} [Field K] [CharZero K]
    (f : K → K) (x₀ : K) {h : K} (hh : h ≠ 0) :
    fornbergStencilEval (fun j : Fin 3 ↦ x₀ + h * ![(-1 : K), 0, 1] j) 2 x₀
        (fun j ↦ f (x₀ + h * ![(-1 : K), 0, 1] j)) =
      (f (x₀ - h) - 2 * f x₀ + f (x₀ + h)) / h ^ 2 := by
  rw [fornbergStencilEval_affine _ x₀ hh, fornbergStencilEval_apply,
    fornbergStencilWeights_centered3_deriv2]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, one_mul, ← sub_eq_add_neg]
  field_simp [hh]; ring

/-- Explicit algebraic formula for the centered 5-point first-derivative Fornberg operator. -/
theorem fornbergStencilEval_centered5_deriv1 {K : Type*} [Field K] [CharZero K]
    (f : K → K) (x₀ : K) {h : K} (hh : h ≠ 0) :
    fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : K), -1, 0, 1, 2] j) 1 x₀
        (fun j ↦ f (x₀ + h * ![(-2 : K), -1, 0, 1, 2] j)) =
      (f (x₀ - 2 * h) - 8 * f (x₀ - h) + 8 * f (x₀ + h) - f (x₀ + 2 * h)) / (12 * h) := by
  rw [fornbergStencilEval_affine _ x₀ hh, fornbergStencilEval_apply,
    fornbergStencilWeights_centered5_deriv1]
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul, pow_one, mul_neg, mul_one, mul_zero, add_zero, zero_mul,
    ← sub_eq_add_neg]
  rw [show x₀ - h * 2 = x₀ - 2 * h by ring, show x₀ + h * 2 = x₀ + 2 * h by ring]
  field_simp [hh]; ring

/-- Explicit algebraic formula for the centered 5-point second-derivative Fornberg operator. -/
theorem fornbergStencilEval_centered5_deriv2 {K : Type*} [Field K] [CharZero K]
    (f : K → K) (x₀ : K) {h : K} (hh : h ≠ 0) :
    fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : K), -1, 0, 1, 2] j) 2 x₀
        (fun j ↦ f (x₀ + h * ![(-2 : K), -1, 0, 1, 2] j)) =
      (-f (x₀ - 2 * h) + 16 * f (x₀ - h) - 30 * f x₀ + 16 * f (x₀ + h) - f (x₀ + 2 * h)) /
        (12 * h ^ 2) := by
  rw [fornbergStencilEval_affine _ x₀ hh, fornbergStencilEval_apply,
    fornbergStencilWeights_centered5_deriv2]
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, ← sub_eq_add_neg]
  rw [show x₀ - h * 2 = x₀ - 2 * h by ring, show x₀ + h * 2 = x₀ + 2 * h by ring]
  field_simp [hh]; ring

/-- Exact sharp error bound `(M₃ / 6) * h ^ 2` for the centered 3-point first-derivative stencil. -/
theorem fornbergStencil_centered3_deriv1_error {f : ℝ → ℝ} {x₀ h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - h) (x₀ + h)))
    (hM₃ : ∀ t ∈ Set.Icc (x₀ - h) (x₀ + h),
      |iteratedDerivWithin 3 f (Set.Icc (x₀ - h) (x₀ + h)) t| ≤ M₃) :
    |fornbergStencilEval (fun j : Fin 3 ↦ x₀ + h * ![(-1 : ℝ), 0, 1] j) 1 x₀
          (fun j ↦ f (x₀ + h * ![(-1 : ℝ), 0, 1] j)) -
        iteratedDerivWithin 1 f (Set.Icc (x₀ - h) (x₀ + h)) x₀| ≤
      (M₃ / 6) * h ^ 2 := by
  have hbound := fornbergStencil_taylorError_bound (n := 2) (m := 1) (x₀ := x₀) (by omega)
    injective_centered3 hh hf ⟨by linarith, by linarith⟩
    (fun j ↦ by fin_cases j <;> simp <;> linarith) hM₃
  rw [fornbergStencilWeights_centered3_deriv1,
    show (∑ j : Fin 3, |![-(1 / 2 : ℝ), 0, 1 / 2] j| * |![(-1 : ℝ), 0, 1] j| ^ 3) = 1 by
      simp [Fin.sum_univ_three]; norm_num] at hbound
  simpa [Nat.factorial] using hbound

/-- Exact sharp error bound `(M₄ / 12) * h ^ 2` for the centered 3-point second-derivative
stencil. -/
theorem fornbergStencil_centered3_deriv2_error {f : ℝ → ℝ} {x₀ h M₄ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 4 f (Set.Icc (x₀ - h) (x₀ + h)))
    (hM₄ : ∀ t ∈ Set.Icc (x₀ - h) (x₀ + h),
      |iteratedDerivWithin 4 f (Set.Icc (x₀ - h) (x₀ + h)) t| ≤ M₄) :
    |fornbergStencilEval (fun j : Fin 3 ↦ x₀ + h * ![(-1 : ℝ), 0, 1] j) 2 x₀
          (fun j ↦ f (x₀ + h * ![(-1 : ℝ), 0, 1] j)) -
        iteratedDerivWithin 2 f (Set.Icc (x₀ - h) (x₀ + h)) x₀| ≤
      (M₄ / 12) * h ^ 2 := by
  let s := Set.Icc (x₀ - h) (x₀ + h)
  have hx₀ : x₀ ∈ s := ⟨by linarith, by linarith⟩
  rw [fornbergStencilEval_centered3_deriv2 f x₀ hh.ne',
    show (f (x₀ - h) - 2 * f x₀ + f (x₀ + h)) / h ^ 2 - iteratedDerivWithin 2 f s x₀ =
        ((f (x₀ - h) - taylorWithinEval f 3 s x₀ (x₀ - h)) +
          (f (x₀ + h) - taylorWithinEval f 3 s x₀ (x₀ + h))) / h ^ 2 by
      simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
        iteratedDerivWithin_zero, Nat.factorial, smul_eq_mul]; field_simp [hh.ne']; ring,
    abs_div, abs_of_pos (sq_pos_of_pos hh)]
  have hrp := abs_sub_taylorWithinEval_le (n := 3) hf hx₀ ⟨by linarith, le_rfl⟩ hM₄
  have hrm := abs_sub_taylorWithinEval_le (n := 3) hf hx₀ ⟨le_rfl, by linarith⟩ hM₄
  simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hh,
    Nat.factorial] at hrp hrm
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    (by simpa [show (3 + 1 : ℕ) = 4 from rfl] using hrm)
    (by simpa [show (3 + 1 : ℕ) = 4 from rfl] using hrp))) (sq_nonneg h)).trans_eq
    (by field_simp [hh.ne']; ring)

private lemma taylor_rem_shift {f : ℝ → ℝ} {a b x₀ r : ℝ} {k : ℕ} (hr : 0 < r)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Set.Icc a b)) (hx₀ : x₀ ∈ Set.Icc a b) :
    (x₀ + r ∈ Set.Icc a b →
      f (x₀ + r) - taylorWithinEval f k (Set.Icc a b) x₀ (x₀ + r) =
        (1 / (k.factorial : ℝ)) * ∫ u in (0 : ℝ)..r, (r - u) ^ k *
          iteratedDerivWithin (k + 1) f (Set.Icc a b) (x₀ + u)) ∧
    (x₀ - r ∈ Set.Icc a b →
      f (x₀ - r) - taylorWithinEval f k (Set.Icc a b) x₀ (x₀ - r) =
        ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * ∫ u in (0 : ℝ)..r, (r - u) ^ k *
          iteratedDerivWithin (k + 1) f (Set.Icc a b) (x₀ - u)) := by
  constructor <;> intro hxr
  · rw [taylor_rem_Icc_eq hf hx₀ hxr (by linarith)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t ↦ ((x₀ + r - t) ^ k / (k.factorial : ℝ)) *
        iteratedDerivWithin (k + 1) f (Set.Icc a b) t) x₀ (a := 0) (b := r)
    simp only [add_zero] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show x₀ + r - (x₀ + u) = r - u by ring]; ring
  · rw [taylor_rem_Icc_eq hf hx₀ hxr (by linarith), intervalIntegral.integral_symm]
    have hshift := intervalIntegral.integral_comp_sub_left
      (fun t ↦ ((x₀ - r - t) ^ k / (k.factorial : ℝ)) *
        iteratedDerivWithin (k + 1) f (Set.Icc a b) t) x₀ (a := 0) (b := r)
    simp only [sub_zero] at hshift
    rw [← hshift, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show x₀ - r - (x₀ - u) = (-1 : ℝ) * (r - u) by ring, mul_pow, pow_succ]; ring

private lemma peano_positive_kernel_bound {g : ℝ → ℝ} {h M c : ℝ} {k : ℕ}
    (hh : 0 < h) (hc : c ≤ (2 : ℝ) ^ k)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * h)))
    (hgM : ∀ u ∈ Set.Icc (0 : ℝ) (2 * h), |g u| ≤ M) :
    |(∫ u in (0 : ℝ)..(2 * h), (2 * h - u) ^ k * g u) -
        c * (∫ u in (0 : ℝ)..h, (h - u) ^ k * g u)| ≤
      M * ((2 * h) ^ (k + 1) - c * h ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
  have hint : ∀ (a' b' r : ℝ), 0 ≤ a' → a' ≤ b' → b' ≤ 2 * h →
      IntervalIntegrable (fun u ↦ (r - u) ^ k * g u) MeasureTheory.volume a' b' :=
    fun a' b' r ha hab hb ↦ ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact ((continuous_const.sub continuous_id).pow k).continuousOn.mul
        (hg_cont.mono (Set.Icc_subset_Icc ha hb)))
  have hker : ∀ u ∈ Set.Icc (0 : ℝ) h, 0 ≤ (2 * h - u) ^ k - c * (h - u) ^ k := fun u hu ↦ by
    have h1 : (2 : ℝ) ^ k * (h - u) ^ k ≤ (2 * h - u) ^ k :=
      (by rw [← mul_pow] : (2 : ℝ) ^ k * (h - u) ^ k = (2 * (h - u)) ^ k).trans_le
        (pow_le_pow_left₀ (by linarith [hu.2]) (by linarith [hu.1]) k)
    have h2 : c * (h - u) ^ k ≤ (2 : ℝ) ^ k * (h - u) ^ k :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith [hu.2]) k)
    linarith
  have h0h := hint 0 h (2 * h) le_rfl hh.le (by linarith)
  have hh2h := hint h (2 * h) (2 * h) hh.le (by linarith) le_rfl
  have hsub := hint 0 h h le_rfl hh.le (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0h hh2h, add_sub_right_comm,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h0h (hsub.const_mul c)]
  have hp1 : |∫ u in (0 : ℝ)..h, ((2 * h - u) ^ k * g u - c * ((h - u) ^ k * g u))| ≤
      ∫ u in (0 : ℝ)..h, ((2 * h - u) ^ k - c * (h - u) ^ k) * M := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume) (a := 0) (b := h) hh.le
      (f := fun u : ℝ ↦ (2 * h - u) ^ k * g u - c * ((h - u) ^ k * g u))
      (g := fun u : ℝ ↦ ((2 * h - u) ^ k - c * (h - u) ^ k) * M)
      (Filter.Eventually.of_forall fun u hu ↦ by
        rw [show (2 * h - u) ^ k * g u - c * ((h - u) ^ k * g u) =
              ((2 * h - u) ^ k - c * (h - u) ^ k) * g u by ring,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker u ⟨hu.1.le, hu.2⟩)]
        exact mul_le_mul_of_nonneg_left (hgM u ⟨hu.1.le, by linarith [hu.2]⟩)
          (hker u ⟨hu.1.le, hu.2⟩))
      ((by fun_prop : Continuous fun u : ℝ ↦
        ((2 * h - u) ^ k - c * (h - u) ^ k) * M).intervalIntegrable 0 h)
  have hp2 : |∫ u in h..(2 * h), (2 * h - u) ^ k * g u| ≤
      ∫ u in h..(2 * h), (2 * h - u) ^ k * M := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume) (a := h) (b := 2 * h) (by linarith)
      (f := fun u : ℝ ↦ (2 * h - u) ^ k * g u) (g := fun u : ℝ ↦ (2 * h - u) ^ k * M)
      (Filter.Eventually.of_forall fun u hu ↦ by
        have hnn : 0 ≤ (2 * h - u) ^ k := pow_nonneg (by linarith [hu.2]) k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hgM u ⟨by linarith [hu.1], hu.2⟩) hnn)
      ((by fun_prop : Continuous fun u : ℝ ↦ (2 * h - u) ^ k * M).intervalIntegrable h (2 * h))
  have heval : (∫ u in (0 : ℝ)..h, ((2 * h - u) ^ k - c * (h - u) ^ k) * M) +
      (∫ u in h..(2 * h), (2 * h - u) ^ k * M) =
      M * ((2 * h) ^ (k + 1) - c * h ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
    have hi : ∀ (a' b' r d : ℝ), IntervalIntegrable (fun u : ℝ ↦ d * (r - u) ^ k * M)
        MeasureTheory.volume a' b' := fun a' b' r d ↦
      (by fun_prop : Continuous fun u : ℝ ↦ d * (r - u) ^ k * M).intervalIntegrable a' b'
    rw [show (fun u : ℝ ↦ ((2 * h - u) ^ k - c * (h - u) ^ k) * M) =
          fun u : ℝ ↦ 1 * (2 * h - u) ^ k * M - c * (h - u) ^ k * M by funext u; ring,
      show (fun u : ℝ ↦ (2 * h - u) ^ k * M) = fun u : ℝ ↦ 1 * (2 * h - u) ^ k * M by
        funext u; ring,
      intervalIntegral.integral_sub (hi 0 h (2 * h) 1) (hi 0 h h c), sub_add_eq_add_sub,
      intervalIntegral.integral_add_adjacent_intervals (hi 0 h (2 * h) 1) (hi h (2 * h) (2 * h) 1)]
    have hpow : ∀ (r d : ℝ), ∫ u in (0 : ℝ)..r, d * (r - u) ^ k * M =
        (d * M) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun r d ↦ by
      rw [show (fun u : ℝ ↦ d * (r - u) ^ k * M) = fun u : ℝ ↦ (d * M) * (r - u) ^ k by
          funext u; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ k) r, sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.cast_add, Nat.cast_one]
    rw [hpow (2 * h) 1, hpow h c]; ring
  exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq heval)

private lemma peano_centered5_rem_bound {f : ℝ → ℝ} {x₀ h M c : ℝ} {k : ℕ}
    (hh : 0 < h) (hc : c ≤ (2 : ℝ) ^ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)))
    (hM : ∀ t ∈ Set.Icc (x₀ - 2 * h) (x₀ + 2 * h),
      |iteratedDerivWithin (k + 1) f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)) t| ≤ M) :
    let s := Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)
    let R := fun y ↦ f y - taylorWithinEval f k s x₀ y
    |(-1 : ℝ) ^ k * R (x₀ - 2 * h) + (-1 : ℝ) ^ (k + 1) * c * R (x₀ - h) +
        c * R (x₀ + h) - R (x₀ + 2 * h)| ≤
      2 * M * ((2 * h) ^ (k + 1) - c * h ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
  intro s R
  have hx₀ : x₀ ∈ s := ⟨by linarith, by linarith⟩
  have hRm2 := (taylor_rem_shift (k := k) (r := 2 * h) (by linarith) hf hx₀).2 ⟨le_rfl, by linarith⟩
  have hRm1 := (taylor_rem_shift (k := k) (r := h) hh hf hx₀).2 ⟨by linarith, by linarith⟩
  have hRp1 := (taylor_rem_shift (k := k) (r := h) hh hf hx₀).1 ⟨by linarith, by linarith⟩
  have hRp2 := (taylor_rem_shift (k := k) (r := 2 * h) (by linarith) hf hx₀).1 ⟨by linarith, le_rfl⟩
  have hcont := hf.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc (by linarith))
  have hbp := peano_positive_kernel_bound hh hc
    (hcont.comp (by fun_prop : ContinuousOn (fun u : ℝ ↦ x₀ + u) (Set.Icc 0 (2 * h)))
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu ↦ hM (x₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hbm := peano_positive_kernel_bound hh hc
    (hcont.comp (by fun_prop : ContinuousOn (fun u : ℝ ↦ x₀ - u) (Set.Icc 0 (2 * h)))
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun u hu ↦ hM (x₀ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hsign1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
  have hsign2 : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]; norm_num
  have hrew : (-1 : ℝ) ^ k * R (x₀ - 2 * h) + (-1 : ℝ) ^ (k + 1) * c * R (x₀ - h) +
        c * R (x₀ + h) - R (x₀ + 2 * h) =
      -((1 / (k.factorial : ℝ)) *
        (((∫ u in (0 : ℝ)..(2 * h), (2 * h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ - u)) -
            c * ∫ u in (0 : ℝ)..h, (h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ - u)) +
          ((∫ u in (0 : ℝ)..(2 * h), (2 * h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ + u)) -
            c * ∫ u in (0 : ℝ)..h, (h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ + u)))) := by
    simp only [R]; rw [hRm2, hRm1, hRp1, hRp2]
    have h1 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) =
        -(1 / (k.factorial : ℝ)) := by rw [← mul_div_assoc, hsign1, neg_div]
    have h2 : (-1 : ℝ) ^ (k + 1) * c * ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) =
        c * (1 / (k.factorial : ℝ)) := by
      rw [show (-1 : ℝ) ^ (k + 1) * c * ((-1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) =
        ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) * c / (k.factorial : ℝ) by ring, hsign2]; ring
    linear_combination h1 * (∫ u in (0 : ℝ)..(2 * h),
        (2 * h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ - u)) +
      h2 * (∫ u in (0 : ℝ)..h, (h - u) ^ k * iteratedDerivWithin (k + 1) f s (x₀ - u))
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k.factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hbm hbp))
    (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul]; ring

/-- Exact sharp Peano error bound `(M₅ / 30) * h ^ 4` for the centered 5-point first-derivative
stencil. -/
theorem fornbergStencil_centered5_deriv1_error {f : ℝ → ℝ} {x₀ h M₅ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 5 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)))
    (hM₅ : ∀ t ∈ Set.Icc (x₀ - 2 * h) (x₀ + 2 * h),
      |iteratedDerivWithin 5 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)) t| ≤ M₅) :
    |fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j) 1 x₀
          (fun j ↦ f (x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j)) -
        iteratedDerivWithin 1 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)) x₀| ≤
      (M₅ / 30) * h ^ 4 := by
  let s := Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)
  let R : ℝ → ℝ := fun y ↦ f y - taylorWithinEval f 4 s x₀ y
  have hT : (taylorWithinEval f 4 s x₀ (x₀ - 2 * h) - 8 * taylorWithinEval f 4 s x₀ (x₀ - h) +
      8 * taylorWithinEval f 4 s x₀ (x₀ + h) - taylorWithinEval f 4 s x₀ (x₀ + 2 * h)) /
      (12 * h) = iteratedDerivWithin 1 f s x₀ := by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial, smul_eq_mul]
    field_simp [hh.ne']; ring
  rw [fornbergStencilEval_centered5_deriv1 f x₀ hh.ne']
  have hrew : (f (x₀ - 2 * h) - 8 * f (x₀ - h) + 8 * f (x₀ + h) - f (x₀ + 2 * h)) / (12 * h) -
        iteratedDerivWithin 1 f s x₀ =
      ((-1 : ℝ) ^ 4 * R (x₀ - 2 * h) + (-1 : ℝ) ^ 5 * 8 * R (x₀ - h) +
        8 * R (x₀ + h) - R (x₀ + 2 * h)) / (12 * h) := by
    rw [← hT]; simp only [R]; norm_num; ring
  rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 12 * h)]
  have hb := peano_centered5_rem_bound (k := 4) (c := 8) hh (by norm_num) hf hM₅
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq
    (by norm_num [Nat.factorial]; field_simp [hh.ne']; ring)

/-- Exact sharp Peano error bound `(M₆ / 90) * h ^ 4` for the centered 5-point second-derivative
stencil. -/
theorem fornbergStencil_centered5_deriv2_error {f : ℝ → ℝ} {x₀ h M₆ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 6 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)))
    (hM₆ : ∀ t ∈ Set.Icc (x₀ - 2 * h) (x₀ + 2 * h),
      |iteratedDerivWithin 6 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)) t| ≤ M₆) :
    |fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j) 2 x₀
          (fun j ↦ f (x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j)) -
        iteratedDerivWithin 2 f (Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)) x₀| ≤
      (M₆ / 90) * h ^ 4 := by
  let s := Set.Icc (x₀ - 2 * h) (x₀ + 2 * h)
  let R : ℝ → ℝ := fun y ↦ f y - taylorWithinEval f 5 s x₀ y
  have hT : (-taylorWithinEval f 5 s x₀ (x₀ - 2 * h) + 16 * taylorWithinEval f 5 s x₀ (x₀ - h) -
      30 * f x₀ + 16 * taylorWithinEval f 5 s x₀ (x₀ + h) -
      taylorWithinEval f 5 s x₀ (x₀ + 2 * h)) / (12 * h ^ 2) = iteratedDerivWithin 2 f s x₀ := by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      iteratedDerivWithin_zero, Nat.factorial, smul_eq_mul]
    field_simp [hh.ne']; ring
  rw [fornbergStencilEval_centered5_deriv2 f x₀ hh.ne']
  have hrew : (-f (x₀ - 2 * h) + 16 * f (x₀ - h) - 30 * f x₀ + 16 * f (x₀ + h) -
        f (x₀ + 2 * h)) / (12 * h ^ 2) - iteratedDerivWithin 2 f s x₀ =
      ((-1 : ℝ) ^ 5 * R (x₀ - 2 * h) + (-1 : ℝ) ^ 6 * 16 * R (x₀ - h) +
        16 * R (x₀ + h) - R (x₀ + 2 * h)) / (12 * h ^ 2) := by
    rw [← hT]; simp only [R]; norm_num; ring
  rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 12 * h ^ 2)]
  have hb := peano_centered5_rem_bound (k := 5) (c := 16) hh (by norm_num) hf hM₆
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq
    (by norm_num [Nat.factorial]; field_simp [hh.ne']; ring)

/-! ### 3. General `k`-Level Recursive Richardson Extrapolation -/

section Richardson

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General `k`-level recursive Richardson extrapolation tableau with refinement ratio `r : ℝ`
and asymptotic exponent schedule `p : ℕ → ℝ`, applied to `U : ℕ → E`. -/
noncomputable def richardsonTableau (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) : ℕ → ℕ → E :=
  NumericalAnalysis.richardsonTableau (NumericalAnalysis.richardsonScheduleDenom r p) U

/-- Bridge between `PaperLib.NumericalDifferentiation.richardsonTableau` and
`NumericalAnalysis.richardsonTableau`. -/
theorem richardsonTableau_eq_numericalAnalysis (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) :
    richardsonTableau r p U =
      NumericalAnalysis.richardsonTableau (NumericalAnalysis.richardsonScheduleDenom r p) U := by
  rfl

/-- Base column (`k = 0`) of the Richardson tableau reproduces `U`. -/
@[simp] theorem richardsonTableau_zero_right (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) (g : ℕ) :
    richardsonTableau r p U g 0 = U g :=
  NumericalAnalysis.richardsonTableau_zero_right _ U g

/-- Upper-triangular padding (`g = 0, k + 1`) of the Richardson tableau vanishes. -/
@[simp] theorem richardsonTableau_zero_left_succ (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) (k : ℕ) :
    richardsonTableau r p U 0 (k + 1) = 0 :=
  NumericalAnalysis.richardsonTableau_zero_left_succ _ U k

/-- Recursive Neville–Aitken / Richardson update step for `richardsonTableau`. -/
@[simp] theorem richardsonTableau_succ_succ (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau r p U (g + 1) (k + 1) =
      richardsonTableau r p U (g + 1) k +
        (r ^ p k - 1)⁻¹ • (richardsonTableau r p U (g + 1) k - richardsonTableau r p U g k) := by
  rw [richardsonTableau_eq_numericalAnalysis, NumericalAnalysis.richardsonTableau_succ_succ,
    NumericalAnalysis.richardsonExtrapStep_def, NumericalAnalysis.richardsonScheduleDenom_def]

/-- The Richardson tableau maps the zero sequence to zero. -/
@[simp] theorem richardsonTableau_zero (r : ℝ) (p : ℕ → ℝ) (g k : ℕ) :
    richardsonTableau r p (0 : ℕ → E) g k = 0 :=
  NumericalAnalysis.richardsonTableau_zero _ g k

/-- Additivity of `richardsonTableau` in the input sequence. -/
theorem richardsonTableau_add (r : ℝ) (p : ℕ → ℝ) (U V : ℕ → E) (g k : ℕ) :
    richardsonTableau r p (U + V) g k = richardsonTableau r p U g k + richardsonTableau r p V g k :=
  NumericalAnalysis.richardsonTableau_add _ U V g k

/-- Negation compatibility of `richardsonTableau`. -/
theorem richardsonTableau_neg (r : ℝ) (p : ℕ → ℝ) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau r p (-U) g k = -richardsonTableau r p U g k :=
  NumericalAnalysis.richardsonTableau_neg _ U g k

/-- Subtractivity of `richardsonTableau` in the input sequence. -/
theorem richardsonTableau_sub (r : ℝ) (p : ℕ → ℝ) (U V : ℕ → E) (g k : ℕ) :
    richardsonTableau r p (U - V) g k = richardsonTableau r p U g k - richardsonTableau r p V g k :=
  NumericalAnalysis.richardsonTableau_sub _ U V g k

/-- Scalar homogeneity of `richardsonTableau`. -/
theorem richardsonTableau_smul (r : ℝ) (p : ℕ → ℝ) (a : ℝ) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau r p (a • U) g k = a • richardsonTableau r p U g k :=
  NumericalAnalysis.richardsonTableau_smul _ a U g k

/-- A lower-triangular entry (`k ≤ g`) of `richardsonTableau` reproduces constant sequences. -/
theorem richardsonTableau_const (r : ℝ) (p : ℕ → ℝ) (uStar : E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau r p (fun _ ↦ uStar) g k = uStar :=
  NumericalAnalysis.richardsonTableau_const _ uStar hk

/-- Shift equivariance of `richardsonTableau` by a constant target vector for `k ≤ g`. -/
theorem richardsonTableau_const_add (r : ℝ) (p : ℕ → ℝ) (uStar : E) (err : ℕ → E)
    {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau r p (fun m ↦ uStar + err m) g k = uStar + richardsonTableau r p err g k :=
  NumericalAnalysis.richardsonTableau_const_add _ uStar err hk

/-- Exact `k`-level asymptotic order elimination: `richardsonTableau r p` eliminates the first `k`
asymptotic error powers `(h₀ / r ^ m) ^ (p 0), ..., (h₀ / r ^ m) ^ (p (k - 1))`. -/
theorem richardsonTableau_orderElimination {h₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (uStar : E) (c : ℕ → E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau r p
        (fun m ↦ uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j) g k = uStar :=
  NumericalAnalysis.richardsonTableau_asymptotic_sum_elim hh₀ hr hp uStar c hk

/-- Quantitative `O((h₀ / r ^ g) ^ (p k))` remainder bound for `k`-level Richardson extrapolation
in any real normed space. -/
theorem norm_richardsonTableau_sub_le_asymptotic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {U : ℕ → F} {uStar : F} {c : ℕ → F} {k : ℕ}
    (hrem : ∀ m, ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j)‖ ≤
      C * (h₀ / r ^ m) ^ (p k))
    {g : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau r p U g k - uStar‖ ≤
      C * (h₀ / r ^ g) ^ (p k) *
        ∏ i ∈ Finset.range k, ((r ^ (p i) + r ^ (p k)) / (r ^ (p i) - 1)) :=
  (NumericalAnalysis.norm_richardsonTableau_sub_le_of_asymptotic_bound hh₀ hr hp hrem hk).trans_eq
    (by ring)

/-- One level of `r = 2, p = 2` Richardson extrapolation upgrades the centered 3-point
first-derivative stencil (at steps `2 * h` and `h`) to the centered 5-point stencil. -/
theorem richardsonTableau_centered3_eq_centered5_deriv1 (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    richardsonTableau 2 (fun _ ↦ 2)
        (fun m ↦ fornbergStencilEval
          (fun j : Fin 3 ↦ x₀ + ((2 * h) / (2 : ℝ) ^ m) * ![(-1 : ℝ), 0, 1] j) 1 x₀
          (fun j ↦ f (x₀ + ((2 * h) / (2 : ℝ) ^ m) * ![(-1 : ℝ), 0, 1] j))) 1 1 =
      fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j) 1 x₀
        (fun j ↦ f (x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j)) := by
  simp only [richardsonTableau_succ_succ, richardsonTableau_zero_right,
    show (2 * h) / (2 : ℝ) ^ (1 : ℕ) = h by ring,
    show (2 * h) / (2 : ℝ) ^ (0 : ℕ) = 2 * h by ring, smul_eq_mul]
  rw [fornbergStencilEval_centered3_deriv1 f x₀ hh,
    fornbergStencilEval_centered3_deriv1 f x₀ (mul_ne_zero two_ne_zero hh),
    fornbergStencilEval_centered5_deriv1 f x₀ hh]
  norm_num; field_simp [hh]; ring

/-- One level of `r = 2, p = 2` Richardson extrapolation upgrades the centered 3-point
second-derivative stencil (at steps `2 * h` and `h`) to the centered 5-point stencil. -/
theorem richardsonTableau_centered3_eq_centered5_deriv2 (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    richardsonTableau 2 (fun _ ↦ 2)
        (fun m ↦ fornbergStencilEval
          (fun j : Fin 3 ↦ x₀ + ((2 * h) / (2 : ℝ) ^ m) * ![(-1 : ℝ), 0, 1] j) 2 x₀
          (fun j ↦ f (x₀ + ((2 * h) / (2 : ℝ) ^ m) * ![(-1 : ℝ), 0, 1] j))) 1 1 =
      fornbergStencilEval (fun j : Fin 5 ↦ x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j) 2 x₀
        (fun j ↦ f (x₀ + h * ![(-2 : ℝ), -1, 0, 1, 2] j)) := by
  simp only [richardsonTableau_succ_succ, richardsonTableau_zero_right,
    show (2 * h) / (2 : ℝ) ^ (1 : ℕ) = h by ring,
    show (2 * h) / (2 : ℝ) ^ (0 : ℕ) = 2 * h by ring, smul_eq_mul]
  rw [fornbergStencilEval_centered3_deriv2 f x₀ hh,
    fornbergStencilEval_centered3_deriv2 f x₀ (mul_ne_zero two_ne_zero hh),
    fornbergStencilEval_centered5_deriv2 f x₀ hh]
  norm_num; field_simp [hh]; ring

end Richardson

/-! ### 4. Truncation–Roundoff Optimal Step Size -/

section OptimalStepSize

/-- Total numerical differentiation error `C₁ * h ^ p + C₂ * ε * h ^ (-m)`. -/
noncomputable def totalDifferentiationError (C₁ C₂ ε p m h : ℝ) : ℝ :=
  C₁ * h ^ p + C₂ * ε * h ^ (-m)

/-- Unapplied definitional characterization of `totalDifferentiationError`. -/
theorem totalDifferentiationError_def (C₁ C₂ ε p m : ℝ) :
    totalDifferentiationError C₁ C₂ ε p m = fun h ↦ C₁ * h ^ p + C₂ * ε * h ^ (-m) := by rfl

/-- Pointwise evaluation formula for `totalDifferentiationError`. -/
@[simp] theorem totalDifferentiationError_apply (C₁ C₂ ε p m h : ℝ) :
    totalDifferentiationError C₁ C₂ ε p m h = C₁ * h ^ p + C₂ * ε * h ^ (-m) := by rfl

/-- Optimal step size minimizing `C₁ * h ^ p + C₂ * ε * h ^ (-m)` on `h > 0`. -/
noncomputable def optimalStepSize (C₁ C₂ ε p m : ℝ) : ℝ :=
  ((m * C₂ * ε) / (p * C₁)) ^ ((p + m)⁻¹)

/-- Definitional characterization of `optimalStepSize`. -/
theorem optimalStepSize_def (C₁ C₂ ε p m : ℝ) :
    optimalStepSize C₁ C₂ ε p m = ((m * C₂ * ε) / (p * C₁)) ^ ((p + m)⁻¹) := by rfl

/-- Pointwise evaluation formula for `optimalStepSize`. -/
@[simp] theorem optimalStepSize_apply (C₁ C₂ ε p m : ℝ) :
    optimalStepSize C₁ C₂ ε p m = ((m * C₂ * ε) / (p * C₁)) ^ ((p + m)⁻¹) := by rfl

/-- Positivity of `optimalStepSize` for positive parameters. -/
theorem optimalStepSize_pos {C₁ C₂ ε p m : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m) :
    0 < optimalStepSize C₁ C₂ ε p m := by
  rw [optimalStepSize_apply]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos hm hC₂) hε) (mul_pos hp hC₁)) _

private lemma weighted_geom_mean_eq_const {C₁ C₂ ε p m h : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) :
    (((p + m) / m) * (C₁ * h ^ p)) ^ (m / (p + m)) *
        (((p + m) / p) * (C₂ * ε * h ^ (-m))) ^ (p / (p + m)) =
      (p + m) * (C₁ / m) ^ (m / (p + m)) * (C₂ * ε / p) ^ (p / (p + m)) := by
  have hpm : 0 < p + m := add_pos hp hm
  have hw : m / (p + m) + p / (p + m) = 1 := by field_simp [hpm.ne']; ring
  have h1 : (((p + m) / m) * (C₁ * h ^ p)) ^ (m / (p + m)) =
      (p + m) ^ (m / (p + m)) * (C₁ / m) ^ (m / (p + m)) * h ^ (p * (m / (p + m))) := by
    rw [show ((p + m) / m) * (C₁ * h ^ p) = ((p + m) * (C₁ / m)) * h ^ p by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hpm.le (by positivity),
      ← Real.rpow_mul hh.le]
  have h2 : (((p + m) / p) * (C₂ * ε * h ^ (-m))) ^ (p / (p + m)) =
      (p + m) ^ (p / (p + m)) * (C₂ * ε / p) ^ (p / (p + m)) * h ^ (-m * (p / (p + m))) := by
    rw [show ((p + m) / p) * (C₂ * ε * h ^ (-m)) = ((p + m) * (C₂ * ε / p)) * h ^ (-m) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hpm.le (by positivity),
      ← Real.rpow_mul hh.le]
  have hh_c : h ^ (p * (m / (p + m))) * h ^ (-m * (p / (p + m))) = 1 := by
    rw [← Real.rpow_add hh, show p * (m / (p + m)) + -m * (p / (p + m)) = 0 by ring,
      Real.rpow_zero]
  have hpm_m : (p + m) ^ (m / (p + m)) * (p + m) ^ (p / (p + m)) = p + m := by
    rw [← Real.rpow_add hpm, hw, Real.rpow_one]
  rw [h1, h2]
  linear_combination ((C₁ / m) ^ (m / (p + m)) * (C₂ * ε / p) ^ (p / (p + m))) *
      (h ^ (p * (m / (p + m))) * h ^ (-m * (p / (p + m)))) * hpm_m +
    ((p + m) * (C₁ / m) ^ (m / (p + m)) * (C₂ * ε / p) ^ (p / (p + m))) * hh_c

private lemma optimalStepSize_balance {C₁ C₂ ε p m : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m) :
    ((p + m) / m) * (C₁ * (optimalStepSize C₁ C₂ ε p m) ^ p) =
      ((p + m) / p) * (C₂ * ε * (optimalStepSize C₁ C₂ ε p m) ^ (-m)) := by
  have hpm : 0 < p + m := add_pos hp hm
  have hpow : (optimalStepSize C₁ C₂ ε p m) ^ (p + m) = (m * C₂ * ε) / (p * C₁) := by
    rw [optimalStepSize_apply, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpm.ne',
      Real.rpow_one]
  have hmul : (optimalStepSize C₁ C₂ ε p m) ^ p =
      ((m * C₂ * ε) / (p * C₁)) * (optimalStepSize C₁ C₂ ε p m) ^ (-m) := by
    rw [← hpow, ← Real.rpow_add (optimalStepSize_pos hC₁ hC₂ hε hp hm)]; congr 1; ring
  rw [hmul]; field_simp [hC₁.ne', hp.ne', hm.ne']

/-- Exact closed-form value of `totalDifferentiationError` at `optimalStepSize`. -/
theorem totalDifferentiationError_optimalStepSize {C₁ C₂ ε p m : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m) :
    totalDifferentiationError C₁ C₂ ε p m (optimalStepSize C₁ C₂ ε p m) =
      (p + m) * (C₁ / m) ^ (m / (p + m)) * (C₂ * ε / p) ^ (p / (p + m)) := by
  have hpm : 0 < p + m := add_pos hp hm
  have hw : m / (p + m) + p / (p + m) = 1 := by field_simp [hpm.ne']; ring
  have hstar_pos := optimalStepSize_pos hC₁ hC₂ hε hp hm
  set a := ((p + m) / m) * (C₁ * (optimalStepSize C₁ C₂ ε p m) ^ p)
  set b := ((p + m) / p) * (C₂ * ε * (optimalStepSize C₁ C₂ ε p m) ^ (-m))
  have harith : m / (p + m) * a + p / (p + m) * b =
      totalDifferentiationError C₁ C₂ ε p m (optimalStepSize C₁ C₂ ε p m) := by
    simp only [a, b, totalDifferentiationError_apply]; field_simp [hpm.ne', hm.ne', hp.ne']
  have heq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (div_pos hm hpm) (div_pos hp hpm)
    (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hw).mpr
    (optimalStepSize_balance hC₁ hC₂ hε hp hm)
  rw [harith] at heq; rw [← heq]
  exact weighted_geom_mean_eq_const hC₁ hC₂ hε hp hm hstar_pos

/-- Global optimality of `optimalStepSize` minimizing `C₁ * h ^ p + C₂ * ε * h ^ (-m)`
on `h > 0`. -/
theorem optimalStepSize_truncationRoundoff {C₁ C₂ ε p m h : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) :
    totalDifferentiationError C₁ C₂ ε p m (optimalStepSize C₁ C₂ ε p m) ≤
      totalDifferentiationError C₁ C₂ ε p m h := by
  have hpm : 0 < p + m := add_pos hp hm
  have hw : m / (p + m) + p / (p + m) = 1 := by field_simp [hpm.ne']; ring
  rw [totalDifferentiationError_optimalStepSize hC₁ hC₂ hε hp hm,
    ← weighted_geom_mean_eq_const hC₁ hC₂ hε hp hm hh]
  refine (Real.geom_mean_le_arith_mean2_weighted (div_pos hm hpm).le (div_pos hp hpm).le
    (by positivity : 0 ≤ ((p + m) / m) * (C₁ * h ^ p))
    (by positivity : 0 ≤ ((p + m) / p) * (C₂ * ε * h ^ (-m))) hw).trans_eq ?_
  rw [totalDifferentiationError_apply]; field_simp [hpm.ne', hm.ne', hp.ne']

/-- Strict uniqueness of the global minimizer `optimalStepSize` on `h > 0`. -/
theorem optimalStepSize_strict_unique {C₁ C₂ ε p m h : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hp : 0 < p) (hm : 0 < m)
    (hh : 0 < h) (hne : h ≠ optimalStepSize C₁ C₂ ε p m) :
    totalDifferentiationError C₁ C₂ ε p m (optimalStepSize C₁ C₂ ε p m) <
      totalDifferentiationError C₁ C₂ ε p m h := by
  have hpm : 0 < p + m := add_pos hp hm
  have hw : m / (p + m) + p / (p + m) = 1 := by field_simp [hpm.ne']; ring
  set a := ((p + m) / m) * (C₁ * h ^ p)
  set b := ((p + m) / p) * (C₂ * ε * h ^ (-m))
  have hab_ne : a ≠ b := fun hab ↦ by
    have hpow : h ^ (p + m) = (m * C₂ * ε) / (p * C₁) := by
      have hhm : h ^ m ≠ 0 := (Real.rpow_pos_of_pos hh m).ne'
      simp only [a, b, Real.rpow_neg hh.le m] at hab
      rw [Real.rpow_add hh p m]; field_simp [hpm.ne', hm.ne', hp.ne', hC₁.ne', hhm] at hab ⊢
      nlinarith
    exact hne (by rw [optimalStepSize_apply, ← hpow, ← Real.rpow_mul hh.le,
      mul_inv_cancel₀ hpm.ne', Real.rpow_one])
  rw [totalDifferentiationError_optimalStepSize hC₁ hC₂ hε hp hm,
    ← weighted_geom_mean_eq_const hC₁ hC₂ hε hp hm hh]
  refine ((Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (div_pos hm hpm) (div_pos hp hpm)
    (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hw).mpr hab_ne).trans_eq ?_
  simp only [a, b, totalDifferentiationError_apply]; field_simp [hpm.ne', hm.ne', hp.ne']

/-- Classical specialization `p = 1, m = 1`: `h★ = √(C₂ ε / C₁)` and min error `2 √(C₁ C₂ ε)`. -/
theorem optimalStepSize_order1_deriv1 {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    optimalStepSize C₁ C₂ ε 1 1 = Real.sqrt (C₂ * ε / C₁) ∧
      totalDifferentiationError C₁ C₂ ε 1 1 (optimalStepSize C₁ C₂ ε 1 1) =
        2 * Real.sqrt (C₁ * C₂ * ε) := by
  refine ⟨by rw [optimalStepSize_apply, Real.sqrt_eq_rpow]; norm_num, ?_⟩
  rw [totalDifferentiationError_optimalStepSize hC₁ hC₂ hε one_pos one_pos, Real.sqrt_eq_rpow,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₁.le hC₂.le]
  norm_num [Real.mul_rpow hC₂.le hε.le]; ring

/-- Classical specialization `p = 2, m = 1`: `h★ = (C₂ ε / (2 C₁)) ^ (1 / 3)`. -/
theorem optimalStepSize_order2_deriv1 {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    optimalStepSize C₁ C₂ ε 2 1 = ((C₂ * ε) / (2 * C₁)) ^ (1 / 3 : ℝ) ∧
      totalDifferentiationError C₁ C₂ ε 2 1 (optimalStepSize C₁ C₂ ε 2 1) =
        3 * C₁ ^ (1 / 3 : ℝ) * (C₂ * ε / 2) ^ (2 / 3 : ℝ) :=
  ⟨by rw [optimalStepSize_apply]; norm_num,
   by rw [totalDifferentiationError_optimalStepSize hC₁ hC₂ hε two_pos one_pos]; norm_num⟩

/-- Classical specialization `p = 2, m = 2`: `h★ = (C₂ ε / C₁) ^ (1 / 4)` and min error
`2 √(C₁ C₂ ε)`. -/
theorem optimalStepSize_order2_deriv2 {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    optimalStepSize C₁ C₂ ε 2 2 = ((C₂ * ε) / C₁) ^ (1 / 4 : ℝ) ∧
      totalDifferentiationError C₁ C₂ ε 2 2 (optimalStepSize C₁ C₂ ε 2 2) =
        2 * Real.sqrt (C₁ * C₂ * ε) := by
  refine ⟨by rw [optimalStepSize_apply,
    show 2 * C₂ * ε / (2 * C₁) = C₂ * ε / C₁ by field_simp [hC₁.ne']]; norm_num, ?_⟩
  rw [totalDifferentiationError_optimalStepSize hC₁ hC₂ hε two_pos two_pos, Real.sqrt_eq_rpow,
    show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num, show (2 + 2 : ℝ) = 4 by norm_num,
    Real.div_rpow hC₁.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hmul : C₁ ^ (1 / 2 : ℝ) * (C₂ * ε) ^ (1 / 2 : ℝ) = (C₁ * C₂ * ε) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hC₁.le (by positivity), mul_assoc]
  rw [show 4 * (C₁ ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) *
      ((C₂ * ε) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) =
      4 * (C₁ ^ (1 / 2 : ℝ) * (C₂ * ε) ^ (1 / 2 : ℝ)) /
      ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) by ring, hmul, hsq2]; ring

end OptimalStepSize

/-! ### 5. Squire–Trapp Holomorphic Complex-Step Differentiation -/

section ComplexStep

/-- Squire--Trapp complex-step derivative approximation `Im(f(x + i h)) / h`. -/
noncomputable def complexStepDeriv (f : ℂ → ℂ) (x h : ℝ) : ℝ :=
  (f ((x : ℂ) + (h : ℂ) * Complex.I)).im / h

/-- Unapplied definitional characterization of `complexStepDeriv`. -/
theorem complexStepDeriv_def (f : ℂ → ℂ) (x : ℝ) :
    complexStepDeriv f x = fun h : ℝ ↦ (f ((x : ℂ) + (h : ℂ) * Complex.I)).im / h := by rfl

/-- Pointwise evaluation formula for `complexStepDeriv`. -/
@[simp] theorem complexStepDeriv_apply (f : ℂ → ℂ) (x h : ℝ) :
    complexStepDeriv f x h = (f ((x : ℂ) + (h : ℂ) * Complex.I)).im / h := by rfl

private lemma abs_le_of_mem_uIcc_zero_cs {h t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) h) : |t| ≤ |h| := by
  rcases le_or_gt 0 h with h0 | h0
  · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
  · rw [Set.uIcc_of_ge h0.le] at ht; rw [abs_of_nonpos ht.2, abs_of_neg h0]; linarith [ht.1]

private lemma add_ofReal_mul_I_mem_ball_cs {x R t : ℝ} (ht : |t| < R) :
    (x : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) R := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs]; exact ht

private lemma contDiffAt_comp_add_mul_I_cs {f : ℂ → ℂ} {x R t : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) (ht : |t| < R) :
    ContDiffAt ℝ n (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) t := by
  have hf_at := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds
    (add_ofReal_mul_I_mem_ball_cs ht))).restrict_scalars ℝ
  have hpath : ContDiff ℝ n (fun s : ℝ ↦ (x : ℂ) + Complex.ofRealCLM s • Complex.I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)
  exact (hf_at.comp t hpath.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp)

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ} {x R : ℝ} {n k : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) (hk : k < n) :
    DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (x : ℂ) R) :=
  (hf.differentiableOn_iteratedDerivWithin (by norm_cast)
    Metric.isOpen_ball.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen Metric.isOpen_ball).symm

private lemma im_iteratedDeriv_ofReal_eq_zero_cs {f : ℂ → ℂ}
    (hreal : ∀ t : ℝ, (f (t : ℂ)).im = 0) {x R : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) :
    ∀ k ≤ n, ∀ t : ℝ, |t - x| < R → (iteratedDeriv k f (t : ℂ)).im = 0 := by
  intro k; induction k with
  | zero => intro _ t _; simpa using hreal t
  | succ k ih =>
    intro hk t ht
    have hmem : (t : ℂ) ∈ Metric.ball (x : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hg := ((differentiableOn_iteratedDeriv_ball hf (by omega : k < n)) _ hmem).differentiableAt
      (Metric.isOpen_ball.mem_nhds hmem)
    rw [iteratedDeriv_succ]
    have h1 : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k f (s : ℂ))
        (deriv (iteratedDeriv k f) (t : ℂ)) t := by
      convert (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        Complex.ofRealCLM.hasDerivAt using 1
      · rfl
      · simp [ContinuousLinearMap.coe_restrictScalars']
    have hev : ∀ᶠ s : ℝ in 𝓝 t, (iteratedDeriv k f (s : ℂ)).im = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show t ∈ Metric.ball x R by rw [Metric.mem_ball, Real.dist_eq]; exact ht)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs; exact ih (by omega) s hs
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma iteratedDeriv_comp_add_mul_I_cs {f : ℂ → ℂ} {x R : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) :
    ∀ k ≤ n, ∀ t : ℝ, |t| < R →
      iteratedDeriv k (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) t =
        Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (t : ℂ) * Complex.I) := by
  intro k; induction k with
  | zero => intro _ t _; simp
  | succ k ih =>
    intro hk t ht
    have hz := add_ofReal_mul_I_mem_ball_cs (x := x) ht
    have hdiff_at :=
      ((differentiableOn_iteratedDeriv_ball hf (by omega : k < n)) _ hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
    have hpath : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      convert (hasDerivAt_const t (x : ℂ)).add
        (Complex.ofRealCLM.hasDerivAt.smul_const Complex.I) using 1 <;> [ext s; skip] <;> simp
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I))
        (Complex.I * deriv (iteratedDeriv k f) ((x : ℂ) + (t : ℂ) * Complex.I)) t := by
      refine ((hdiff_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        hpath).congr_deriv ?_; simp [ContinuousLinearMap.coe_restrictScalars', mul_comm]
    have hmul : HasDerivAt
        (fun s : ℝ ↦ Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I))
        (Complex.I ^ (k + 1) * iteratedDeriv (k + 1) f ((x : ℂ) + (t : ℂ) * Complex.I)) t := by
      convert hcomp.const_mul (Complex.I ^ k) using 1; rw [iteratedDeriv_succ, pow_succ]; ring
    have hev : iteratedDeriv k (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show t ∈ Metric.ball (0 : ℝ) R by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ht)]
        with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact ih (by omega) s hs
    rw [iteratedDeriv_succ, hev.deriv_eq, hmul.deriv]

private lemma complexStep_taylor_rem_norm_le {f : ℂ → ℂ} {x R M : ℝ} {n : ℕ}
    (hR : 0 < R) (hf : ContDiffOn ℂ (n + 1 : ℕ) f (Metric.ball (x : ℂ) R))
    (hM : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv (n + 1) f z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |(f ((x : ℂ) + (h : ℂ) * Complex.I) -
        taylorWithinEval (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) n
          (Set.uIcc (0 : ℝ) h) 0 h).im| / |h| ≤
      (M / ((n + 1).factorial : ℝ)) * |h| ^ n := by
  let g : ℝ → ℂ := fun s ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)
  have hg_cd : ContDiffOn ℝ (n + 1 : ℕ) g (Set.uIcc (0 : ℝ) h) := fun _ ht ↦
    (contDiffAt_comp_add_mul_I_cs hf
      ((abs_le_of_mem_uIcc_zero_cs ht).trans_lt hhR)).contDiffWithinAt
  have htaylor := taylor_integral_remainder (f := g) (x₀ := (0 : ℝ)) (x := h) (n := n) hg_cd
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (x : ℂ) (Metric.mem_ball_self hR))
  have hint_norm : ‖∫ t in (0 : ℝ)..h, ((h - t) ^ n / (n.factorial : ℝ)) •
        iteratedDerivWithin (n + 1) g (Set.uIcc (0 : ℝ) h) t‖ ≤
      |∫ t in (0 : ℝ)..h, (|h - t| ^ n / (n.factorial : ℝ)) * M| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le (μ := MeasureTheory.volume) ?_
      ((by fun_prop : Continuous fun t : ℝ ↦
        |h - t| ^ n / (n.factorial : ℝ) * M).intervalIntegrable 0 h)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    have ht_mem := Set.uIoc_subset_uIcc ht
    have ht_abs := abs_le_of_mem_uIcc_zero_cs ht_mem
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (abs_pos.mp hh0).symm)
        (contDiffAt_comp_add_mul_I_cs hf (ht_abs.trans_lt hhR)) ht_mem,
      iteratedDeriv_comp_add_mul_I_cs hf (n + 1) le_rfl t (ht_abs.trans_lt hhR),
      norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)),
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (add_ofReal_mul_I_mem_ball_cs (ht_abs.trans_lt hhR)))
      (by positivity)
  have hint_eval : |∫ t in (0 : ℝ)..h, (|h - t| ^ n / (n.factorial : ℝ)) * M| =
      (M / ((n + 1).factorial : ℝ)) * |h| ^ (n + 1) := by
    have h1 : (∫ t in (0 : ℝ)..h, (|h - t| ^ n / (n.factorial : ℝ)) * M) =
        (M / (n.factorial : ℝ)) * ∫ t in (0 : ℝ)..h, |h - t| ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h1, abs_mul, abs_of_nonneg (div_nonneg hM_nn (by positivity)),
      abs_integral_sub_pow_eq, sub_zero, Nat.factorial_succ, Nat.cast_mul]; ring
  rw [htaylor]
  exact (div_le_div_of_nonneg_right
    ((Complex.abs_im_le_norm _).trans (hint_norm.trans_eq hint_eval)) hh0.le).trans_eq
    (by rw [pow_succ]; field_simp [hh0.ne'])

private lemma iteratedDerivWithin_comp_I_zero {f : ℂ → ℂ} {x R h : ℝ} {n k : ℕ}
    (hR : 0 < R) (hh_ne : h ≠ 0) (hf : ContDiffOn ℂ (n : ℕ) f (Metric.ball (x : ℂ) R))
    (hk : k ≤ n) :
    iteratedDerivWithin k (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I))
      (Set.uIcc (0 : ℝ) h) 0 = Complex.I ^ k * iteratedDeriv k f (x : ℂ) := by
  have hg0_cd := contDiffAt_comp_add_mul_I_cs hf (t := (0 : ℝ)) (by simpa using hR)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh_ne.symm)
      (hg0_cd.of_le (by exact_mod_cast hk)) Set.left_mem_uIcc,
    iteratedDeriv_comp_add_mul_I_cs hf k hk 0 (by simpa using hR)]
  simp

/-- Classical second-order Squire--Trapp error bound: if `f` is `C^3` holomorphic on
`Metric.ball (x : ℂ) R`, real-valued on `ℝ`, and `‖iteratedDeriv 3 f z‖ ≤ M₃` on the ball, then
`|complexStepDeriv f x h - (deriv f (x : ℂ)).re| ≤ (M₃ / 6) * h ^ 2` for `0 < |h| < R`. -/
theorem complexStepDeriv_secondOrder_error {f : ℂ → ℂ} {x R M₃ : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R))
    (hreal : ∀ t : ℝ, (f (t : ℂ)).im = 0)
    (hM₃ : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv 3 f z‖ ≤ M₃)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepDeriv f x h - (deriv f (x : ℂ)).re| ≤ (M₃ / 6) * h ^ 2 := by
  have hh_ne : h ≠ 0 := abs_pos.mp hh0
  let g : ℝ → ℂ := fun s ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)
  have him_k : ∀ k ≤ 2, (iteratedDeriv k f (x : ℂ)).im = 0 := fun k hk ↦
    im_iteratedDeriv_ofReal_eq_zero_cs (n := 3) hreal hf k (by omega) x (by simpa using hR)
  have hpoly_im : (taylorWithinEval g 2 (Set.uIcc (0 : ℝ) h) 0 h).im =
      h * (deriv f (x : ℂ)).re := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 3) (k := 0) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 3) (k := 1) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 3) (k := 2) (by omega)]
    have him0 := him_k 0 (by omega); have him2 := him_k 2 (by omega)
    simp only [Nat.factorial, pow_zero, pow_one, Complex.I_sq, sub_zero, Complex.real_smul,
      Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, one_mul, neg_mul, him0, him2, iteratedDeriv_one]
    push_cast; ring
  rw [show complexStepDeriv f x h - (deriv f (x : ℂ)).re =
      (f ((x : ℂ) + (h : ℂ) * Complex.I) - taylorWithinEval g 2 (Set.uIcc (0 : ℝ) h) 0 h).im / h
    by rw [complexStepDeriv_apply, Complex.sub_im, hpoly_im, sub_div, mul_div_cancel_left₀ _ hh_ne],
    abs_div]
  simpa [g, Nat.factorial, sq_abs] using complexStep_taylor_rem_norm_le (n := 2) hR hf hM₃ hh0 hhR

/-- Fourth-order Squire--Trapp complex-step expansion: for `f` `C^5`-holomorphic on
`Metric.ball (x : ℂ) R` and real on `ℝ` with `‖iteratedDeriv 5 f z‖ ≤ M₅`,
`|complexStepDeriv f x h - ((deriv f x).re - (h ^ 2 / 6) * (iteratedDeriv 3 f x).re)| ≤
(M₅ / 120) * h ^ 4`. -/
theorem complexStepDeriv_fourthOrder_expansion {f : ℂ → ℂ} {x R M₅ : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 5 f (Metric.ball (x : ℂ) R))
    (hreal : ∀ t : ℝ, (f (t : ℂ)).im = 0)
    (hM₅ : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv 5 f z‖ ≤ M₅)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepDeriv f x h -
        ((deriv f (x : ℂ)).re - (h ^ 2 / 6) * (iteratedDeriv 3 f (x : ℂ)).re)| ≤
      (M₅ / 120) * h ^ 4 := by
  have hh_ne : h ≠ 0 := abs_pos.mp hh0
  let g : ℝ → ℂ := fun s ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)
  have him_k : ∀ k ≤ 4, (iteratedDeriv k f (x : ℂ)).im = 0 := fun k hk ↦
    im_iteratedDeriv_ofReal_eq_zero_cs (n := 5) hreal hf k (by omega) x (by simpa using hR)
  have hpoly_im : (taylorWithinEval g 4 (Set.uIcc (0 : ℝ) h) 0 h).im =
      h * (deriv f (x : ℂ)).re - (h ^ 3 / 6) * (iteratedDeriv 3 f (x : ℂ)).re := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 5) (k := 0) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 5) (k := 1) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 5) (k := 2) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 5) (k := 3) (by omega),
      iteratedDerivWithin_comp_I_zero hR hh_ne hf (n := 5) (k := 4) (by omega)]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
    have him0 := him_k 0 (by omega); have him2 := him_k 2 (by omega)
    have him4 := him_k 4 (by omega)
    simp only [Nat.factorial, pow_zero, pow_one, Complex.I_sq, hI3, hI4, sub_zero,
      Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, neg_mul,
      him0, him2, him4, iteratedDeriv_one]
    push_cast; ring
  rw [show complexStepDeriv f x h -
        ((deriv f (x : ℂ)).re - (h ^ 2 / 6) * (iteratedDeriv 3 f (x : ℂ)).re) =
      (f ((x : ℂ) + (h : ℂ) * Complex.I) - taylorWithinEval g 4 (Set.uIcc (0 : ℝ) h) 0 h).im / h
    by rw [complexStepDeriv_apply, Complex.sub_im, hpoly_im]; field_simp [hh_ne], abs_div]
  have hpow4 : |h| ^ 4 = h ^ 4 := by rw [show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring
  simpa [g, Nat.factorial, hpow4] using complexStep_taylor_rem_norm_le (n := 4) hR hf hM₅ hh0 hhR

/-- Polynomial exactness of `complexStepDeriv` for all real polynomials of degree `≤ 2`. -/
theorem complexStepDeriv_poly_exact_of_natDegree_le_two (p : ℝ[X]) (hp : p.natDegree ≤ 2)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    complexStepDeriv (fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z) x h =
      p.derivative.eval x := by
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simpa [pow_zero, pow_one, mul_one] using hsum
  have halg : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  rw [complexStepDeriv_apply]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, halg, zero_add, mul_one, zero_mul, sq,
    Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp [hh]; ring

/-- Exact cubic formula for `complexStepDeriv`, witnessing sharpness of the `(M₃ / 6) * h ^ 2`
second-order constant (`f'''(x) = 6`). -/
theorem complexStepDeriv_cubic_eq (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    complexStepDeriv (fun z : ℂ ↦ z ^ 3) x h = 3 * x ^ 2 - h ^ 2 := by
  rw [complexStepDeriv_apply, show ((x : ℂ) + (h : ℂ) * Complex.I) ^ 3 =
      ((x ^ 3 - 3 * x * h ^ 2 : ℝ) : ℂ) + ((3 * x ^ 2 * h - h ^ 3 : ℝ) : ℂ) * Complex.I by
    push_cast; linear_combination
      (3 * (x : ℂ) * (h : ℂ) ^ 2 + (h : ℂ) ^ 3 * Complex.I) * Complex.I_sq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  field_simp [hh]

/-- Exact quintic witness at `x = 0`, confirming sharpness of the `(M₅ / 120) * h ^ 4` fourth-order
constant (`f^(5)(0) = 120`). -/
theorem complexStepDeriv_quintic_zero {h : ℝ} (hh : h ≠ 0) :
    complexStepDeriv (fun z : ℂ ↦ z ^ 5) 0 h = h ^ 4 := by
  rw [complexStepDeriv_apply]
  have hI5 : Complex.I ^ 5 = Complex.I := by
    rw [show Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  simp only [Complex.ofReal_zero, zero_add, mul_pow, hI5, ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  field_simp [hh]

/-- Non-holomorphic counterexample: holomorphicity cannot be dropped in `complexStepDeriv`. -/
theorem complexStepDeriv_nonholomorphic_counterexample :
    ∃ f : ℂ → ℂ, (∀ t : ℝ, (f (t : ℂ)).im = 0) ∧
      (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).re) 1 x) ∧
      (∀ z : ℂ, ¬ DifferentiableAt ℂ f z) ∧
      (∀ x h : ℝ, complexStepDeriv f x h = 0 ∧
        complexStepDeriv f x h ≠ deriv (fun t : ℝ ↦ (f (t : ℂ)).re) x) := by
  let f : ℂ → ℂ := fun z ↦ (z.re : ℂ)
  refine ⟨f, fun t ↦ by simp [f], fun x ↦ hasDerivAt_id' x, fun z hdiff ↦ ?_, fun x h ↦ ?_⟩
  · have heq := (hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
    have hre := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) heq
    have him := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) heq
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.one_re, Complex.I_re,
      Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, one_mul] at hre him
    rw [hre, mul_one] at him; exact Complex.I_ne_zero him
  · simp [complexStepDeriv_apply, f]

end ComplexStep

end

end PaperLib.NumericalDifferentiation
