module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Order.Basic
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gauss's Hypergeometric ODE, Quadratic Transformation, Summation, and Half-Argument Symmetries

This module develops core analytic identities for Gauss's ordinary hypergeometric function
`₂F₁(a, b; c; z)` (`ordinaryHypergeometric`) in `namespace Hypergeometric`, proved under standard
Lean axioms:

1. **Termwise differentiation and Gauss's second-order ODE**:
   `Hypergeometric.ordinaryHypergeometric_hasDerivAt`,
   `Hypergeometric.ordinaryHypergeometric_deriv`, and
   `Hypergeometric.ordinaryHypergeometric_ode` on the open unit disk `‖z‖ < 1` over `ℝ` and `ℂ`
   whenever `c ∉ -ℕ`.
2. **Gauss's quadratic transformation**:
   `Hypergeometric.ordinaryHypergeometric_quadratic` establishing
   `₂F₁(a, b; (a + b + 1) / 2; z) = ₂F₁(a / 2, b / 2; (a + b + 1) / 2; 4 z (1 - z))`
   on `(-1 / 6, 1 / 2)` by analyticity, second-order ODE invariance, and Leibniz-rule Taylor
   uniqueness at `0`.
3. **Gauss's summation theorem as left boundary limit at `w = 1`**:
   `Hypergeometric.ordinaryHypergeometric_tendsto_one_of_sub_pos` proving
   `Tendsto (fun w ↦ ₂F₁ a b c w) (𝓝[<] 1) (𝓝 (Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))))`
   for `0 < a`, `0 < c - a`, and `0 < c - a - b` via Euler's Beta integral
   (`Complex.betaIntegral`, `Complex.Gamma_mul_Gamma_eq_betaIntegral`) and Dominated Convergence
   as `w → 1⁻`.
4. **Gauss's second summation at `z = 1 / 2` and Euler reflection**:
   `Hypergeometric.ordinaryHypergeometric_half_symm` and
   `Hypergeometric.deriv_ordinaryHypergeometric_half_symm`
   (together with their pole-free denominator-Gamma forms
   `Hypergeometric.ordinaryHypergeometric_half_symm_eq_div_Gamma` and
   `Hypergeometric.deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma`, plus pole sharpness
   witnesses),
   proved on `(-1, 0)` from the quadratic transformation and boundary summation at `w = 1`,
   extended to all `s ∈ ℂ` by entire analyticity of `s ↦ ₂F₁(-s, s + n - 2; (n - 1) / 2; 1 / 2)`
   and `1 / Γ`, and rewritten via Euler's reflection formula and `Real.Gamma_add_one`.

## Main declarations

* `Hypergeometric.ordinaryHypergeometric_hasDerivAt`,
  `Hypergeometric.ordinaryHypergeometric_deriv`,
  `Hypergeometric.ordinaryHypergeometric_ode`.
* `Hypergeometric.ordinaryHypergeometric_quadratic`.
* `Hypergeometric.ordinaryHypergeometric_tendsto_one_of_sub_pos`.
* `Hypergeometric.ordinaryHypergeometric_half_symm_eq_div_Gamma`,
  `Hypergeometric.ordinaryHypergeometric_half_symm`,
  `Hypergeometric.deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma`,
  `Hypergeometric.deriv_ordinaryHypergeometric_half_symm`.
* `Hypergeometric.ordinaryHypergeometric_half_symm_pole_ne`,
  `Hypergeometric.deriv_ordinaryHypergeometric_half_symm_pole_ne`: pole sharpness witnesses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Interval Nat Real Topology

namespace Hypergeometric

/-! ### 1. Hypergeometric Derivative and Second-Order ODE -/

section DerivativeAndODE

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma hasSum_mul_pow_shift {𝕂 : Type*} [RCLike 𝕂] (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasSum_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) {z : 𝕂}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      ((₂F₁ a b c : 𝕂 → 𝕂) z) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c
  have hmem : z ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries 𝕂 a b c).hasSum hmem

private lemma summable_norm_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c
  have hmem : (r : 𝕂) ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, RCLike.norm_ofReal, abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries 𝕂 a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg hr0]

private lemma mul_succ_ordinaryHypergeometricCoefficient {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂)
    {c : 𝕂} (hc : c ≠ 0) (n : ℕ) :
    ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv, mul_inv]
  field_simp [hc, hn1]

private lemma gauss_coeff_recurrence {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂)
    {c : 𝕂} (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) (n : ℕ) :
    (c + n) * (((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hcn : c + (n : 𝕂) ≠ 0 := fun h ↦ hc n (by linear_combination h)
  rw [mul_inv, mul_inv]
  field_simp [hn1, hcn]

/-- **Termwise derivative of Gauss's hypergeometric function** on the open unit ball `‖z‖ < 1`
(over `ℝ` or `ℂ`) whenever `c` is not a nonpositive integer (`∀ k : ℕ, (k : 𝕂) ≠ -c`):
`HasDerivAt (₂F₁ a b c) ((a * b / c) * ₂F₁ (a + 1) (b + 1) (c + 1) z) z`. -/
theorem ordinaryHypergeometric_hasDerivAt {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂)
    (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) {z : 𝕂} (hz : ‖z‖ < 1) :
    HasDerivAt (₂F₁ a b c : 𝕂 → 𝕂)
      ((a * b / c) * (₂F₁ (a + 1) (b + 1) (c + 1) : 𝕂 → 𝕂) z) z := by
  have hc0 : c ≠ 0 := fun h ↦ hc 0 (by simp [h])
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : 𝕂) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  let g : ℕ → 𝕂 → 𝕂 := fun m w ↦ ordinaryHypergeometricCoefficient a b c m * w ^ m
  let g' : ℕ → 𝕂 → 𝕂 := fun m w ↦
    (m : 𝕂) * ordinaryHypergeometricCoefficient a b c m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | n + 1 => ‖a * b / c‖ *
        (‖ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n‖ * R ^ n)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hR0.le hR1).mul_left _
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (ordinaryHypergeometricCoefficient a b c m)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → ‖g' m w‖ ≤ u m := by
    intro m w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, Nat.cast_succ,
        mul_succ_ordinaryHypergeometricCoefficient a b hc0 n, norm_mul, norm_mul, norm_pow,
        mul_assoc]
      gcongr
  have hg0 : Summable (fun m ↦ g m 0) :=
    (hasSum_ordinaryHypergeometric a b c (z := (0 : 𝕂)) (by simp)).summable
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : 𝕂) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : 𝕂) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hzR
  have hfun : (₂F₁ a b c : 𝕂 → 𝕂) = fun w : 𝕂 ↦ ∑' m, g m w := by
    rw [ordinaryHypergeometric_eq_tsum]
    ext w
    simp [g]
  rw [hfun]
  refine hd.congr_deriv ?_
  have hsum_rhs : HasSum (fun m : ℕ ↦ g' m z)
      ((a * b / c) * (₂F₁ (a + 1) (b + 1) (c + 1) : 𝕂 → 𝕂) z) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ range 1, g' i z = 0 := by simp [g']
    rw [h0, sub_zero]
    refine ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).congr_fun fun n ↦ ?_
    dsimp only [g']
    rw [Nat.add_sub_cancel, Nat.cast_succ,
      mul_succ_ordinaryHypergeometricCoefficient a b hc0 n, mul_assoc]
  exact hsum_rhs.tsum_eq

/-- **Derivative formula for Gauss's hypergeometric function** on `‖z‖ < 1`:
`deriv (₂F₁ a b c) z = (a * b / c) * ₂F₁ (a + 1) (b + 1) (c + 1) z`. -/
theorem ordinaryHypergeometric_deriv {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂)
    (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) {z : 𝕂} (hz : ‖z‖ < 1) :
    deriv (₂F₁ a b c : 𝕂 → 𝕂) z =
      (a * b / c) * (₂F₁ (a + 1) (b + 1) (c + 1) : 𝕂 → 𝕂) z :=
  (ordinaryHypergeometric_hasDerivAt a b c hc hz).deriv

/-- **Gauss's second-order hypergeometric differential equation** on `‖z‖ < 1` whenever
`∀ k : ℕ, (k : 𝕂) ≠ -c`:
`z * (1 - z) * f''(z) + (c - (a + b + 1) * z) * f'(z) - a * b * f(z) = 0`. -/
theorem ordinaryHypergeometric_ode {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂)
    (hc : ∀ k : ℕ, (k : 𝕂) ≠ -c) {z : 𝕂} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (₂F₁ a b c : 𝕂 → 𝕂)) z +
      (c - (a + b + 1) * z) * deriv (₂F₁ a b c : 𝕂 → 𝕂) z -
      a * b * (₂F₁ a b c : 𝕂 → 𝕂) z = 0 := by
  let f : 𝕂 → 𝕂 := ₂F₁ a b c
  let d : ℕ → 𝕂 := ordinaryHypergeometricCoefficient a b c
  have hc0 : c ≠ 0 := fun h ↦ hc 0 (by simp [h])
  have hc1 : ∀ k : ℕ, (k : 𝕂) ≠ -(c + 1) := fun k h ↦
    hc (k + 1) (by push_cast; linear_combination h)
  have hc1_0 : c + 1 ≠ 0 := fun h ↦ hc1 0 (by simp [h])
  have hf0 : HasSum (fun n : ℕ ↦ d n * z ^ n) (f z) := hasSum_ordinaryHypergeometric a b c hz
  have hf1 : HasSum (fun n : ℕ ↦ ((n : 𝕂) + 1) * d (n + 1) * z ^ n) (deriv f z) := by
    rw [show f = (₂F₁ a b c : 𝕂 → 𝕂) from rfl, ordinaryHypergeometric_deriv a b c hc hz]
    refine ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).congr_fun fun n ↦ ?_
    dsimp only [d]
    rw [mul_succ_ordinaryHypergeometricCoefficient a b hc0 n, mul_assoc]
  have hd_nhd : deriv f =ᶠ[𝓝 z]
      fun w ↦ a * b / c * (₂F₁ (a + 1) (b + 1) (c + 1) : 𝕂 → 𝕂) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : 𝕂) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ordinaryHypergeometric_deriv a b c hc hw
  have hd2_eq : deriv (deriv f) z =
      (a * b / c) * ((a + 1) * (b + 1) / (c + 1) *
        (₂F₁ (a + 2) (b + 2) (c + 2) : 𝕂 → 𝕂) z) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((ordinaryHypergeometric_hasDerivAt (a + 1) (b + 1) (c + 1) hc1 hz).const_mul
        (a * b / c)).deriv]
    simp [add_assoc, one_add_one_eq_two]
  have hf2 : HasSum (fun m : ℕ ↦ ((m : 𝕂) + 2) * ((m : 𝕂) + 1) * d (m + 2) * z ^ m)
      (deriv (deriv f) z) := by
    rw [hd2_eq]
    refine (((hasSum_ordinaryHypergeometric (a + 2) (b + 2) (c + 2) hz).mul_left
      ((a + 1) * (b + 1) / (c + 1))).mul_left (a * b / c)).congr_fun fun m ↦ ?_
    have hstep1 := mul_succ_ordinaryHypergeometricCoefficient a b hc0 (m + 1)
    have hstep2 := mul_succ_ordinaryHypergeometricCoefficient (a + 1) (b + 1) hc1_0 m
    simp only [add_assoc, one_add_one_eq_two] at hstep2
    dsimp only [d]
    push_cast at hstep1 ⊢
    linear_combination ((m : 𝕂) + 1) * z ^ m * hstep1 + (a * b / c) * z ^ m * hstep2
  have hzf2 : HasSum (fun n : ℕ ↦ (n : 𝕂) * ((n : 𝕂) + 1) * d (n + 1) * z ^ n)
      (z * deriv (deriv f) z) :=
    (hasSum_mul_pow_shift _ z _ hf2).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hz2f2 : HasSum (fun n : ℕ ↦ (n : 𝕂) * ((n : 𝕂) - 1) * d n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    have h := hasSum_mul_pow_shift _ z _ hzf2
    rw [← mul_assoc, ← sq] at h
    refine h.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hzf1 : HasSum (fun n : ℕ ↦ (n : 𝕂) * d n * z ^ n) (z * deriv f z) :=
    (hasSum_mul_pow_shift _ z _ hf1).congr_fun fun n ↦ by
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hcomb := (hzf2.add (hf1.mul_left c)).sub
    ((hz2f2.add (hzf1.mul_left (a + b + 1))).add (hf0.mul_left (a * b)))
  have heq := hcomb.unique ((hasSum_zero (α := 𝕂)).congr_fun fun n ↦ calc
      (n : 𝕂) * ((n : 𝕂) + 1) * d (n + 1) * z ^ n + c * (((n : 𝕂) + 1) * d (n + 1) * z ^ n) -
        ((n : 𝕂) * ((n : 𝕂) - 1) * d n * z ^ n + (a + b + 1) * ((n : 𝕂) * d n * z ^ n) +
          a * b * (d n * z ^ n))
        = ((c + n) * (((n : 𝕂) + 1) * d (n + 1)) - (a + n) * (b + n) * d n) * z ^ n := by ring
      _ = 0 := by rw [gauss_coeff_recurrence a b hc n, sub_self, zero_mul])
  linear_combination heq

end DerivativeAndODE

/-! ### 2. Gauss's Quadratic Transformation -/

section QuadraticTransformation

private lemma abs_lt_one_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :
    |z| < 1 :=
  abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma abs_four_mul_one_sub_lt_one {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :
    |4 * z * (1 - z)| < 1 := by
  have h1 : 1 - 4 * z * (1 - z) = (1 - 2 * z) ^ 2 := by ring
  have hlt1 : 4 * z * (1 - z) < 1 := by
    have hsq : 0 < (1 - 2 * z) ^ 2 := sq_pos_of_pos (by linarith [hz.2])
    linarith
  have hgt_neg1 : -1 < 4 * z * (1 - z) := by
    have hprod : 0 < (6 * z + 1) * (7 - 6 * z) :=
      mul_pos (by linarith [hz.1]) (by linarith [hz.2])
    linarith
  exact abs_lt.mpr ⟨hgt_neg1, hlt1⟩

private lemma quadratic_rhs_ode {a b c : ℝ} (hc_eq : c = (a + b + 1) / 2)
    (hc : ∀ k : ℕ, (k : ℝ) ≠ -c) {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :
    let g : ℝ → ℝ := fun t ↦ ₂F₁ (a / 2) (b / 2) c (4 * t * (1 - t))
    z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z - a * b * g z = 0 := by
  intro g
  let h : ℝ → ℝ := ₂F₁ (a / 2) (b / 2) c
  let quad : ℝ → ℝ := fun t ↦ 4 * t * (1 - t)
  have hh_an : AnalyticOnNhd ℝ h (Metric.ball 0 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (a / 2) (b / 2) c
  have hquad_deriv : ∀ t : ℝ, HasDerivAt quad (4 * (1 - 2 * t)) t := fun t ↦
    (((hasDerivAt_id t).const_mul 4).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hg_deriv : ∀ t ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2),
      HasDerivAt g (4 * (1 - 2 * t) * deriv h (quad t)) t := by
    intro t ht
    have hmem : quad t ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_four_mul_one_sub_lt_one ht
    exact ((hh_an (quad t) hmem).differentiableAt.hasDerivAt.comp t (hquad_deriv t)).congr_deriv
      (by ring)
  have hg_ev : deriv g =ᶠ[𝓝 z] fun t ↦ 4 * (1 - 2 * t) * deriv h (quad t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact (hg_deriv t ht).deriv
  have hmem_z : quad z ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact abs_four_mul_one_sub_lt_one hz
  have hdh_diff : DifferentiableAt ℝ (deriv h) (quad z) := by
    have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball 0 1) :=
      (hh_an.contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top
    have hdh_cd : ContDiffOn ℝ ∞ (deriv h) (Metric.ball 0 1) :=
      (contDiffOn_infty_iff_deriv_of_isOpen Metric.isOpen_ball).mp hh_cd |>.2
    exact (hdh_cd.differentiableOn (by simp) (quad z) hmem_z).differentiableAt
      (Metric.isOpen_ball.mem_nhds hmem_z)
  have hg2_deriv : HasDerivAt (fun t ↦ 4 * (1 - 2 * t) * deriv h (quad t))
      (-8 * deriv h (quad z) + 16 * (1 - 2 * z) ^ 2 * deriv (deriv h) (quad z)) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * (1 - 2 * t)) (-8) z :=
      ((((hasDerivAt_id z).const_mul 2).const_sub 1).const_mul 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv h (quad t))
        (deriv (deriv h) (quad z) * (4 * (1 - 2 * z))) z :=
      hdh_diff.hasDerivAt.comp z (hquad_deriv z)
    exact (h1.mul h2).congr_deriv (by ring)
  have hg2_eq : deriv (deriv g) z =
      -8 * deriv h (quad z) + 16 * (1 - 2 * z) ^ 2 * deriv (deriv h) (quad z) := by
    rw [Filter.EventuallyEq.deriv_eq hg_ev, hg2_deriv.deriv]
  have hg1_eq : deriv g z = 4 * (1 - 2 * z) * deriv h (quad z) := (hg_deriv z hz).deriv
  have hode_h := ordinaryHypergeometric_ode (a / 2) (b / 2) c hc (abs_four_mul_one_sub_lt_one hz)
  change quad z * (1 - quad z) * deriv (deriv h) (quad z) +
      (c - (a / 2 + b / 2 + 1) * quad z) * deriv h (quad z) -
      (a / 2) * (b / 2) * h (quad z) = 0 at hode_h
  have h1_sub_quad : 1 - quad z = (1 - 2 * z) ^ 2 := by dsimp only [quad]; ring
  have h_mid : 4 * (c - (a / 2 + b / 2 + 1) * quad z) =
      4 * (1 - 2 * z) * (c - (a + b + 1) * z) - 8 * z * (1 - z) := by
    dsimp only [quad]
    rw [hc_eq]
    ring
  rw [hg2_eq, hg1_eq]
  change z * (1 - z) * (-8 * deriv h (quad z) + 16 * (1 - 2 * z) ^ 2 * deriv (deriv h) (quad z)) +
      (c - (a + b + 1) * z) * (4 * (1 - 2 * z) * deriv h (quad z)) - a * b * h (quad z) = 0
  calc
    z * (1 - z) * (-8 * deriv h (quad z) + 16 * (1 - 2 * z) ^ 2 * deriv (deriv h) (quad z)) +
        (c - (a + b + 1) * z) * (4 * (1 - 2 * z) * deriv h (quad z)) - a * b * h (quad z)
      = 4 * ((4 * z * (1 - z)) * (1 - 2 * z) ^ 2 * deriv (deriv h) (quad z)) +
          (4 * (1 - 2 * z) * (c - (a + b + 1) * z) - 8 * z * (1 - z)) * deriv h (quad z) -
          4 * ((a / 2) * (b / 2) * h (quad z)) := by ring
    _ = 4 * (quad z * (1 - quad z) * deriv (deriv h) (quad z) +
          (c - (a / 2 + b / 2 + 1) * quad z) * deriv h (quad z) -
          (a / 2) * (b / 2) * h (quad z)) := by
        rw [← h1_sub_quad, ← h_mid]
        dsimp only [quad]
        ring
    _ = 0 := by rw [hode_h, mul_zero]

private lemma iteratedDeriv_id_sub_sq (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t - t ^ 2) 0 =
      if k = 1 then 1 else if k = 2 then -2 else 0 := by
  have hsub : (fun t : ℝ ↦ t - t ^ 2) = id - (· ^ 2) := rfl
  rw [hsub, iteratedDeriv_sub contDiffAt_id (contDiffAt_id.pow 2), iteratedDeriv_id,
    iteratedDeriv_fun_pow_zero]
  rcases k with _ | _ | _ | k <;> norm_num

private lemma iteratedDeriv_id_sub_sq_mul (k : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (k + 1) g 0) :
    iteratedDeriv (k + 1) ((fun t : ℝ ↦ t - t ^ 2) * g) 0 =
      ((k : ℝ) + 1) * iteratedDeriv k g 0 -
        ((k : ℝ) + 1) * (k : ℝ) * iteratedDeriv (k - 1) g 0 := by
  have hp : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ t - t ^ 2) 0 :=
    contDiffAt_id.sub (contDiffAt_id.pow 2)
  rw [iteratedDeriv_mul hp hg]
  rcases k with _ | k
  · rw [sum_range_succ, sum_range_succ, range_zero, sum_empty]
    simp [iteratedDeriv_id_sub_sq]
  · change ∑ i ∈ range ((k + 2) + 1),
        ((k + 2).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 *
          iteratedDeriv ((k + 2) - i) g 0 = _
    have hsub : ({1, 2} : Finset ℕ) ⊆ range ((k + 2) + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Finset.mem_range] <;> omega
    have hsum : ∑ i ∈ range ((k + 2) + 1),
        ((k + 2).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 *
          iteratedDeriv ((k + 2) - i) g 0 =
        ∑ i ∈ ({1, 2} : Finset ℕ),
        ((k + 2).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 *
          iteratedDeriv ((k + 2) - i) g 0 := by
      refine (sum_subset hsub fun i _ hi ↦ ?_).symm
      have hi1 : i ≠ 1 := fun h ↦ hi (by simp [h])
      have hi2 : i ≠ 2 := fun h ↦ hi (by simp [h])
      rw [iteratedDeriv_id_sub_sq]
      simp [hi1, hi2]
    rw [hsum]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, sum_insert,
      sum_singleton, iteratedDeriv_id_sub_sq, ↓reduceIte, Nat.reduceEqDiff, Nat.choose_one_right]
    have hch2 : ((k + 2).choose 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ (k + 2) * (k + 2 - 1) := (Nat.even_mul_pred_self (k + 2)).two_dvd
      rw [Nat.cast_div heven (by norm_num)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ k + 2)]
      ring
    rw [hch2]
    have hm1 : (k + 2) - 1 = k + 1 := rfl
    have hm2 : (k + 2) - 2 = k := rfl
    rw [hm1, hm2]
    push_cast
    ring

private lemma iteratedDeriv_linear_mul (k : ℕ) (α β : ℝ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ k g 0) :
    iteratedDeriv k ((fun t : ℝ ↦ α + β * t) * g) 0 =
      α * iteratedDeriv k g 0 + (k : ℝ) * β * iteratedDeriv (k - 1) g 0 := by
  have hlin : (fun t : ℝ ↦ α + β * t) = (fun _ ↦ α) + (β * ·) := rfl
  have hp : ContDiffAt ℝ k (fun t : ℝ ↦ α + β * t) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hd_val : ∀ i : ℕ, iteratedDeriv i (fun t : ℝ ↦ α + β * t) 0 =
      if i = 0 then α else if i = 1 then β else 0 := by
    intro i
    rw [hlin, iteratedDeriv_add contDiffAt_const (contDiffAt_const.mul contDiffAt_id),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    rcases i with _ | _ | i <;> simp [iteratedDeriv_const]
  rw [iteratedDeriv_mul hp hg]
  rcases k with _ | k
  · simp
  · change ∑ i ∈ range ((k + 1) + 1),
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ α + β * t) 0 *
          iteratedDeriv ((k + 1) - i) g 0 = _
    have hsub : ({0, 1} : Finset ℕ) ⊆ range ((k + 1) + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Finset.mem_range] <;> omega
    have hsum : ∑ i ∈ range ((k + 1) + 1),
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ α + β * t) 0 *
          iteratedDeriv ((k + 1) - i) g 0 =
        ∑ i ∈ ({0, 1} : Finset ℕ),
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ α + β * t) 0 *
          iteratedDeriv ((k + 1) - i) g 0 := by
      refine (sum_subset hsub fun i _ hi ↦ ?_).symm
      have hi0 : i ≠ 0 := fun h ↦ hi (by simp [h])
      have hi1 : i ≠ 1 := fun h ↦ hi (by simp [h])
      rw [hd_val]
      simp [hi0, hi1]
    rw [hsum]
    simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, sum_insert, sum_singleton,
      hd_val, ↓reduceIte, one_ne_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
      Nat.sub_zero]
    have hm1 : (k + 1) - 1 = k := rfl
    rw [hm1]
    push_cast
    ring

private lemma eq_zero_of_ode_on_Ioo {a b c : ℝ} (hc : ∀ k : ℕ, (k : ℝ) ≠ -c)
    {u : ℝ → ℝ} (hu_an : AnalyticOnNhd ℝ u (Set.Ioo (-1 / 6 : ℝ) (1 / 2)))
    (hu0 : u 0 = 0)
    (hode : ∀ z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2),
      z * (1 - z) * deriv (deriv u) z + (c - (a + b + 1) * z) * deriv u z - a * b * u z = 0) :
    ∀ z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2), u z = 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hu_cd_on : ContDiffOn ℝ ∞ u (Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :=
    (hu_an.contDiffOn isOpen_Ioo.uniqueDiffOn).of_le le_top
  have hdu_cd_on : ContDiffOn ℝ ∞ (deriv u) (Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hu_cd_on |>.2
  have hd2u_cd_on : ContDiffOn ℝ ∞ (deriv (deriv u)) (Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hdu_cd_on |>.2
  have hu_cd : ∀ k : ℕ, ContDiffAt ℝ k u 0 :=
    fun k ↦ (hu_cd_on.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le (by simp)
  have hdu_cd : ∀ k : ℕ, ContDiffAt ℝ k (deriv u) 0 :=
    fun k ↦ (hdu_cd_on.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le (by simp)
  have hd2u_cd : ∀ k : ℕ, ContDiffAt ℝ k (deriv (deriv u)) 0 :=
    fun k ↦ (hd2u_cd_on.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le (by simp)
  have hP_ev : (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t +
      (c - (a + b + 1) * t) * deriv u t - a * b * u t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with z hz
    dsimp only [Pi.zero_apply]
    linear_combination hode z hz
  have hderiv_zero : ∀ m : ℕ, iteratedDeriv m u 0 = 0 := by
    intro m
    induction m with
    | zero => simpa using hu0
    | succ k ih =>
      have hPk : iteratedDeriv k (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t +
          (c - (a + b + 1) * t) * deriv u t - a * b * u t) 0 = 0 := by
        rw [hP_ev.iteratedDeriv_eq k]
        simp
      have hterm1 : ContDiffAt ℝ k (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t) 0 :=
        (contDiffAt_id.sub (contDiffAt_id.pow 2)).mul (hd2u_cd k)
      have hterm2 : ContDiffAt ℝ k (fun t : ℝ ↦ (c - (a + b + 1) * t) * deriv u t) 0 :=
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).mul (hdu_cd k)
      have hterm3 : ContDiffAt ℝ k (fun t : ℝ ↦ a * b * u t) 0 :=
        contDiffAt_const.mul (hu_cd k)
      have hsum12 : ContDiffAt ℝ k (fun t : ℝ ↦
          (t - t ^ 2) * deriv (deriv u) t + (c - (a + b + 1) * t) * deriv u t) 0 :=
        hterm1.add hterm2
      change iteratedDeriv k ((fun t : ℝ ↦
          (t - t ^ 2) * deriv (deriv u) t + (c - (a + b + 1) * t) * deriv u t) -
          (fun t : ℝ ↦ a * b * u t)) 0 = 0 at hPk
      rw [iteratedDeriv_sub hsum12 hterm3] at hPk
      change iteratedDeriv k ((fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t) +
          (fun t : ℝ ↦ (c - (a + b + 1) * t) * deriv u t)) 0 -
          iteratedDeriv k (fun t : ℝ ↦ a * b * u t) 0 = 0 at hPk
      rw [iteratedDeriv_add hterm1 hterm2, iteratedDeriv_const_mul_field] at hPk
      have hlin_eq : (fun t : ℝ ↦ (c - (a + b + 1) * t) * deriv u t) =
          (fun t : ℝ ↦ c + (-(a + b + 1)) * t) * deriv u := by
        ext t
        dsimp only [Pi.mul_apply]
        ring
      rw [hlin_eq, iteratedDeriv_linear_mul k c (-(a + b + 1)) (hdu_cd k)] at hPk
      rcases k with _ | k
      · have h0_mul : iteratedDeriv 0 (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t) 0 = 0 := by
          simp
        rw [h0_mul, zero_add] at hPk
        simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero] at hPk
        rw [hu0, mul_zero, sub_zero] at hPk
        have hc0 : c ≠ 0 := fun h ↦ hc 0 (by simp [h])
        rw [iteratedDeriv_one]
        exact (mul_eq_zero.mp hPk).resolve_left hc0
      · have hmul_eq : (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv u) t) =
            (fun t : ℝ ↦ t - t ^ 2) * deriv (deriv u) := rfl
        rw [hmul_eq, iteratedDeriv_id_sub_sq_mul k (hd2u_cd (k + 1))] at hPk
        simp only [Nat.add_sub_cancel] at hPk
        rw [← iteratedDeriv_succ' (f := deriv u), ← iteratedDeriv_succ' (f := u),
          ← iteratedDeriv_succ' (f := u)] at hPk
        have hzero_term : ((k : ℝ) + 1) * (k : ℝ) *
            iteratedDeriv (k - 1) (deriv (deriv u)) 0 = 0 := by
          rcases k with _ | k
          · simp
          · rw [Nat.add_sub_cancel, ← iteratedDeriv_succ', ← iteratedDeriv_succ', ih, mul_zero]
        rw [hzero_term, sub_zero, ih, mul_zero, add_zero, mul_zero, sub_zero] at hPk
        have hfact : (c + ((k + 1 : ℕ) : ℝ)) * iteratedDeriv (k + 1 + 1) u 0 = 0 := by
          push_cast
          linear_combination hPk
        have hck : c + ((k + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦ hc (k + 1) (by linear_combination h)
        exact (mul_eq_zero.mp hfact).resolve_left hck
  have hu_loc : u =ᶠ[𝓝 0] 0 := by
    obtain ⟨p, r, hp⟩ := hu_an 0 h0_mem
    change ∀ᶠ z in 𝓝 0, u z = 0
    rw [hp.hasFPowerSeriesAt.locally_zero_iff]
    ext m
    have hsmul : (m ! : ℝ) * p m (fun _ ↦ 1) = 0 := by
      have hfac := hp.factorial_smul (1 : ℝ) m
      rw [← iteratedDeriv_eq_iteratedFDeriv, hderiv_zero m, nsmul_eq_mul] at hfac
      exact hfac
    rcases mul_eq_zero.mp hsmul with hm0 | hp0
    · exact absurd hm0 (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    · rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p m), hp0]
      simp
  exact fun z hz ↦ hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo h0_mem hu_loc hz

/-- **Gauss's quadratic transformation**: for `a b : ℝ` with
`∀ k : ℕ, (k : ℝ) ≠ -((a + b + 1) / 2)` and `z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2)`,
`₂F₁ a b ((a + b + 1) / 2) z = ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) (4 * z * (1 - z))`. -/
theorem ordinaryHypergeometric_quadratic (a b : ℝ)
    (hc : ∀ k : ℕ, (k : ℝ) ≠ -((a + b + 1) / 2))
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 2)) :
    ₂F₁ a b ((a + b + 1) / 2) z =
      ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) (4 * z * (1 - z)) := by
  set c : ℝ := (a + b + 1) / 2
  set U : Set ℝ := Set.Ioo (-1 / 6 : ℝ) (1 / 2)
  let f : ℝ → ℝ := ₂F₁ a b c
  let g : ℝ → ℝ := fun t ↦ ₂F₁ (a / 2) (b / 2) c (4 * t * (1 - t))
  have hf_an : AnalyticOnNhd ℝ f U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).mono fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_lt_one_of_mem_Ioo ht
  have hg_an : AnalyticOnNhd ℝ g U := by
    have hquad : AnalyticOnNhd ℝ (fun t : ℝ ↦ 4 * t * (1 - t)) U :=
      ((analyticOnNhd_const (v := (4 : ℝ))).mul analyticOnNhd_id).mul
        ((analyticOnNhd_const (v := (1 : ℝ))).sub analyticOnNhd_id)
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (a / 2) (b / 2) c).comp hquad
      fun t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact abs_four_mul_one_sub_lt_one ht
  have hu0 : (f - g) 0 = 0 := by
    simp [f, g]
  have hf_cd : ContDiffOn ℝ ∞ f U := (hf_an.contDiffOn isOpen_Ioo.uniqueDiffOn).of_le le_top
  have hg_cd : ContDiffOn ℝ ∞ g U := (hg_an.contDiffOn isOpen_Ioo.uniqueDiffOn).of_le le_top
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) U :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hf_cd |>.2
  have hdg_cd : ContDiffOn ℝ ∞ (deriv g) U :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hg_cd |>.2
  have hode_u : ∀ t ∈ U,
      t * (1 - t) * deriv (deriv (f - g)) t +
        (c - (a + b + 1) * t) * deriv (f - g) t - a * b * (f - g) t = 0 := by
    intro t ht
    have hf_d1 : DifferentiableAt ℝ f t :=
      (hf_cd.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hg_d1 : DifferentiableAt ℝ g t :=
      (hg_cd.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hf_d2 : DifferentiableAt ℝ (deriv f) t :=
      (hdf_cd.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hg_d2 : DifferentiableAt ℝ (deriv g) t :=
      (hdg_cd.differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hd1 : deriv (f - g) t = deriv f t - deriv g t := deriv_sub hf_d1 hg_d1
    have hd2_ev : deriv (f - g) =ᶠ[𝓝 t] deriv f - deriv g := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact deriv_sub
        ((hf_cd.differentiableOn (by simp) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy))
        ((hg_cd.differentiableOn (by simp) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy))
    have hd2 : deriv (deriv (f - g)) t = deriv (deriv f) t - deriv (deriv g) t := by
      rw [Filter.EventuallyEq.deriv_eq hd2_ev, deriv_sub hf_d2 hg_d2]
    have hode_f := ordinaryHypergeometric_ode a b c hc (abs_lt_one_of_mem_Ioo ht)
    have hode_g := quadratic_rhs_ode (rfl : c = (a + b + 1) / 2) hc ht
    dsimp only [Pi.sub_apply]
    rw [hd1, hd2]
    linear_combination hode_f - hode_g
  have hdiff := eq_zero_of_ode_on_Ioo hc (hf_an.sub hg_an) hu0 hode_u z hz
  exact sub_eq_zero.mp hdiff

end QuadraticTransformation

/-! ### 3. Gauss's Summation Theorem as Left Limit at `w = 1` -/

section SummationAtOne

private lemma integral_beta_eq_gamma_div {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ u in (0 : ℝ)..1, u ^ (p - 1) * (1 - u) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hcb := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p : ℂ)) (t := (q : ℂ))
    (by simpa using hp) (by simpa using hq)
  have hGpq : (Real.Gamma (p + q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  have hbeta_val : Complex.betaIntegral (p : ℂ) (q : ℂ) =
      ((Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      at hcb
    push_cast
    rw [eq_div_iff hGpq]
    linear_combination -hcb
  have hf_int : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ (q - 1)) (Set.Ioc 0 1) :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hp hq ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩).1
  have hcomm : ((∫ x in Set.Ioc (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) =
      ∫ x in Set.Ioc (0 : ℝ) 1, ((x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hf_int).symm
  rw [← Complex.ofReal_inj, ← hbeta_val, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    hcomm, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hu0.le, Complex.ofReal_cpow h1u.le]
  push_cast
  rfl

private lemma neg_one_pow_mul_ringChoose_neg_real (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg_real]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow_real (b : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * x ^ n‖) := by
  refine (summable_norm_ordinaryHypergeometric b (1 : ℝ) (1 : ℝ) (abs_nonneg x) hx).congr
    fun n ↦ ?_
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  simp only [Real.norm_eq_abs, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, abs_mul,
    abs_inv, abs_div, abs_pow, abs_of_pos hn_pos]
  field_simp [hn_pos.ne']

private lemma ordinaryHypergeometric_eq_euler_integral_Ico {a : ℝ} (b : ℝ) {c w : ℝ}
    (ha : 0 < a) (hca : 0 < c - a) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ₂F₁ a b c w = Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
      ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (c - a - 1) * (1 - w * u) ^ (-b) := by
  have hc_pos : 0 < c := by linarith
  have hw_abs : |w| < 1 := by rw [abs_of_nonneg hw0]; exact hw1
  let F : ℕ → ℝ → ℝ := fun m u ↦
    ((ascPochhammer ℝ m).eval b / (m ! : ℝ) * w ^ m) * (u ^ (a + m - 1) * (1 - u) ^ (c - a - 1))
  let bound : ℕ → ℝ → ℝ := fun m u ↦
    |(ascPochhammer ℝ m).eval b / (m ! : ℝ) * w ^ m| * (u ^ (a - 1) * (1 - u) ^ (c - a - 1))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro m
    rw [uIoc_of_le zero_le_one]
    exact ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by positivity : 0 < a + m) hca
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul
      ((ascPochhammer ℝ m).eval b / (m ! : ℝ) * w ^ m)).1.aestronglyMeasurable
  have h_bound : ∀ m : ℕ, ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F m u‖ ≤ bound m u := by
    intro m
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hpow : u ^ (a + m - 1) ≤ u ^ (a - 1) := by
      have hexp : a + m - 1 = (a - 1) + (m : ℝ) := by ring
      rw [hexp, Real.rpow_add hu0, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (pow_le_one₀ hu0.le hu1)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg h1u _))]
    gcongr
  have hs_coeff : Summable (fun m : ℕ ↦ |(ascPochhammer ℝ m).eval b / (m ! : ℝ) * w ^ m|) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow_real b hw_abs
  have bound_summable : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → Summable fun m ↦ bound m u :=
    Filter.Eventually.of_forall fun u _ ↦ hs_coeff.mul_right _
  have bound_integrable : IntervalIntegrable (fun u ↦ ∑' m, bound m u) volume 0 1 := by
    have hsum_eq : (fun u : ℝ ↦ ∑' m, bound m u) = fun u : ℝ ↦
        (∑' m : ℕ, |(ascPochhammer ℝ m).eval b / (m ! : ℝ) * w ^ m|) *
          (u ^ (a - 1) * (1 - u) ^ (c - a - 1)) := by
      ext u
      exact tsum_mul_right
    rw [hsum_eq]
    exact (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hca ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩).const_mul _
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      HasSum (fun m ↦ F m u) (u ^ (a - 1) * (1 - u) ^ (c - a - 1) * (1 - w * u) ^ (-b)) := by
    have hae : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with u hu_ne hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 hu_ne
    have hwu : |w * u| < 1 := by
      rw [abs_mul, abs_of_nonneg hw0, abs_of_pos hu0]
      exact (mul_le_of_le_one_right hw0 hu1.le).trans_lt hw1
    refine ((hasSum_one_sub_rpow_neg_real b hwu).mul_left
      (u ^ (a - 1) * (1 - u) ^ (c - a - 1))).congr_fun fun m ↦ ?_
    dsimp only [F]
    have hupow : u ^ (a + (m : ℝ) - 1) = u ^ (a - 1) * u ^ m := by
      rw [show a + (m : ℝ) - 1 = (a - 1) + (m : ℝ) by ring, Real.rpow_add hu0, Real.rpow_natCast]
    rw [hupow, mul_pow]
    ring
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    bound_summable bound_integrable h_lim
  refine (hasSum_ordinaryHypergeometric a b c hw_abs).unique
    ((hint_sum.mul_left
      (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)))).congr_fun fun m ↦ ?_)
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_beta_eq_gamma_div (by positivity) hca]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc_pos).ne'
  have hGan : Real.Gamma (a + m) = (ascPochhammer ℝ m).eval a * Real.Gamma a :=
    (div_eq_iff hGa).mp
      (Real.Gamma_add_nat_div_Gamma_eq a fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGcn : Real.Gamma (c + m) = (ascPochhammer ℝ m).eval c * Real.Gamma c :=
    (div_eq_iff hGc).mp
      (Real.Gamma_add_nat_div_Gamma_eq c fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hpoch_c : (ascPochhammer ℝ m).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient]
  rw [show a + (m : ℝ) + (c - a) = c + m by ring, hGan, hGcn]
  field_simp [hGa, hGca, hGc, hpoch_c, hm_ne]

private lemma one_sub_mul_rpow_neg_le {b w u : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - w * u) ^ (-b) ≤ 1 + (1 - u) ^ (-b) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hwu_le : w * u ≤ u := mul_le_of_le_one_left hu0.le hw1.le
  have h1wu_ge : 1 - u ≤ 1 - w * u := by linarith
  have h1wu_pos : 0 < 1 - w * u := lt_of_lt_of_le h1u h1wu_ge
  have h1wu_le1 : 1 - w * u ≤ 1 := by
    have : 0 ≤ w * u := mul_nonneg hw0 hu0.le
    linarith
  rcases le_total 0 b with hb | hb
  · have hpow : (1 - w * u) ^ (-b) ≤ (1 - u) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos h1u h1wu_ge (neg_nonpos.mpr hb)
    linarith
  · have hpow : (1 - w * u) ^ (-b) ≤ 1 :=
      Real.rpow_le_one h1wu_pos.le h1wu_le1 (neg_nonneg.mpr hb)
    have hnn : 0 ≤ (1 - u) ^ (-b) := Real.rpow_nonneg h1u.le _
    linarith

/-- **Gauss's summation theorem as a left boundary limit at `w = 1`**: for `a b c : ℝ` with
`0 < a`, `0 < c - a`, and `0 < c - a - b`,
`Tendsto (fun w : ℝ ↦ ₂F₁ a b c w) (𝓝[<] 1) (𝓝 (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))))`.
-/
theorem ordinaryHypergeometric_tendsto_one_of_sub_pos (a b c : ℝ)
    (ha : 0 < a) (hca : 0 < c - a) (hcab : 0 < c - a - b) :
    Tendsto (fun w : ℝ ↦ ₂F₁ a b c w) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  have hc_pos : 0 < c := by linarith
  have hcb : 0 < c - b := by linarith
  let F : ℝ → ℝ → ℝ := fun w u ↦ u ^ (a - 1) * (1 - u) ^ (c - a - 1) * (1 - w * u) ^ (-b)
  let bound : ℝ → ℝ := fun u ↦ u ^ (a - 1) * (1 - u) ^ (c - a - 1) * (1 + (1 - u) ^ (-b))
  have hF_meas : ∀ᶠ w in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (F w) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with w hw
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - w * u) ^ (-b)) (Set.uIcc 0 1) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hwu : w * u ≤ w := mul_le_of_le_one_right hw.1 hu.2
      linarith [hw.2]
    rw [uIoc_of_le zero_le_one]
    exact ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hca ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩).mul_continuousOn hcont).1.aestronglyMeasurable
  have h_bound : ∀ᶠ w in 𝓝[<] (1 : ℝ), ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ‖F w u‖ ≤ bound u := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with w hw
    have hae : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with u hu_ne hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 hu_ne
    have h1wu : 0 < 1 - w * u := by
      have hwu : w * u < 1 := (mul_le_of_le_one_right hw.1 hu1.le).trans_lt hw.2
      linarith
    have hnn : 0 ≤ F w u := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu1.le) _))
      (Real.rpow_nonneg h1wu.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (one_sub_mul_rpow_neg_le hw.1 hw.2 hu0 hu1)
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu1.le) _))
  have bound_integrable : IntervalIntegrable bound volume 0 1 := by
    have h1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hca ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
    have h2 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hcab ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h12 : IntegrableOn (fun t : ℝ ↦
        t ^ (a - 1) * (1 - t) ^ (c - a - 1) + t ^ (a - 1) * (1 - t) ^ (c - a - b - 1))
        (Set.Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h1.add h2)).congr_set_ae
        Ioo_ae_eq_Ioc
    refine (h12.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hexp : (1 - u) ^ (c - a - 1) * (1 - u) ^ (-b) = (1 - u) ^ (c - a - b - 1) := by
      rw [← Real.rpow_add h1u]
      congr 1
      ring
    dsimp only [bound]
    rw [← hexp]
    ring
  have h_lim : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 →
      Tendsto (fun w ↦ F w u) (𝓝[<] 1) (𝓝 (u ^ (a - 1) * (1 - u) ^ (c - a - b - 1))) := by
    have hae : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with u hu_ne hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 hu_ne
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hcont : ContinuousAt (fun w : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (c - a - 1) *
        (1 - w * u) ^ (-b)) 1 := by
      refine ContinuousAt.mul continuousAt_const ?_
      exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl (by simpa using h1u.ne')))
    have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    have hlim_eq : u ^ (a - 1) * (1 - u) ^ (c - a - 1) * (1 - 1 * u) ^ (-b) =
        u ^ (a - 1) * (1 - u) ^ (c - a - b - 1) := by
      rw [one_mul, mul_assoc, ← Real.rpow_add h1u, show c - a - 1 + -b = c - a - b - 1 by ring]
    simpa only [F, hlim_eq] using htend
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound bound_integrable h_lim
  rw [integral_beta_eq_gamma_div ha hcab] at hdct
  have hpref := hdct.const_mul (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)))
  have hval : Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
      (Real.Gamma a * Real.Gamma (c - a - b) / Real.Gamma (a + (c - a - b))) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGca : Real.Gamma (c - a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
    have hGcb : Real.Gamma (c - b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
    rw [show a + (c - a - b) = c - b by ring]
    field_simp [hGa, hGca, hGcb]
  rw [hval] at hpref
  refine hpref.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with w hw
  exact (ordinaryHypergeometric_eq_euler_integral_Ico b ha hca hw.1 hw.2).symm

end SummationAtOne

/-! ### 4. Gauss's Second Summation at `z = 1 / 2` and Euler Reflection -/

section HalfSymmetry

private lemma ordinaryHypergeometric_half_symm_Ioo (n : ℕ) (hn : 2 ≤ n)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 0) :
    ₂F₁ (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) =
      Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
        (Real.Gamma ((1 - lam) / 2) * Real.Gamma ((lam + n - 1 : ℝ) / 2)) := by
  set a' : ℝ := -lam / 2
  set b' : ℝ := (lam + n - 2) / 2
  set c' : ℝ := (n - 1 : ℝ) / 2
  have ha' : 0 < a' := by dsimp only [a']; linarith [hlam.2]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc'a' : 0 < c' - a' := by dsimp only [a', c']; linarith [hlam.1]
  have hc'a'b' : 0 < c' - a' - b' := by
    have : c' - a' - b' = 1 / 2 := by dsimp only [a', b', c']; ring
    linarith
  have hc_ne : ∀ k : ℕ, (k : ℝ) ≠ -((-lam + (lam + n - 2) + 1) / 2) := by
    intro k
    have : (-lam + (lam + n - 2) + 1) / 2 = c' := by dsimp only [c']; ring
    rw [this]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc'_eq : (-lam + (lam + n - 2) + 1) / 2 = c' := by dsimp only [c']; ring
  have hlhs_lim : Tendsto (fun z : ℝ ↦ ₂F₁ (-lam) (lam + n - 2) c' z)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (₂F₁ (-lam) (lam + n - 2) c' (1 / 2))) := by
    have hcont := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-lam) (lam + n - 2) c'
      (1 / 2 : ℝ) (by norm_num [Metric.mem_ball, dist_zero_right])).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hquad_lim : Tendsto (fun z : ℝ ↦ 4 * z * (1 - z)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun z : ℝ ↦ 4 * z * (1 - z)) := by fun_prop
      have htend : Tendsto (fun z : ℝ ↦ 4 * z * (1 - z)) (𝓝[<] (1 / 2 : ℝ))
          (𝓝 (4 * (1 / 2 : ℝ) * (1 - 1 / 2))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [show (4 * (1 / 2 : ℝ) * (1 - 1 / 2) : ℝ) = 1 by norm_num] at htend
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z < 1 / 2)
      have hsq : 0 < (1 - 2 * z) ^ 2 := sq_pos_of_pos (by linarith)
      change 4 * z * (1 - z) < 1
      linarith
  have hrhs_lim := (ordinaryHypergeometric_tendsto_one_of_sub_pos a' b' c' ha' hc'a' hc'a'b').comp
    hquad_lim
  have hev_eq : (fun z : ℝ ↦ ₂F₁ (-lam) (lam + n - 2) c' z) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
      fun z : ℝ ↦ ₂F₁ a' b' c' (4 * z * (1 - z)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 6 : ℝ) < 1 / 2)] with z hz
    simpa only [hc'_eq] using ordinaryHypergeometric_quadratic (-lam) (lam + n - 2) hc_ne hz
  have h_eq := tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim
  have hc'a'b'_val : c' - a' - b' = 1 / 2 := by dsimp only [a', b', c']; ring
  have hc'a'_val : c' - a' = (lam + n - 1 : ℝ) / 2 := by dsimp only [a', c']; ring
  have hc'b'_val : c' - b' = (1 - lam) / 2 := by dsimp only [b', c']; ring
  rw [h_eq, hc'a'b'_val, hc'a'_val, hc'b'_val, Real.Gamma_one_half_eq]
  ring

private lemma differentiable_ordinaryHypergeometric_half_complex (n : ℕ) (hn : 2 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦
      ∑' m : ℕ, ordinaryHypergeometricCoefficient (-s) (s + (n : ℂ) - 2) (((n : ℂ) - 1) / 2) m *
        (1 / 2 : ℂ) ^ m) := by
  intro s₀
  set R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by positivity
  set c : ℝ := (n - 1 : ℝ) / 2
  have hc_pos : 0 < c := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [c]
    linarith
  let term : ℕ → ℂ → ℂ := fun m s ↦
    ordinaryHypergeometricCoefficient (-s) (s + (n : ℂ) - 2) (((n : ℂ) - 1) / 2) m *
      (1 / 2 : ℂ) ^ m
  let u : ℕ → ℝ := fun m ↦
    ordinaryHypergeometricCoefficient R (R + n + 2) c m * (1 / 2 : ℝ) ^ m
  have hu : Summable u :=
    (hasSum_ordinaryHypergeometric R (R + n + 2) c (z := (1 / 2 : ℝ))
      (by norm_num)).summable.congr fun m ↦ rfl
  have h_poch_bound : ∀ (m : ℕ) {z : ℂ} {M : ℝ}, ‖z‖ ≤ M →
      ‖(ascPochhammer ℂ m).eval z‖ ≤ (ascPochhammer ℝ m).eval M := by
    intro m z M hzM
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
      have h1 : ‖z + (m : ℂ)‖ ≤ M + (m : ℝ) := by
        calc ‖z + (m : ℂ)‖ ≤ ‖z‖ + ‖(m : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + (m : ℝ) := by simp
          _ ≤ M + (m : ℝ) := by gcongr
      exact mul_le_mul ih h1 (norm_nonneg _) (le_trans (norm_nonneg _) ih)
  have h_poch_c : ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval (((n : ℂ) - 1) / 2)‖ = (ascPochhammer ℝ m).eval c := by
    intro m
    have heq : (ascPochhammer ℂ m).eval (((n : ℂ) - 1) / 2) =
        (((ascPochhammer ℝ m).eval c : ℝ) : ℂ) := by
      dsimp only [c]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
        push_cast
        ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (ascPochhammer_pos m c hc_pos).le]
  have hbound : ∀ m : ℕ, ∀ s ∈ Metric.ball (0 : ℂ) R, ‖term m s‖ ≤ u m := by
    intro m s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have h1 : ‖-s‖ ≤ R := by rw [norm_neg]; exact hs.le
    have h2 : ‖s + (n : ℂ) - 2‖ ≤ R + n + 2 := by
      calc ‖s + (n : ℂ) - 2‖
          = ‖s + ((n : ℂ) - 2)‖ := by ring_nf
        _ ≤ ‖s‖ + ‖(n : ℂ) - 2‖ := norm_add_le _ _
        _ ≤ ‖s‖ + (‖(n : ℂ)‖ + ‖(2 : ℂ)‖) := by gcongr; exact norm_sub_le _ _
        _ = ‖s‖ + n + 2 := by simp; ring
        _ ≤ R + n + 2 := by gcongr
    have hp1 := h_poch_bound m h1
    have hp2 := h_poch_bound m h2
    have hpc := h_poch_c m
    have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    have hpc_pos : 0 < (ascPochhammer ℝ m).eval c := ascPochhammer_pos m c hc_pos
    have hpR_pos : 0 < (ascPochhammer ℝ m).eval R := ascPochhammer_pos m R hR_pos
    dsimp only [term, u, ordinaryHypergeometricCoefficient]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
      Complex.norm_natCast, hpc]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    gcongr
  have h_poch_diff : ∀ (m : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ fun s ↦ (ascPochhammer ℂ m).eval (f s) := by
    intro m f hf
    induction m with
    | zero => simp
    | succ m ih =>
      simpa [ascPochhammer_succ_eval] using ih.fun_mul (hf.add_const _)
  have hdiff_on : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, term m s)
      (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m ↦ ?_) Metric.isOpen_ball
      hbound
    have hp1 : Differentiable ℂ (fun s : ℂ ↦ (ascPochhammer ℂ m).eval (-s)) :=
      h_poch_diff m _ differentiable_neg
    have hp2 : Differentiable ℂ (fun s : ℂ ↦ (ascPochhammer ℂ m).eval (s + (n : ℂ) - 2)) :=
      h_poch_diff m _ ((differentiable_id.add_const (n : ℂ)).sub_const 2)
    exact ((((hp1.const_mul _).mul hp2).mul_const _).mul_const _).differentiableOn
  have hs₀ : s₀ ∈ Metric.ball (0 : ℂ) R := by simp [R]
  exact (hdiff_on s₀ hs₀).differentiableAt (Metric.isOpen_ball.mem_nhds hs₀)

private lemma ofReal_ascPochhammer_eval (m : ℕ) (r : ℝ) :
    Complex.ofReal ((ascPochhammer ℝ m).eval r) =
      (ascPochhammer ℂ m).eval (Complex.ofReal r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [ascPochhammer_succ_eval]
    conv_rhs => rw [ascPochhammer_succ_eval]
    rw [Complex.ofReal_mul, ih, Complex.ofReal_add, Complex.ofReal_natCast]

/-- **Unconditional pole-free form of Gauss's second summation at `z = 1 / 2`**:
for all `n : ℕ` with `2 ≤ n` and all `λ : ℝ`,
`₂F₁ (-λ) (λ + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) =`
`Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /`
`  (Real.Gamma ((1 - λ) / 2) * Real.Gamma ((λ + n - 1 : ℝ) / 2))`. -/
theorem ordinaryHypergeometric_half_symm_eq_div_Gamma (n : ℕ) (hn : 2 ≤ n) (lam : ℝ) :
    ₂F₁ (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) =
      Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
        (Real.Gamma ((1 - lam) / 2) * Real.Gamma ((lam + n - 1 : ℝ) / 2)) := by
  let F : ℂ → ℂ := fun s ↦
    ∑' m : ℕ, ordinaryHypergeometricCoefficient (-s) (s + (n : ℂ) - 2) (((n : ℂ) - 1) / 2) m *
      (1 / 2 : ℂ) ^ m
  let G : ℂ → ℂ := fun s ↦
    (Real.sqrt Real.pi : ℂ) * Complex.Gamma (((n : ℂ) - 1) / 2) *
      (Complex.Gamma ((1 - s) / 2))⁻¹ * (Complex.Gamma ((s + (n : ℂ) - 1) / 2))⁻¹
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    (differentiable_ordinaryHypergeometric_half_complex n hn).differentiableOn.analyticOnNhd
      isOpen_univ
  have hG_an : AnalyticOnNhd ℂ G Set.univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    have hg1 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma ((1 - s) / 2))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const (1 : ℂ)).sub differentiable_id |>.div_const 2)
    have hg2 : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma ((s + (n : ℂ) - 1) / 2))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp
        (((differentiable_id.add_const (n : ℂ)).sub_const 1).div_const 2)
    exact ((hg1.const_mul _).mul hg2).differentiableOn
  have hF_real : ∀ x : ℝ, F (x : ℂ) =
      ((₂F₁ (-x) (x + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) : ℝ) : ℂ) := by
    intro x
    have hsum_real := Complex.ofRealCLM.hasSum
      (hasSum_ordinaryHypergeometric (-x) (x + n - 2) ((n - 1 : ℝ) / 2)
        (z := (1 / 2 : ℝ)) (by norm_num))
    simp only [Complex.ofRealCLM_apply] at hsum_real
    dsimp only [F]
    rw [← hsum_real.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ordinaryHypergeometricCoefficient]
    rw [show (((n : ℂ) - 1) / 2) = (((n - 1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((x : ℂ) + (n : ℂ) - 2) = ((x + (n : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
      show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]
    push_cast
    rfl
  have hG_real : ∀ x : ℝ, G (x : ℂ) =
      ((Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
        (Real.Gamma ((1 - x) / 2) * Real.Gamma ((x + n - 1 : ℝ) / 2)) : ℝ) : ℂ) := by
    intro x
    dsimp only [G]
    rw [show (((n : ℂ) - 1) / 2) = (((n - 1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 - (x : ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((x : ℂ) + (n : ℂ) - 1) / 2 = (((x + n - 1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (-1 / 2 : ℂ), F z = G z := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (-1 / 2 : ℝ)) (𝓝[≠] (-1 / 2 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)⟩
      · have hc : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (-1 / 2 : ℝ)) (𝓝 ((-1 / 2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hc
      · intro h
        apply hx
        exact Complex.ofReal_injective (by simpa using h)
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (-1 / 2 : ℝ), F (x : ℂ) = G (x : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
        (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0))] with x hx
      rw [hF_real x, hG_real x, ordinaryHypergeometric_half_symm_Ioo n hn hx]
    exact htend.frequently hev.frequently
  have hFG := hF_an.eqOn_of_preconnected_of_frequently_eq hG_an isPreconnected_univ
    (Set.mem_univ (-1 / 2 : ℂ)) hfreq (Set.mem_univ (lam : ℂ))
  rw [hF_real lam, hG_real lam, Complex.ofReal_inj] at hFG
  exact hFG

/-- **Gauss's second summation at `z = 1 / 2` in Euler-reflected cosine form**:
for all `n : ℕ` with `2 ≤ n` and all `λ : ℝ` away from the odd negative integer poles
`∀ k : ℕ, (1 + λ) / 2 ≠ -k`,
`₂F₁ (-λ) (λ + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) =`
`Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma ((1 + λ) / 2) /`
`  (Real.sqrt Real.pi * Real.Gamma ((λ + n - 1 : ℝ) / 2)) * Real.cos (λ * Real.pi / 2)`. -/
theorem ordinaryHypergeometric_half_symm (n : ℕ) (hn : 2 ≤ n) (lam : ℝ)
    (hlam : ∀ k : ℕ, (1 + lam) / 2 ≠ -k) :
    ₂F₁ (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) (1 / 2) =
      Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma ((1 + lam) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((lam + n - 1 : ℝ) / 2)) *
        Real.cos (lam * Real.pi / 2) := by
  rw [ordinaryHypergeometric_half_symm_eq_div_Gamma n hn lam]
  have href := Real.Gamma_mul_Gamma_one_sub ((1 + lam) / 2)
  have h1sub : 1 - (1 + lam) / 2 = (1 - lam) / 2 := by ring
  have hsin : Real.sin (Real.pi * ((1 + lam) / 2)) = Real.cos (lam * Real.pi / 2) := by
    rw [show Real.pi * ((1 + lam) / 2) = lam * Real.pi / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  rw [h1sub, hsin] at href
  have hG1_ne : Real.Gamma ((1 + lam) / 2) ≠ 0 := Real.Gamma_ne_zero hlam
  by_cases hcos : Real.cos (lam * Real.pi / 2) = 0
  · rw [hcos, div_zero, mul_eq_zero] at href
    have hG2_zero : Real.Gamma ((1 - lam) / 2) = 0 := href.resolve_left hG1_ne
    simp [hG2_zero, hcos]
  · have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG2_eq : Real.Gamma ((1 - lam) / 2) =
        Real.pi / (Real.Gamma ((1 + lam) / 2) * Real.cos (lam * Real.pi / 2)) := by
      rw [eq_div_iff (mul_ne_zero hG1_ne hcos)]
      have hmul : Real.Gamma ((1 + lam) / 2) * Real.Gamma ((1 - lam) / 2) *
          Real.cos (lam * Real.pi / 2) = Real.pi :=
        (eq_div_iff hcos).mp href
      linear_combination hmul
    have hG2_inv : (Real.Gamma ((1 - lam) / 2))⁻¹ =
        Real.Gamma ((1 + lam) / 2) * Real.cos (lam * Real.pi / 2) / Real.pi := by
      rw [hG2_eq, inv_div]
    have hsqrt_div : Real.sqrt Real.pi / Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
        (Real.mul_self_sqrt Real.pi_pos.le).symm
      conv_lhs => rhs; rw [hpi_eq]
      rw [div_mul_cancel_left₀ hsqrt_ne]
    calc
      Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
          (Real.Gamma ((1 - lam) / 2) * Real.Gamma ((lam + n - 1 : ℝ) / 2))
        = (Real.sqrt Real.pi * (Real.Gamma ((1 - lam) / 2))⁻¹) *
            Real.Gamma ((n - 1 : ℝ) / 2) * (Real.Gamma ((lam + n - 1 : ℝ) / 2))⁻¹ := by ring
      _ = (Real.sqrt Real.pi / Real.pi) * Real.Gamma ((1 + lam) / 2) *
            Real.cos (lam * Real.pi / 2) * Real.Gamma ((n - 1 : ℝ) / 2) *
            (Real.Gamma ((lam + n - 1 : ℝ) / 2))⁻¹ := by
          rw [hG2_inv]
          ring
      _ = Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma ((1 + lam) / 2) /
            (Real.sqrt Real.pi * Real.Gamma ((lam + n - 1 : ℝ) / 2)) *
            Real.cos (lam * Real.pi / 2) := by
          rw [hsqrt_div]
          ring

/-- **Unconditional pole-free derivative at `z = 1 / 2`**:
for all `n : ℕ` with `2 ≤ n` and all `λ : ℝ`,
`deriv (₂F₁ (-λ) (λ + n - 2) ((n - 1 : ℝ) / 2) : ℝ → ℝ) (1 / 2) =`
`-(λ * (λ + n - 2) * Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /`
`  (Real.Gamma (1 - λ / 2) * Real.Gamma ((λ + n : ℝ) / 2)))`. -/
theorem deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma (n : ℕ) (hn : 2 ≤ n) (lam : ℝ) :
    deriv (₂F₁ (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) : ℝ → ℝ) (1 / 2) =
      -(lam * (lam + n - 2) * Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
        (Real.Gamma (1 - lam / 2) * Real.Gamma ((lam + n : ℝ) / 2))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc_pos : 0 < (n - 1 : ℝ) / 2 := by linarith
  have hc_ne : ∀ k : ℕ, (k : ℝ) ≠ -((n - 1 : ℝ) / 2) := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ordinaryHypergeometric_deriv (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) hc_ne
    (z := (1 / 2 : ℝ)) (by norm_num)]
  have hp1 : -lam + 1 = -(lam - 1) := by ring
  have hp2 : lam + n - 2 + 1 = (lam - 1) + ((n + 2 : ℕ) : ℝ) - 2 := by push_cast; ring
  have hp3 : (n - 1 : ℝ) / 2 + 1 = (((n + 2 : ℕ) : ℝ) - 1) / 2 := by push_cast; ring
  rw [hp1, hp2, hp3, ordinaryHypergeometric_half_symm_eq_div_Gamma (n + 2) (by omega) (lam - 1)]
  have hG_add : Real.Gamma ((((n + 2 : ℕ) : ℝ) - 1) / 2) =
      ((n - 1 : ℝ) / 2) * Real.Gamma ((n - 1 : ℝ) / 2) := by
    rw [← hp3, Real.Gamma_add_one hc_pos.ne']
  have h1sub : (1 - (lam - 1)) / 2 = 1 - lam / 2 := by ring
  have hsum : ((lam - 1) + ((n + 2 : ℕ) : ℝ) - 1) / 2 = (lam + n : ℝ) / 2 := by
    push_cast
    ring
  have hcancel : (-lam * (lam + n - 2) / ((n - 1 : ℝ) / 2)) * ((n - 1 : ℝ) / 2) =
      -(lam * (lam + n - 2)) := by
    rw [div_mul_cancel₀ _ hc_pos.ne']
    ring
  rw [hG_add, h1sub, hsum]
  calc
    (-lam * (lam + n - 2) / ((n - 1 : ℝ) / 2)) *
        (Real.sqrt Real.pi * (((n - 1 : ℝ) / 2) * Real.Gamma ((n - 1 : ℝ) / 2)) /
          (Real.Gamma (1 - lam / 2) * Real.Gamma ((lam + n : ℝ) / 2)))
      = ((-lam * (lam + n - 2) / ((n - 1 : ℝ) / 2)) * ((n - 1 : ℝ) / 2)) *
          (Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2)) /
          (Real.Gamma (1 - lam / 2) * Real.Gamma ((lam + n : ℝ) / 2)) := by ring
    _ = -(lam * (lam + n - 2) * Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
          (Real.Gamma (1 - lam / 2) * Real.Gamma ((lam + n : ℝ) / 2))) := by
        rw [hcancel]
        ring

/-- **Derivative at `z = 1 / 2` in Euler-reflected sine form**:
for all `n : ℕ` with `2 ≤ n` and all `λ : ℝ` satisfying `λ = 0 ∨ ∀ k : ℕ, λ / 2 ≠ -k`,
`deriv (₂F₁ (-λ) (λ + n - 2) ((n - 1 : ℝ) / 2) : ℝ → ℝ) (1 / 2) =`
`-(λ * (λ + n - 2) * Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma (λ / 2) /`
`  (Real.sqrt Real.pi * Real.Gamma ((λ + n : ℝ) / 2))) * Real.sin (λ * Real.pi / 2)`. -/
theorem deriv_ordinaryHypergeometric_half_symm (n : ℕ) (hn : 2 ≤ n) (lam : ℝ)
    (hlam : lam = 0 ∨ ∀ k : ℕ, lam / 2 ≠ -k) :
    deriv (₂F₁ (-lam) (lam + n - 2) ((n - 1 : ℝ) / 2) : ℝ → ℝ) (1 / 2) =
      -(lam * (lam + n - 2) * Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma (lam / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((lam + n : ℝ) / 2))) *
        Real.sin (lam * Real.pi / 2) := by
  rcases hlam with rfl | hlam_ne
  · rw [deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma n hn 0]
    simp
  · rw [deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma n hn lam]
    have href := Real.Gamma_mul_Gamma_one_sub (lam / 2)
    rw [show Real.pi * (lam / 2) = lam * Real.pi / 2 by ring] at href
    have hG1_ne : Real.Gamma (lam / 2) ≠ 0 := Real.Gamma_ne_zero hlam_ne
    by_cases hsin : Real.sin (lam * Real.pi / 2) = 0
    · rw [hsin, div_zero, mul_eq_zero] at href
      have hG2_zero : Real.Gamma (1 - lam / 2) = 0 := href.resolve_left hG1_ne
      simp [hG2_zero, hsin]
    · have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hG2_eq : Real.Gamma (1 - lam / 2) =
          Real.pi / (Real.Gamma (lam / 2) * Real.sin (lam * Real.pi / 2)) := by
        rw [eq_div_iff (mul_ne_zero hG1_ne hsin)]
        have hmul : Real.Gamma (lam / 2) * Real.Gamma (1 - lam / 2) *
            Real.sin (lam * Real.pi / 2) = Real.pi :=
          (eq_div_iff hsin).mp href
        linear_combination hmul
      have hG2_inv : (Real.Gamma (1 - lam / 2))⁻¹ =
          Real.Gamma (lam / 2) * Real.sin (lam * Real.pi / 2) / Real.pi := by
        rw [hG2_eq, inv_div]
      have hsqrt_div : Real.sqrt Real.pi / Real.pi = (Real.sqrt Real.pi)⁻¹ := by
        have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
          (Real.mul_self_sqrt Real.pi_pos.le).symm
        conv_lhs => rhs; rw [hpi_eq]
        rw [div_mul_cancel_left₀ hsqrt_ne]
      calc
        -(lam * (lam + n - 2) * Real.sqrt Real.pi * Real.Gamma ((n - 1 : ℝ) / 2) /
            (Real.Gamma (1 - lam / 2) * Real.Gamma ((lam + n : ℝ) / 2)))
          = -(lam * (lam + n - 2) * Real.Gamma ((n - 1 : ℝ) / 2) *
              (Real.sqrt Real.pi * (Real.Gamma (1 - lam / 2))⁻¹) *
              (Real.Gamma ((lam + n : ℝ) / 2))⁻¹) := by ring
        _ = -(lam * (lam + n - 2) * Real.Gamma ((n - 1 : ℝ) / 2) *
              ((Real.sqrt Real.pi / Real.pi) * Real.Gamma (lam / 2) *
                Real.sin (lam * Real.pi / 2)) *
              (Real.Gamma ((lam + n : ℝ) / 2))⁻¹) := by
            rw [hG2_inv]
            ring
        _ = -(lam * (lam + n - 2) * Real.Gamma ((n - 1 : ℝ) / 2) * Real.Gamma (lam / 2) /
              (Real.sqrt Real.pi * Real.Gamma ((lam + n : ℝ) / 2))) *
              Real.sin (lam * Real.pi / 2) := by
            rw [hsqrt_div]
            ring

/-! ### 5. Pole Sharpness Witnesses -/

/-- Sharpness witness for `ordinaryHypergeometric_half_symm`: at `n = 4` and `λ = -1` (where
`(1 + λ) / 2 = 0`), the left-hand side equals `π / 2 ≠ 0` while the totalized cosine-Gamma
expression vanishes (`Real.Gamma 0 = 0` and `Real.cos (-π / 2) = 0`). -/
theorem ordinaryHypergeometric_half_symm_pole_ne :
    ₂F₁ (-(-1 : ℝ)) ((-1 : ℝ) + (4 : ℝ) - 2) (((4 : ℝ) - 1) / 2) (1 / 2) ≠
      Real.Gamma (((4 : ℝ) - 1) / 2) * Real.Gamma ((1 + (-1 : ℝ)) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((-1 : ℝ) + (4 : ℝ) - 1) / 2)) *
        Real.cos ((-1 : ℝ) * Real.pi / 2) := by
  have hlhs := ordinaryHypergeometric_half_symm_eq_div_Gamma 4 (by norm_num) (-1)
  norm_num at hlhs
  norm_num
  rw [hlhs]
  positivity

/-- Sharpness witness for `deriv_ordinaryHypergeometric_half_symm`: at `n = 5` and `λ = -2` (where
`λ / 2 = -1`), the derivative equals `4 ≠ 0` while the totalized sine-Gamma expression vanishes
(`Real.Gamma (-1) = 0` and `Real.sin (-π) = 0`). -/
theorem deriv_ordinaryHypergeometric_half_symm_pole_ne :
    deriv (₂F₁ (-(-2 : ℝ)) ((-2 : ℝ) + (5 : ℝ) - 2) (((5 : ℝ) - 1) / 2) : ℝ → ℝ) (1 / 2) ≠
      -((-2 : ℝ) * ((-2 : ℝ) + (5 : ℝ) - 2) * Real.Gamma (((5 : ℝ) - 1) / 2) *
        Real.Gamma ((-2 : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((-2 : ℝ) + (5 : ℝ)) / 2))) *
        Real.sin ((-2 : ℝ) * Real.pi / 2) := by
  have hG_neg1 : Real.Gamma (-1 : ℝ) = 0 := by
    rw [← Nat.cast_one, Real.Gamma_neg_nat_eq_zero]
  have hlhs := deriv_ordinaryHypergeometric_half_symm_eq_div_Gamma 5 (by norm_num) (-2)
  norm_num at hlhs
  norm_num [hG_neg1]
  rw [hlhs, neg_div, neg_neg]
  exact ne_of_gt (by positivity)

end HalfSymmetry

end Hypergeometric

end
