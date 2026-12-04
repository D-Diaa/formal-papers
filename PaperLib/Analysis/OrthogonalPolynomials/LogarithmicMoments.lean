module

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Logarithmic Moments and Blue's Shifted Legendre Logarithmic Integral

Develops the real-analytic and algebraic theory of logarithmic moments on `[0, b]` and `[0, 1]`,
factored adjacent Legendre derivative identities, `[0, 1]` shifted Legendre harmonic kernel
integrals, and James L. Blue's closed-form evaluation (1979) of the shifted Legendre logarithmic
integral `∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log x`, together with its
degree-zero sharpness witness and its classical `[-1, 1]` counterpart against `Real.log (1 + u)`:

1. **Continuous-multiplier logarithmic integrability and monomial logarithmic moments**:
   `IntervalIntegrable` on `a..b` for `f x * Real.log x` and `Real.log x * f x` when `f` is
   continuous on `Set.uIcc a b` (`MeasureTheory.intervalIntegrable_mul_log`,
   `MeasureTheory.intervalIntegrable_log_mul`), polynomial and shifted Legendre specializations,
   exact monomial logarithmic moments on `[0, b]` (`Real.integral_pow_mul_log_zero_of_pos`) and
   `[0, 1]` (`Real.integral_pow_mul_log_zero_one`), and general polynomial logarithmic moments on
   `[0, 1]` (`Polynomial.integral_eval_mul_log_zero_one`).
2. **Factored adjacent Legendre derivative identities and harmonic kernel integrals**:
   cancellation of `X - 1` and `X + 1` in `ℚ[X]` from `sub_one_mul_derivative_legendre` and
   `sub_one_mul_derivative_legendre_succ` (`Polynomial.mul_legendre_succ_add_legendre`,
   `Polynomial.mul_legendre_succ_sub_legendre`), exact divisibility at `0` and `1` of the shifted
   Legendre difference polynomials, the adjacent quotient integral
   `Polynomial.integral_aeval_shifted_legendre_succ_add_div_zero_one`, and the harmonic kernel
   integrals `Polynomial.integral_aeval_shifted_legendre_sub_div_zero_one` and
   `Polynomial.integral_one_sub_aeval_shifted_legendre_div_zero_one` in terms of `harmonic n`.
3. **Shifted Legendre bridges and Blue's logarithmic integral (1979)**:
   bridges connecting `shiftedJacobiPoly K 1 1 n`, `legendre n` at `2 * x - 1`, and
   `shiftedLegendre n`, unweighted `L²([0, 1])` orthogonality
   (`Polynomial.integral_aeval_shifted_legendre_mul_zero_one`), Blue's shifted Legendre logarithmic
   integral for `0 < n` (`Polynomial.integral_aeval_shifted_legendre_mul_log_of_pos`) and `1 ≤ n`
   (`Polynomial.integral_aeval_shifted_legendre_mul_log_of_one_le`), the `ℤ[X]` `shiftedLegendre`
   counterpart (`Polynomial.integral_aeval_shiftedLegendre_mul_log_of_pos`), the `n = 0` value and
   division-by-zero sharpness witness
   (`Polynomial.integral_aeval_shifted_legendre_zero_mul_log_ne_formula`), and the classical
   `[-1, 1]` Legendre logarithmic integrals against `Real.log (1 + u)`
   (`Polynomial.integral_log_one_add_neg_one_one`,
   `Polynomial.integral_aeval_legendre_mul_log_one_add_of_pos`).

## Main declarations

* **Logarithmic integrability and monomial moments**:
  `MeasureTheory.intervalIntegrable_mul_log`, `MeasureTheory.intervalIntegrable_log_mul`,
  `Polynomial.intervalIntegrable_eval_mul_log`, `Polynomial.intervalIntegrable_log_mul_eval`,
  `Polynomial.intervalIntegrable_aeval_shifted_legendre_mul_log`,
  `Polynomial.intervalIntegrable_log_mul_aeval_shifted_legendre`,
  `Real.integral_log_zero_one`, `Real.integral_pow_mul_log_zero_of_pos`,
  `Real.integral_pow_mul_log_zero_one`, `Polynomial.integral_eval_mul_log_zero_one`.
* **Adjacent Legendre derivatives and harmonic kernel integrals**:
  `Polynomial.mul_legendre_succ_add_legendre`, `Polynomial.mul_legendre_succ_sub_legendre`,
  `Polynomial.X_dvd_legendre_comp_two_mul_X_sub_one_sub`,
  `Polynomial.one_sub_X_dvd_one_sub_legendre_comp_two_mul_X_sub_one`,
  `Polynomial.intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one`,
  `Polynomial.intervalIntegrable_aeval_shifted_legendre_succ_add_div_zero_one`,
  `Polynomial.intervalIntegrable_one_sub_aeval_shifted_legendre_div_zero_one`,
  `Polynomial.integral_aeval_shifted_legendre_succ_add_div_zero_one`,
  `Polynomial.integral_aeval_shifted_legendre_sub_div_zero_one`,
  `Polynomial.integral_one_sub_aeval_shifted_legendre_div_zero_one`.
* **Shifted Legendre bridges and Blue's logarithmic integral**:
  `Polynomial.shiftedJacobiPoly_one_one_eq_map_legendre_comp`,
  `Polynomial.eval_shiftedJacobiPoly_one_one_eq_aeval_legendre`,
  `Polynomial.aeval_two_mul_sub_one_legendre_eq_shiftedLegendre`,
  `Polynomial.integral_aeval_shifted_legendre_mul_zero_one`,
  `Polynomial.integral_aeval_shifted_legendre_zero_mul_log`,
  `Polynomial.integral_aeval_shifted_legendre_mul_log_of_pos`,
  `Polynomial.integral_aeval_shifted_legendre_mul_log_of_one_le`,
  `Polynomial.integral_aeval_shiftedLegendre_mul_log_of_pos`,
  `Polynomial.integral_aeval_shiftedLegendre_mul_log_of_one_le`,
  `Polynomial.integral_aeval_shifted_legendre_zero_mul_log_ne_formula`,
  `Polynomial.integral_log_one_add_neg_one_one`,
  `Polynomial.integral_aeval_legendre_zero_mul_log_one_add`,
  `Polynomial.integral_aeval_legendre_mul_log_one_add_of_pos`,
  `Polynomial.integral_aeval_legendre_mul_log_one_add_of_one_le`.
-/

@[expose] public section

open PaperLib.Polynomial

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Continuous-Multiplier Logarithmic Integrability and Monomial Logarithmic Moments -/

namespace MeasureTheory

/-- For any compact interval endpoints `a b : ℝ` and any `f : ℝ → ℝ` continuous on `Set.uIcc a b`,
the product `x ↦ f x * Real.log x` is Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_mul_log {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x * Real.log x) volume a b := by
  simpa only [mul_comm] using (intervalIntegral.intervalIntegrable_log' (a := a) (b := b))
    |>.mul_continuousOn hf

/-- For any compact interval endpoints `a b : ℝ` and any `f : ℝ → ℝ` continuous on `Set.uIcc a b`,
the product `x ↦ Real.log x * f x` is Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_log_mul {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ Real.log x * f x) volume a b :=
  (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).mul_continuousOn hf

end MeasureTheory

namespace Real

/-- The definite integral of `Real.log x` on `0..1` equals `-1`. -/
theorem integral_log_zero_one : ∫ x in (0 : ℝ)..1, Real.log x = -1 := by
  simp [integral_log]

/-- Exact monomial logarithmic moment on `0..b` for `0 < b` and `k : ℕ`:
`∫ x in (0 : ℝ)..b, x ^ k * Real.log x` equals
`b ^ (k + 1) * Real.log b / (k + 1) - b ^ (k + 1) / (k + 1) ^ 2`. -/
theorem integral_pow_mul_log_zero_of_pos {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x in (0 : ℝ)..b, x ^ k * Real.log x =
      b ^ (k + 1) * Real.log b / ((k : ℝ) + 1) - b ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  set c : ℝ := (k : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let F : ℝ → ℝ := fun x ↦ x ^ (k + 1) * Real.log x / c - x ^ (k + 1) / c ^ 2
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt F (x ^ k * Real.log x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * Real.log t)
        (c * x ^ k * Real.log x + x ^ (k + 1) * x⁻¹) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (c * x ^ k) x := by
        simpa [c, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
      exact hp.mul (Real.hasDerivAt_log hx_ne)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (c * x ^ k) x := by
      simpa [c, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
    have hdF := (hd1.div_const c).sub (hd2.div_const (c ^ 2))
    refine hdF.congr_deriv ?_
    have hpow : x ^ (k + 1) * x⁻¹ = x ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
    rw [hpow]
    field_simp [hc_ne]
    ring
  have hint : IntervalIntegrable (fun x ↦ x ^ k * Real.log x) volume 0 b :=
    intervalIntegrable_mul_log (continuous_pow k).continuousOn
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlogpow : Tendsto (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hrpow := tendsto_log_mul_rpow_nhdsGT_zero (r := ((k + 1 : ℕ) : ℝ)) (by positivity)
      refine hrpow.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
      rw [Real.rpow_natCast, mul_comm]
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow (k + 1)).tendsto (0 : ℝ))
    have hF0 := (hlogpow.div_const c).sub (hpow0.div_const (c ^ 2))
    simpa [F] using hF0
  have hlimb : Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
    have hcont : ContinuousAt F b := by
      refine (((continuousAt_id.pow (k + 1)).mul (Real.continuousAt_log hb.ne')).div_const c).sub
        ((continuousAt_id.pow (k + 1)).div_const (c ^ 2))
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  simpa [F, c] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv hint
    hlim0 hlimb

/-- Exact monomial logarithmic moment on `0..1`:
`∫ x in (0 : ℝ)..1, x ^ k * Real.log x = -1 / (k + 1) ^ 2`. -/
theorem integral_pow_mul_log_zero_one (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k * Real.log x = -1 / ((k : ℝ) + 1) ^ 2 := by
  rw [integral_pow_mul_log_zero_of_pos zero_lt_one k, one_pow, Real.log_one, mul_zero, zero_div,
    zero_sub, neg_div]

end Real

namespace Polynomial

section PolynomialLogIntegrability

/-- For every real polynomial `P : ℝ[X]` and any `a b : ℝ`, `x ↦ P.eval x * Real.log x` is
Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_eval_mul_log (P : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ P.eval x * Real.log x) volume a b :=
  intervalIntegrable_mul_log P.continuous.continuousOn

/-- For every real polynomial `P : ℝ[X]` and any `a b : ℝ`, `x ↦ Real.log x * P.eval x` is
Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_log_mul_eval (P : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ Real.log x * P.eval x) volume a b :=
  intervalIntegrable_log_mul P.continuous.continuousOn

private lemma continuous_aeval_rat_poly (Q : ℚ[X]) :
    Continuous (fun x : ℝ ↦ aeval x Q) := by
  have heq : (fun x : ℝ ↦ aeval x Q) = fun x : ℝ ↦ (Q.map (algebraMap ℚ ℝ)).eval x := by
    ext x; rw [eval_map, aeval_def]
  rw [heq]
  exact (Q.map (algebraMap ℚ ℝ)).continuous

private lemma continuous_aeval_shifted_legendre (n : ℕ) :
    Continuous (fun x : ℝ ↦ aeval (2 * x - 1) (legendre n)) :=
  (continuous_aeval_rat_poly (legendre n)).comp ((continuous_const.mul continuous_id).sub
    continuous_const)

/-- For every `n : ℕ` and any `a b : ℝ`, `x ↦ aeval (2 * x - 1) (legendre n) * Real.log x` is
Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_aeval_shifted_legendre_mul_log (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ aeval (2 * x - 1) (legendre n) * Real.log x) volume a b :=
  intervalIntegrable_mul_log (continuous_aeval_shifted_legendre n).continuousOn

/-- For every `n : ℕ` and any `a b : ℝ`, `x ↦ Real.log x * aeval (2 * x - 1) (legendre n)` is
Lebesgue interval integrable on `a..b`. -/
theorem intervalIntegrable_log_mul_aeval_shifted_legendre (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ Real.log x * aeval (2 * x - 1) (legendre n)) volume a b :=
  intervalIntegrable_log_mul (continuous_aeval_shifted_legendre n).continuousOn

/-- Exact logarithmic moment of any real polynomial `P : ℝ[X]` on `0..1` in terms of its
coefficients: `∫ x in (0 : ℝ)..1, P.eval x * Real.log x` equals
`-∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k / (k + 1) ^ 2`. -/
theorem integral_eval_mul_log_zero_one (P : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, P.eval x * Real.log x =
      -∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k / ((k : ℝ) + 1) ^ 2 := by
  have hexp : (fun x : ℝ ↦ P.eval x * Real.log x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (x ^ k * Real.log x) := by
    ext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [hexp, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, Real.integral_pow_mul_log_zero_one]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro k _
    exact (intervalIntegrable_mul_log (continuous_pow k).continuousOn).const_mul (P.coeff k)

end PolynomialLogIntegrability

/-! ### 2. Adjacent Legendre Derivative Identities and Harmonic Kernel Integrals -/

section AdjacentLegendreAndHarmonic

private lemma X_sub_one_ne_zero : (X - 1 : ℚ[X]) ≠ 0 := by
  intro h
  have hev := congrArg (eval (0 : ℚ)) h
  simp at hev

private lemma X_add_one_ne_zero : (X + 1 : ℚ[X]) ≠ 0 := by
  intro h
  have hev := congrArg (eval (0 : ℚ)) h
  simp at hev

/-- Factored sum-to-derivative-difference identity for adjacent Legendre polynomials in `ℚ[X]`:
`C (n + 1) * (legendre (n + 1) + legendre n)` equals
`(X + 1) * (derivative (legendre (n + 1)) - derivative (legendre n))`. -/
theorem mul_legendre_succ_add_legendre (n : ℕ) :
    C ((n : ℚ) + 1) * (legendre (n + 1) + legendre n) =
      (X + 1) * (derivative (legendre (n + 1)) - derivative (legendre n)) := by
  have h1 := sub_one_mul_derivative_legendre n
  have h2 := sub_one_mul_derivative_legendre_succ n
  refine mul_left_cancel₀ X_sub_one_ne_zero ?_
  linear_combination h1 - h2

/-- Factored difference-to-derivative-sum identity for adjacent Legendre polynomials in `ℚ[X]`:
`C (n + 1) * (legendre (n + 1) - legendre n)` equals
`(X - 1) * (derivative (legendre (n + 1)) + derivative (legendre n))`. -/
theorem mul_legendre_succ_sub_legendre (n : ℕ) :
    C ((n : ℚ) + 1) * (legendre (n + 1) - legendre n) =
      (X - 1) * (derivative (legendre (n + 1)) + derivative (legendre n)) := by
  have h1 := sub_one_mul_derivative_legendre n
  have h2 := sub_one_mul_derivative_legendre_succ n
  refine mul_left_cancel₀ X_add_one_ne_zero ?_
  linear_combination -h1 - h2

/-- In `ℚ[X]`, `X` divides `(legendre n).comp (2 * X - 1) - C ((-1) ^ n)`. -/
theorem X_dvd_legendre_comp_two_mul_X_sub_one_sub (n : ℕ) :
    X ∣ (legendre n).comp (2 * X - 1) - C ((-1 : ℚ) ^ n) := by
  have hdvd : X - C (0 : ℚ) ∣ (legendre n).comp (2 * X - 1) - C ((-1 : ℚ) ^ n) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
      eval_one, eval_C, mul_zero, zero_sub, legendre_eval_neg_one, sub_self]
  simpa using hdvd

/-- In `ℚ[X]`, `1 - X` divides `1 - (legendre n).comp (2 * X - 1)`. -/
theorem one_sub_X_dvd_one_sub_legendre_comp_two_mul_X_sub_one (n : ℕ) :
    1 - X ∣ 1 - (legendre n).comp (2 * X - 1) := by
  have hdvd : X - C (1 : ℚ) ∣ (legendre n).comp (2 * X - 1) - 1 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
      eval_one, show (2 : ℚ) * 1 - 1 = 1 by norm_num, legendre_eval_one, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  rw [C_1] at hQ
  linear_combination -hQ

private lemma ae_zero_one_ne_zero : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → x ≠ 0 := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  exact h0.mono fun x hx _ ↦ hx

private lemma ae_zero_one_ne_one : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → 1 - x ≠ 0 := by
  have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  exact h1.mono fun x hx _ h0 ↦ hx (sub_eq_zero.mp h0).symm

/-- For every `n : ℕ`, `(aeval (2 * x - 1) (legendre n) - (-1) ^ n) / x` is Lebesgue interval
integrable on `0..1`. -/
theorem intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x)
      volume 0 1 := by
  rcases X_dvd_legendre_comp_two_mul_X_sub_one_sub n with ⟨Q, hQ⟩
  have hcont : IntervalIntegrable (fun x : ℝ ↦ aeval x Q) volume 0 1 :=
    (continuous_aeval_rat_poly Q).intervalIntegrable 0 1
  refine hcont.congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (uIoc 0 1),
    aeval x Q = (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_
  have hx0 := hx hmem
  have heval := congrArg (aeval x) hQ
  simp only [map_sub, aeval_comp, map_mul, map_ofNat, aeval_X, map_one, map_pow, map_neg] at heval
  rw [heval, mul_div_cancel_left₀ _ hx0]

/-- For every `n : ℕ`, `(aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x`
is Lebesgue interval integrable on `0..1`. -/
theorem intervalIntegrable_aeval_shifted_legendre_succ_add_div_zero_one (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x)
      volume 0 1 := by
  have h1 := intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (n + 1)
  have h2 := intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one n
  refine (h1.add h2).congr fun x _ ↦ ?_
  rw [← add_div]
  congr 1
  rw [pow_succ]
  ring

/-- For every `n : ℕ`, `(1 - aeval (2 * x - 1) (legendre n)) / (1 - x)` is Lebesgue interval
integrable on `0..1`. -/
theorem intervalIntegrable_one_sub_aeval_shifted_legendre_div_zero_one (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - aeval (2 * x - 1) (legendre n)) / (1 - x))
      volume 0 1 := by
  rcases one_sub_X_dvd_one_sub_legendre_comp_two_mul_X_sub_one n with ⟨Q, hQ⟩
  have hcont : IntervalIntegrable (fun x : ℝ ↦ aeval x Q) volume 0 1 :=
    (continuous_aeval_rat_poly Q).intervalIntegrable 0 1
  refine hcont.congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (uIoc 0 1),
    aeval x Q = (1 - aeval (2 * x - 1) (legendre n)) / (1 - x)
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine ae_zero_one_ne_one.mono fun x hx hmem ↦ ?_
  have hx1 := hx hmem
  have heval := congrArg (aeval x) hQ
  simp only [map_sub, map_one, aeval_comp, map_mul, map_ofNat, aeval_X] at heval
  rw [heval, mul_div_cancel_left₀ _ hx1]

private lemma hasDerivAt_aeval_rat_poly (P : ℚ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ aeval t P) (aeval x P.derivative) x := by
  have heq : (fun t : ℝ ↦ aeval t P) = fun t : ℝ ↦ (P.map (algebraMap ℚ ℝ)).eval t := by
    ext t; rw [eval_map, aeval_def]
  have hd : aeval x P.derivative = (P.map (algebraMap ℚ ℝ)).derivative.eval x := by
    rw [derivative_map, eval_map, aeval_def]
  rw [heq, hd]
  exact (P.map (algebraMap ℚ ℝ)).hasDerivAt x

/-- Exact integral on `0..1` of the adjacent shifted Legendre sum quotient:
`∫ x in (0 : ℝ)..1, (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x`
equals `2 * (-1) ^ n / (n + 1)`. -/
theorem integral_aeval_shifted_legendre_succ_add_div_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x =
      2 * (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  let D : ℚ[X] := legendre (n + 1) - legendre n
  let G : ℝ → ℝ := fun x ↦ aeval (2 * x - 1) D / ((n : ℝ) + 1)
  let g : ℝ → ℝ := fun x ↦ 2 * aeval (2 * x - 1) D.derivative / ((n : ℝ) + 1)
  have hcongr : ∫ x in (0 : ℝ)..1,
      (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x =
      ∫ x in (0 : ℝ)..1, g x := by
    refine intervalIntegral.integral_congr_ae (ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_)
    have hx0 := hx hmem
    have hid := congrArg (aeval (2 * x - 1)) (mul_legendre_succ_add_legendre n)
    simp only [map_mul, map_add, map_natCast, map_one, aeval_X, map_sub] at hid
    have hid' : ((n : ℝ) + 1) *
        (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) =
        2 * x * aeval (2 * x - 1) D.derivative := by
      dsimp only [D]
      rw [derivative_sub, map_sub]
      rw [show 2 * x - 1 + 1 = 2 * x by ring] at hid
      exact hid
    dsimp only [g]
    rw [div_eq_div_iff hx0 hn1]
    linear_combination hid'
  rw [hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hcomp := (hasDerivAt_aeval_rat_poly D (2 * x - 1)).comp x hlin
    simpa [G, g, mul_comm] using hcomp.div_const ((n : ℝ) + 1)
  have hint_g : IntervalIntegrable g volume 0 1 := by
    dsimp only [g]
    exact (((continuous_aeval_rat_poly D.derivative).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).const_mul 2
      |>.div_const ((n : ℝ) + 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
  dsimp only [G, D]
  simp only [map_sub, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    show (2 : ℝ) * 0 - 1 = -1 by norm_num, aeval_one_legendre, aeval_neg_one_legendre, sub_self,
    zero_div, zero_sub, pow_succ]
  ring

/-- **Shifted Legendre harmonic kernel integral at `x = 0`**: for every `n : ℕ`,
`∫ x in (0 : ℝ)..1, (aeval (2 * x - 1) (legendre n) - (-1) ^ n) / x` equals
`(-1) ^ (n + 1) * 2 * harmonic n`. -/
theorem integral_aeval_shifted_legendre_sub_div_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x =
      (-1 : ℝ) ^ (n + 1) * 2 * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [legendre_zero, harmonic_zero]
  | succ n ih =>
    have hdecomp : (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre (n + 1)) - (-1 : ℝ) ^ (n + 1)) / x) =
        fun x : ℝ ↦
          (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x -
            (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x := by
      ext x
      rw [← sub_div]
      congr 1
      rw [pow_succ]
      ring
    rw [hdecomp, intervalIntegral.integral_sub
        (intervalIntegrable_aeval_shifted_legendre_succ_add_div_zero_one n)
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one n),
      integral_aeval_shifted_legendre_succ_add_div_zero_one n, ih, harmonic_succ]
    push_cast
    rw [pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring

/-- **Symmetric shifted Legendre harmonic kernel integral at `x = 1`**: for every `n : ℕ`,
`∫ x in (0 : ℝ)..1, (1 - aeval (2 * x - 1) (legendre n)) / (1 - x) = 2 * harmonic n`. -/
theorem integral_one_sub_aeval_shifted_legendre_div_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - aeval (2 * x - 1) (legendre n)) / (1 - x) =
      2 * (harmonic n : ℝ) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (1 - aeval (2 * t - 1) (legendre n)) / (1 - t)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hrew : (fun x : ℝ ↦ (1 - aeval (2 * (1 - x) - 1) (legendre n)) / (1 - (1 - x))) =
      fun x : ℝ ↦ -(-1 : ℝ) ^ n * ((aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x) := by
    ext x
    have harg : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
    rw [harg, aeval_neg_legendre, show 1 - (1 - x) = x by ring, ← mul_div_assoc]
    congr 1
    linear_combination -hsign
  rw [hrew, intervalIntegral.integral_const_mul,
    integral_aeval_shifted_legendre_sub_div_zero_one n, pow_succ]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
  linear_combination 2 * (harmonic n : ℝ) * hsign

end AdjacentLegendreAndHarmonic

/-! ### 3. Shifted Legendre Bridges and Blue's Logarithmic Integral (1979) -/

section BlueLogarithmicIntegral

/-- Over any characteristic-zero field `K`, `shiftedJacobiPoly K 1 1 n` coincides with
`(legendre n).map (algebraMap ℚ K)` composed with `2 * X - 1`. -/
theorem shiftedJacobiPoly_one_one_eq_map_legendre_comp (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    shiftedJacobiPoly K 1 1 n = ((legendre n).map (algebraMap ℚ K)).comp (C 2 * X - 1) := by
  rw [shiftedJacobiPoly_def, sub_self, legendre_map_eq_jacobiPoly]

/-- Pointwise evaluation bridge on `ℝ`: `(shiftedJacobiPoly ℝ 1 1 n).eval x` equals
`aeval (2 * x - 1) (legendre n)`. -/
theorem eval_shiftedJacobiPoly_one_one_eq_aeval_legendre (n : ℕ) (x : ℝ) :
    (shiftedJacobiPoly ℝ 1 1 n).eval x = aeval (2 * x - 1) (legendre n) := by
  rw [shiftedJacobiPoly_one_one_eq_map_legendre_comp ℝ n, eval_comp, eval_sub, eval_mul, eval_C,
    eval_X, eval_one, eval_map, aeval_def]

/-- Sign-parity bridge between `aeval (2 * x - 1) (legendre n)` and Mathlib's `shiftedLegendre n`
in any commutative `ℚ`-algebra `R`:
`aeval (2 * x - 1) (legendre n) = (-1) ^ n * aeval x (shiftedLegendre n)`. -/
theorem aeval_two_mul_sub_one_legendre_eq_shiftedLegendre {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval (2 * x - 1) (legendre n) = (-1 : R) ^ n * aeval x (shiftedLegendre n) := by
  rw [aeval_shiftedLegendre_eq_legendre, show (1 - 2 * x : R) = -(2 * x - 1) by ring,
    aeval_neg_legendre, ← mul_assoc, ← mul_pow, show (-1 : R) * -1 = 1 by ring, one_pow, one_mul]

/-- Unweighted `L²([0, 1])` orthogonality and squared norm of shifted Legendre polynomials:
`∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre m) * aeval (2 * x - 1) (legendre n)` equals
`if m = n then 1 / (2 * n + 1) else 0`. -/
theorem integral_aeval_shifted_legendre_mul_zero_one (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre m) * aeval (2 * x - 1) (legendre n) =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ ↦ aeval u (legendre m) * aeval u (legendre n))
    (a := 0) (b := 1) (c := 2) (d := 1) two_ne_zero
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul,
    integral_aeval_legendre_mul] at hsub
  rw [hsub]
  split_ifs <;> ring

/-- At degree `n = 0`, `∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre 0) * Real.log x = -1`. -/
theorem integral_aeval_shifted_legendre_zero_mul_log :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre 0) * Real.log x = -1 := by
  simp [legendre_zero]

/-- **Blue's shifted Legendre logarithmic integral (1979)** for `0 < n`:
`∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log x` equals
`(-1) ^ (n + 1) / (n * (n + 1))`. -/
theorem integral_aeval_shifted_legendre_mul_log_of_pos {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log x =
      (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2m3_q : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have h2m3_r : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hm1_r : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2_r : ((m : ℝ) + 2) ≠ 0 := by positivity
  let S : ℚ[X] := (legendre (m + 2)).comp (2 * X - 1) - (legendre m).comp (2 * X - 1)
  let A : ℚ[X] := C ((2 * (2 * (m : ℚ) + 3))⁻¹) * S
  have hA0 : A.eval 0 = 0 := by
    dsimp only [A, S]
    simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_ofNat, eval_X, eval_one, mul_zero,
      zero_sub, legendre_eval_neg_one, pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one,
      sub_self, mul_zero]
  have hA1 : A.eval 1 = 0 := by
    dsimp only [A, S]
    simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_ofNat, eval_X, eval_one,
      show (2 : ℚ) * 1 - 1 = 1 by norm_num, legendre_eval_one, sub_self, mul_zero]
  have hdvd : X ∣ A := by
    rwa [← sub_zero X, ← C_0, dvd_iff_isRoot, IsRoot.def]
  rcases hdvd with ⟨B, hAB⟩
  have hA_deriv : A.derivative = (legendre (m + 1)).comp (2 * X - 1) := by
    dsimp only [A, S]
    have hd1 : ((legendre (m + 2)).comp (2 * X - 1)).derivative =
        C 2 * (legendre (m + 2)).derivative.comp (2 * X - 1) := by
      rw [derivative_comp, derivative_sub, derivative_mul, derivative_ofNat, derivative_X,
        derivative_one, zero_mul, zero_add, mul_one, sub_zero, C_ofNat, mul_comm]
    have hd0 : ((legendre m).comp (2 * X - 1)).derivative =
        C 2 * (legendre m).derivative.comp (2 * X - 1) := by
      rw [derivative_comp, derivative_sub, derivative_mul, derivative_ofNat, derivative_X,
        derivative_one, zero_mul, zero_add, mul_one, sub_zero, C_ofNat, mul_comm]
    rw [derivative_C_mul, derivative_sub, hd1, hd0, ← mul_sub, ← sub_comp,
      derivative_legendre_add_two_sub_derivative_legendre m, mul_comp, C_comp, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul]
    have hcancel : (2 * (2 * (m : ℚ) + 3))⁻¹ * 2 * (2 * (m : ℚ) + 3) = 1 := by
      field_simp [h2m3_q]
    rw [hcancel, C_1, one_mul]
  let F : ℝ → ℝ := fun x ↦ aeval x A * Real.log x
  let f' : ℝ → ℝ := fun x ↦ aeval (2 * x - 1) (legendre (m + 1)) * Real.log x + aeval x B
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hdA := hasDerivAt_aeval_rat_poly A x
    rw [hA_deriv, aeval_comp] at hdA
    simp only [map_sub, map_mul, map_ofNat, aeval_X, map_one] at hdA
    have hdF := hdA.mul (Real.hasDerivAt_log hx0)
    refine hdF.congr_deriv ?_
    have hevAB := congrArg (aeval x) hAB
    simp only [map_mul, aeval_X] at hevAB
    dsimp only [f']
    rw [hevAB]
    field_simp [hx0]
  have hint_log := intervalIntegrable_aeval_shifted_legendre_mul_log (m + 1) 0 1
  have hint_B : IntervalIntegrable (fun x : ℝ ↦ aeval x B) volume 0 1 :=
    (continuous_aeval_rat_poly B).intervalIntegrable 0 1
  have hint : IntervalIntegrable f' volume 0 1 := hint_log.add hint_B
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hFx : F = fun x : ℝ ↦ aeval x B * (Real.log x * x) := by
      ext x
      have hevAB := congrArg (aeval x) hAB
      simp only [map_mul, aeval_X] at hevAB
      dsimp only [F]
      rw [hevAB]
      ring
    rw [hFx]
    have hB0 : Tendsto (fun x : ℝ ↦ aeval x B) (𝓝[>] (0 : ℝ)) (𝓝 (aeval (0 : ℝ) B)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_aeval_rat_poly B).tendsto 0)
    have hlog0 : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa only [mul_zero] using hB0.mul hlog0
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont1 : ContinuousAt F 1 :=
      (continuous_aeval_rat_poly A).continuousAt.mul (Real.continuousAt_log one_ne_zero)
    have hF1 : F 1 = 0 := by
      dsimp only [F]
      rw [Real.log_one, mul_zero]
    rw [← hF1]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont1.tendsto
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    hlim0 hlim1
  rw [sub_self] at hftc
  have hsum : (∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre (m + 1)) * Real.log x) +
      ∫ x in (0 : ℝ)..1, aeval x B = 0 := by
    rw [← intervalIntegral.integral_add hint_log hint_B]
    exact hftc
  have hB_int : ∫ x in (0 : ℝ)..1, aeval x B =
      (-1 : ℝ) ^ (m + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    have hB_ae : ∫ x in (0 : ℝ)..1, aeval x B =
        ∫ x in (0 : ℝ)..1, (2 * (2 * (m : ℝ) + 3))⁻¹ *
          ((aeval (2 * x - 1) (legendre (m + 2)) - (-1 : ℝ) ^ (m + 2)) / x -
            (aeval (2 * x - 1) (legendre m) - (-1 : ℝ) ^ m) / x) := by
      refine intervalIntegral.integral_congr_ae (ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_)
      have hx0 := hx hmem
      have hevAB := congrArg (aeval x) hAB
      simp only [map_mul, aeval_X] at hevAB
      have hevA : aeval x A = (2 * (2 * (m : ℝ) + 3))⁻¹ *
          (aeval (2 * x - 1) (legendre (m + 2)) - aeval (2 * x - 1) (legendre m)) := by
        dsimp only [A, S]
        simp only [map_mul, aeval_C, map_inv₀, map_add, map_natCast, map_ofNat, map_sub,
          aeval_comp, aeval_X, map_one]
      have hB_eq : aeval x B = aeval x A / x := by
        rw [hevAB, mul_div_cancel_left₀ _ hx0]
      rw [hB_eq, hevA, mul_div_assoc]
      congr 1
      rw [← sub_div, pow_add (-1 : ℝ) m 2, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      congr 1
      ring
    rw [hB_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (m + 2))
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one m),
      integral_aeval_shifted_legendre_sub_div_zero_one (m + 2),
      integral_aeval_shifted_legendre_sub_div_zero_one m,
      harmonic_succ (m + 1), harmonic_succ m]
    push_cast
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add (-1 : ℝ) (m + 1) 2,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    field_simp [h2m3_r, hm1_r, hm2_r]
    ring
  have heq_neg : ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre (m + 1)) * Real.log x =
      -(∫ x in (0 : ℝ)..1, aeval x B) := eq_neg_of_add_eq_zero_left hsum
  rw [heq_neg, hB_int]
  push_cast
  rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ (-1 : ℝ) (m + 1)]
  ring

/-- **Blue's shifted Legendre logarithmic integral (1979)** stated with `1 ≤ n`. -/
theorem integral_aeval_shifted_legendre_mul_log_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log x =
      (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) :=
  integral_aeval_shifted_legendre_mul_log_of_pos hn

/-- Logarithmic integral on `0..1` for Mathlib's `ℤ[X]` `shiftedLegendre n` when `0 < n`:
`∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre n) * Real.log x = -1 / (n * (n + 1))`. -/
theorem integral_aeval_shiftedLegendre_mul_log_of_pos {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, (aeval x (shiftedLegendre n) : ℝ) * Real.log x =
      -1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hrew : (fun x : ℝ ↦ (aeval x (shiftedLegendre n) : ℝ) * Real.log x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ n * (aeval (2 * x - 1) (legendre n) * Real.log x) := by
    ext x
    rw [aeval_two_mul_sub_one_legendre_eq_shiftedLegendre, ← mul_assoc, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
  rw [hrew, intervalIntegral.integral_const_mul,
    integral_aeval_shifted_legendre_mul_log_of_pos hn, pow_succ]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
  field_simp
  linear_combination -hsign

/-- Logarithmic integral on `0..1` for Mathlib's `ℤ[X]` `shiftedLegendre n` when `1 ≤ n`. -/
theorem integral_aeval_shiftedLegendre_mul_log_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, (aeval x (shiftedLegendre n) : ℝ) * Real.log x =
      -1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
  integral_aeval_shiftedLegendre_mul_log_of_pos hn

/-- **Degree-zero sharpness of Blue's formula**: at `n = 0`, the shifted Legendre logarithmic
integral equals `-1`, which differs from the division-by-zero totalized value `0` of
`(-1) ^ (0 + 1) / (0 * (0 + 1))`. -/
theorem integral_aeval_shifted_legendre_zero_mul_log_ne_formula :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre 0) * Real.log x = -1 ∧
      ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre 0) * Real.log x ≠
        (-1 : ℝ) ^ (0 + 1) / (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1)) := by
  refine ⟨integral_aeval_shifted_legendre_zero_mul_log, ?_⟩
  rw [integral_aeval_shifted_legendre_zero_mul_log]
  norm_num

private lemma ae_zero_one_pos : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → 0 < x := by
  refine ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_
  rw [uIoc_of_le zero_le_one] at hmem
  exact hmem.1

/-- Classical `[-1, 1]` integral of `Real.log (1 + u)`:
`∫ u in (-1 : ℝ)..1, Real.log (1 + u) = 2 * Real.log 2 - 2`. -/
theorem integral_log_one_add_neg_one_one :
    ∫ u in (-1 : ℝ)..1, Real.log (1 + u) = 2 * Real.log 2 - 2 := by
  have hsub := intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ Real.log t) (1 : ℝ)
    (a := -1) (b := 1)
  rw [add_neg_cancel, show (1 : ℝ) + 1 = 2 by norm_num, integral_log] at hsub
  rw [hsub]
  simp [Real.log_zero]

/-- Degree-zero classical `[-1, 1]` Legendre logarithmic integral against `Real.log (1 + u)`. -/
theorem integral_aeval_legendre_zero_mul_log_one_add :
    ∫ u in (-1 : ℝ)..1, aeval u (legendre 0) * Real.log (1 + u) = 2 * Real.log 2 - 2 := by
  simpa [legendre_zero] using integral_log_one_add_neg_one_one

/-- **Classical `[-1, 1]` Legendre logarithmic integral** for `0 < n`:
`∫ u in (-1 : ℝ)..1, aeval u (legendre n) * Real.log (1 + u)` equals
`2 * (-1) ^ (n + 1) / (n * (n + 1))`. -/
theorem integral_aeval_legendre_mul_log_one_add_of_pos {n : ℕ} (hn : 0 < n) :
    ∫ u in (-1 : ℝ)..1, aeval u (legendre n) * Real.log (1 + u) =
      2 * (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hsub := intervalIntegral.mul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ aeval u (legendre n) * Real.log (1 + u)) (c := 2) (d := 1)
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
  rw [← hsub]
  have hae : ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log (1 + (2 * x - 1)) =
      ∫ x in (0 : ℝ)..1, (Real.log 2 * aeval (2 * x - 1) (legendre n) +
        aeval (2 * x - 1) (legendre n) * Real.log x) := by
    refine intervalIntegral.integral_congr_ae (ae_zero_one_pos.mono fun x hx hmem ↦ ?_)
    have hx_pos := hx hmem
    rw [show 1 + (2 * x - 1) = 2 * x by ring, Real.log_mul two_ne_zero hx_pos.ne']
    ring
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.log 2 * aeval (2 * x - 1) (legendre n)) volume 0 1 :=
    ((continuous_aeval_shifted_legendre n).const_mul (Real.log 2)).intervalIntegrable 0 1
  have hint2 := intervalIntegrable_aeval_shifted_legendre_mul_log n 0 1
  have horth : ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) = 0 := by
    have h0 := integral_aeval_shifted_legendre_mul_zero_one 0 n
    simpa [legendre_zero, hn.ne] using h0
  rw [hae, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, horth,
    mul_zero, zero_add, integral_aeval_shifted_legendre_mul_log_of_pos hn, mul_div_assoc]

/-- **Classical `[-1, 1]` Legendre logarithmic integral** stated with `1 ≤ n`. -/
theorem integral_aeval_legendre_mul_log_one_add_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (-1 : ℝ)..1, aeval u (legendre n) * Real.log (1 + u) =
      2 * (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) :=
  integral_aeval_legendre_mul_log_one_add_of_pos hn

end BlueLogarithmicIntegral

end Polynomial
