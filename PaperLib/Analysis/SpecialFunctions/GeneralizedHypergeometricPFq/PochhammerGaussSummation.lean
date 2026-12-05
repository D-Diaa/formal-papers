module

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PochhammerBounds
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Terminating
import PaperLib.Analysis.SpecificLimits.KummerRaabe
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Pochhammer Symbols, Generalized Hypergeometric Series, Gauss ODE, and Summation

Unified canonical API in `Analysis.ClassicalOrthogHypergeom` covering:
1. Rising Pochhammer symbols (`pochhammerRising`), recurrences, zero characterization, reflection,
   Euler reflection (`gamma_reflection_euler`, `gamma_reflection_euler_real`), and Legendre
   duplication.
2. Formal `${}_pF_q$` series (`hypergeomPFqSeries`) and bridges to `Hypergeometric.generalized`,
   `ordinaryHypergeometric`, `confluentHypergeometric`, `Complex.exp`, and `(1 - z) ^ (-a)`.
3. Complete four-regime convergence trichotomy (`hypergeomPFq_convergence_trichotomy`).
4. Generalized Euler-`ϑ` differential equation and derivatives for `${}_pF_q$`.
5. Gauss `${}_2F_1$` ODE, Pfaff/Euler transformations, Euler Beta integral, Chu–Vandermonde, and
   Gauss summation (`gauss2F1_ode_eulerIntegral_summation`).
6. Concrete numerical evaluations and non-vacuity witnesses.

All proofs rely solely on standard Lean axioms.
-/

open Finset Filter Metric Polynomial Topology
open scoped BigOperators Nat
open Hypergeometric (generalized generalizedCoeff NonResonantLower evalThetaOp
  hypergeometricPolyLeft hypergeometricPolyRight ascPochhammer_eval_ne_zero generalizedCoeff_def
  generalized_def generalizedCoeff_eq_mul_pow generalizedCoeff_neg_natCast_eq_zero_of_lt
  terminatingGeneralized_eq_generalized terminatingGeneralized_def
  ascPochhammer_eval_ne_zero_of_re_pos Gamma_add_nat_div_Gamma
  Gamma_add_nat_eq_ascPochhammer_mul_Gamma summable_one_add_nat_rpow_mul_pow
  norm_ascPochhammer_div_factorial_le gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
  generalized_eq_gamma_prod_mul_regularizedHGFun
  generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient hasSum_generalized_of_norm_lt_one
  analyticOnNhd_generalized_ball_of_le summable_generalizedCoeff_of_norm_lt_one)
open TauCeti (analyticOnNhd_ordinaryHypergeometric)
open MeasureTheory (Integrable volume ae_restrict_mem integral_congr_ae integral_const_mul
  integral_mono_ae integral_nonneg integral_Ioc_eq_integral_Ioo
  hasSum_integral_of_summable_integral_norm)

public section

namespace Analysis.ClassicalOrthogHypergeom

/-! ### 1. Rising Pochhammer Symbol and Gamma Identities -/

/-- The rising Pochhammer symbol `(a)_n = a (a + 1) ⋯ (a + n - 1)` in any semiring `R`. -/
noncomputable def pochhammerRising {R : Type*} [Semiring R] (a : R) (n : ℕ) : R :=
  (ascPochhammer R n).eval a

/-- Definitional bridge between `pochhammerRising` and `ascPochhammer`. -/
theorem pochhammerRising_def {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    pochhammerRising a n = (ascPochhammer R n).eval a := by rw [pochhammerRising]

@[simp] theorem pochhammerRising_zero {R : Type*} [Semiring R] (a : R) :
    pochhammerRising a 0 = 1 := by rw [pochhammerRising_def, ascPochhammer_zero, eval_one]

@[simp] theorem pochhammerRising_one {R : Type*} [Semiring R] (a : R) :
    pochhammerRising a 1 = a := by rw [pochhammerRising_def, ascPochhammer_one, eval_X]

/-- Right-shift recurrence `(a)_{n+1} = (a)_n (a + n)`. -/
theorem pochhammerRising_succ_right {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    pochhammerRising a (n + 1) = pochhammerRising a n * (a + (n : R)) := by
  rw [pochhammerRising_def, pochhammerRising_def, ascPochhammer_succ_eval]

/-- Left-shift recurrence `(a)_{n+1} = a (a + 1)_n`. -/
theorem pochhammerRising_succ_left {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    pochhammerRising a (n + 1) = a * pochhammerRising (a + 1) n := by
  induction n with | zero => simp | succ n ih => rw [pochhammerRising_succ_right, ih,
    pochhammerRising_succ_right, mul_assoc, Nat.cast_succ, add_comm (n : R) 1, ← add_assoc]

/-- Additive index composition `(a)_{m+n} = (a)_m (a + m)_n`. -/
theorem pochhammerRising_add {R : Type*} [Semiring R] (a : R) (m n : ℕ) :
    pochhammerRising a (m + n) = pochhammerRising a m * pochhammerRising (a + (m : R)) n := by
  induction n with | zero => simp | succ n ih => rw [← Nat.add_assoc,
    pochhammerRising_succ_right, ih, pochhammerRising_succ_right, mul_assoc, Nat.cast_add,
      add_assoc]

/-- Finite-product expansion `(a)_n = ∏_{k < n} (a + k)` in any commutative semiring. -/
theorem pochhammerRising_eq_prod {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    pochhammerRising a n = ∏ k ∈ range n, (a + (k : R)) := by
  induction n <;> simp_all [pochhammerRising_succ_right, prod_range_succ]

@[simp] theorem pochhammerRising_one_left {R : Type*} [Semiring R] (n : ℕ) :
    pochhammerRising (1 : R) n = (n ! : R) := by rw [pochhammerRising_def, ascPochhammer_eval_one]

/-- Evaluation at a natural number equals the ascending factorial. -/
theorem pochhammerRising_natCast {R : Type*} [Semiring R] (m n : ℕ) :
    pochhammerRising (m : R) n = (m.ascFactorial n : R) := by
  rw [pochhammerRising_def, ascPochhammer_nat_eq_natCast_ascFactorial]

/-- Evaluation at a negative integer equals `(-1)^n` times the falling factorial. -/
@[simp] theorem pochhammerRising_eval_neg_natCast {R : Type*} [Ring R] (m n : ℕ) :
    pochhammerRising (-(m : R)) n = (-1 : R) ^ n * (m.descFactorial n : R) := by
  rw [pochhammerRising_def]; exact Hypergeometric.ascPochhammer_eval_neg_nat_eq_descFactorial m n

/-- Vanishing of `(-m)_n` whenever `m < n`. -/
theorem pochhammerRising_neg_natCast_of_lt {R : Type*} [Ring R] {m n : ℕ} (h : m < n) :
    pochhammerRising (-(m : R)) n = 0 := by
  rw [pochhammerRising_def]; exact ascPochhammer_eval_neg_natCast_of_lt h

/-- Exact zero characterization `(a)_n = 0 ↔ ∃ k < n, a + k = 0` in an integral domain. -/
@[simp] theorem pochhammerRising_eq_zero_iff {R : Type*} [Ring R] [IsDomain R] (a : R) (n : ℕ) :
    pochhammerRising a n = 0 ↔ ∃ k < n, a + (k : R) = 0 := by
  rw [pochhammerRising_def, ascPochhammer_eval_eq_zero_iff]
  simp [eq_neg_iff_add_eq_zero, add_comm]

/-- Nonvanishing characterization for `(a)_n` in an integral domain. -/
theorem pochhammerRising_ne_zero_iff {R : Type*} [Ring R] [IsDomain R] (a : R) (n : ℕ) :
    pochhammerRising a n ≠ 0 ↔ ∀ k < n, a + (k : R) ≠ 0 := by simp

/-- Negative-argument product identity `(-a)_n = (-1)^n ∏_{k < n} (a - k)`. -/
theorem pochhammerRising_neg_eq_prod {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    pochhammerRising (-a) n = (-1 : R) ^ n * ∏ k ∈ range n, (a - (k : R)) := by
  rw [pochhammerRising_def, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_prod_range]

/-- Negative-argument reflection identity `(-a)_n = (-1)^n (a + 1 - n)_n`. -/
theorem pochhammerRising_neg_eq_reflect {R : Type*} [Ring R] (a : R) (n : ℕ) :
    pochhammerRising (-a) n = (-1 : R) ^ n * pochhammerRising (a - (n : R) + 1) n := by
  rw [pochhammerRising_def, pochhammerRising_def, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer]

/-- Complex Gamma ratio representation `(a)_n = Γ(a + n) / Γ(a)` when `a ∉ -ℕ`. -/
theorem pochhammerRising_eq_gamma_div (a : ℂ) (n : ℕ) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) :
    pochhammerRising a n = Complex.Gamma (a + (n : ℂ)) / Complex.Gamma a := by
  rw [pochhammerRising_def]; exact (Gamma_add_nat_div_Gamma a n ha).symm

/-- Euler's reflection formula `Γ(z) Γ(1 - z) = π / sin (π z)` on `ℂ`. -/
theorem gamma_reflection_euler (z : ℂ) :
    Complex.Gamma z * Complex.Gamma (1 - z) = Real.pi / Complex.sin (Real.pi * z) :=
  Complex.Gamma_mul_Gamma_one_sub z

/-- Euler's reflection formula `Γ(x) Γ(1 - x) = π / sin (π x)` on `ℝ`. -/
theorem gamma_reflection_euler_real (x : ℝ) :
    Real.Gamma x * Real.Gamma (1 - x) = Real.pi / Real.sin (Real.pi * x) :=
  Real.Gamma_mul_Gamma_one_sub x

/-- Negative-argument Pochhammer Gamma ratio `(-a)_n = (-1)^n Γ(a + 1) / Γ(a + 1 - n)`. -/
theorem pochhammerRising_neg_eq_gamma_div (a : ℂ) (n : ℕ)
    (ha : ∀ k : ℕ, a - (n : ℂ) + 1 ≠ -(k : ℂ)) : pochhammerRising (-a) n =
      (-1 : ℂ) ^ n * (Complex.Gamma (a + 1) / Complex.Gamma (a - (n : ℂ) + 1)) := by
  rw [pochhammerRising_neg_eq_reflect, pochhammerRising_eq_gamma_div _ n ha,
    show a - (n : ℂ) + 1 + (n : ℂ) = a + 1 by ring]

/-- Legendre duplication for Pochhammer symbols: `(a)_{2n} = 4^n (a/2)_n ((a+1)/2)_n`. -/
theorem pochhammerRising_two_mul {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    pochhammerRising a (2 * n) =
      (4 : K) ^ n * pochhammerRising (a / 2) n * pochhammerRising ((a + 1) / 2) n := by
  simp only [pochhammerRising_def]; exact Hypergeometric.ascPochhammer_two_mul_eq n a

/-- Legendre's duplication formula for `Complex.Gamma` solved for `Γ(2z)`. -/
theorem gamma_legendre_duplication_complex (z : ℂ) : Complex.Gamma (2 * z) =
    (2 : ℂ) ^ (2 * z - 1) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma z *
      Complex.Gamma (z + 1 / 2) := by
  have h2 : (2 : ℂ) ^ (1 - 2 * z) * (2 : ℂ) ^ (2 * z - 1) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num)]; simp
  rw [mul_assoc (_ / _), Complex.Gamma_mul_Gamma_add_half z, div_mul_eq_mul_div, eq_comm,
    div_eq_iff (by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne')]
  linear_combination Complex.Gamma (2 * z) * (Real.sqrt Real.pi : ℂ) * h2

/-- Legendre's duplication formula for `Real.Gamma` solved for `Γ(2x)`. -/
theorem gamma_legendre_duplication_real (x : ℝ) : Real.Gamma (2 * x) =
    (2 : ℝ) ^ (2 * x - 1) / Real.sqrt Real.pi * Real.Gamma x * Real.Gamma (x + 1 / 2) := by
  have h2 : (2 : ℝ) ^ (1 - 2 * x) * (2 : ℝ) ^ (2 * x - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  rw [mul_assoc (_ / _), Real.Gamma_mul_Gamma_add_half x, div_mul_eq_mul_div, eq_comm,
    div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linear_combination Real.Gamma (2 * x) * Real.sqrt Real.pi * h2

/-! ### 2. Generalized Hypergeometric Series `${}_pF_q$` and Canonical Bridges -/

/-- The formal power series of `${}_pF_q(a; b; z)$` as a `FormalMultilinearSeries ℂ ℂ ℂ`. -/
noncomputable def hypergeomPFqSeries {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ generalizedCoeff a b 1 n)

/-- Definitional expansion of `hypergeomPFqSeries`. -/
theorem hypergeomPFqSeries_def {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    hypergeomPFqSeries a b =
      FormalMultilinearSeries.ofScalars ℂ (fun n ↦ generalizedCoeff a b 1 n) := by
  rw [hypergeomPFqSeries]

/-- Evaluation of the `n`-th multilinear term of `hypergeomPFqSeries`. -/
theorem hypergeomPFqSeries_apply_eq {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) (n : ℕ) :
    hypergeomPFqSeries a b n (fun _ ↦ z) = generalizedCoeff a b z n := by
  rw [hypergeomPFqSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← generalizedCoeff_eq_mul_pow]

/-- Expansion of `Hypergeometric.generalizedCoeff` in terms of `pochhammerRising`. -/
theorem generalizedCoeff_eq_pochhammerRising {K : Type*} [Field K] {p q : ℕ} (a : Fin p → K)
    (b : Fin q → K) (z : K) (n : ℕ) : generalizedCoeff a b z n =
      ((∏ i : Fin p, pochhammerRising (a i) n) * z ^ n) /
        ((n ! : K) * ∏ j : Fin q, pochhammerRising (b j) n) := by
  simp only [generalizedCoeff_def, pochhammerRising_def]

/-- Series sum of `hypergeomPFqSeries` equals the `tsum` of generalized coefficients. -/
theorem hypergeomPFqSeries_sum_eq_tsum {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    (hypergeomPFqSeries a b).sum z = ∑' n : ℕ, generalizedCoeff a b z n := by
  simp only [FormalMultilinearSeries.sum, hypergeomPFqSeries_apply_eq]

/-- Canonical bridge: the sum of `hypergeomPFqSeries` equals `Hypergeometric.generalized`. -/
@[simp] theorem hypergeomPFqSeries_sum_eq_generalized {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (z : ℂ) : (hypergeomPFqSeries a b).sum z = generalized a b z := by
  rw [hypergeomPFqSeries_sum_eq_tsum, generalized_def]

/-- Evaluation at the origin: `(hypergeomPFqSeries a b).sum 0 = 1`. -/
theorem hypergeomPFqSeries_sum_zero {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    (hypergeomPFqSeries a b).sum 0 = 1 := by
  rw [hypergeomPFqSeries_sum_eq_generalized, Hypergeometric.generalized_zero]

/-- Exact series equivalence between `(2, 1)` `hypergeomPFqSeries` and
`ordinaryHypergeometricSeries`. -/
theorem hypergeomPFqSeries_two_one (a₀ a₁ b₀ : ℂ) :
    hypergeomPFqSeries ![a₀, a₁] ![b₀] = ordinaryHypergeometricSeries ℂ a₀ a₁ b₀ := by
  rw [hypergeomPFqSeries_def, ordinaryHypergeometricSeries]; congr 1; funext n
  simpa using generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient a₀ a₁ b₀ (1 : ℂ) n

/-- Pointwise `(2, 1)` bridge to `ordinaryHypergeometric`. -/
theorem hypergeomPFqSeries_sum_two_one (a₀ a₁ b₀ z : ℂ) :
    (hypergeomPFqSeries ![a₀, a₁] ![b₀]).sum z = ordinaryHypergeometric a₀ a₁ b₀ z := by
  rw [hypergeomPFqSeries_sum_eq_generalized,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Termwise `(1, 1)` bridge to `SpecialFunctions.confluentHypergeometricSeries`. -/
theorem hypergeomPFqSeries_one_one_apply_confluent (a₀ b₀ z : ℂ) (n : ℕ) :
    hypergeomPFqSeries ![a₀] ![b₀] n (fun _ ↦ z) =
      SpecialFunctions.confluentHypergeometricSeries ℂ a₀ b₀ n (fun _ ↦ z) := by
  rw [hypergeomPFqSeries_apply_eq, SpecialFunctions.confluentHypergeometricSeries_apply_eq,
    generalizedCoeff_def, smul_eq_mul, Fin.prod_univ_one, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  have hcoeff : SpecialFunctions.confluentHypergeometricCoefficient a₀ b₀ n =
      (n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval a₀ * ((ascPochhammer ℂ n).eval b₀)⁻¹ := rfl
  rw [hcoeff]; ring

/-- Pointwise `(1, 1)` bridge to `SpecialFunctions.confluentHypergeometric`. -/
theorem hypergeomPFqSeries_sum_one_one_confluent (a₀ b₀ z : ℂ) :
    (hypergeomPFqSeries ![a₀] ![b₀]).sum z =
      SpecialFunctions.confluentHypergeometric a₀ b₀ z := by
  rw [hypergeomPFqSeries_sum_eq_generalized,
    Hypergeometric.generalized_one_one_eq_confluentHypergeometric]

private lemma hasSum_one_sub_cpow_neg (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval a / (n ! : ℂ)) * z ^ n) ((1 - z) ^ (-a)) := by
  have hsm (n : ℕ) (x : ℂ) : (descPochhammer ℤ n).smeval x = (descPochhammer ℂ n).eval x := by
    induction n <;> simp_all [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X,
      smeval_natCast]
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (by
    simpa [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using (show (‖z‖₊ : ENNReal) < 1 by
      exact_mod_cast hz))
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div,
    ← Complex.cpow_neg] at hsum; refine hsum.congr_fun fun n ↦ ?_
  rw [Ring.choose_eq_smul, hsm, descPochhammer_eval_eq_ascPochhammer, smul_eq_mul, div_eq_inv_mul]
  congr 3; ring

/-- Elementary `(0, 0)` specialization: `${}_0F_0(; ; z) = \exp(z)` for all `z : ℂ`. -/
theorem hypergeomPFq_zero_zero_eq_exp (z : ℂ) :
    generalized (![] : Fin 0 → ℂ) (![] : Fin 0 → ℂ) z = Complex.exp z := by
  rw [generalized_eq_gamma_prod_mul_regularizedHGFun _ (fun j ↦ Fin.elim0 j) z]
  simp [Complex.regularizedHGFun_zero_zero]

/-- Binomial specialization: `${}_1F_0(a; ; z) = (1 - z)^{-a}` for `‖z‖ < 1`. -/
theorem hypergeomPFq_one_zero_eq_one_sub_cpow_neg (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    generalized ![a] (![] : Fin 0 → ℂ) z = (1 - z) ^ (-a) := by
  rw [generalized_def]; exact ((hasSum_one_sub_cpow_neg a hz).congr_fun fun n ↦ by
    simp [generalizedCoeff_def]; ring).tsum_eq

/-! ### 3. Complete Four-Regime Convergence Trichotomy for `${}_pF_q$` -/

private lemma nonneg_cast_norm (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using
    Complex.norm_real ((n : ℝ) + 1)

private lemma hasSum_generalized_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ) :
    HasSum (fun m : ℕ ↦ generalizedCoeff a b 1 m * z ^ m) (generalized a b z) := by
  rw [generalized_eq_gamma_prod_mul_regularizedHGFun a hb z]
  refine ((Complex.hasSum_regularizedHGFun (a := Multiset.ofList (List.ofFn a))
    (b := Multiset.ofList (List.ofFn b)) (by simpa using hpq) z).mul_left _).congr_fun fun m ↦ ?_
  rw [← generalizedCoeff_eq_mul_pow,
    ← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z m hb]; ring

private lemma analyticOnNhd_generalized_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) : AnalyticOnNhd ℂ (generalized a b) Set.univ := by
  let A := Multiset.ofList (List.ofFn a); let B := Multiset.ofList (List.ofFn b)
  have hcard : A.card ≤ B.card := by simpa [A, B] using hpq
  have hfps : HasFPowerSeriesOnBall (Complex.regularizedHGFun A B)
      (Complex.regularizedHGFunSeries A B) 0 ⊤ :=
    ⟨(Complex.radius_regularizedHGFunSeries_eq_top hcard).ge, ENNReal.zero_lt_top, fun {y} _ ↦ by
      simpa [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul, zero_add, mul_comm] using Complex.hasSum_regularizedHGFun hcard y⟩
  rw [show generalized a b =
      fun z ↦ (∏ j : Fin q, Complex.Gamma (b j)) * Complex.regularizedHGFun A B z from
    funext fun z ↦ generalized_eq_gamma_prod_mul_regularizedHGFun a hb z]
  exact (analyticOnNhd_const (v := ∏ j : Fin q, Complex.Gamma (b j))).mul
    (by simpa [Metric.eball_top] using hfps.analyticOnNhd)

/-- Terminating polynomial representation of `${}_pF_q$` when an upper parameter equals `-m`. -/
theorem hypergeomPFq_terminating_poly {p q m : ℕ} {a : Fin p → ℂ} (b : Fin q → ℂ)
    {i₀ : Fin p} (ha : a i₀ = -(m : ℂ)) :
    (∀ (z : ℂ) (n : ℕ), m < n → generalizedCoeff a b z n = 0) ∧
      (∀ z : ℂ, HasSum (generalizedCoeff a b z) (generalized a b z)) ∧
      AnalyticOnNhd ℂ (generalized a b) Set.univ ∧
      ∃ P : ℂ[X], P.natDegree ≤ m ∧ ∀ z : ℂ, generalized a b z = P.eval z := by
  let P : ℂ[X] := ∑ k ∈ range (m + 1), C (generalizedCoeff a b 1 k) * X ^ k
  have hsum_eq (z : ℂ) : generalized a b z =
      ∑ k ∈ range (m + 1), generalizedCoeff a b 1 k * z ^ k := by
    rw [← terminatingGeneralized_eq_generalized b z ha, terminatingGeneralized_def]
    exact sum_congr rfl fun k _ ↦ generalizedCoeff_eq_mul_pow a b z k
  refine ⟨fun z n hn ↦ generalizedCoeff_neg_natCast_eq_zero_of_lt b z ha hn,
    fun z ↦ by
      have h : HasSum (generalizedCoeff a b z) (∑ k ∈ range (m + 1), generalizedCoeff a b z k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ generalizedCoeff_neg_natCast_eq_zero_of_lt
          b z ha (by rw [mem_range, not_lt] at hk; omega)
      rwa [← terminatingGeneralized_def, terminatingGeneralized_eq_generalized b z ha] at h,
    fun z _ ↦ (Finset.analyticAt_sum (range (m + 1)) fun k _ ↦
      (analyticAt_const (v := generalizedCoeff a b 1 k)).mul
        (analyticAt_id.pow k)).congr (Eventually.of_forall fun w ↦ by simp [hsum_eq w]),
    ⟨P, (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
        (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hk; omega)),
      fun z ↦ by
        rw [hsum_eq z]; change _ = (evalRingHom z) P; rw [map_sum]
        exact sum_congr rfl fun k _ ↦ by simp⟩⟩

private lemma summable_norm_generalizedCoeff_of_lt_radius {p q : ℕ} (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : (‖z‖₊ : ENNReal) <
      (Complex.regularizedHGFunSeries (Multiset.ofList (List.ofFn a))
        (Multiset.ofList (List.ofFn b))).radius) :
    Summable (fun n ↦ ‖generalizedCoeff a b z n‖) := by
  refine (((Complex.regularizedHGFunSeries (Multiset.ofList (List.ofFn a))
    (Multiset.ofList (List.ofFn b))).summable_norm_apply (by
      simpa [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hz)).mul_left
    ‖∏ j : Fin q, Complex.Gamma (b j)‖).congr fun k ↦ ?_
  simp [← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb,
    Complex.regularizedHGFunSeries]; ring

/-- Absolute summability of `${}_pF_q$` on all of `ℂ` in the entire regime `p ≤ q`. -/
theorem hypergeomPFq_summable_norm_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) :=
  summable_norm_generalizedCoeff_of_lt_radius a (fun j n h ↦ hb j n (by linear_combination h))
    (by rw [Complex.radius_regularizedHGFunSeries_eq_top (by simpa using hpq)]
        exact ENNReal.coe_lt_top)

/-- Absolute summability of `${}_pF_q$` on the open unit disk `‖z‖ < 1` when `p = q + 1`. -/
theorem hypergeomPFq_summable_norm_of_eq_succ {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) :=
  summable_norm_generalizedCoeff_of_lt_radius a (fun j n h ↦ hb j n (by linear_combination h))
    ((show (‖z‖₊ : ENNReal) < 1 by exact_mod_cast hz).trans_le
      (Complex.radius_regularizedHGFunSeries_ge_one (by simpa using hpq)))

private lemma tendsto_div_natCast_zero (w : ℂ) : Tendsto (fun n : ℕ ↦ w / (n : ℂ)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [norm_div] using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma tendsto_norm_one_add_div_nat (w : ℂ) :
    Tendsto (fun n : ℕ ↦ ‖(1 : ℂ) + w / (n : ℂ)‖) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_div_natCast_zero w)).norm

private lemma tendsto_prod_one {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) : Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simpa [prod_insert ha] using (hf a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_nat_mul_norm_one_add_div_sub_one (w : ℂ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖(1 : ℂ) + w / (n : ℂ)‖ - 1)) atTop (𝓝 w.re) := by
  have hquot : Tendsto (fun n : ℕ ↦ (2 * w.re + ‖w‖ ^ 2 / (n : ℝ)) /
      (‖(1 : ℂ) + w / (n : ℂ)‖ + 1)) atTop (𝓝 ((2 * w.re + 0) / (1 + 1))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
      ((tendsto_norm_one_add_div_nat w).add tendsto_const_nhds) (by norm_num)
  rw [add_zero, show 2 * w.re / (1 + 1) = w.re by ring] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_eq_iff (by positivity : 0 < ‖(1 : ℂ) + w / (n : ℂ)‖ + 1).ne']
  have hsq : (n : ℝ) * (‖(1 : ℂ) + w / (n : ℂ)‖ ^ 2 - 1) = 2 * w.re + ‖w‖ ^ 2 / (n : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.div_natCast_re, Complex.div_natCast_im]; field_simp [Nat.cast_ne_zero.mpr hn]
    ring
  linear_combination -hsq

private lemma tendsto_nat_mul_prod_sub_one {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf1 : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1))
    (hfL : ∀ i ∈ s, Tendsto (fun n : ℕ ↦ (n : ℝ) * (f i n - 1)) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((∏ i ∈ s, f i n) - 1)) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    have hf1_s := fun i hi ↦ hf1 i (mem_insert_of_mem hi)
    have h1 := ((hfL a (mem_insert_self a s)).mul (tendsto_prod_one s hf1_s)).add
      (ih hf1_s fun i hi ↦ hfL i (mem_insert_of_mem hi))
    rw [mul_one, ← sum_insert ha] at h1; exact h1.congr fun n ↦ by rw [prod_insert ha]; ring

private lemma tendsto_prod_norm_one_add_div {m : ℕ} (v : Fin m → ℂ) :
    Tendsto (fun n : ℕ ↦ ∏ i : Fin m, ‖(1 : ℂ) + v i / (n : ℂ)‖) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((∏ i : Fin m, ‖(1 : ℂ) + v i / (n : ℂ)‖) - 1)) atTop
      (𝓝 (∑ i : Fin m, (v i).re)) :=
  ⟨tendsto_prod_one univ fun i _ ↦ tendsto_norm_one_add_div_nat (v i),
   tendsto_nat_mul_prod_sub_one univ (fun i n ↦ ‖(1 : ℂ) + v i / (n : ℂ)‖) (fun i ↦ (v i).re)
     (fun i _ ↦ tendsto_norm_one_add_div_nat (v i))
     (fun i _ ↦ tendsto_nat_mul_norm_one_add_div_sub_one (v i))⟩

private lemma norm_prod_add_natCast {m : ℕ} (v : Fin m → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (∏ i : Fin m, ‖v i + (n : ℂ)‖) = (n : ℝ) ^ m * ∏ i : Fin m, ‖(1 : ℂ) + v i / (n : ℂ)‖ := by
  have hfac (w : ℂ) : ‖w + (n : ℂ)‖ = (n : ℝ) * ‖(1 : ℂ) + w / (n : ℂ)‖ := by
    rw [show w + (n : ℂ) = (n : ℂ) * ((1 : ℂ) + w / (n : ℂ)) by
      field_simp [Nat.cast_ne_zero.mpr hn]; ring, norm_mul, Complex.norm_natCast]
  simp only [hfac, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

private lemma generalizedCoeff_ne_zero_of_ne_neg_nat {p q : ℕ}
    {a : Fin p → ℂ} (ha : ∀ i, ∀ n : ℕ, a i ≠ -(n : ℂ))
    {b : Fin q → ℂ} (hb : ∀ j, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    generalizedCoeff a b z n ≠ 0 := by
  rw [generalizedCoeff_def]; exact div_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦
    ascPochhammer_eval_ne_zero fun m _ h ↦ ha i m (by linear_combination h))
    (pow_ne_zero n hz)) (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    (prod_ne_zero_iff.mpr fun j _ ↦
      ascPochhammer_eval_ne_zero fun m _ h ↦ hb j m (by linear_combination h)))

private lemma tendsto_raabe_generalizedCoeff {p q : ℕ} (hpq : p = q + 1)
    {a : Fin p → ℂ} (ha : ∀ i, ∀ n : ℕ, a i ≠ -(n : ℂ))
    {b : Fin q → ℂ} (hb : ∀ j, ∀ n : ℕ, b j ≠ -(n : ℂ)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (‖generalizedCoeff a b 1 n‖ /
        ‖generalizedCoeff a b 1 (n + 1)‖ - 1))
      atTop (𝓝 (1 + ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re)) := by
  subst hpq; let N : ℕ → ℝ := fun n ↦ (1 + (n : ℝ)⁻¹) * ∏ j : Fin q, ‖(1 : ℂ) + b j / (n : ℂ)‖
  let D : ℕ → ℝ := fun n ↦ ∏ i : Fin (q + 1), ‖(1 : ℂ) + a i / (n : ℂ)‖
  have hD := tendsto_prod_norm_one_add_div a
  have hNL : Tendsto (fun n : ℕ ↦ (n : ℝ) * (N n - 1)) atTop (𝓝 (1 + ∑ j, (b j).re)) :=
    ((tendsto_prod_norm_one_add_div b).1.add (tendsto_prod_norm_one_add_div b).2).congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      dsimp only [N]; field_simp [Nat.cast_ne_zero.mpr hn]; ring)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop)).mul ((hNL.sub hD.2).div hD.1 one_ne_zero)
  rw [add_zero, one_mul, div_one, show (1 + ∑ j : Fin q, (b j).re) - ∑ i : Fin (q + 1),
      (a i).re = 1 + ((∑ j : Fin q, b j) - ∑ i : Fin (q + 1), a i).re by
    simp [Complex.sub_re, Complex.re_sum]; ring] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hD.1.eventually (lt_mem_nhds zero_lt_one)] with n hn hDn
  rw [← norm_div, ← inv_div (generalizedCoeff a b 1 (n + 1)),
    Hypergeometric.generalizedCoeff_succ_div_self a b 1 n
      (generalizedCoeff_ne_zero_of_ne_neg_nat ha hb one_ne_zero n)
      (by exact_mod_cast Nat.succ_ne_zero n) (fun j h ↦ hb j n (by linear_combination h)),
    norm_inv, mul_one, norm_div, norm_mul, norm_prod, norm_prod, nonneg_cast_norm,
    norm_prod_add_natCast a hn, norm_prod_add_natCast b hn, pow_succ, inv_div]
  dsimp only [N, D, Pi.div_apply, Function.comp_apply]
  generalize (∏ j : Fin q, ‖(1 : ℂ) + b j / (n : ℂ)‖) = Pb
  generalize (∏ i : Fin (q + 1), ‖(1 : ℂ) + a i / (n : ℂ)‖) = Pa at hDn ⊢
  field_simp [Nat.cast_ne_zero.mpr hn, hDn.ne']; ring

/-- Absolute summability of `${}_pF_q$` on `‖z‖ ≤ 1` when `p = q + 1` and `0 < (∑ b - ∑ a).re`. -/
theorem hypergeomPFq_summable_norm_closedBall_of_eq_succ {p q : ℕ} (hpq : p = q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ))
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) := by
  by_cases hterm : ∃ (i₀ : Fin p) (m : ℕ), a i₀ = -(m : ℂ)
  · rcases hterm with ⟨i₀, m, ha⟩
    exact summable_of_ne_finset_zero (s := range (m + 1)) fun k hk ↦ by
      rw [generalizedCoeff_neg_natCast_eq_zero_of_lt b z ha
        (by rw [mem_range, not_lt] at hk; omega), norm_zero]
  push Not at hterm; refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_of_tendsto_raabe (fun n ↦ norm_pos_iff.mpr
      (generalizedCoeff_ne_zero_of_ne_neg_nat hterm hb one_ne_zero n)) (by linarith)
      (tendsto_raabe_generalizedCoeff hpq hterm hb))
  rw [generalizedCoeff_eq_mul_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- Non-terminating divergence of `${}_{q+1}F_q$` outside the closed unit disk (`1 < ‖z‖`). -/
theorem hypergeomPFq_not_summable_of_eq_succ_of_one_lt_norm {p q : ℕ} (hpq : p = q + 1)
    {a : Fin p → ℂ} (ha : ∀ i : Fin p, ∀ n : ℕ, a i ≠ -(n : ℂ))
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : 1 < ‖z‖) :
    ¬ Summable (generalizedCoeff a b z) := by
  subst hpq; intro hs
  let A := Multiset.ofList (List.ofFn a); let B := Multiset.ofList (List.ofFn b)
  have hreg_sum : Summable (fun k ↦ Complex.regularizedHGFunCoeff A B k * z ^ k) :=
    (hs.mul_left (∏ j : Fin q, Complex.Gamma (b j))⁻¹).congr fun k ↦ by
      rw [← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k
        (fun j n h ↦ hb j n (by linear_combination h))]
      field_simp [prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero (hb j)]; ring
  have hle : (‖z‖₊ : ENNReal) ≤ 1 := (Complex.radius_regularizedHGFunSeries_eq_one (a := A)
    (b := B) (by simp [A, B]) fun u hu k ↦ by
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hu) with ⟨i, rfl⟩; exact ha i k) ▸
    FormalMultilinearSeries.le_radius_of_tendsto _ ((by
      simpa [Nat.cofinite_eq_atTop] using hreg_sum.tendsto_cofinite_zero.norm :
      Tendsto (fun k ↦ ‖Complex.regularizedHGFunCoeff A B k * z ^ k‖) atTop (𝓝 0)).congr
      fun k ↦ by simp [Complex.regularizedHGFunSeries])
  linarith [(by exact_mod_cast hle : ‖z‖ ≤ 1)]

private lemma not_summable_generalizedCoeff_of_gt {p q : ℕ} (hpq : q + 1 < p)
    {a : Fin p → ℂ} (ha : ∀ i, ∀ n : ℕ, a i ≠ -(n : ℂ))
    {b : Fin q → ℂ} (hb : ∀ j, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable (generalizedCoeff a b z) := by
  intro hs; have hc_ne := generalizedCoeff_ne_zero_of_ne_neg_nat ha hb hz
  have hratio_top : Tendsto (fun n : ℕ ↦ ‖generalizedCoeff a b z (n + 1)‖ /
      ‖generalizedCoeff a b z n‖) atTop atTop := by
    refine (Tendsto.atTop_mul_pos (norm_pos_iff.mpr hz)
      ((tendsto_pow_atTop (by omega : p - (q + 1) ≠ 0)).comp tendsto_natCast_atTop_atTop)
      (by simpa using ((tendsto_const_nhds (x := ‖z‖)).mul
        (tendsto_prod_norm_one_add_div a).1).div (((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul
          (tendsto_prod_norm_one_add_div b).1) (by norm_num))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [← norm_div, Hypergeometric.generalizedCoeff_succ_div_self a b z n (hc_ne n)
        (by exact_mod_cast Nat.succ_ne_zero n) (fun j h ↦ hb j n (by linear_combination h)),
      norm_div, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod_add_natCast a hn,
      norm_prod_add_natCast b hn, nonneg_cast_norm,
      show (n : ℝ) ^ p = (n : ℝ) ^ (p - (q + 1)) * (n : ℝ) ^ (q + 1) by
        rw [← pow_add, Nat.sub_add_cancel hpq.le], pow_succ]; field_simp [Nat.cast_ne_zero.mpr hn]
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hratio_top 1).exists_forall_of_atTop
  have hmono (k : ℕ) : ‖generalizedCoeff a b z N‖ ≤ ‖generalizedCoeff a b z (N + k)‖ := by
    induction k with | zero => simp | succ k ih =>
      exact ih.trans (by simpa [Nat.add_assoc] using (one_le_div (norm_pos_iff.mpr
        (hc_ne (N + k)))).mp (hN (N + k) (Nat.le_add_right N k)))
  exact (norm_pos_iff.mpr (hc_ne N)).not_ge (ge_of_tendsto'
    ((by simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero.norm :
      Tendsto (fun n ↦ ‖generalizedCoeff a b z n‖) atTop (𝓝 0)).comp
      ((tendsto_add_atTop_nat N).congr fun k ↦ add_comm k N)) hmono)

/-- **Complete four-regime convergence trichotomy for `${}_pF_q(a; b; z)$`**. -/
theorem hypergeomPFq_convergence_trichotomy {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) : (∀ (i₀ : Fin p) (m : ℕ), a i₀ = -(m : ℂ) →
      (∀ (z : ℂ) (n : ℕ), m < n → generalizedCoeff a b z n = 0) ∧
      (∀ z : ℂ, HasSum (generalizedCoeff a b z) (generalized a b z)) ∧
      AnalyticOnNhd ℂ (generalized a b) Set.univ ∧
      ∃ P : ℂ[X], P.natDegree ≤ m ∧ ∀ z : ℂ, generalized a b z = P.eval z) ∧
    (p ≤ q → (∀ z : ℂ, Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖)) ∧
      (∀ z : ℂ, HasSum (generalizedCoeff a b z) (generalized a b z)) ∧
      AnalyticOnNhd ℂ (generalized a b) Set.univ) ∧
    (p = q + 1 → ((∀ z : ℂ, ‖z‖ < 1 → Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) ∧
          HasSum (generalizedCoeff a b z) (generalized a b z)) ∧
        AnalyticOnNhd ℂ (generalized a b) (ball 0 1)) ∧
      (0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re → ∀ z : ℂ, ‖z‖ ≤ 1 →
        Summable (fun n : ℕ ↦ ‖generalizedCoeff a b z n‖) ∧
        HasSum (generalizedCoeff a b z) (generalized a b z)) ∧
      ((∀ i : Fin p, ∀ n : ℕ, a i ≠ -(n : ℂ)) →
        ∀ z : ℂ, 1 < ‖z‖ → ¬ Summable (generalizedCoeff a b z))) ∧
    (q + 1 < p → (∀ i : Fin p, ∀ n : ℕ, a i ≠ -(n : ℂ)) →
      ∀ z : ℂ, z ≠ 0 → ¬ Summable (generalizedCoeff a b z)) := by
  have hb' : NonResonantLower b := fun j n h ↦ hb j n (by linear_combination h)
  refine ⟨fun i₀ m ha ↦ hypergeomPFq_terminating_poly b ha,
    fun hpq ↦ ⟨fun z ↦ hypergeomPFq_summable_norm_of_le hpq a hb z,
      fun z ↦ (hasSum_generalized_of_le hpq a hb' z).congr_fun fun m ↦
        generalizedCoeff_eq_mul_pow a b z m, analyticOnNhd_generalized_of_le hpq a hb'⟩,
    fun hpq ↦ ⟨⟨fun z hz ↦ ⟨hypergeomPFq_summable_norm_of_eq_succ hpq a hb hz, by
        rw [generalized_def]
        exact (summable_generalizedCoeff_of_norm_lt_one (by omega) a hb' hz).hasSum⟩,
      analyticOnNhd_generalized_ball_of_le (by omega) a hb'⟩,
      fun hre z hz ↦ ⟨hypergeomPFq_summable_norm_closedBall_of_eq_succ hpq a hb hre hz, by
        rw [generalized_def]
        exact (hypergeomPFq_summable_norm_closedBall_of_eq_succ hpq a hb hre hz).of_norm.hasSum⟩,
      fun ha z hz ↦ hypergeomPFq_not_summable_of_eq_succ_of_one_lt_norm hpq ha hb hz⟩,
    fun hpq ha z hz ↦ not_summable_generalizedCoeff_of_gt hpq ha hb hz⟩

/-! ### 4. Generalized Euler-`ϑ` Differential Equation and Derivatives for `${}_pF_q$` -/

private lemma nonResonantLower_of {q : ℕ} {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) : NonResonantLower b :=
  fun j n h ↦ hb j n (by linear_combination h)

private lemma nonResonantLower_succ {q : ℕ} {b : Fin q → ℂ} (hb : NonResonantLower b) :
    NonResonantLower (fun j ↦ b j + 1) := fun j m ↦ by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb j (m + 1)

private lemma evalThetaOp_comp_const_mul (P : ℂ[X]) (R : ℂ) {g : ℂ → ℂ} {u : ℂ}
    (hg : AnalyticAt ℂ g (R * u)) :
    evalThetaOp P (fun w ↦ g (R * w)) u = evalThetaOp P g (R * u) := by
  have hiter (k : ℕ) : ∀ {v : ℂ}, AnalyticAt ℂ g (R * v) →
      Hypergeometric.iterEulerThetaOp k (fun w ↦ g (R * w)) v =
        Hypergeometric.iterEulerThetaOp k g (R * v) := by
    induction k with | zero => intro _ _; simp | succ k ih =>
      intro v hv; rw [Hypergeometric.iterEulerThetaOp_succ, Hypergeometric.iterEulerThetaOp_succ]
      have hev : Hypergeometric.iterEulerThetaOp k (fun w ↦ g (R * w)) =ᶠ[𝓝 v]
          fun w ↦ Hypergeometric.iterEulerThetaOp k g (R * w) := by
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
          hv.eventually_analyticAt] with w hw using ih hw
      have hcomp : HasDerivAt (fun w ↦ Hypergeometric.iterEulerThetaOp k g (R * w))
          (deriv (Hypergeometric.iterEulerThetaOp k g) (R * v) * R) v := HasDerivAt.comp v
        (Hypergeometric.analyticAt_iterEulerThetaOp k hv).differentiableAt.hasDerivAt
        (by simpa using (hasDerivAt_id v).const_mul R)
      rw [Hypergeometric.eulerThetaOp_congr_of_eventuallyEq hev,
        Hypergeometric.eulerThetaOp_apply, Hypergeometric.eulerThetaOp_apply, hcomp.deriv]; ring
  rw [Hypergeometric.evalThetaOp_def, Hypergeometric.evalThetaOp_def, Polynomial.sum_def,
    Polynomial.sum_def]; exact sum_congr rfl fun k _ ↦ by rw [hiter k hg]

private lemma hasSum_evalThetaOp_pow_series_ball {R : ℝ} (hR : 0 < R) (P : ℂ[X])
    {c : ℕ → ℂ} {g : ℂ → ℂ} (hg : ∀ w, ‖w‖ < R → HasSum (fun m : ℕ ↦ c m * w ^ m) (g w))
    (hga : ∀ w, ‖w‖ < R → AnalyticAt ℂ g w) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun m : ℕ ↦ P.eval (m : ℂ) * c m * z ^ m) (evalThetaOp P g z) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'; have hscaled : ∀ u : ℂ, ‖u‖ < 1 →
      HasSum (fun m : ℕ ↦ (c m * (R : ℂ) ^ m) * u ^ m) (g ((R : ℂ) * u)) := fun u hu ↦
    (hg ((R : ℂ) * u) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact (mul_lt_mul_of_pos_left hu hR).trans_eq (mul_one R))).congr_fun fun m ↦ by
        rw [mul_pow]; ring
  have hsum := Hypergeometric.hasSum_evalThetaOp_pow_series P hscaled (show ‖z / (R : ℂ)‖ < 1 by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; exact (div_lt_one hR).mpr hz)
  have hRz : (R : ℂ) * (z / (R : ℂ)) = z := mul_div_cancel₀ z hRc
  rw [evalThetaOp_comp_const_mul P (R : ℂ) (by rw [hRz]; exact hga z hz), hRz] at hsum
  refine hsum.congr_fun fun m ↦ ?_; rw [div_pow]; field_simp [pow_ne_zero m hRc]

private lemma hypergeomPFq_eulerTheta_ode_of_ball {p q : ℕ} {R : ℝ} (hR : 0 < R)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hsum : ∀ w, ‖w‖ < R → HasSum (fun m ↦ generalizedCoeff a b 1 m * w ^ m) (generalized a b w))
    (han : ∀ w, ‖w‖ < R → AnalyticAt ℂ (generalized a b) w) {z : ℂ} (hz : ‖z‖ < R) :
    evalThetaOp (X * hypergeometricPolyRight b) (generalized a b) z =
      z * evalThetaOp (hypergeometricPolyLeft a) (generalized a b) z := by
  let P := X * hypergeometricPolyRight b
  have hLHS : HasSum (fun m : ℕ ↦ P.eval ((m + 1 : ℕ) : ℂ) * generalizedCoeff a b 1 (m + 1) *
      z ^ (m + 1)) (evalThetaOp P (generalized a b) z) := by
    simpa [P, sum_range_one] using (hasSum_nat_add_iff' (f := fun k : ℕ ↦
      P.eval (k : ℂ) * generalizedCoeff a b 1 k * z ^ k) 1).mpr
      (hasSum_evalThetaOp_pow_series_ball hR P hsum han hz)
  refine hLHS.unique (((hasSum_evalThetaOp_pow_series_ball hR
    (hypergeometricPolyLeft a) hsum han hz).mul_left z).congr_fun fun m ↦ ?_)
  have hstep := Hypergeometric.mul_generalizedCoeff_succ a b 1 m
    (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero)
    (fun j ↦ ascPochhammer_eval_ne_zero fun k _ ↦ hb j k)
  simp only [P, eval_mul, eval_X, Hypergeometric.eval_hypergeometricPolyRight,
    Hypergeometric.eval_hypergeometricPolyLeft, Nat.cast_succ]
  simp_rw [show ∀ u : ℂ, (m : ℂ) + 1 + (u - 1) = u + (m : ℂ) from fun u ↦ by ring,
    show ∀ u : ℂ, (m : ℂ) + u = u + (m : ℂ) from fun u ↦ add_comm _ _]
  rw [add_comm (1 : ℂ) (m : ℂ), hstep, mul_one, pow_succ]; ring

/-- **Generalized `${}_pF_q$` Euler-`ϑ` differential equation in the entire regime `p ≤ q`**. -/
theorem hypergeomPFq_eulerTheta_ode_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) (z : ℂ) :
    evalThetaOp (X * hypergeometricPolyRight b) (generalized a b) z =
      z * evalThetaOp (hypergeometricPolyLeft a) (generalized a b) z :=
  hypergeomPFq_eulerTheta_ode_of_ball (by positivity : 0 < ‖z‖ + 1) a (nonResonantLower_of hb)
    (fun w _ ↦ hasSum_generalized_of_le hpq a (nonResonantLower_of hb) w)
    (fun w _ ↦ analyticOnNhd_generalized_of_le hpq a (nonResonantLower_of hb) w trivial)
    (by linarith)

/-- **Generalized `${}_{q+1}F_q$` Euler-`ϑ` differential equation on `Metric.ball 0 1`**. -/
theorem hypergeomPFq_eulerTheta_ode_of_eq_succ {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    evalThetaOp (X * hypergeometricPolyRight b) (generalized a b) z =
      z * evalThetaOp (hypergeometricPolyLeft a) (generalized a b) z :=
  hypergeomPFq_eulerTheta_ode_of_ball one_pos a (nonResonantLower_of hb)
    (fun w hw ↦ hasSum_generalized_of_norm_lt_one (by omega) a (nonResonantLower_of hb) hw)
    (fun w hw ↦ analyticOnNhd_generalized_ball_of_le (by omega) a (nonResonantLower_of hb) w
      (by simpa [mem_ball, dist_zero_right] using hw)) hz

/-- **Generalized `${}_pF_q$` Euler-`ϑ` ODE in the terminating polynomial regime**. -/
theorem hypergeomPFq_eulerTheta_ode_terminating {p q m : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {i₀ : Fin p} (ha : a i₀ = -(m : ℂ)) (z : ℂ) :
    evalThetaOp (X * hypergeometricPolyRight b) (generalized a b) z =
      z * evalThetaOp (hypergeometricPolyLeft a) (generalized a b) z := by
  have hterm := hypergeomPFq_terminating_poly b ha
  exact hypergeomPFq_eulerTheta_ode_of_ball (by positivity : 0 < ‖z‖ + 1) a
    (nonResonantLower_of hb) (fun w _ ↦ (hterm.2.1 w).congr_fun fun k ↦
      (generalizedCoeff_eq_mul_pow a b w k).symm) (fun w _ ↦ hterm.2.2.1 w trivial) (by linarith)

/-- Bridge to `Hypergeometric.hypergeometricDiffOp` on `Metric.ball 0 1`. -/
theorem hypergeomPFq_diffOp_eq_zero_of_eq_succ {q : ℕ} (a : Fin (q + 1) → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    Hypergeometric.hypergeometricDiffOp a (Fin.cons (1 : ℂ) b) (generalized a b) z = 0 := by
  rw [Hypergeometric.hypergeometricDiffOp_apply,
    show hypergeometricPolyRight (Fin.cons (1 : ℂ) b) = X * hypergeometricPolyRight b by
      simp [Hypergeometric.hypergeometricPolyRight_def, Fin.prod_univ_succ],
    hypergeomPFq_eulerTheta_ode_of_eq_succ rfl a hb hz, sub_self]

private lemma hypergeomPFq_deriv_of_ball {p q : ℕ} {R : ℝ} (hR : 0 < R) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hsum : ∀ w, ‖w‖ < R → HasSum (fun m ↦ generalizedCoeff a b 1 m * w ^ m) (generalized a b w))
    (han : ∀ w, ‖w‖ < R → AnalyticAt ℂ (generalized a b) w)
    (hsum_shift : ∀ w, ‖w‖ < R → HasSum (fun m ↦ generalizedCoeff (fun i ↦ a i + 1)
      (fun j ↦ b j + 1) 1 m * w ^ m) (generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) w))
    (han_shift : AnalyticAt ℂ (generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1)) 0)
    {z : ℂ} (hz : ‖z‖ < R) : deriv (generalized a b) z = ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
      generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) z := by
  have hne (w : ℂ) (hw : ‖w‖ < R) (hw0 : w ≠ 0) : deriv (generalized a b) w =
      ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) w := by
    have hθ := hasSum_evalThetaOp_pow_series_ball hR X hsum han hw
    rw [Hypergeometric.evalThetaOp_X, Hypergeometric.eulerThetaOp_apply] at hθ
    have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * generalizedCoeff a b 1 (k + 1) *
        w ^ (k + 1)) (w * deriv (generalized a b) w) := by
      simpa [sum_range_one] using (hasSum_nat_add_iff' (f := fun m : ℕ ↦
        (X : ℂ[X]).eval (m : ℂ) * generalizedCoeff a b 1 m * w ^ m) 1).mpr hθ
    refine mul_left_cancel₀ hw0 (hshift.unique (((hsum_shift w hw).mul_left
      ((∏ i : Fin p, a i) / ∏ j : Fin q, b j)).mul_left w |>.congr_fun fun k ↦ ?_))
    have hps {m : ℕ} (v : Fin m → ℂ) : (∏ i, (ascPochhammer ℂ (k + 1)).eval (v i)) =
        (∏ i, v i) * ∏ i, (ascPochhammer ℂ k).eval (v i + 1) := by
      rw [← prod_mul_distrib]; simp only [← pochhammerRising_def, pochhammerRising_succ_left]
    simp only [generalizedCoeff_def, one_pow, mul_one, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]; rw [hps a, hps b]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k), prod_ne_zero_iff.mpr (fun j _ ↦ by
      simpa using hb j 0), prod_ne_zero_iff.mpr (fun j _ ↦
      ascPochhammer_eval_ne_zero fun m _ ↦ nonResonantLower_succ hb j m),
      Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  by_cases hz0 : z = 0
  · subst hz0
    refine tendsto_nhds_unique ((han 0 (by simpa using hR)).deriv.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (((continuousAt_const.mul han_shift.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hR), self_mem_nhdsWithin] with w hw hw0
    exact (hne w (by simpa [mem_ball] using hw) hw0).symm
  · exact hne z hz hz0

/-- Explicit derivative formula for `${}_pF_q$` on all of `ℂ` when `p ≤ q`. -/
theorem hypergeomPFq_deriv_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) (z : ℂ) :
    deriv (generalized a b) z = ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
      generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) z :=
  hypergeomPFq_deriv_of_ball (by positivity : 0 < ‖z‖ + 1) a (nonResonantLower_of hb)
    (fun w _ ↦ hasSum_generalized_of_le hpq a (nonResonantLower_of hb) w)
    (fun w _ ↦ analyticOnNhd_generalized_of_le hpq a (nonResonantLower_of hb) w trivial)
    (fun w _ ↦ hasSum_generalized_of_le hpq _ (nonResonantLower_succ (nonResonantLower_of hb)) w)
    (analyticOnNhd_generalized_of_le hpq _ (nonResonantLower_succ (nonResonantLower_of hb)) 0
      trivial) (by linarith)

/-- Explicit derivative formula for `${}_{q+1}F_q$` on `Metric.ball 0 1`. -/
theorem hypergeomPFq_deriv_of_eq_succ {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : ∀ j : Fin q, ∀ n : ℕ, b j ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (generalized a b) z = ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
      generalized (fun i ↦ a i + 1) (fun j ↦ b j + 1) z :=
  hypergeomPFq_deriv_of_ball one_pos a (nonResonantLower_of hb)
    (fun w hw ↦ hasSum_generalized_of_norm_lt_one (by omega) a (nonResonantLower_of hb) hw)
    (fun w hw ↦ analyticOnNhd_generalized_ball_of_le (by omega) a (nonResonantLower_of hb) w
      (by simpa [mem_ball, dist_zero_right] using hw))
    (fun w hw ↦ hasSum_generalized_of_norm_lt_one (by omega) _
      (nonResonantLower_succ (nonResonantLower_of hb)) hw)
    (analyticOnNhd_generalized_ball_of_le (by omega) _
      (nonResonantLower_succ (nonResonantLower_of hb)) 0 (by simp)) hz

/-! ### 5. Gauss `${}_2F_1$` ODE, Pfaff/Euler Transformations, Beta Integral,
Chu–Vandermonde, and Gauss Summation -/

private lemma sub_one_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : w - 1 ≠ 0 := fun h ↦
  hw.ne (by rw [sub_eq_zero.mp h, norm_one])

private lemma ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w ≠ -(n : ℂ) := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith

private lemma ordinaryHypergeometric_symm_local {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸]
    [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (a b c : 𝕂) (x : 𝔸) :
    ordinaryHypergeometric a b c x = ordinaryHypergeometric b a c x := by
  simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

/-- Initial derivative of Gauss's `${}_2F_1$` at the origin: `deriv (₂F₁ a b c) 0 = a * b / c`. -/
theorem gauss2F1_deriv_zero (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    deriv (ordinaryHypergeometric a b c) 0 = a * b / c := by
  have h := hypergeomPFq_deriv_of_eq_succ rfl ![a, b] (b := ![c])
    (fun j n ↦ by fin_cases j; exact hc n) (z := 0) (by norm_num)
  rw [show generalized ![a, b] ![c] = ordinaryHypergeometric a b c from
    funext (Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric a b c),
    Fin.prod_univ_two, Fin.prod_univ_one] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Hypergeometric.generalized_zero, mul_one] using h

/-- **Gauss's second-order hypergeometric ODE** on `Metric.ball (0 : ℂ) 1` when `c ∉ -ℕ`. -/
theorem gauss2F1_ode (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * (1 - z) * deriv^[2] (ordinaryHypergeometric a b c) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
      a * b * ordinaryHypergeometric a b c z = 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply] using
    TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b c
      (fun k h ↦ hc k (by linear_combination h)) hz

/-- **Pole-free Chu–Vandermonde identity** in any commutative ring `R`. -/
theorem chu_vandermonde_commRing {R : Type*} [CommRing R] (n : ℕ) (b c : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        pochhammerRising b k * pochhammerRising (c + (k : R)) (n - k) =
      pochhammerRising (c - b) n := by
  rw [pochhammerRising_def, ← TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer n b c]
  exact sum_congr rfl fun k _ ↦ by simp only [pochhammerRising_def]; ring

/-- **Algebraic Chu–Vandermonde identity** over any characteristic-zero field `K`. -/
theorem chu_vandermonde_field {K : Type*} [Field K] [CharZero K] (n : ℕ) (b : K) {c : K}
    (hc : ∀ k < n, c + (k : K) ≠ 0) :
    ∑ k ∈ range (n + 1), (pochhammerRising (-(n : K)) k * pochhammerRising b k) /
        ((k ! : K) * pochhammerRising c k) =
      pochhammerRising (c - b) n / pochhammerRising c n := by
  rw [eq_div_iff ((pochhammerRising_ne_zero_iff c n).mpr hc), Finset.sum_mul,
    ← chu_vandermonde_commRing n b c]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show pochhammerRising c n = pochhammerRising c k * pochhammerRising (c + (k : K)) (n - k)
      by rw [← pochhammerRising_add, Nat.add_sub_of_le hkn], pochhammerRising_eval_neg_natCast]
  field_simp [(pochhammerRising_ne_zero_iff c k).mpr fun j hj ↦ hc j (lt_of_lt_of_le hj hkn),
    Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  rw [← (by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k ▸
    mul_comm (n.choose k) (k !) : (n.choose k : K) * (k ! : K) = (n.descFactorial k : K))]; ring

/-- **Analytic Chu–Vandermonde identity** for `ordinaryHypergeometric` at `z = 1` over `ℂ`. -/
theorem chu_vandermonde_complex (n : ℕ) (b : ℂ) {c : ℂ} (hc : ∀ k < n, c + (k : ℂ) ≠ 0) :
    HasSum (ordinaryHypergeometricCoefficient (-(n : ℂ)) b c)
        (pochhammerRising (c - b) n / pochhammerRising c n) ∧
      ordinaryHypergeometric (-(n : ℂ)) b c 1 =
        pochhammerRising (c - b) n / pochhammerRising c n := by
  have hfin : (∑ k ∈ range (n + 1), ordinaryHypergeometricCoefficient (-(n : ℂ)) b c k) =
      pochhammerRising (c - b) n / pochhammerRising c n := by
    rw [← chu_vandermonde_field n b hc]; exact sum_congr rfl fun k _ ↦ by
      simp only [ordinaryHypergeometricCoefficient, pochhammerRising_def]; ring
  refine ⟨hfin ▸ hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt
        (show n < k by rw [mem_range, not_lt] at hk; omega)],
    by rw [Hypergeometric.ordinaryHypergeometric_neg_nat]; simpa using hfin⟩

private lemma exists_poly_bound_ascPochhammer_div (v c : ℂ) : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ k : ℕ,
    ‖(ascPochhammer ℂ k).eval v / (ascPochhammer ℂ k).eval c‖ ≤ C * (1 + (k : ℝ)) ^ M := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-c.re); have hcK : 0 < (c + (K : ℂ)).re := by simp; linarith
  let f : ℕ → ℝ := fun k ↦ ‖(ascPochhammer ℂ k).eval v / (ascPochhammer ℂ k).eval c‖; let C : ℝ :=
    max (f K * max ((c + (K : ℂ)).re)⁻¹ 1) ((range (K + 1)).sup' nonempty_range_add_one f)
  have hC : 0 ≤ C :=
    (by positivity : 0 ≤ f K * max ((c + (K : ℂ)).re)⁻¹ 1).trans (le_max_left _ _)
  refine ⟨C, 1 + ‖v + (K : ℂ)‖, hC, by positivity, fun k ↦ ?_⟩
  by_cases hk : k ≤ K
  · exact ((le_sup' f (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow
            (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)) hC)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp hk).le
    have hbd := Hypergeometric.norm_ascPochhammer_add_natCast_div_le hcK (v + (K : ℂ)) 0 m
    simp only [Nat.cast_zero, add_zero] at hbd; change f (K + m) ≤ _
    rw [show f (K + m) = f K * ‖(ascPochhammer ℂ m).eval (v + (K : ℂ)) /
        (ascPochhammer ℂ m).eval (c + (K : ℂ))‖ by
      simp only [f, ← pochhammerRising_def, pochhammerRising_add, ← norm_mul]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans (by
      rw [← mul_assoc]; exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity)) (by positivity) hC)

private lemma ordinaryHypergeometric_pfaff_small (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1 / 2) : ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have hz1 : ‖z‖ < 1 := hz.trans (by norm_num); have hzm1 := sub_one_ne_zero_of_norm_lt_one hz1
  have h1mz : 1 - z ≠ 0 := fun h ↦ hzm1 (by linear_combination -h)
  let g : ℕ × ℕ → ℂ := fun p ↦ ordinaryHypergeometricCoefficient a (c - b) c p.1 *
    (-1 : ℂ) ^ p.1 * ((ascPochhammer ℂ p.2).eval (a + (p.1 : ℂ)) / (p.2 ! : ℂ)) * z ^ (p.1 + p.2)
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ := ⟨fun x ↦ (x.2.1, x.1 - x.2.1),
    fun p ↦ ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩, fun ⟨_, ⟨_, _⟩⟩ ↦ Sigma.ext (by dsimp; omega)
    ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl), fun ⟨k, j⟩ ↦ Prod.ext rfl (by dsimp; omega)⟩
  have he (n : ℕ) (k : Fin (n + 1)) : e ⟨n, k⟩ = (k.1, n - k.1) := rfl
  have hg_eq (n k : ℕ) (hkn : k ≤ n) : g (k, n - k) = (n.choose k : ℂ) * (-1 : ℂ) ^ k *
      ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
      ((ascPochhammer ℂ n).eval a / (n ! : ℂ)) * z ^ n := by
    dsimp only [g, ordinaryHypergeometricCoefficient]; rw [Nat.add_sub_of_le hkn,
      show (ascPochhammer ℂ n).eval a = (ascPochhammer ℂ k).eval a *
        (ascPochhammer ℂ (n - k)).eval (a + (k : ℂ)) by
          simp only [← pochhammerRising_def, ← pochhammerRising_add, Nat.add_sub_of_le hkn]]
    field_simp [ascPochhammer_eval_ne_zero fun j _ h ↦ hc j (by linear_combination h),
      Nat.cast_ne_zero.2 n.factorial_ne_zero, Nat.cast_ne_zero.2 k.factorial_ne_zero,
      Nat.cast_ne_zero.2 (n - k).factorial_ne_zero]
    rw [← (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn :
      (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ))]; ring
  have hsum_ge : Summable (fun x : Σ n : ℕ, Fin (n + 1) ↦ ‖g (e x)‖) := by
    obtain ⟨C, M, hC, hM, hbd⟩ := exists_poly_bound_ascPochhammer_div (c - b) c
    have hterm (n : ℕ) (k : Fin (n + 1)) : ‖g (e ⟨n, k⟩)‖ ≤
        (n.choose k.1 : ℝ) * (C * (1 + (n : ℝ)) ^ (M + ‖a‖) * ‖z‖ ^ n) := by
      rw [he, hg_eq n k.1 (Nat.lt_succ_iff.mp k.2)]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast,
        norm_div ((ascPochhammer ℂ n).eval a)]
      have hm := (mul_le_mul ((hbd k.1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (y := 1 + (n : ℝ)) (by positivity)
          (by exact_mod_cast Nat.add_le_add_left (Nat.lt_succ_iff.mp k.2) 1) hM) hC))
        (norm_ascPochhammer_div_factorial_le a n) (by positivity)
        (by positivity)).trans_eq (by rw [mul_assoc, ← Real.rpow_add (by positivity)])
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg z) n)
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦
      (hasSum_fintype _).summable, by
      simp only [tsum_fintype]
      refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦
        (sum_le_sum fun k _ ↦ hterm n k).trans_eq (by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ)),
            show (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n by
              exact_mod_cast Nat.sum_range_choose n,
            Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]; ring))
        ((summable_one_add_nat_rpow_mul_pow (M + ‖a‖) (ρ := ((2 * ‖z‖ : ℝ) : ℂ))
          (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)).mul_left C)⟩
  have hLHS : (∑' p : ℕ × ℕ, g p) = ordinaryHypergeometric a b c z := by
    rw [← e.tsum_eq g, hsum_ge.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable),
      ordinaryHypergeometric_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]; simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k, n - k)), smul_eq_mul]
    trans ∑ k ∈ range (n + 1), ((ascPochhammer ℂ n).eval a * z ^ n / (n ! : ℂ)) *
        ((pochhammerRising (-(n : ℂ)) k * pochhammerRising (c - b) k) /
          ((k ! : ℂ) * pochhammerRising c k))
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [hg_eq n k (Nat.lt_succ_iff.mp (mem_range.mp hk)), pochhammerRising_eval_neg_natCast,
        Nat.descFactorial_eq_factorial_mul_choose]; simp only [pochhammerRising_def]; push_cast
      field_simp [Nat.cast_ne_zero.2 k.factorial_ne_zero, Nat.cast_ne_zero.2 n.factorial_ne_zero,
        ascPochhammer_eval_ne_zero fun j _ h ↦ hc j (by linear_combination h)]
    rw [← Finset.mul_sum, chu_vandermonde_field n (c - b) (fun j _ h ↦ hc j
      (by linear_combination h)), show c - (c - b) = b by ring]
    simp only [pochhammerRising_def]; ring
  have hsg : Summable g := (e.summable_iff (f := g)).mp hsum_ge.of_norm
  rw [← hLHS, hsg.tsum_prod' (fun _ ↦ hsg.comp_injective fun x y h ↦ (Prod.mk.inj h).2),
    ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  have hinner : (∑' j : ℕ, g (k, j)) = ordinaryHypergeometricCoefficient a (c - b) c k *
      (-1 : ℂ) ^ k * z ^ k * (1 - z) ^ (-(a + (k : ℂ))) :=
    (((hasSum_one_sub_cpow_neg (a + (k : ℂ)) hz1).mul_left (ordinaryHypergeometricCoefficient a
      (c - b) c k * (-1 : ℂ) ^ k * z ^ k)).congr_fun fun j ↦ by
      dsimp only [g]; rw [pow_add]; ring).tsum_eq
  rw [hinner, smul_eq_mul, neg_add, Complex.cpow_add _ _ h1mz, show z / (z - 1) = (-1 : ℂ) * z *
    (1 - z)⁻¹ by field_simp [hzm1, h1mz]; ring, mul_pow, mul_pow]
  simp only [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]; ring

/-- **Complex Pfaff transformation**: for `c ∉ -ℕ`, `‖z‖ < 1`, and `‖z / (z - 1)‖ < 1`. -/
theorem gauss2F1_pfaff_transform_complex (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) : ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have hre_iff (w : ℂ) (hw : ‖w‖ < 1) : ‖w / (w - 1)‖ < 1 ↔ w.re < 1 / 2 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_one_ne_zero_of_norm_lt_one hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hRHS_an : AnalyticOnNhd ℂ
      (fun w ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)))
      (ball (0 : ℂ) 1 ∩ {w : ℂ | w.re < 1 / 2}) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw.1
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (Or.inl (by simp; linarith [(Complex.re_le_norm w).trans_lt hw1]))).mul
      (AnalyticAt.comp (g := ordinaryHypergeometric a (c - b) c) (f := fun u : ℂ ↦ u / (u - 1))
        (analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) a (c - b) c _
          (by simpa [mem_ball, dist_zero_right] using (hre_iff w hw1).mpr hw.2))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const)
          (sub_one_ne_zero_of_norm_lt_one hw1)))
  have hev : ordinaryHypergeometric a b c =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact ordinaryHypergeometric_pfaff_small a b hc (by simpa [mem_ball] using hw)
  exact ((analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) a b c).mono
    Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hRHS_an ((convex_ball (0 : ℂ)
      1).inter (convex_halfSpace_lt Complex.reCLM.isLinear (1 / 2))).isPreconnected (by simp) hev
    ⟨by simpa [mem_ball, dist_zero_right] using hz, (hre_iff z hz).mp hz'⟩

/-- **Complex Euler transformation**: for `c ∉ -ℕ` and `‖z‖ < 1`. -/
theorem gauss2F1_euler_transform_complex (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1) : ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z := by
  have hRHS_an : AnalyticOnNhd ℂ
      (fun w ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c w)
      (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (Or.inl (by simp; linarith [(Complex.re_le_norm w).trans_lt hw1]))).mul
      (analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) (c - a) (c - b) c w hw)
  have hev : ordinaryHypergeometric a b c =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw1 : ‖w‖ < 1 := (by simpa [mem_ball] using hw : ‖w‖ < 1 / 2).trans (by norm_num)
    have hwm1 := sub_one_ne_zero_of_norm_lt_one hw1
    have h1mw : 1 - w ≠ 0 := fun h ↦ hwm1 (by linear_combination -h)
    have hfrac : ‖w / (w - 1)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hwm1)]
      have h := norm_sub_norm_le (1 : ℂ) w; rw [norm_one, norm_sub_rev] at h
      linarith [show ‖w‖ < 1 / 2 by simpa [mem_ball] using hw]
    have hinv : (w / (w - 1)) / (w / (w - 1) - 1) = w := by field_simp [hwm1]; ring
    rw [gauss2F1_pfaff_transform_complex a b hc hw1 hfrac,
      ordinaryHypergeometric_symm_local a (c - b) c,
      gauss2F1_pfaff_transform_complex (c - b) a hc hfrac (by rwa [hinv]), hinv,
      show 1 - w / (w - 1) = (1 - w)⁻¹ by field_simp [hwm1, h1mw]; ring,
      Complex.inv_cpow (1 - w) (-(c - b)) (fun h ↦ by
        have hre : 0 < (1 - w).re := by simp; linarith [(Complex.re_le_norm w).trans_lt hw1]
        linarith [(Complex.arg_eq_pi_iff.mp h).1]), ← Complex.cpow_neg, neg_neg,
      ordinaryHypergeometric_symm_local (c - b) (c - a) c, ← mul_assoc,
      ← Complex.cpow_add _ _ h1mw, show -a + (c - b) = c - a - b by ring]
  exact (analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) a b c).eqOn_of_preconnected_of_eventuallyEq
    hRHS_an (convex_ball (0 : ℂ) 1).isPreconnected (by simp) hev (by simpa [mem_ball] using hz)

private lemma ordinaryHypergeometric_ofReal (a b c x : ℝ) (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hx_eb : x ∈ eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    simpa [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using (show (‖x‖₊ : ENNReal) < 1 by
      exact_mod_cast (by simpa [Real.norm_eq_abs] using hx : ‖x‖ < 1)).trans_le
      (TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝕂 := ℝ) (𝔸 := ℝ) a b c)
  have hs : HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n)
      (ordinaryHypergeometric a b c x) := by
    simpa [ordinaryHypergeometric, ordinaryHypergeometricSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (ordinaryHypergeometricSeries ℝ a b c).hasSum hx_eb
  rw [ordinaryHypergeometric_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)]
  refine ((Complex.ofRealCLM.hasSum hs).congr_fun fun n ↦ ?_).tsum_eq.symm
  have hpoch (u : ℝ) : (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (u : ℂ) := by
    simp only [← pochhammerRising_def, pochhammerRising_eq_prod, Complex.ofReal_prod,
      Complex.ofReal_add, Complex.ofReal_natCast]
  change ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n * (x : ℂ) ^ n =
    Complex.ofRealCLM (ordinaryHypergeometricCoefficient a b c n * x ^ n)
  simp [ordinaryHypergeometricCoefficient, hpoch]

/-- **Real Pfaff transformation**: for `c ∉ -ℕ` and `-1 < x < 1/2`. -/
theorem gauss2F1_pfaff_transform_real (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ))
    {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1 / 2) : ordinaryHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  have hx : |x| < 1 := abs_lt.mpr ⟨hx₁, by linarith⟩; have hfrac : |x / (x - 1)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr (by linarith)), abs_of_neg (by linarith : x - 1 < 0),
      abs_lt]; exact ⟨by linarith, by linarith⟩
  apply Complex.ofReal_injective
  rw [ordinaryHypergeometric_ofReal a b c x hx, gauss2F1_pfaff_transform_complex (a : ℂ) (b : ℂ)
      (fun n h ↦ hc n (Complex.ofReal_injective (by simpa using h))) (z := (x : ℂ))
      (by simpa [Complex.norm_real] using hx)
      (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real]
          exact hfrac),
    Complex.ofReal_mul, ordinaryHypergeometric_ofReal a (c - b) c (x / (x - 1)) hfrac,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by simp,
    Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x)]; push_cast; rfl

/-- **Real Euler transformation**: for `c ∉ -ℕ` and `|x| < 1`. -/
theorem gauss2F1_euler_transform_real (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ))
    (hx : |x| < 1) : ordinaryHypergeometric a b c x =
      (1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x := by
  apply Complex.ofReal_injective
  rw [ordinaryHypergeometric_ofReal a b c x hx, gauss2F1_euler_transform_complex (a : ℂ) (b : ℂ)
      (fun n h ↦ hc n (Complex.ofReal_injective (by simpa using h))) (z := (x : ℂ))
      (by simpa [Complex.norm_real] using hx), Complex.ofReal_mul,
    ordinaryHypergeometric_ofReal (c - a) (c - b) c x hx, ← Complex.ofReal_sub,
    Complex.ofReal_cpow (by linarith [(abs_lt.mp hx).2] : 0 ≤ 1 - x)]; simp

/-- **Complex Euler Beta integral representation** of `₂F₁(a, b; c; z)` on `0..1`. -/
theorem gauss2F1_euler_integral_complex {a b c z : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re)
    (hz : ‖z‖ < 1) : ordinaryHypergeometric a b c z =
      Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
  have hcb : 0 < (c - b).re := Complex.sub_re c b ▸ sub_pos.mpr hbc; have hc_pos := hb.trans hbc
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F (n : ℕ) (t : ℝ) : ℂ := (((ascPochhammer ℂ n).eval a / (n ! : ℂ)) * z ^ n) *
    ((t : ℂ) ^ (b + (n : ℂ) - 1) * (1 - (t : ℂ)) ^ (c - b - 1))
  have hF_int (n : ℕ) : Integrable (F n) μ := ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    zero_le_one).mp (Complex.betaIntegral_convergent (by
      simp; linarith [Nat.cast_nonneg (α := ℝ) n]) hcb)).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    have hcoeff : Summable (fun n : ℕ ↦ ‖((ascPochhammer ℂ n).eval a / (n ! : ℂ)) * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_ascPochhammer_div_factorial_le a n)
          (pow_nonneg (norm_nonneg _) _)) (summable_one_add_nat_rpow_mul_pow ‖a‖ hz)
    have hbase := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hb hcb)).norm
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hcoeff.mul_right (∫ t, ‖(t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1)‖ ∂μ))
    rw [← integral_const_mul]; refine integral_mono_ae (hF_int n).norm (hbase.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [F]; simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hrpow : t ^ (b + (n : ℂ) - 1).re ≤ t ^ (b - 1).re :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by simp)
    gcongr
  have hterm := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hRHS_eq : (∫ t, ∑' n : ℕ, F n t ∂μ) = ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hz
    exact (((hasSum_one_sub_cpow_neg a htz).mul_left ((t : ℂ) ^ (b - 1) *
      ((1 - t : ℝ) : ℂ) ^ (c - b - 1))).congr_fun fun n ↦ by
        dsimp only [F]
        have htpow : (t : ℂ) ^ (b + (n : ℂ) - 1) = (t : ℂ) ^ (b - 1) * (t : ℂ) ^ n := by
          rw [show b + (n : ℂ) - 1 = (b - 1) + (n : ℂ) by ring,
            Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), Complex.cpow_natCast]
        rw [Complex.ofReal_sub, Complex.ofReal_one, htpow, mul_pow]; ring).tsum_eq
  rw [hRHS_eq] at hterm; rw [ordinaryHypergeometric_eq_tsum]; refine ((hterm.mul_left
    (Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)))).congr_fun fun n ↦ ?_).tsum_eq
  rw [show ∫ t, F n t ∂μ = (((ascPochhammer ℂ n).eval a / (n ! : ℂ)) * z ^ n) *
        Complex.betaIntegral (b + n) (c - b) from by
      dsimp only [F]; rw [integral_const_mul, Complex.betaIntegral,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo],
    Complex.betaIntegral_eq_Gamma_mul_div (b + n) (c - b)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]) hcb,
    show b + (n : ℂ) + (c - b) = c + (n : ℂ) by ring,
    Gamma_add_nat_eq_ascPochhammer_mul_Gamma b n
      (fun k _ h ↦ ne_neg_nat_of_re_pos hb k (by linear_combination h)),
    Gamma_add_nat_eq_ascPochhammer_mul_Gamma c n
      (fun k _ h ↦ ne_neg_nat_of_re_pos hc_pos k (by linear_combination h))]
  simp only [smul_eq_mul]; field_simp [Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hb),
    Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hcb), Complex.Gamma_ne_zero
      (ne_neg_nat_of_re_pos hc_pos), ascPochhammer_eval_ne_zero_of_re_pos hc_pos n,
    Nat.cast_ne_zero.2 n.factorial_ne_zero]

/-- **Real Euler Beta integral representation** of `₂F₁(a, b; c; x)` on `0..1`. -/
theorem gauss2F1_euler_integral_real (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : |x| < 1) : ordinaryHypergeometric a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  apply Complex.ofReal_injective
  rw [ordinaryHypergeometric_ofReal a b c x hx, gauss2F1_euler_integral_complex
      (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ)) (z := (x : ℂ)) (by simpa using hb)
      (by simpa using hbc) (by simpa [Complex.norm_real] using hx), Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_sub, Complex.Gamma_ofReal, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1 - t),
    Complex.ofReal_cpow (by nlinarith [ht.1, ht.2, (abs_lt.mp hx).2] : 0 ≤ 1 - x * t),
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, mul_comm (t : ℂ) (x : ℂ)]

private lemma tendsto_nat_mul_log_one_add_div (w : ℂ) :
    Tendsto (fun k : ℕ ↦ ((k : ℂ) + w - 1 / 2) * Complex.log (1 + w / (k : ℂ))) atTop (𝓝 w) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℂ) * Complex.log (1 + w / (k : ℂ))) atTop (𝓝 w) := by
    by_cases hw : w = 0
    · subst hw; simp
    · have hmul := ((hasDerivAt_iff_tendsto_slope_zero.mp (by
        simpa using Complex.hasDerivAt_log (by simp : (1 : ℂ) ∈ Complex.slitPlane))).comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_natCast_zero w, by
          filter_upwards [eventually_ne_atTop 0] with k hk
          exact div_ne_zero hw (Nat.cast_ne_zero.mpr hk)⟩)).const_mul w
      rw [mul_one] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      simp only [Function.comp_apply, smul_eq_mul, Complex.log_one, sub_zero]
      field_simp [hw, Nat.cast_ne_zero.mpr hk]
  have h2 : Tendsto (fun k : ℕ ↦ (w - 1 / 2) * Complex.log (1 + w / (k : ℂ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℂ) + w / (k : ℂ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_div_natCast_zero w)
    simpa [Complex.log_one] using ((Complex.hasDerivAt_log
      (by simp : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto.comp h0).const_mul (w - 1 / 2)
  simpa using (h1.add h2).congr fun k ↦ by ring

private lemma tendsto_gamma_ratio_four (α β γ δ : ℂ) (hsum : α + β = γ + δ) :
    Tendsto (fun k : ℕ ↦ Complex.Gamma ((k : ℂ) + α) * Complex.Gamma ((k : ℂ) + β) /
        (Complex.Gamma ((k : ℂ) + γ) * Complex.Gamma ((k : ℂ) + δ))) atTop (𝓝 1) := by
  let S : ℂ → ℂ := fun s ↦ (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ)
  have hre_pos (w : ℂ) : ∀ᶠ k : ℕ in atTop, 0 < ((k : ℂ) + w).re := by
    filter_upwards [eventually_gt_atTop (Nat.ceil (max 0 (-w.re)))] with k hk
    simp; linarith [Nat.lt_of_ceil_lt hk, le_max_right (0 : ℝ) (-w.re)]
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_logGamma_sub_stirling_le (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
  have herr (w : ℂ) : Tendsto (fun k : ℕ ↦ TauCeti.logGamma ((k : ℂ) + w) - S ((k : ℂ) + w))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_atTop_mono (fun k ↦ by simpa using Complex.re_le_norm ((k : ℂ) + w))
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := w.re)))))
    filter_upwards [hre_pos w] with k hre
    exact hC _ (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)])
      (fun h ↦ by rw [h, Complex.zero_re] at hre; exact hre.false)
  have hmain : Tendsto (fun k : ℕ ↦
      S ((k : ℂ) + α) + S ((k : ℂ) + β) - S ((k : ℂ) + γ) - S ((k : ℂ) + δ)) atTop (𝓝 0) := by
    have hcomb := ((tendsto_nat_mul_log_one_add_div α).add
      (tendsto_nat_mul_log_one_add_div β)).sub ((tendsto_nat_mul_log_one_add_div γ).add
        (tendsto_nat_mul_log_one_add_div δ)); rw [hsum, sub_self] at hcomb; refine hcomb.congr' ?_
    filter_upwards [hre_pos α, hre_pos β, hre_pos γ, hre_pos δ, eventually_gt_atTop 0]
      with k hα hβ hγ hδ hk
    have hlog (w : ℂ) (hw : 0 < ((k : ℂ) + w).re) :
        Complex.log ((k : ℂ) + w) = Complex.log (k : ℂ) + Complex.log (1 + w / (k : ℂ)) := by
      have h1 : (k : ℂ) + w = ((k : ℝ) : ℂ) * (1 + w / (k : ℂ)) := by
        rw [Complex.ofReal_natCast]; field_simp [Nat.cast_ne_zero.mpr hk.ne']
      rw [h1, Complex.log_ofReal_mul (Nat.cast_pos.mpr hk) (fun h ↦ by
        rw [h, mul_zero] at h1; rw [h1] at hw; simp at hw),
        Complex.ofReal_log (Nat.cast_pos.mpr hk).le, Complex.ofReal_natCast]
    dsimp only [S]; rw [hlog α hα, hlog β hβ, hlog γ hγ, hlog δ hδ]
    linear_combination (1 - Complex.log (k : ℂ)) * hsum
  have hexp : Tendsto (fun k : ℕ ↦ Complex.exp (TauCeti.logGamma ((k : ℂ) + α) +
      TauCeti.logGamma ((k : ℂ) + β) - TauCeti.logGamma ((k : ℂ) + γ) -
      TauCeti.logGamma ((k : ℂ) + δ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.exp_zero, add_zero, sub_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((((((herr α).add (herr β)).sub (herr γ)).sub (herr δ)).add hmain).congr fun k ↦ by ring)
  refine hexp.congr' ?_
  filter_upwards [hre_pos α, hre_pos β, hre_pos γ, hre_pos δ] with k hα hβ hγ hδ
  simp only [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, TauCeti.exp_logGamma (Or.inl hα),
    TauCeti.exp_logGamma (Or.inl hβ), TauCeti.exp_logGamma (Or.inl hγ),
    TauCeti.exp_logGamma (Or.inl hδ)]; ring

private lemma summable_norm_ordinaryHypergeometricCoefficient_complex {a b c : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hcab : 0 < (c - a - b).re) :
    Summable (fun n ↦ ‖ordinaryHypergeometricCoefficient a b c n‖) :=
  (hypergeomPFq_summable_norm_closedBall_of_eq_succ rfl ![a, b] (b := ![c])
    (fun j n ↦ by fin_cases j; exact hc n) (by simpa [Fin.sum_univ_one, Fin.sum_univ_two,
      sub_sub] using hcab) (z := 1) (by simp)).congr fun n ↦ by
    rw [generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, one_pow, mul_one]

private lemma tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero_complex {a b c : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hcab : 0 < (c - a - b).re) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1))
      atTop (𝓝 0) := by
  by_cases hab : (∃ k : ℕ, a = -(k : ℂ)) ∨ ∃ k : ℕ, b = -(k : ℂ)
  · rcases hab with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact tendsto_atTop_of_eventually_const (i₀ := k)
      fun n hn ↦ by simp [ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) (show k < n + 1 by omega)]
  push Not at hab; suffices hnorm : Tendsto (fun m : ℕ ↦
      ((m : ℝ) + 1) * ‖ordinaryHypergeometricCoefficient a b c m‖) atTop (𝓝 0) by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hnorm.comp (tendsto_add_atTop_nat 1)))
    rw [norm_mul, nonneg_cast_norm]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
      (norm_nonneg _)
  have ha' (i : Fin 2) (n : ℕ) : (![a, b] : Fin 2 → ℂ) i ≠ -(n : ℂ) := by
    fin_cases i; exacts [hab.1 n, hab.2 n]
  have hb' (j : Fin 1) (n : ℕ) : (![c] : Fin 1 → ℂ) j ≠ -(n : ℂ) := by fin_cases j; exact hc n
  obtain ⟨N, hN⟩ := ((tendsto_raabe_generalizedCoeff rfl ha' hb').eventually (lt_mem_nhds (by
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← sub_sub]; linarith : 1 < 1 + ((∑ j : Fin 1,
        (![c] : Fin 1 → ℂ) j) - ∑ i : Fin 2, (![a, b] : Fin 2 → ℂ) i).re))).exists_forall_of_atTop
  let v : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * ‖ordinaryHypergeometricCoefficient a b c m‖
  have hv_anti : Antitone (fun k ↦ v (N + k)) := antitone_nat_of_succ_le fun k ↦ by
    have hpos : 0 < ‖ordinaryHypergeometricCoefficient a b c (N + k + 1)‖ := norm_pos_iff.mpr (by
      simpa [generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient] using
        generalizedCoeff_ne_zero_of_ne_neg_nat ha' hb' one_ne_zero (N + k + 1))
    have h1 := mul_lt_mul_of_pos_right (by
      simpa only [generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, one_pow, mul_one]
        using hN (N + k) (Nat.le_add_right N k)) hpos
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at h1
    dsimp only [v]; rw [← Nat.add_assoc]; push_cast at h1 ⊢; linarith
  have hv_bdd : BddBelow (Set.range (fun k ↦ v (N + k))) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hL_zero : (⨅ k, v (N + k)) = 0 := by
    by_contra hne; have hL_pos := lt_of_le_of_ne (le_ciInf fun _ ↦ by positivity) (Ne.symm hne)
    have hsum_inv : Summable (fun k : ℕ ↦ (⨅ j, v (N + j)) * (((N + k : ℕ) : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1)]
        simpa [v, mul_comm] using ciInf_le hv_bdd k)
        ((summable_norm_ordinaryHypergeometricCoefficient_complex hc hcab).comp_injective
          (add_right_injective N))
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
      simpa using (summable_nat_add_iff N).mp ((hsum_inv.mul_left (⨅ j, v (N + j))⁻¹).congr
        fun k ↦ by simp [hL_pos.ne', add_comm N k])))
  exact (tendsto_add_atTop_iff_nat N).mp ((hL_zero ▸ tendsto_atTop_ciInf hv_anti hv_bdd).congr
    fun k ↦ by simp [v, add_comm N k])

private lemma tsum_ordinaryHypergeometricCoefficient_step_complex {a b c : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hcab : 0 < (c - a - b).re) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      (c - a) * (c - b) / (c * (c - a - b)) *
        ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (c + 1) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 (n : ℕ) : c + 1 ≠ -(n : ℂ) := fun h ↦ hc (n + 1) (by push_cast; linear_combination h)
  have hs0 := (summable_norm_ordinaryHypergeometricCoefficient_complex hc hcab).of_norm
  have hs1 := (summable_norm_ordinaryHypergeometricCoefficient_complex (a := a) (b := b) hc1
    (by simp at hcab ⊢; linarith)).of_norm
  let w : ℕ → ℂ := Nat.rec 0 fun m _ ↦
    c * (((m : ℂ) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1))
  have htele (n : ℕ) : w n - w (n + 1) =
      c * (c - a - b) * ordinaryHypergeometricCoefficient a b c n -
        (c - a) * (c - b) * ordinaryHypergeometricCoefficient a b (c + 1) n := by
    cases n with
    | zero => simp [w, ordinaryHypergeometricCoefficient]; field_simp [hc0]; ring
    | succ m =>
      have hcm1_ne : c + (m + 1 : ℕ) ≠ 0 := fun h ↦ hc (m + 1) (by linear_combination h)
      change w (m + 1) - w (m + 2) = _; dsimp only [w, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) b,
        show (ascPochhammer ℂ (m + 2)).eval c = c * (ascPochhammer ℂ (m + 1)).eval (c + 1) by
          simp only [← pochhammerRising_def, pochhammerRising_succ_left],
        Nat.factorial_succ (m + 1), (eq_div_iff hcm1_ne).mpr (ascPochhammer_eval_succ (m + 1)
          c).symm]; push_cast at hcm1_ne ⊢
      field_simp [hc0, ascPochhammer_eval_ne_zero fun j _ h ↦ hc1 j
          (eq_neg_of_add_eq_zero_left h), Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero,
        (by exact_mod_cast (show m + 2 ≠ 0 by omega) : ((m : ℂ) + 1 + 1) ≠ 0), hcm1_ne]; ring
  have hdiff := tendsto_nhds_unique (((hs0.hasSum.mul_left (c * (c - a - b))).sub
    (hs1.hasSum.mul_left ((c - a) * (c - b)))).congr_fun htele).tendsto_sum_nat (by
      simp only [sum_range_sub', show w 0 = 0 from rfl, zero_sub]
      simpa using ((tendsto_add_atTop_iff_nat 1).mp (by
        simpa using (tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero_complex
          hc hcab).const_mul c)).neg)
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc0
    (fun h ↦ by rw [h, Complex.zero_re] at hcab; exact hcab.false))]; linear_combination hdiff

/-- **Gauss's summation theorem at `z = 1`**: when `c ∉ -ℕ` and `0 < (c - a - b).re`. -/
theorem gauss2F1_summation_one (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hcab : 0 < (c - a - b).re) : HasSum (ordinaryHypergeometricCoefficient a b c)
        (Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b))) ∧
      (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) = Complex.Gamma c *
        Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  have hs := (summable_norm_ordinaryHypergeometricCoefficient_complex hc hcab).of_norm
  suffices htsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) from ⟨htsum ▸ hs.hasSum, htsum⟩
  set F : ℂ → ℂ := fun γ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b γ n
  have hiter (k : ℕ) : F c = ((ascPochhammer ℂ k).eval (c - a) *
      (ascPochhammer ℂ k).eval (c - b)) / ((ascPochhammer ℂ k).eval c *
      (ascPochhammer ℂ k).eval (c - a - b)) * F (c + (k : ℂ)) := by
    induction k with | zero => simp | succ k ih =>
      have hstep := tsum_ordinaryHypergeometricCoefficient_step_complex (a := a) (b := b)
        (c := c + (k : ℂ)) (fun n h ↦ hc (k + n) (by push_cast; linear_combination h))
        (by simp at hcab ⊢; linarith [Nat.cast_nonneg (α := ℝ) k])
      change F (c + (k : ℂ)) = _ * F (c + (k : ℂ) + 1) at hstep
      rw [show c + (k : ℂ) - a - b = c - a - b + (k : ℂ) by ring, show c + (k : ℂ) - a =
          c - a + (k : ℂ) by ring, show c + (k : ℂ) - b = c - b + (k : ℂ) by ring] at hstep
      rw [ih, hstep, Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      field_simp [show c + (k : ℂ) ≠ 0 from fun h ↦ hc k (by linear_combination h),
        (by simpa using ne_neg_nat_of_re_pos (w := c - a - b + (k : ℂ)) (by
          rw [Complex.add_re, Complex.natCast_re]
          exact add_pos_of_pos_of_nonneg hcab (Nat.cast_nonneg k)) 0),
        ascPochhammer_eval_ne_zero fun j _ h ↦ hc j (by linear_combination h),
        ascPochhammer_eval_ne_zero_of_re_pos hcab k]
  have hF_lim : Tendsto (fun k : ℕ ↦ F (c + (k : ℂ))) atTop (𝓝 1) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (-c.re); have hcK' : 0 < (c + (K : ℂ)).re := by simp; linarith
    have hmaj := summable_norm_ordinaryHypergeometricCoefficient_complex (a := a) (b := b)
      (c := c + (K : ℂ)) (ne_neg_nat_of_re_pos hcK')
      (by simp at hcab ⊢; linarith [Nat.cast_nonneg (α := ℝ) K])
    refine (tendsto_add_atTop_iff_nat K).mp ?_
    have hdom : Tendsto (fun m : ℕ ↦ ∑' n : ℕ,
        ordinaryHypergeometricCoefficient a b (c + ((m + K : ℕ) : ℂ)) n) atTop (𝓝 1) := by
      rw [← show (∑' n : ℕ, if n = 0 then (1 : ℂ) else 0) = 1 by simp]
      refine tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · cases n with | zero => simp [ordinaryHypergeometricCoefficient] | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]; have hdiv : Tendsto (fun m : ℕ ↦
              ‖(ascPochhammer ℂ (n + 1)).eval (c + ((m + K : ℕ) : ℂ))‖) atTop atTop := by
            refine tendsto_atTop_mono (fun m ↦ ?_)
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c.re + K)))
            have hcK : 0 < c.re + (K : ℝ) := by simpa using hcK'
            have hlb : (m : ℝ) + (c.re + K) ≤ (c + ((m + K : ℕ) : ℂ)).re * (n ! : ℝ) := by
              simp; nlinarith [(by exact_mod_cast n.factorial_pos : (1 : ℝ) ≤ (n ! : ℝ)), hcK,
                Nat.cast_nonneg (α := ℝ) m]
            exact hlb.trans (Hypergeometric.le_norm_ascPochhammer
              (by simp; linarith [hcK, Nat.cast_nonneg (α := ℝ) m]) (Nat.succ_pos n))
          simpa only [ordinaryHypergeometricCoefficient, mul_zero] using
            (tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_inv_atTop_zero.comp hdiv).congr
              fun m ↦ (norm_inv _).symm)).const_mul (((n + 1)! : ℂ)⁻¹ *
                (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b)
      · simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv]
        gcongr; · exact norm_pos_iff.mpr (ascPochhammer_eval_ne_zero_of_re_pos hcK' n)
        simp only [← pochhammerRising_def, pochhammerRising_eq_prod, norm_prod]; gcongr with j _
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp; nlinarith [show 0 < c.re + (K : ℝ) by simpa using hcK',
          Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    exact hdom
  have hratio_lim : Tendsto (fun k : ℕ ↦ ((ascPochhammer ℂ k).eval (c - a) *
      (ascPochhammer ℂ k).eval (c - b)) / ((ascPochhammer ℂ k).eval c *
      (ascPochhammer ℂ k).eval (c - a - b))) atTop (𝓝 (Complex.Gamma c *
      Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
    by_cases hca : ∃ j : ℕ, c - a = -(j : ℂ)
    · obtain ⟨j, hj⟩ := hca; rw [hj, Complex.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
    by_cases hcb : ∃ j : ℕ, c - b = -(j : ℂ)
    · obtain ⟨j, hj⟩ := hcb; rw [hj, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
    push Not at hca hcb
    have h4 := (tendsto_gamma_ratio_four (c - a) (c - b) c (c - a - b) (by ring)).const_mul
      (Complex.Gamma c * Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c -
        b))); rw [mul_one] at h4; refine h4.congr fun k ↦ ?_
    rw [← Gamma_add_nat_div_Gamma (c - a) k hca, ← Gamma_add_nat_div_Gamma (c - b) k hcb,
      ← Gamma_add_nat_div_Gamma c k hc,
      ← Gamma_add_nat_div_Gamma (c - a - b) k (ne_neg_nat_of_re_pos hcab),
      add_comm (c - a), add_comm (c - b), add_comm c, add_comm (c - a - b)]
    field_simp [Complex.Gamma_ne_zero hca, Complex.Gamma_ne_zero hcb,
      Complex.Gamma_ne_zero hc, Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hcab)]
  exact tendsto_nhds_unique (tendsto_const_nhds (x := F c) (f := atTop))
    (by simpa only [mul_one] using (hratio_lim.mul hF_lim).congr fun k ↦ (hiter k).symm)

/-- **Master theorem for Gauss's `${}_2F_1$`**: packages ODE, Beta integral, Chu–Vandermonde,
and Gauss summation at `z = 1`. -/
theorem gauss2F1_ode_eulerIntegral_summation (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    ((∀ z ∈ ball (0 : ℂ) 1, z * (1 - z) * deriv^[2] (ordinaryHypergeometric a b c) z +
          (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
          a * b * ordinaryHypergeometric a b c z = 0) ∧
      (∀ z : ℂ, ordinaryHypergeometric a b c z = ordinaryHypergeometric b a c z) ∧
      ordinaryHypergeometric a b c (0 : ℂ) = 1 ∧
      deriv (ordinaryHypergeometric a b c) 0 = a * b / c) ∧
    (0 < b.re → b.re < c.re → ∀ z ∈ ball (0 : ℂ) 1, ordinaryHypergeometric a b c z =
      Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)) ∧
    (∀ n : ℕ, HasSum (ordinaryHypergeometricCoefficient (-(n : ℂ)) b c)
        (pochhammerRising (c - b) n / pochhammerRising c n) ∧
      ordinaryHypergeometric (-(n : ℂ)) b c (1 : ℂ) =
        pochhammerRising (c - b) n / pochhammerRising c n) ∧
    (0 < (c - a - b).re → HasSum (ordinaryHypergeometricCoefficient a b c) (Complex.Gamma c *
        Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c - b))) ∧
      (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) = Complex.Gamma c *
        Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c - b))) :=
  ⟨⟨fun _ hz ↦ gauss2F1_ode a b hc hz, fun z ↦ ordinaryHypergeometric_symm_local a b c z,
      ordinaryHypergeometric_zero a b c, gauss2F1_deriv_zero a b hc⟩,
    fun hb hbc _ hz ↦ gauss2F1_euler_integral_complex hb hbc (by simpa [mem_ball] using hz),
    fun n ↦ chu_vandermonde_complex n b fun k _ h ↦ hc k (by linear_combination h),
    fun hcab ↦ gauss2F1_summation_one a b hc hcab⟩

/-! ### 6. Concrete Evaluation and Non-Vacuity Witnesses -/

/-- Numerical `n = 2` Chu–Vandermonde witness over `ℚ`: `₂F₁(-2, 1; 4; 1) = 3/5`. -/
theorem chu_vandermonde_two_witness :
    (∑ k ∈ range 3, (pochhammerRising (-(2 : ℚ)) k * pochhammerRising (1 : ℚ) k) /
        ((k ! : ℚ) * pochhammerRising (4 : ℚ) k)) = 3 / 5 ∧
      pochhammerRising ((4 : ℚ) - 1) 2 / pochhammerRising (4 : ℚ) 2 = 3 / 5 := by
  have hrhs : pochhammerRising ((4 : ℚ) - 1) 2 / pochhammerRising (4 : ℚ) 2 = 3 / 5 := by
    simp only [pochhammerRising_eq_prod, prod_range_succ, prod_range_zero]; norm_num
  exact ⟨(chu_vandermonde_field (K := ℚ) 2 1 (c := 4) fun _ _ ↦ by positivity).trans hrhs, hrhs⟩

/-- Concrete Gauss summation evaluation `₂F₁(1/2, 1/2; 3/2; 1) = π / 2`. -/
theorem gauss2F1_half_half_three_halves_one :
    HasSum (ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) (3 / 2)) ((Real.pi : ℂ) / 2) ∧
      ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) (3 / 2) (1 : ℂ) = (Real.pi : ℂ) / 2 := by
  have hgauss := gauss2F1_summation_one (1 / 2 : ℂ) (1 / 2)
    (ne_neg_nat_of_re_pos (w := (3 / 2 : ℂ)) (by norm_num)) (by norm_num)
  have hgam : Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma ((3 / 2 : ℂ) - 1 / 2 - 1 / 2) /
      (Complex.Gamma ((3 / 2 : ℂ) - 1 / 2) * Complex.Gamma ((3 / 2 : ℂ) - 1 / 2)) =
      (Real.pi : ℂ) / 2 := by
    rw [show (3 / 2 : ℂ) - 1 / 2 - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (3 / 2 : ℂ) - 1 / 2 = 1 by ring,
      show (3 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_ofReal, Real.Gamma_one_half_eq,
      Complex.Gamma_one, mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    push_cast; ring
  rw [hgam] at hgauss
  exact ⟨hgauss.1, by rw [ordinaryHypergeometric_eq_tsum]; simpa using hgauss.2⟩

/-- Pochhammer duplication at `a = 1/2`: `(1/2)_{2n} = 4^n (1/4)_n (3/4)_n`. -/
theorem pochhammerRising_duplication_half_witness (n : ℕ) : pochhammerRising (1 / 2 : ℂ) (2 * n) =
    (4 : ℂ) ^ n * pochhammerRising (1 / 4 : ℂ) n * pochhammerRising (3 / 4 : ℂ) n := by
  have h := pochhammerRising_two_mul (1 / 2 : ℂ) n; norm_num at h; exact h

/-- Numerical `n = 2` check of Pochhammer duplication at `a = 1/2`: both sides equal
`105 / 16`. -/
theorem pochhammerRising_duplication_half_two_witness :
    pochhammerRising (1 / 2 : ℚ) 4 = 105 / 16 ∧ (4 : ℚ) ^ 2 * pochhammerRising (1 / 4 : ℚ) 2 *
      pochhammerRising (3 / 4 : ℚ) 2 = 105 / 16 := by
  constructor <;>
    (simp only [pochhammerRising_eq_prod, prod_range_succ, prod_range_zero]; norm_num)

/-- Non-vacuity and sharpness witness for `hypergeomPFq_convergence_trichotomy`. -/
theorem hypergeomPFq_trichotomy_witness :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff ![(1 / 2 : ℂ), 1 / 2] ![(3 / 2 : ℂ)] 1 n‖) ∧
      ¬ Summable (generalizedCoeff ![(1 / 2 : ℂ), 1 / 2] ![(3 / 2 : ℂ)] 2) := by
  have htri := (hypergeomPFq_convergence_trichotomy ![(1 / 2 : ℂ), 1 / 2] ![(3 / 2 : ℂ)]
    fun j n ↦ by fin_cases j; exact ne_neg_nat_of_re_pos (by norm_num) n).2.2.1 rfl
  exact ⟨(htri.2.1 (by simp; norm_num) 1 (by simp)).1, htri.2.2
    (fun i n ↦ by fin_cases i <;> exact ne_neg_nat_of_re_pos (by norm_num) n) 2 (by norm_num)⟩

/-- Non-vacuity witness showing all hypotheses of `gauss2F1_ode_eulerIntegral_summation` hold. -/
theorem gauss2F1_package_nonvacuity_witness : (∀ n : ℕ, (3 / 2 : ℂ) ≠ -(n : ℂ)) ∧
    (0 : ℝ) < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < (3 / 2 : ℂ).re ∧
    (0 : ℝ) < ((3 / 2 : ℂ) - 1 / 2 - 1 / 2).re ∧ (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 :=
  ⟨ne_neg_nat_of_re_pos (by norm_num), by norm_num, by norm_num, by norm_num,
    by simp [mem_ball]; norm_num⟩

end Analysis.ClassicalOrthogHypergeom

end
