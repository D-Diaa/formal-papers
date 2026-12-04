module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Trigonometric–Polynomial Moment Evaluation via Characteristic Function Derivatives

This module establishes closed-form evaluation of mixed polynomial–trigonometric expectations in
one and several dimensions via iterated derivatives and Fréchet derivatives of characteristic
functions, together with exact trigonometric–polynomial evaluations for real Gaussian and uniform
distributions.

## Main declarations

- `ProbabilityTheory.TrigProdIdx`, `ProbabilityTheory.trigProdCoeff`,
  `ProbabilityTheory.trigProdFreq`, `ProbabilityTheory.trigProdFreqReal`: Euler-expansion index
  space, complex coefficients, and signed frequency vectors for finite products of cosine and sine
  powers.
- `Real.cos_pow_eq_sum_cexp`, `Real.sin_pow_eq_sum_cexp`,
  `Real.prod_cos_pow_mul_prod_sin_pow_eq_sum_cexp`,
  `Real.prod_cos_pow_mul_prod_sin_pow_real_eq_sum_cexp`: exact finite complex-exponential
  linearizations of trigonometric powers and multivariate trigonometric monomial products.
- `ProbabilityTheory.integral_pow_mul_cexp_eq_iteratedDeriv_charFun`,
  `ProbabilityTheory.integral_pow_mul_cexp_map_eq_iteratedDeriv_charFun`: one-dimensional
  polynomial–exponential expectations via `iteratedDeriv n (charFun μ) b`.
- `ProbabilityTheory.monomialDir`, `ProbabilityTheory.prod_inner_monomialDir`,
  `ProbabilityTheory.integral_prod_pow_mul_cexp_eq_iteratedFDeriv_charFun`,
  `ProbabilityTheory.integral_prod_pow_mul_cexp_map_eq_iteratedFDeriv_charFun`,
  `ProbabilityTheory.integral_indepFun_prod_pow_mul_cexp`: multivariate polynomial–exponential
  expectations via `iteratedFDeriv ℝ α.degree (charFun μ) b` and factorization under independence.
- `ProbabilityTheory.integrable_pow_mul_prod_trig`,
  `ProbabilityTheory.integral_pow_mul_prod_trig_eq_iteratedDeriv_charFun`,
  `ProbabilityTheory.integrable_prod_pow_mul_prod_trig`,
  `ProbabilityTheory.integral_prod_pow_mul_prod_trig_eq_iteratedFDeriv_charFun`: integrability and
  characteristic-function derivative formulas for mixed trigonometric–polynomial moments.
- `ProbabilityTheory.integral_cos_gaussianReal`, `ProbabilityTheory.integral_sin_gaussianReal`,
  `ProbabilityTheory.integral_cos_sq_gaussianReal`,
  `ProbabilityTheory.integral_sin_sq_gaussianReal`,
  `ProbabilityTheory.integral_cos_mul_sin_gaussianReal`,
  `ProbabilityTheory.integral_pow_three_gaussianReal`,
  `ProbabilityTheory.integral_pow_four_gaussianReal`: exact Gaussian trigonometric and raw
  moments.
- `ProbabilityTheory.integral_cos_uniformMeasure`, `ProbabilityTheory.integral_sin_uniformMeasure`,
  `ProbabilityTheory.integral_pow_odd_uniformMeasure_symm`,
  `ProbabilityTheory.integral_sq_uniformMeasure_symm`,
  `ProbabilityTheory.integral_pow_four_uniformMeasure_symm`,
  `ProbabilityTheory.integral_cos_uniformMeasure_symm`,
  `ProbabilityTheory.integral_sin_uniformMeasure_symm`,
  `ProbabilityTheory.integral_mul_cos_uniformMeasure_symm`,
  `ProbabilityTheory.integral_sq_mul_sin_uniformMeasure_symm`,
  `ProbabilityTheory.integral_mul_sin_uniformMeasure_symm`,
  `ProbabilityTheory.integral_sq_mul_cos_uniformMeasure_symm`,
  `ProbabilityTheory.integral_cos_sq_uniformMeasure_symm`: exact uniform trigonometric and
  mixed polynomial–trigonometric moments.
- `ProbabilityTheory.witness_charFun_deriv_gaussianReal`,
  `ProbabilityTheory.witness_charFun_deriv_uniformMeasure`,
  `ProbabilityTheory.witness_cauchyMeasure_not_integrable_id`: concrete non-vacuity and
  integrability-sharpness witnesses.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

/-! ### Euler expansion indices, coefficients, and frequency vectors -/

namespace ProbabilityTheory

/-- Finite index set enumerating the complex-exponential terms in the Euler expansion of a
product `∏ j, cos (⟨c j, x⟩ + δ j) ^ β j * ∏ r, sin (⟨s r, x⟩ + η r) ^ γ r`. -/
abbrev TrigProdIdx {p q : ℕ} (β : Fin p → ℕ) (γ : Fin q → ℕ) : Type :=
  (∀ j : Fin p, Fin (β j + 1)) × (∀ r : Fin q, Fin (γ r + 1))

/-- Definitional unfolding of `ProbabilityTheory.TrigProdIdx`. -/
lemma TrigProdIdx_def {p q : ℕ} (β : Fin p → ℕ) (γ : Fin q → ℕ) :
    TrigProdIdx β γ = ((∀ j : Fin p, Fin (β j + 1)) × (∀ r : Fin q, Fin (γ r + 1))) :=
  rfl

/-- Complex scalar coefficient attached to the Euler-expansion multi-index `m : TrigProdIdx β γ`
for a product of cosine and sine powers with phase shifts `δ` and `η`. -/
def trigProdCoeff {p q : ℕ} (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (η : Fin q → ℝ) (γ : Fin q → ℕ) (m : TrigProdIdx β γ) : ℂ :=
  (∏ j : Fin p,
    (2⁻¹ : ℂ) ^ β j * ((β j).choose (m.1 j : ℕ) : ℂ) *
      Complex.exp (((2 * ((m.1 j : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℂ) * δ j * Complex.I)) *
  (∏ r : Fin q,
    (2 * Complex.I)⁻¹ ^ γ r * (-1 : ℂ) ^ (γ r - (m.2 r : ℕ)) *
      ((γ r).choose (m.2 r : ℕ) : ℂ) *
      Complex.exp (((2 * ((m.2 r : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℂ) * η r * Complex.I))

/-- Definitional unfolding of `ProbabilityTheory.trigProdCoeff`. -/
lemma trigProdCoeff_def {p q : ℕ} (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (η : Fin q → ℝ) (γ : Fin q → ℕ) (m : TrigProdIdx β γ) :
    trigProdCoeff δ β η γ m =
      (∏ j : Fin p,
        (2⁻¹ : ℂ) ^ β j * ((β j).choose (m.1 j : ℕ) : ℂ) *
          Complex.exp (((2 * ((m.1 j : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℂ) * δ j * Complex.I)) *
      (∏ r : Fin q,
        (2 * Complex.I)⁻¹ ^ γ r * (-1 : ℂ) ^ (γ r - (m.2 r : ℕ)) *
          ((γ r).choose (m.2 r : ℕ) : ℂ) *
          Complex.exp (((2 * ((m.2 r : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℂ) * η r * Complex.I)) := by
  rfl

@[simp]
lemma trigProdCoeff_zero {δ : Fin 0 → ℝ} {β : Fin 0 → ℕ}
    {η : Fin 0 → ℝ} {γ : Fin 0 → ℕ} (m : TrigProdIdx β γ) :
    trigProdCoeff δ β η γ m = 1 := by
  simp [trigProdCoeff]

/-- Signed frequency vector in `E` attached to the Euler-expansion multi-index
`m : TrigProdIdx β γ`. -/
def trigProdFreq {E : Type*} [AddCommMonoid E] [Module ℝ E] {p q : ℕ}
    (c : Fin p → E) (s : Fin q → E) (β : Fin p → ℕ) (γ : Fin q → ℕ)
    (m : TrigProdIdx β γ) : E :=
  (∑ j : Fin p, ((2 * ((m.1 j : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℝ) • c j) +
    (∑ r : Fin q, ((2 * ((m.2 r : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℝ) • s r)

/-- Definitional unfolding of `ProbabilityTheory.trigProdFreq`. -/
lemma trigProdFreq_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {p q : ℕ}
    (c : Fin p → E) (s : Fin q → E) (β : Fin p → ℕ) (γ : Fin q → ℕ)
    (m : TrigProdIdx β γ) :
    trigProdFreq c s β γ m =
      (∑ j : Fin p, ((2 * ((m.1 j : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℝ) • c j) +
        (∑ r : Fin q, ((2 * ((m.2 r : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℝ) • s r) := by
  rfl

@[simp]
lemma trigProdFreq_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {c : Fin 0 → E} {s : Fin 0 → E} {β : Fin 0 → ℕ} {γ : Fin 0 → ℕ}
    (m : TrigProdIdx β γ) :
    trigProdFreq c s β γ m = 0 := by
  simp [trigProdFreq]

/-- One-dimensional signed scalar frequency attached to `m : TrigProdIdx β γ`. -/
def trigProdFreqReal {p q : ℕ} (c : Fin p → ℝ) (s : Fin q → ℝ)
    (β : Fin p → ℕ) (γ : Fin q → ℕ) (m : TrigProdIdx β γ) : ℝ :=
  trigProdFreq c s β γ m

/-- Definitional unfolding of `ProbabilityTheory.trigProdFreqReal`. -/
lemma trigProdFreqReal_def {p q : ℕ} (c : Fin p → ℝ) (s : Fin q → ℝ)
    (β : Fin p → ℕ) (γ : Fin q → ℕ) (m : TrigProdIdx β γ) :
    trigProdFreqReal c s β γ m =
      (∑ j : Fin p, ((2 * ((m.1 j : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℝ) * c j) +
        (∑ r : Fin q, ((2 * ((m.2 r : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℝ) * s r) := by
  simp [trigProdFreqReal, trigProdFreq, smul_eq_mul]

@[simp]
lemma trigProdFreqReal_eq_trigProdFreq {p q : ℕ} (c : Fin p → ℝ) (s : Fin q → ℝ)
    (β : Fin p → ℕ) (γ : Fin q → ℕ) (m : TrigProdIdx β γ) :
    trigProdFreqReal c s β γ m = trigProdFreq c s β γ m := by
  rfl

end ProbabilityTheory

/-! ### Euler expansions of trigonometric powers and products -/

namespace Real

private lemma cexp_pow_mul_cexp_neg_pow (y : ℝ) (n k : ℕ) (hk : k ≤ n) :
    Complex.exp ((y : ℂ) * Complex.I) ^ k *
        Complex.exp (-(y : ℂ) * Complex.I) ^ (n - k) =
      Complex.exp (((2 * (k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (y : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_sub hk]
  push_cast
  ring

private lemma cexp_int_affine_eq (m : ℤ) (a x δ : ℝ) :
    Complex.exp ((m : ℂ) * ((a * x + δ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((m : ℂ) * δ * Complex.I) *
        Complex.exp ((m : ℂ) * a * x * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact Euler binomial expansion for `(cos (c * x + δ)) ^ n` in `ℂ`. -/
theorem cos_pow_eq_sum_cexp (c δ x : ℝ) (n : ℕ) :
    ((Real.cos (c * x + δ) ^ n : ℝ) : ℂ) =
      (2⁻¹ : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * δ * Complex.I) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * c * x * Complex.I) := by
  rw [Complex.ofReal_pow, Complex.ofReal_cos, Complex.cos, div_eq_mul_inv, mul_pow,
    add_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [cexp_pow_mul_cexp_neg_pow (c * x + δ) n k hkn, cexp_int_affine_eq]
  ring

/-- Exact Euler binomial expansion for `(sin (s * x + η)) ^ n` in `ℂ`. -/
theorem sin_pow_eq_sum_cexp (s η x : ℝ) (n : ℕ) :
    ((Real.sin (s * x + η) ^ n : ℝ) : ℂ) =
      (2 * Complex.I)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * η * Complex.I) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * s * x * Complex.I) := by
  have hsin : ∀ z : ℂ, Complex.sin z =
      (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) * (2 * Complex.I)⁻¹ := by
    intro z
    rw [Complex.sin]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [eq_mul_inv_iff_mul_eq₀ hI]
    calc
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 *
          (2 * Complex.I) =
          Complex.I ^ 2 * (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) := by
        ring
      _ = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
        rw [Complex.I_sq]; ring
  rw [Complex.ofReal_pow, Complex.ofReal_sin, hsin, sub_eq_add_neg, mul_pow,
    add_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [neg_eq_neg_one_mul, mul_pow]
  calc
    Complex.exp (((s * x + η : ℝ) : ℂ) * Complex.I) ^ k *
          ((-1 : ℂ) ^ (n - k) *
            Complex.exp (-((s * x + η : ℝ) : ℂ) * Complex.I) ^ (n - k)) *
          (n.choose k : ℂ) * (2 * Complex.I)⁻¹ ^ n =
        (2 * Complex.I)⁻¹ ^ n * ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          (Complex.exp (((s * x + η : ℝ) : ℂ) * Complex.I) ^ k *
            Complex.exp (-((s * x + η : ℝ) : ℂ) * Complex.I) ^ (n - k))) := by ring
    _ = (2 * Complex.I)⁻¹ ^ n * ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * (s * x + η : ℝ) * Complex.I)) := by
        rw [cexp_pow_mul_cexp_neg_pow (s * x + η) n k hkn]
    _ = (2 * Complex.I)⁻¹ ^ n * ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * η * Complex.I) *
          Complex.exp (((2 * (k : ℤ) - n : ℤ) : ℂ) * s * x * Complex.I)) := by
        rw [cexp_int_affine_eq]; ring

/-- Exact complex-exponential expansion for an arbitrary finite product of powers of affine cosines
and sines on a real inner product space `E`. -/
theorem prod_cos_pow_mul_prod_sin_pow_eq_sum_cexp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℕ}
    (c : Fin p → E) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → E) (η : Fin q → ℝ) (γ : Fin q → ℕ) (x : E) :
    (((∏ j, Real.cos (⟪c j, x⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, x⟫ + η r) ^ γ r) : ℝ) : ℂ) =
      ∑ m : ProbabilityTheory.TrigProdIdx β γ,
        ProbabilityTheory.trigProdCoeff δ β η γ m *
          Complex.exp
            ((⟪ProbabilityTheory.trigProdFreq c s β γ m, x⟫ : ℂ) * Complex.I) := by
  let A : ∀ j : Fin p, Fin (β j + 1) → ℂ := fun j k ↦
    (2⁻¹ : ℂ) ^ β j * ((β j).choose (k : ℕ) : ℂ) *
      Complex.exp (((2 * ((k : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℂ) * δ j * Complex.I)
  let zc : ∀ j : Fin p, Fin (β j + 1) → ℂ := fun j k ↦
    ((2 * ((k : ℕ) : ℤ) - (β j : ℤ) : ℤ) : ℂ) * (⟪c j, x⟫ : ℂ) * Complex.I
  let B : ∀ r : Fin q, Fin (γ r + 1) → ℂ := fun r l ↦
    (2 * Complex.I)⁻¹ ^ γ r * (-1 : ℂ) ^ (γ r - (l : ℕ)) *
      ((γ r).choose (l : ℕ) : ℂ) *
      Complex.exp (((2 * ((l : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℂ) * η r * Complex.I)
  let zs : ∀ r : Fin q, Fin (γ r + 1) → ℂ := fun r l ↦
    ((2 * ((l : ℕ) : ℤ) - (γ r : ℤ) : ℤ) : ℂ) * (⟪s r, x⟫ : ℂ) * Complex.I
  have hcos :
      (∏ j : Fin p, ((Real.cos (⟪c j, x⟫ + δ j) ^ β j : ℝ) : ℂ)) =
        ∑ a : (∀ j : Fin p, Fin (β j + 1)),
          (∏ j : Fin p, A j (a j)) * Complex.exp (∑ j : Fin p, zc j (a j)) := by
    have hterm : ∀ j : Fin p, ((Real.cos (⟪c j, x⟫ + δ j) ^ β j : ℝ) : ℂ) =
        ∑ k : Fin (β j + 1), A j k * Complex.exp (zc j k) := by
      intro j
      have h := cos_pow_eq_sum_cexp ⟪c j, x⟫ (δ j) 1 (β j)
      simp only [mul_one, Complex.ofReal_one] at h
      rw [h, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [A, zc]
      ring
    simp_rw [hterm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.exp_sum]
  have hsin :
      (∏ r : Fin q, ((Real.sin (⟪s r, x⟫ + η r) ^ γ r : ℝ) : ℂ)) =
        ∑ b : (∀ r : Fin q, Fin (γ r + 1)),
          (∏ r : Fin q, B r (b r)) * Complex.exp (∑ r : Fin q, zs r (b r)) := by
    have hterm : ∀ r : Fin q, ((Real.sin (⟪s r, x⟫ + η r) ^ γ r : ℝ) : ℂ) =
        ∑ l : Fin (γ r + 1), B r l * Complex.exp (zs r l) := by
      intro r
      have h := sin_pow_eq_sum_cexp ⟪s r, x⟫ (η r) 1 (γ r)
      simp only [mul_one, Complex.ofReal_one] at h
      rw [h, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [B, zs]
      ring
    simp_rw [hterm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.exp_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, hcos, hsin,
    Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hexp :
      (∏ j, A j (a j)) * Complex.exp (∑ j, zc j (a j)) *
        ((∏ r, B r (b r)) * Complex.exp (∑ r, zs r (b r))) =
      ((∏ j, A j (a j)) * (∏ r, B r (b r))) *
        Complex.exp ((∑ j, zc j (a j)) + (∑ r, zs r (b r))) := by
    rw [Complex.exp_add]
    ring
  rw [hexp]
  let m : ProbabilityTheory.TrigProdIdx β γ := (a, b)
  have hcoeff :
      (∏ j, A j (a j)) * (∏ r, B r (b r)) = ProbabilityTheory.trigProdCoeff δ β η γ m := rfl
  rw [hcoeff]
  congr 1
  congr 1
  rw [ProbabilityTheory.trigProdFreq_def, inner_add_left, sum_inner, sum_inner]
  simp only [real_inner_smul_left, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, add_mul, Finset.sum_mul, zc, zs]

/-- One-dimensional specialization of `Real.prod_cos_pow_mul_prod_sin_pow_eq_sum_cexp`. -/
theorem prod_cos_pow_mul_prod_sin_pow_real_eq_sum_cexp {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) (x : ℝ) :
    (((∏ j, Real.cos (c j * x + δ j) ^ β j) *
        (∏ r, Real.sin (s r * x + η r) ^ γ r) : ℝ) : ℂ) =
      ∑ m : ProbabilityTheory.TrigProdIdx β γ,
        ProbabilityTheory.trigProdCoeff δ β η γ m *
          Complex.exp
            ((ProbabilityTheory.trigProdFreqReal c s β γ m : ℂ) * x * Complex.I) := by
  have h := prod_cos_pow_mul_prod_sin_pow_eq_sum_cexp (E := ℝ) c δ β s η γ x
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm x] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ProbabilityTheory.trigProdFreqReal_def, ProbabilityTheory.trigProdFreq_def]
  simp only [smul_eq_mul, Complex.ofReal_mul]

end Real

/-! ### Characteristic function derivatives and polynomial–exponential expectations -/

namespace ProbabilityTheory

section CharFunDeriv

private lemma neg_I_pow_mul_I_pow (n : ℕ) : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
  rw [← mul_pow]
  have h : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h, one_pow]

/-- One-dimensional polynomial–exponential expectation evaluated via the `n`-th derivative of
`charFun μ`. -/
theorem integral_pow_mul_cexp_eq_iteratedDeriv_charFun
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} (hμ : MemLp id n μ) (b : ℝ) :
    ∫ x, (x : ℂ) ^ n * Complex.exp (b * x * Complex.I) ∂μ =
      (-Complex.I) ^ n * iteratedDeriv n (charFun μ) b := by
  rw [iteratedDeriv_charFun hμ, ← mul_assoc, neg_I_pow_mul_I_pow, one_mul]

/-- Pushforward version of `integral_pow_mul_cexp_eq_iteratedDeriv_charFun` for a real random
variable `X : Ω → ℝ`. -/
theorem integral_pow_mul_cexp_map_eq_iteratedDeriv_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hXm : AEMeasurable X P) {n : ℕ} (hX : MemLp X n P) (b : ℝ) :
    ∫ ω, (X ω : ℂ) ^ n * Complex.exp (b * X ω * Complex.I) ∂P =
      (-Complex.I) ^ n * iteratedDeriv n (charFun (P.map X)) b := by
  have hmap : MemLp (id : ℝ → ℝ) n (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hint :
      ∫ x, (x : ℂ) ^ n * Complex.exp (b * x * Complex.I) ∂(P.map X) =
        ∫ ω, (X ω : ℂ) ^ n * Complex.exp (b * X ω * Complex.I) ∂P := by
    refine integral_map hXm ?_
    have hcont : Continuous fun x : ℝ ↦
        (x : ℂ) ^ n * Complex.exp (b * x * Complex.I) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  rw [← hint]
  exact integral_pow_mul_cexp_eq_iteratedDeriv_charFun hmap b

/-- Canonical equivalence indexing the `α.degree` coordinate repetitions of a multi-index `α`. -/
def monomialDirEquiv {ι : Type*} [Fintype ι] (α : ι →₀ ℕ) :
    Fin α.degree ≃ Σ i : ι, Fin (α i) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, Finsupp.degree_eq_sum])).symm

/-- Canonical list of `α.degree` coordinate basis vectors in `EuclideanSpace ℝ ι` obtained by
repeating the `i`-th standard basis vector `α i` times. -/
def monomialDir {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ) :
    Fin α.degree → EuclideanSpace ℝ ι :=
  fun k ↦ EuclideanSpace.single (monomialDirEquiv α k).1 (1 : ℝ)

@[simp]
lemma monomialDir_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ)
    (k : Fin α.degree) :
    monomialDir α k = EuclideanSpace.single (monomialDirEquiv α k).1 (1 : ℝ) := by
  rfl

/-- Multiplying the inner products `⟪y, monomialDir α k⟫` over `k : Fin α.degree` recovers the
multivariate monomial `∏ i, y i ^ α i`. -/
theorem prod_inner_monomialDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι →₀ ℕ) (y : EuclideanSpace ℝ ι) :
    ∏ k, ⟪y, monomialDir α k⟫ = ∏ i, y i ^ α i := by
  have hterm : ∀ k : Fin α.degree, ⟪y, monomialDir α k⟫ = y (monomialDirEquiv α k).1 := by
    intro k
    simp [monomialDir, EuclideanSpace.inner_single_right]
  simp_rw [hterm]
  calc
    ∏ k : Fin α.degree, y (monomialDirEquiv α k).1 =
        ∏ p : (Σ i : ι, Fin (α i)), y p.1 := by
      refine Fintype.prod_equiv (monomialDirEquiv α) _ (fun p ↦ y p.1) fun k ↦ rfl
    _ = ∏ i : ι, ∏ _ : Fin (α i), y i :=
      Fintype.prod_sigma (fun p : (Σ i : ι, Fin (α i)) ↦ y p.1)
    _ = ∏ i : ι, y i ^ α i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Finset.prod_const]

/-- Multivariate polynomial–exponential expectation on `EuclideanSpace ℝ ι` evaluated via the
`α.degree`-th Fréchet derivative of `charFun μ` in directions `monomialDir α`. -/
theorem integral_prod_pow_mul_cexp_eq_iteratedFDeriv_charFun
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (α : ι →₀ ℕ) (hμ : MemLp id α.degree μ) (b : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ α i) * Complex.exp ((⟪x, b⟫ : ℂ) * Complex.I) ∂μ =
      (-Complex.I) ^ α.degree * iteratedFDeriv ℝ α.degree (charFun μ) b (monomialDir α) := by
  rw [iteratedFDeriv_charFun hμ (monomialDir α), ← mul_assoc, neg_I_pow_mul_I_pow, one_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  refine congrArg (· * Complex.exp ((⟪y, b⟫ : ℂ) * Complex.I)) ?_
  calc
    (∏ i, (y i : ℂ) ^ α i) = ((∏ i, y i ^ α i : ℝ) : ℂ) := by
      simp [Complex.ofReal_prod, Complex.ofReal_pow]
    _ = ((∏ k, ⟪y, monomialDir α k⟫ : ℝ) : ℂ) := by
      rw [prod_inner_monomialDir]

/-- Pushforward version of `integral_prod_pow_mul_cexp_eq_iteratedFDeriv_charFun` for a random
vector `X : Ω → EuclideanSpace ℝ ι`. -/
theorem integral_prod_pow_mul_cexp_map_eq_iteratedFDeriv_charFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hXm : AEMeasurable X P) (α : ι →₀ ℕ) (hX : MemLp X α.degree P)
    (b : EuclideanSpace ℝ ι) :
    ∫ ω, (∏ i, (X ω i : ℂ) ^ α i) * Complex.exp ((⟪X ω, b⟫ : ℂ) * Complex.I) ∂P =
      (-Complex.I) ^ α.degree *
        iteratedFDeriv ℝ α.degree (charFun (P.map X)) b (monomialDir α) := by
  have hmap : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) α.degree (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦
      (∏ i, (x i : ℂ) ^ α i) * Complex.exp ((⟪x, b⟫ : ℂ) * Complex.I) := by
    fun_prop
  rw [← integral_map hXm hcont.aestronglyMeasurable]
  exact integral_prod_pow_mul_cexp_eq_iteratedFDeriv_charFun α hmap b

/-- Factorization of joint polynomial–exponential expectations for independent Euclidean random
vectors `X ⟂ᵢ[P] W`. -/
theorem integral_indepFun_prod_pow_mul_cexp
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι₁} {W : Ω → EuclideanSpace ℝ ι₂}
    (hXW : X ⟂ᵢ[P] W) (α : ι₁ →₀ ℕ) (β : ι₂ →₀ ℕ)
    (hX : MemLp X α.degree P) (hW : MemLp W β.degree P)
    (b₁ : EuclideanSpace ℝ ι₁) (b₂ : EuclideanSpace ℝ ι₂) :
    ∫ ω, ((∏ i, (X ω i : ℂ) ^ α i) * Complex.exp ((⟪X ω, b₁⟫ : ℂ) * Complex.I)) *
        ((∏ j, (W ω j : ℂ) ^ β j) * Complex.exp ((⟪W ω, b₂⟫ : ℂ) * Complex.I)) ∂P =
      ((-Complex.I) ^ α.degree *
          iteratedFDeriv ℝ α.degree (charFun (P.map X)) b₁ (monomialDir α)) *
        ((-Complex.I) ^ β.degree *
          iteratedFDeriv ℝ β.degree (charFun (P.map W)) b₂ (monomialDir β)) := by
  let f : EuclideanSpace ℝ ι₁ → ℂ := fun x ↦
    (∏ i, (x i : ℂ) ^ α i) * Complex.exp ((⟪x, b₁⟫ : ℂ) * Complex.I)
  let g : EuclideanSpace ℝ ι₂ → ℂ := fun w ↦
    (∏ j, (w j : ℂ) ^ β j) * Complex.exp ((⟪w, b₂⟫ : ℂ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hWm : AEMeasurable W P := hW.aestronglyMeasurable.aemeasurable
  change ∫ ω, f (X ω) * g (W ω) ∂P = _
  rw [hXW.integral_fun_comp_mul_comp hXm hWm
    hf_cont.aestronglyMeasurable hg_cont.aestronglyMeasurable]
  rw [integral_prod_pow_mul_cexp_map_eq_iteratedFDeriv_charFun hXm α hX b₁,
    integral_prod_pow_mul_cexp_map_eq_iteratedFDeriv_charFun hWm β hW b₂]

end CharFunDeriv

/-! ### Mixed trigonometric–polynomial expectations -/

section MixedTrigPoly

private lemma integral_finset_sum_univ
    {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (f : ι → α → E) (hf : ∀ i, Integrable (f i) μ) :
    ∫ a, (∑ i, f i a) ∂μ = ∑ i, ∫ a, f i a ∂μ := by
  classical
  have hgen : ∀ s : Finset ι,
      Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
        ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact ⟨(hf x).add ih.1, by rw [integral_add (hf x) ih.1, ih.2]⟩
  exact (hgen Finset.univ).2

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul ha1 hs1 hs0 zero_le_one).trans_eq (mul_one _)

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hafg : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hsfg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hafg hsfg hs0 (ha0.trans hafg)

private lemma abs_prod_cos_pow_mul_prod_sin_pow_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℕ}
    (c : Fin p → E) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → E) (η : Fin q → ℝ) (γ : Fin q → ℕ) (x : E) :
    |(∏ j, Real.cos (⟪c j, x⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, x⟫ + η r) ^ γ r)| ≤ 1 := by
  rw [abs_mul, abs_prod, abs_prod]
  have h1 : (∏ j : Fin p, |Real.cos (⟪c j, x⟫ + δ j) ^ β j|) ≤ 1 := by
    refine finset_prod_le_one_real Finset.univ _ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : (∏ r : Fin q, |Real.sin (⟪s r, x⟫ + η r) ^ γ r|) ≤ 1 := by
    refine finset_prod_le_one_real Finset.univ _ (fun _ _ ↦ by positivity) fun r _ ↦ ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ by positivity) zero_le_one).trans_eq
    (mul_one _)

/-- On a finite measure space, `MemLp X n P` guarantees integrability of every mixed product
`X ^ n * (∏ cos(...)^β) * (∏ sin(...)^γ)`. -/
theorem integrable_pow_mul_prod_trig
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {n : ℕ} (hX : MemLp X n P) {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    Integrable (fun ω ↦ X ω ^ n *
      ((∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
        (∏ r, Real.sin (s r * X ω + η r) ^ γ r))) P := by
  have hcont : Continuous fun x : ℝ ↦ x ^ n *
      ((∏ j, Real.cos (c j * x + δ j) ^ β j) *
        (∏ r, Real.sin (s r * x + η r) ^ γ r)) := by
    fun_prop
  have hm : AEStronglyMeasurable (fun ω ↦ X ω ^ n *
      ((∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
        (∏ r, Real.sin (s r * X ω + η r) ^ γ r))) P :=
    hcont.aestronglyMeasurable.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable
  refine (hX.integrable_norm_pow').mono' hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have htrig : |(∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
      (∏ r, Real.sin (s r * X ω + η r) ^ γ r)| ≤ 1 := by
    have h0 := abs_prod_cos_pow_mul_prod_sin_pow_le_one (E := ℝ) c δ β s η γ (X ω)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm (X ω)] at h0
    exact h0
  simpa using mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) n) htrig

/-- Evaluation of one-dimensional mixed trigonometric–polynomial expectations in terms of the
`n`-th derivative of `charFun (P.map X)` at the signed Euler frequencies `trigProdFreqReal`. -/
theorem integral_pow_mul_prod_trig_eq_iteratedDeriv_charFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {n : ℕ} (hX : MemLp X n P) {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    ∫ ω, X ω ^ n * ((∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
        (∏ r, Real.sin (s r * X ω + η r) ^ γ r)) ∂P =
      (∑ m : TrigProdIdx β γ, trigProdCoeff δ β η γ m * (-Complex.I) ^ n *
        iteratedDeriv n (charFun (P.map X)) (trigProdFreqReal c s β γ m)).re := by
  let f : Ω → ℝ := fun ω ↦ X ω ^ n * ((∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
    (∏ r, Real.sin (s r * X ω + η r) ^ γ r))
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hf_cexp : ∀ ω : Ω, (f ω : ℂ) = ∑ m : TrigProdIdx β γ,
      trigProdCoeff δ β η γ m *
        ((X ω : ℂ) ^ n *
          Complex.exp ((trigProdFreqReal c s β γ m : ℂ) * X ω * Complex.I)) := by
    intro ω
    dsimp [f]
    rw [Complex.ofReal_mul, Complex.ofReal_pow,
      Real.prod_cos_pow_mul_prod_sin_pow_real_eq_sum_cexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [trigProdFreqReal_eq_trigProdFreq]
    ring
  have hint_m : ∀ m : TrigProdIdx β γ, Integrable (fun ω ↦
      trigProdCoeff δ β η γ m * ((X ω : ℂ) ^ n *
        Complex.exp ((trigProdFreqReal c s β γ m : ℂ) * X ω * Complex.I))) P := by
    intro m
    refine Integrable.const_mul ?_ _
    have hcont : Continuous fun x : ℝ ↦
        (x : ℂ) ^ n * Complex.exp ((trigProdFreqReal c s β γ m : ℂ) * x * Complex.I) := by
      fun_prop
    refine (hX.integrable_norm_pow').mono'
      (hcont.aestronglyMeasurable.comp_aemeasurable hXm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (trigProdFreqReal c s β γ m : ℂ) * (X ω : ℂ) * Complex.I =
        ((trigProdFreqReal c s β γ m * X ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hC : ((∫ ω, f ω ∂P : ℝ) : ℂ) =
      ∑ m : TrigProdIdx β γ, trigProdCoeff δ β η γ m * (-Complex.I) ^ n *
        iteratedDeriv n (charFun (P.map X)) (trigProdFreqReal c s β γ m) := by
    rw [← integral_complex_ofReal]
    simp_rw [hf_cexp]
    rw [integral_finset_sum_univ _ hint_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul,
      integral_pow_mul_cexp_map_eq_iteratedDeriv_charFun hXm hX (trigProdFreqReal c s β γ m),
      mul_assoc]
  exact congrArg Complex.re hC

/-- On a finite measure space, `MemLp X α.degree P` guarantees integrability of every
multivariate mixed product `(∏ i, X i ^ α i) * (∏ cos(...)^β) * (∏ sin(...)^γ)`. -/
theorem integrable_prod_pow_mul_prod_trig
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (α : ι →₀ ℕ) (hX : MemLp X α.degree P) {p q : ℕ}
    (c : Fin p → EuclideanSpace ℝ ι) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → EuclideanSpace ℝ ι) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    Integrable (fun ω ↦ (∏ i, X ω i ^ α i) *
      ((∏ j, Real.cos (⟪c j, X ω⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, X ω⟫ + η r) ^ γ r))) P := by
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ (∏ i, x i ^ α i) *
      ((∏ j, Real.cos (⟪c j, x⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, x⟫ + η r) ^ γ r)) := by
    fun_prop
  have hm : AEStronglyMeasurable (fun ω ↦ (∏ i, X ω i ^ α i) *
      ((∏ j, Real.cos (⟪c j, X ω⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, X ω⟫ + η r) ^ γ r))) P :=
    hcont.aestronglyMeasurable.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable
  refine (hX.integrable_norm_pow').mono' hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_prod]
  have hpow : (∏ i : ι, |X ω i ^ α i|) ≤ ‖X ω‖ ^ α.degree := by
    calc
      (∏ i : ι, |X ω i ^ α i|) = ∏ i : ι, ‖X ω i‖ ^ α i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [abs_pow, Real.norm_eq_abs]
      _ ≤ ∏ i : ι, ‖X ω‖ ^ α i := by
        refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (X ω) i) (α i)
      _ = ‖X ω‖ ^ (∑ i : ι, α i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = ‖X ω‖ ^ α.degree := by rw [Finsupp.degree_eq_sum]
  exact (mul_le_mul hpow (abs_prod_cos_pow_mul_prod_sin_pow_le_one c δ β s η γ (X ω))
    (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)

/-- Evaluation of multivariate mixed trigonometric–polynomial expectations in terms of the
`α.degree`-th Fréchet derivative of `charFun (P.map X)` at the signed Euler frequency vectors
`trigProdFreq`. -/
theorem integral_prod_pow_mul_prod_trig_eq_iteratedFDeriv_charFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (α : ι →₀ ℕ) (hX : MemLp X α.degree P) {p q : ℕ}
    (c : Fin p → EuclideanSpace ℝ ι) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → EuclideanSpace ℝ ι) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    ∫ ω, (∏ i, X ω i ^ α i) * ((∏ j, Real.cos (⟪c j, X ω⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, X ω⟫ + η r) ^ γ r)) ∂P =
      (∑ m : TrigProdIdx β γ, trigProdCoeff δ β η γ m * (-Complex.I) ^ α.degree *
        iteratedFDeriv ℝ α.degree (charFun (P.map X))
          (trigProdFreq c s β γ m) (monomialDir α)).re := by
  let f : Ω → ℝ := fun ω ↦ (∏ i, X ω i ^ α i) *
    ((∏ j, Real.cos (⟪c j, X ω⟫ + δ j) ^ β j) *
      (∏ r, Real.sin (⟪s r, X ω⟫ + η r) ^ γ r))
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hf_cexp : ∀ ω : Ω, (f ω : ℂ) = ∑ m : TrigProdIdx β γ,
      trigProdCoeff δ β η γ m *
        ((∏ i, (X ω i : ℂ) ^ α i) *
          Complex.exp ((⟪X ω, trigProdFreq c s β γ m⟫ : ℂ) * Complex.I)) := by
    intro ω
    dsimp [f]
    rw [Complex.ofReal_mul, Complex.ofReal_prod,
      Real.prod_cos_pow_mul_prod_sin_pow_eq_sum_cexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Complex.ofReal_pow]
    rw [real_inner_comm (trigProdFreq c s β γ m) (X ω)]
    ring
  have hint_m : ∀ m : TrigProdIdx β γ, Integrable (fun ω ↦
      trigProdCoeff δ β η γ m * ((∏ i, (X ω i : ℂ) ^ α i) *
        Complex.exp ((⟪X ω, trigProdFreq c s β γ m⟫ : ℂ) * Complex.I))) P := by
    intro m
    refine Integrable.const_mul ?_ _
    have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦
        (∏ i, (x i : ℂ) ^ α i) *
          Complex.exp ((⟪x, trigProdFreq c s β γ m⟫ : ℂ) * Complex.I) := by
      fun_prop
    refine (hX.integrable_norm_pow').mono'
      (hcont.aestronglyMeasurable.comp_aemeasurable hXm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc
      (∏ i : ι, ‖(X ω i : ℂ) ^ α i‖) = ∏ i : ι, ‖X ω i‖ ^ α i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_pow, Complex.norm_real]
      _ ≤ ∏ i : ι, ‖X ω‖ ^ α i := by
        refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (X ω) i) (α i)
      _ = ‖X ω‖ ^ α.degree := by
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  have hC : ((∫ ω, f ω ∂P : ℝ) : ℂ) =
      ∑ m : TrigProdIdx β γ, trigProdCoeff δ β η γ m * (-Complex.I) ^ α.degree *
        iteratedFDeriv ℝ α.degree (charFun (P.map X))
          (trigProdFreq c s β γ m) (monomialDir α) := by
    rw [← integral_complex_ofReal]
    simp_rw [hf_cexp]
    rw [integral_finset_sum_univ _ hint_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul,
      integral_prod_pow_mul_cexp_map_eq_iteratedFDeriv_charFun hXm α hX
        (trigProdFreq c s β γ m),
      mul_assoc]
  exact congrArg Complex.re hC

end MixedTrigPoly

/-! ### Gaussian trigonometric and polynomial moment evaluations -/

section GaussianEval

private lemma integrable_cexp_mul_I {μ : Measure ℝ} [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((c : ℂ) * x * Complex.I)) μ := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp ((c : ℂ) * x * Complex.I) := by
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [show (c : ℂ) * (x : ℂ) * Complex.I = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cexp_mul_real_I_re_im (c x : ℝ) :
    (Complex.exp ((c : ℂ) * x * Complex.I)).re = Real.cos (c * x) ∧
      (Complex.exp ((c : ℂ) * x * Complex.I)).im = Real.sin (c * x) := by
  have heq : Complex.exp ((c : ℂ) * x * Complex.I) =
      (Real.cos (c * x) : ℂ) + (Real.sin (c * x) : ℂ) * Complex.I := by
    rw [show (c : ℂ) * (x : ℂ) * Complex.I = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, and_self]

/-- Cosine expectation under a centered real Gaussian law:
`∫ x, cos (c * x) ∂gaussianReal 0 v = exp (-v * c ^ 2 / 2)`. -/
theorem integral_cos_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.cos (c * x) ∂gaussianReal 0 v = Real.exp (-(v : ℝ) * c ^ 2 / 2) := by
  have hcf := charFun_gaussianReal (μ := 0) (v := v) c
  rw [charFun_apply_real] at hcf
  have hre := congrArg Complex.re hcf
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_cexp_mul_I c)] at hre
  simp only [Complex.reCLM_apply, (cexp_mul_real_I_re_im c _).1, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub] at hre
  have hrhs : (Complex.exp (-((v : ℂ) * (c : ℂ) ^ 2 / 2))).re =
      Real.exp (-(v : ℝ) * c ^ 2 / 2) := by
    rw [show -((v : ℂ) * (c : ℂ) ^ 2 / 2) =
        ((-(v : ℝ) * c ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hre.trans hrhs

/-- Sine expectation under a centered real Gaussian law vanishes identically. -/
theorem integral_sin_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.sin (c * x) ∂gaussianReal 0 v = 0 := by
  have hcf := charFun_gaussianReal (μ := 0) (v := v) c
  rw [charFun_apply_real] at hcf
  have him := congrArg Complex.im hcf
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (integrable_cexp_mul_I c)] at him
  simp only [Complex.imCLM_apply, (cexp_mul_real_I_re_im c _).2, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub] at him
  have hrhs : (Complex.exp (-((v : ℂ) * (c : ℂ) ^ 2 / 2))).im = 0 := by
    rw [show -((v : ℂ) * (c : ℂ) ^ 2 / 2) =
        ((-(v : ℝ) * c ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_im]
  exact him.trans hrhs

/-- Squared cosine expectation under a centered real Gaussian law:
`∫ x, cos (c * x) ^ 2 ∂gaussianReal 0 v = (1 + exp (-2 * v * c ^ 2)) / 2`. -/
theorem integral_cos_sq_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.cos (c * x) ^ 2 ∂gaussianReal 0 v = (1 + Real.exp (-2 * (v : ℝ) * c ^ 2)) / 2 := by
  have hid : ∀ x : ℝ, Real.cos (c * x) ^ 2 = (1 + Real.cos ((2 * c) * x)) / 2 := by
    intro x
    have h2 := Real.cos_two_mul (c * x)
    have hmul : 2 * (c * x) = (2 * c) * x := by ring
    rw [hmul] at h2
    linarith
  have hint : Integrable (fun x : ℝ ↦ Real.cos ((2 * c) * x)) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by simpa using Real.abs_cos_le_one _)
  simp_rw [hid, integral_div, integral_add (integrable_const 1) hint, integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_cos_gaussianReal]
  congr 3
  ring

/-- Squared sine expectation under a centered real Gaussian law:
`∫ x, sin (c * x) ^ 2 ∂gaussianReal 0 v = (1 - exp (-2 * v * c ^ 2)) / 2`. -/
theorem integral_sin_sq_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.sin (c * x) ^ 2 ∂gaussianReal 0 v = (1 - Real.exp (-2 * (v : ℝ) * c ^ 2)) / 2 := by
  have hid : ∀ x : ℝ, Real.sin (c * x) ^ 2 = (1 - Real.cos ((2 * c) * x)) / 2 := by
    intro x
    have h2 := Real.cos_two_mul_eq_one_sub (c * x)
    have hmul : 2 * (c * x) = (2 * c) * x := by ring
    rw [hmul] at h2
    linarith
  have hint : Integrable (fun x : ℝ ↦ Real.cos ((2 * c) * x)) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by simpa using Real.abs_cos_le_one _)
  simp_rw [hid, integral_div, integral_sub (integrable_const 1) hint, integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_cos_gaussianReal]
  congr 3
  ring

/-- Cross cosine–sine expectation under a centered real Gaussian law vanishes identically. -/
theorem integral_cos_mul_sin_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.cos (c * x) * Real.sin (c * x) ∂gaussianReal 0 v = 0 := by
  have hid : ∀ x : ℝ, Real.cos (c * x) * Real.sin (c * x) = Real.sin ((2 * c) * x) / 2 := by
    intro x
    have h2 := Real.sin_two_mul (c * x)
    have hmul : 2 * (c * x) = (2 * c) * x := by ring
    rw [hmul] at h2
    linarith
  simp_rw [hid, integral_div, integral_sin_gaussianReal, zero_div]

/-- Third raw moment of a centered real Gaussian law vanishes. -/
theorem integral_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂gaussianReal 0 v = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  simpa [centralMoment] using h

/-- Fourth raw moment of a centered real Gaussian law equals `3 * v ^ 2`. -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

end GaussianEval

/-! ### Uniform trigonometric and polynomial moment evaluations -/

section UniformEval

private lemma integral_uniformMeasure_eq_sub_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {f F : ℝ → ℝ} (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x) (hf : Continuous f) :
    ∫ x, f x ∂TauCeti.Probability.uniformMeasure a b = (F b - F a) / (b - a) := by
  rw [TauCeti.Probability.integral_uniformMeasure hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable a b),
    smul_eq_mul, div_eq_inv_mul]

private lemma integral_uniformMeasure_symm_of_odd {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂TauCeti.Probability.uniformMeasure (-r) r = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -r) (b := r) f
  simp only [neg_neg] at hcomp
  have hneg : ∫ x in (-r)..r, f (-x) = -(∫ x in (-r)..r, f x) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  have hint0 : ∫ x in (-r)..r, f x = 0 := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -r ≤ r), hint0, smul_zero]

/-- Cosine expectation under the uniform distribution on `(a, b]` for nonzero frequency `c`. -/
theorem integral_cos_uniformMeasure {a b : ℝ} (hab : a < b) {c : ℝ} (hc : c ≠ 0) (δ : ℝ) :
    ∫ x, Real.cos (c * x + δ) ∂TauCeti.Probability.uniformMeasure a b =
      (Real.sin (c * b + δ) - Real.sin (c * a + δ)) / (c * (b - a)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ Real.sin (c * y + δ) / c) (Real.cos (c * x + δ)) x := by
    intro x _
    have hin : HasDerivAt (fun y : ℝ ↦ c * y + δ) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const δ
    have hs := (Real.hasDerivAt_sin (c * x + δ)).comp x hin
    convert hs.div_const c using 1
    · rfl
    · field_simp [hc]
  have hcont : Continuous fun x : ℝ ↦ Real.cos (c * x + δ) := by fun_prop
  rw [integral_uniformMeasure_eq_sub_of_hasDerivAt hab hderiv hcont]
  field_simp [hc, sub_ne_zero.mpr hab.ne']

/-- Sine expectation under the uniform distribution on `(a, b]` for nonzero frequency `c`. -/
theorem integral_sin_uniformMeasure {a b : ℝ} (hab : a < b) {c : ℝ} (hc : c ≠ 0) (δ : ℝ) :
    ∫ x, Real.sin (c * x + δ) ∂TauCeti.Probability.uniformMeasure a b =
      (Real.cos (c * a + δ) - Real.cos (c * b + δ)) / (c * (b - a)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -Real.cos (c * y + δ) / c) (Real.sin (c * x + δ)) x := by
    intro x _
    have hin : HasDerivAt (fun y : ℝ ↦ c * y + δ) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const δ
    have hc' := ((Real.hasDerivAt_cos (c * x + δ)).comp x hin).neg
    convert hc'.div_const c using 1
    · rfl
    · field_simp [hc]
  have hcont : Continuous fun x : ℝ ↦ Real.sin (c * x + δ) := by fun_prop
  rw [integral_uniformMeasure_eq_sub_of_hasDerivAt hab hderiv hcont]
  field_simp [hc, sub_ne_zero.mpr hab.ne']
  ring

/-- Odd raw moments of the symmetric uniform law `uniformMeasure (-r) r` (`0 < r`) vanish. -/
theorem integral_pow_odd_uniformMeasure_symm {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂TauCeti.Probability.uniformMeasure (-r) r = 0 :=
  integral_uniformMeasure_symm_of_odd hr fun x ↦ (odd_two_mul_add_one k).neg_pow x

/-- Second moment of the symmetric uniform law `uniformMeasure (-r) r` (`0 < r`) equals
`r ^ 2 / 3`. -/
theorem integral_sq_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-r) r = r ^ 2 / 3 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -r ≤ r),
    integral_pow, smul_eq_mul]
  field_simp [hr.ne']
  ring

/-- Fourth moment of the symmetric uniform law `uniformMeasure (-r) r` (`0 < r`) equals
`r ^ 4 / 5`. -/
theorem integral_pow_four_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 4 ∂TauCeti.Probability.uniformMeasure (-r) r = r ^ 4 / 5 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -r ≤ r),
    integral_pow, smul_eq_mul]
  field_simp [hr.ne']
  ring

/-- Cosine expectation under the symmetric uniform law `uniformMeasure (-r) r` (`0 < r`) equals
`sin r / r`. -/
theorem integral_cos_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.cos x ∂TauCeti.Probability.uniformMeasure (-r) r = Real.sin r / r := by
  have h := integral_cos_uniformMeasure (a := -r) (b := r) (by linarith) one_ne_zero 0
  simp only [one_mul, add_zero, Real.sin_neg] at h
  rw [h]
  field_simp [hr.ne']

/-- Sine expectation under the symmetric uniform law `uniformMeasure (-r) r` (`0 < r`) vanishes. -/
theorem integral_sin_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.sin x ∂TauCeti.Probability.uniformMeasure (-r) r = 0 :=
  integral_uniformMeasure_symm_of_odd hr Real.sin_neg

/-- Expectation of `x * cos x` under `uniformMeasure (-r) r` (`0 < r`) vanishes by oddness. -/
theorem integral_mul_cos_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x * Real.cos x ∂TauCeti.Probability.uniformMeasure (-r) r = 0 :=
  integral_uniformMeasure_symm_of_odd hr fun x ↦ by rw [Real.cos_neg, neg_mul]

/-- Expectation of `x ^ 2 * sin x` under `uniformMeasure (-r) r` (`0 < r`) vanishes by oddness. -/
theorem integral_sq_mul_sin_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 * Real.sin x ∂TauCeti.Probability.uniformMeasure (-r) r = 0 :=
  integral_uniformMeasure_symm_of_odd hr fun x ↦ by rw [neg_sq, Real.sin_neg, mul_neg]

/-- Expectation of `x * sin x` under `uniformMeasure (-r) r` (`0 < r`) equals
`(sin r - r * cos r) / r`. -/
theorem integral_mul_sin_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x * Real.sin x ∂TauCeti.Probability.uniformMeasure (-r) r =
      (Real.sin r - r * Real.cos r) / r := by
  have hderiv : ∀ x ∈ Set.uIcc (-r) r,
      HasDerivAt (fun y : ℝ ↦ Real.sin y - y * Real.cos y) (x * Real.sin x) x := by
    intro x _
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.cos y)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    convert (Real.hasDerivAt_sin x).sub hmul using 1
    ring
  rw [integral_uniformMeasure_eq_sub_of_hasDerivAt (by linarith) hderiv
    (continuous_id.mul Real.continuous_sin), Real.sin_neg, Real.cos_neg]
  field_simp [hr.ne']
  ring

/-- Expectation of `x ^ 2 * cos x` under `uniformMeasure (-r) r` (`0 < r`) equals
`((r ^ 2 - 2) * sin r + 2 * r * cos r) / r`. -/
theorem integral_sq_mul_cos_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 * Real.cos x ∂TauCeti.Probability.uniformMeasure (-r) r =
      ((r ^ 2 - 2) * Real.sin r + 2 * r * Real.cos r) / r := by
  have hderiv : ∀ x ∈ Set.uIcc (-r) r,
      HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 2) * Real.sin y + 2 * y * Real.cos y)
        (x ^ 2 * Real.cos x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 2) * Real.sin y)
        (((2 : ℝ) * x ^ (2 - 1)) * Real.sin x + (x ^ 2 - 2) * Real.cos x) x := by
      convert (((hasDerivAt_pow 2 x).sub_const 2).mul (Real.hasDerivAt_sin x)) using 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.cos y)
        ((2 * 1) * Real.cos x + (2 * x) * (-Real.sin x)) x :=
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_cos x))
    convert h1.add h2 using 1
    ring
  rw [integral_uniformMeasure_eq_sub_of_hasDerivAt (by linarith) hderiv
    ((continuous_pow 2).mul Real.continuous_cos), neg_sq, Real.sin_neg, Real.cos_neg]
  field_simp [hr.ne']
  ring

/-- Expectation of `cos x ^ 2` under `uniformMeasure (-r) r` (`0 < r`) equals
`(1 + sin (2 * r) / (2 * r)) / 2`. -/
theorem integral_cos_sq_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.cos x ^ 2 ∂TauCeti.Probability.uniformMeasure (-r) r =
      (1 + Real.sin (2 * r) / (2 * r)) / 2 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -r ≤ r),
    integral_cos_sq, Real.cos_neg, Real.sin_neg, smul_eq_mul, Real.sin_two_mul]
  field_simp [hr.ne']
  ring

end UniformEval

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma iteratedDeriv_one_charFun_gaussianReal_std (b : ℝ) :
    iteratedDeriv 1 (charFun (gaussianReal 0 1)) b =
      -(b : ℂ) * Complex.exp (-(b : ℂ) ^ 2 / 2) := by
  have hcf : charFun (gaussianReal 0 1) = fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    ext t
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, neg_div]
  rw [iteratedDeriv_one, hcf]
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 b := by
    simpa using (hasDerivAt_id b).ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) ^ 2 / 2) (-(b : ℂ)) b := by
    convert (((hid.pow 2).neg).div_const 2) using 1
    norm_num
    ring
  convert (hexp.cexp).deriv using 1
  ring

/-- Non-vacuity witness on the standard Gaussian law `gaussianReal 0 1`: the characteristic
function derivative evaluation matches `∫ x, x * sin x ∂gaussianReal 0 1 = exp (-1 / 2)` and
`∫ x, cos x ^ 2 ∂gaussianReal 0 1 = (1 + exp (-2)) / 2`. -/
theorem witness_charFun_deriv_gaussianReal :
    iteratedDeriv 1 (charFun (gaussianReal 0 1)) 1 = -Complex.exp (-1 / 2 : ℂ) ∧
      (∫ x, x * Real.sin x ∂gaussianReal 0 1 = Real.exp (-1 / 2)) ∧
      (∫ x, Real.cos x ^ 2 ∂gaussianReal 0 1 = (1 + Real.exp (-2)) / 2) := by
  have hd1 : iteratedDeriv 1 (charFun (gaussianReal 0 1)) 1 = -Complex.exp (-1 / 2 : ℂ) := by
    simpa using iteratedDeriv_one_charFun_gaussianReal_std 1
  have hd_neg1 : iteratedDeriv 1 (charFun (gaussianReal 0 1)) (-1) =
      Complex.exp (-1 / 2 : ℂ) := by
    simpa using iteratedDeriv_one_charFun_gaussianReal_std (-1)
  have hmem : MemLp (id : ℝ → ℝ) (1 : ℕ) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 1
  have hmixed : ∫ x, x * Real.sin x ∂gaussianReal 0 1 = Real.exp (-1 / 2) := by
    have h := integral_pow_mul_prod_trig_eq_iteratedDeriv_charFun
      (P := gaussianReal 0 1) (X := id) (n := 1) hmem
      (p := 0) (q := 1) Fin.elim0 Fin.elim0 Fin.elim0 ![1] ![0] ![1]
    simp only [Measure.map_id, id_eq, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, add_zero, pow_one] at h
    rw [h]
    change Complex.re (∑ m : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1], _) = _
    let mkIdx : Fin 2 → TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1] :=
      fun k ↦ (fun j ↦ Fin.elim0 j, fun r ↦ ⟨k.1, by fin_cases r; exact k.2⟩)
    let toIdx : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1] → Fin 2 :=
      fun m ↦ ⟨(m.2 0).1, by
        have hlt := (m.2 0).2
        simpa using hlt⟩
    have hleft : ∀ m : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1], mkIdx (toIdx m) = m := by
      intro m
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext r; fin_cases r; rfl
    let e : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1] ≃ Fin 2 :=
      { toFun := toIdx
        invFun := mkIdx
        left_inv := hleft
        right_inv := fun k ↦ by ext; rfl }
    have hsum : (∑ m : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1],
        trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] m * (-Complex.I) *
          iteratedDeriv 1 (charFun (gaussianReal 0 1))
            (trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] m)) =
        Complex.exp (-1 / 2 : ℂ) := by
      have heq : ∑ m : TrigProdIdx (p := 0) (q := 1) Fin.elim0 ![1],
          trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] m * (-Complex.I) *
            iteratedDeriv 1 (charFun (gaussianReal 0 1))
              (trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] m) =
          ∑ k : Fin 2,
            trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] (mkIdx k) *
              (-Complex.I) *
              iteratedDeriv 1 (charFun (gaussianReal 0 1))
                (trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] (mkIdx k)) := by
        refine Fintype.sum_equiv e _ _ fun m ↦ ?_
        change _ = trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] (mkIdx (toIdx m)) *
            (-Complex.I) *
            iteratedDeriv 1 (charFun (gaussianReal 0 1))
              (trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] (mkIdx (toIdx m)))
        rw [hleft m]
      rw [heq, Fin.sum_univ_two]
      have hfreq0 :
          trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] (mkIdx 0) = -1 := by
        rw [trigProdFreqReal_def]
        simp [mkIdx]
      have hfreq1 :
          trigProdFreqReal Fin.elim0 ![1] Fin.elim0 ![1] (mkIdx 1) = 1 := by
        rw [trigProdFreqReal_def]
        simp [mkIdx]
      have hcoeff0 :
          trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] (mkIdx 0) =
            -(2 * Complex.I)⁻¹ := by
        rw [trigProdCoeff_def]
        simp [mkIdx]
      have hcoeff1 :
          trigProdCoeff Fin.elim0 Fin.elim0 ![0] ![1] (mkIdx 1) =
            (2 * Complex.I)⁻¹ := by
        rw [trigProdCoeff_def]
        simp [mkIdx]
      rw [hfreq0, hfreq1, hcoeff0, hcoeff1, hd_neg1, hd1]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      calc
        (-(2 * Complex.I)⁻¹ * -Complex.I * Complex.exp (-1 / 2) +
              (2 * Complex.I)⁻¹ * -Complex.I * -Complex.exp (-1 / 2)) *
            (2 * Complex.I) =
            ((2 * Complex.I) * (2 * Complex.I)⁻¹) *
              (2 * Complex.I * Complex.exp (-1 / 2)) := by ring
        _ = 1 * (2 * Complex.I * Complex.exp (-1 / 2)) := by rw [mul_inv_cancel₀ hI]
        _ = Complex.exp (-1 / 2) * (2 * Complex.I) := by ring
    rw [hsum, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  have hcos2 : ∫ x, Real.cos x ^ 2 ∂gaussianReal 0 1 = (1 + Real.exp (-2)) / 2 := by
    simpa using integral_cos_sq_gaussianReal 1 1
  exact ⟨hd1, hmixed, hcos2⟩

/-- Non-vacuity witness on the symmetric uniform distribution `uniformMeasure (-1 / 2) (1 / 2)`:
exact second moment, cosine moment, mixed moment `x * sin x`, and first derivative of its
characteristic function at `1`. -/
theorem witness_charFun_deriv_uniformMeasure :
    (∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) = 1 / 12) ∧
      (∫ x, Real.cos x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
        2 * Real.sin (1 / 2)) ∧
      (∫ x, x * Real.sin x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
        2 * Real.sin (1 / 2) - Real.cos (1 / 2)) ∧
      iteratedDeriv 1 (charFun (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2))) 1 =
        ((Real.cos (1 / 2) - 2 * Real.sin (1 / 2) : ℝ) : ℂ) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hsq : ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) = 1 / 12 := by
    rw [integral_sq_uniformMeasure_symm hr]
    norm_num
  have hcos :
      ∫ x, Real.cos x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
        2 * Real.sin (1 / 2) := by
    rw [integral_cos_uniformMeasure_symm hr]
    ring
  have hxsin :
      ∫ x, x * Real.sin x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
        2 * Real.sin (1 / 2) - Real.cos (1 / 2) := by
    rw [integral_mul_sin_uniformMeasure_symm hr]
    ring
  have hxcos :
      ∫ x, x * Real.cos x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) = 0 :=
    integral_mul_cos_uniformMeasure_symm hr
  have hmem :
      MemLp (id : ℝ → ℝ) (1 : ℕ) (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine MemLp.of_bound aestronglyMeasurable_id (1 / 2 : ℝ) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hid_cf := integral_pow_mul_cexp_eq_iteratedDeriv_charFun hmem 1
  simp only [pow_one, Complex.ofReal_one, one_mul] at hid_cf
  have hsplit :
      ∫ x, (x : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
          ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
        (∫ x, x * Real.cos x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) : ℝ) +
          ((∫ x, x * Real.sin x
              ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) : ℝ) : ℂ) *
            Complex.I := by
    have hpt : ∀ x : ℝ, (x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) =
        ((x * Real.cos x : ℝ) : ℂ) + ((x * Real.sin x : ℝ) : ℂ) * Complex.I := by
      intro x
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    simp_rw [hpt]
    have hint_c :
        Integrable (fun x : ℝ ↦ ((x * Real.cos x : ℝ) : ℂ))
          (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2)) := by
      refine (hmem.integrable (by norm_num)).norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hint_s :
        Integrable (fun x : ℝ ↦ ((x * Real.sin x : ℝ) : ℂ) * Complex.I)
          (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2)) := by
      refine (hmem.integrable (by norm_num)).norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [integral_add hint_c hint_s, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal]
  have hd1 :
      iteratedDeriv 1
          (charFun (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2))) 1 =
        ((Real.cos (1 / 2) - 2 * Real.sin (1 / 2) : ℝ) : ℂ) := by
    have hmul := congrArg (Complex.I * ·) hid_cf
    rw [← mul_assoc, show Complex.I * (-Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
      one_mul] at hmul
    rw [← hmul, hsplit, hxcos, hxsin]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  exact ⟨hsq, hcos, hxsin, hd1⟩

/-- Sharpness witness for the `MemLp` hypothesis: the standard Cauchy law `cauchyMeasure 0 1`
is a probability measure whose characteristic function `t ↦ exp (-|t|)` fails to be
differentiable at `0`, and `id` is not integrable under `cauchyMeasure 0 1`. -/
theorem witness_cauchyMeasure_not_integrable_id :
    ¬ Integrable (fun x : ℝ ↦ x) (cauchyMeasure 0 1) :=
  TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero

end Witnesses

end ProbabilityTheory
