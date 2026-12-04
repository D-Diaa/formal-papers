module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Periodic Analytic Trapezoidal Quadrature (Trefethen–Weideman Theorem 3.2)

This module develops the uniform-grid periodic trapezoidal rule on compact intervals $[a, b]$ with
values in a real vector space or complex Banach space $E$, proves its exactness on non-aliased
Fourier modes and its relation to `intervalIntegral.compositeTrapezoidal`, and establishes
exponential convergence for periodic analytic functions on horizontal strips
$\overline{\mathcal{D}_d}$ (Trefethen and Weideman 2014, Theorem 3.2), together with
real-valued, vector-valued, symmetric-interval, and sharpness witnesses.

## Main declarations

- `Quadrature.periodicTrapezoidal`, `Quadrature.periodicTrapezoidal_def`: the $n$-point periodic
  trapezoidal rule $\frac{b - a}{n} \sum_{k=0}^{n-1} f(a + k(b - a)/n)$, with algebraic linearity
  lemmas and `Quadrature.map_periodicTrapezoidal`.
- `Quadrature.compositeTrapezoidal_sub_periodicTrapezoidal`,
  `Quadrature.compositeTrapezoidal_eq_periodicTrapezoidal`: exact identity relating the composite
  and periodic trapezoidal rules, and equality when $f(a) = f(b)$.
- `Quadrature.periodicTrapezoidal_fourierMode_eq_zero`,
  `Quadrature.periodicTrapezoidal_fourierMode_of_dvd`,
  `Quadrature.periodicTrapezoidal_fourierMode_eq_ite`,
  `Quadrature.integral_fourierMode_eq_ite`,
  `Quadrature.integral_fourierMode_eq_periodicTrapezoidal`,
  `Quadrature.integral_fourierMode_eq_periodicTrapezoidal_of_natAbs_lt`: exact evaluation and
  aliasing identity for periodic Fourier modes $x \mapsto \exp(2\pi i m x / (b - a))$.
- `Quadrature.norm_integral_sub_periodicTrapezoidal_le`: Trefethen–Weideman (2014) Theorem 3.2
  for Banach-space-valued $(b - a)$-periodic analytic functions bounded on `closedStrip d`.
- `Quadrature.norm_integral_sub_periodicTrapezoidal_clm_le`,
  `Quadrature.abs_integral_sub_periodicTrapezoidal_le`,
  `Quadrature.abs_integral_sub_compositeTrapezoidal_analytic_le`,
  `Quadrature.norm_integral_sub_periodicTrapezoidal_real_le`: continuous-linear projection,
  real-valued, composite-trapezoidal, and $\mathbb{R}^m$-valued corollaries.
- `Quadrature.norm_integral_sub_periodicTrapezoidal_symm_le`,
  `Quadrature.abs_integral_sub_periodicTrapezoidal_symm_le`: symmetric interval $[-L, L]$
  specializations.
- `Quadrature.abs_integral_sub_periodicTrapezoidal_cos_two_pi_le`,
  `Quadrature.periodicTrapezoidal_cos_two_pi_one`,
  `Quadrature.periodicTrapezoidal_cos_two_pi_exact`,
  `Quadrature.integral_sub_periodicTrapezoidal_cos_two_pi_mul_nat`,
  `Quadrature.tendsto_periodicTrapezoidal_cos_bound`: non-vacuity and asymptotic sharpness
  witnesses on $z \mapsto \cos(2\pi n z)$.
-/

public section

noncomputable section

namespace Quadrature

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Real Interval

/-! ### 1. Periodic Trapezoidal Rule and Algebraic Properties -/

section Algebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The $n$-point periodic trapezoidal rule on $[a, b]$:
$\frac{b - a}{n} \sum_{k=0}^{n-1} f\!\left(a + \frac{k (b - a)}{n}\right)$
(totalized to $0$ when $n = 0$; error and exactness theorems require $n \ge 1$). -/
def periodicTrapezoidal (n : ℕ) (f : ℝ → E) (a b : ℝ) : E :=
  ((b - a) / (n : ℝ)) • ∑ k : Fin n, f (a + (k : ℝ) * (b - a) / (n : ℝ))

/-- Definitional unfolding of `Quadrature.periodicTrapezoidal`. -/
theorem periodicTrapezoidal_def (n : ℕ) (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n f a b =
      ((b - a) / (n : ℝ)) • ∑ k : Fin n, f (a + (k : ℝ) * (b - a) / (n : ℝ)) := by
  rfl

/-- With `0` quadrature nodes, `Quadrature.periodicTrapezoidal` evaluates to `0`. -/
@[simp, grind =]
theorem periodicTrapezoidal_zero_steps (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal 0 f a b = 0 := by
  simp [periodicTrapezoidal_def]

/-- On a zero-length interval `[a, a]`, `Quadrature.periodicTrapezoidal` evaluates to `0`. -/
@[simp, grind =]
theorem periodicTrapezoidal_self (n : ℕ) (f : ℝ → E) (a : ℝ) :
    periodicTrapezoidal n f a a = 0 := by
  simp [periodicTrapezoidal_def]

/-- The `1`-point periodic trapezoidal rule evaluates to `(b - a) • f a`. -/
@[simp, grind =]
theorem periodicTrapezoidal_one (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal 1 f a b = (b - a) • f a := by
  simp [periodicTrapezoidal_def]

/-- The periodic trapezoidal rule of the zero function equals `0`. -/
@[simp, grind =]
theorem periodicTrapezoidal_zero (n : ℕ) (a b : ℝ) :
    periodicTrapezoidal n (fun _ : ℝ ↦ (0 : E)) a b = 0 := by
  simp [periodicTrapezoidal_def]

/-- Pointwise additivity of `Quadrature.periodicTrapezoidal`. -/
@[simp]
theorem periodicTrapezoidal_add (n : ℕ) (f g : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n (fun x ↦ f x + g x) a b =
      periodicTrapezoidal n f a b + periodicTrapezoidal n g a b := by
  simp [periodicTrapezoidal_def, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `Quadrature.periodicTrapezoidal`. -/
@[simp]
theorem periodicTrapezoidal_smul (n : ℕ) (c : ℝ) (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n (fun x ↦ c • f x) a b = c • periodicTrapezoidal n f a b := by
  simp only [periodicTrapezoidal_def, ← Finset.smul_sum, smul_comm c]

/-- Exactness of `Quadrature.periodicTrapezoidal` on constant functions for `n ≠ 0`. -/
theorem periodicTrapezoidal_const {n : ℕ} (hn : n ≠ 0) (c : E) (a b : ℝ) :
    periodicTrapezoidal n (fun _ ↦ c) a b = (b - a) • c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [periodicTrapezoidal_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ n c, smul_smul, div_mul_cancel₀ _ hn']

/-- Congruence of `Quadrature.periodicTrapezoidal` on the $n$ grid nodes. -/
theorem periodicTrapezoidal_congr {n : ℕ} {f₁ f₂ : ℝ → E} {a b : ℝ}
    (h : ∀ k : Fin n,
      f₁ (a + (k : ℝ) * (b - a) / (n : ℝ)) = f₂ (a + (k : ℝ) * (b - a) / (n : ℝ))) :
    periodicTrapezoidal n f₁ a b = periodicTrapezoidal n f₂ a b := by
  simp only [periodicTrapezoidal_def]
  exact congrArg (((b - a) / (n : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦ h k)

/-- An $\mathbb{R}$-linear map commutes with `Quadrature.periodicTrapezoidal`. -/
theorem map_periodicTrapezoidal {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (n : ℕ) (f : ℝ → E) (a b : ℝ) :
    L (periodicTrapezoidal n f a b) = periodicTrapezoidal n (fun x ↦ L (f x)) a b := by
  simp [periodicTrapezoidal_def, map_smul, map_sum]

end Algebraic

section GroupAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pointwise negation compatibility of `Quadrature.periodicTrapezoidal`. -/
@[simp]
theorem periodicTrapezoidal_neg (n : ℕ) (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n (fun x ↦ -f x) a b = -periodicTrapezoidal n f a b := by
  simp [periodicTrapezoidal_def, Finset.sum_neg_distrib]

/-- Pointwise subtraction compatibility of `Quadrature.periodicTrapezoidal`. -/
@[simp]
theorem periodicTrapezoidal_sub (n : ℕ) (f g : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n (fun x ↦ f x - g x) a b =
      periodicTrapezoidal n f a b - periodicTrapezoidal n g a b := by
  simp [periodicTrapezoidal_def, Finset.sum_sub_distrib, smul_sub]

end GroupAlgebraic

section ComplexAlgebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℂ E] [SMulCommClass ℂ ℝ E]

/-- Complex scalar homogeneity of `Quadrature.periodicTrapezoidal`. -/
@[simp]
theorem periodicTrapezoidal_smul_complex (n : ℕ) (c : ℂ) (f : ℝ → E) (a b : ℝ) :
    periodicTrapezoidal n (fun x ↦ c • f x) a b = c • periodicTrapezoidal n f a b := by
  simp only [periodicTrapezoidal_def, ← Finset.smul_sum, smul_comm c]

end ComplexAlgebraic

/-! ### 2. Bridge to Composite Trapezoidal Rule and Fourier Mode Exactness -/

section BridgeAndModes

/-- Exact difference between `intervalIntegral.compositeTrapezoidal` and
`Quadrature.periodicTrapezoidal` for `n ≠ 0`. -/
theorem compositeTrapezoidal_sub_periodicTrapezoidal (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    intervalIntegral.compositeTrapezoidal f a b n - periodicTrapezoidal n f a b =
      ((b - a) / (2 * (n : ℝ))) * (f b - f a) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f a b hn,
    intervalIntegral.trapezoidalStep_def, periodicTrapezoidal_def, smul_eq_mul]
  have hsum : (∑ k : Fin n, f (a + (k : ℝ) * (b - a) / (n : ℝ))) =
      f a + ∑ k ∈ Finset.Ico 1 n, f (intervalIntegral.trapezoidalNode a b n k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (a + (k : ℝ) * (b - a) / (n : ℝ))),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn_pos]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, mul_div_assoc]
  rw [hsum]
  field_simp
  ring

/-- For any `f : ℝ → ℝ` satisfying `f a = f b` and `n ≠ 0`,
`intervalIntegral.compositeTrapezoidal` coincides with `Quadrature.periodicTrapezoidal`. -/
theorem compositeTrapezoidal_eq_periodicTrapezoidal {f : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hper : f a = f b) :
    intervalIntegral.compositeTrapezoidal f a b n = periodicTrapezoidal n f a b := by
  have h := compositeTrapezoidal_sub_periodicTrapezoidal f a b hn
  rw [hper, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

private lemma sum_fin_exp_fourier_eq_ite {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    (∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hsum : (∑ k : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ))) =
      ∑ k ∈ Finset.range n, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hζ_one : ζ = 1 ↔ (n : ℤ) ∣ m := by
    dsimp [ζ]
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hC : (m : ℂ) = ((q : ℤ) : ℂ) * (n : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : (m : ℂ) / (n : ℂ) = (q : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hq
        exact (div_eq_iff hnC).mp hdiv
      exact_mod_cast (show (m : ℂ) = ((n : ℤ) * q : ℤ) by push_cast; rw [mul_comm]; exact hC)
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      push_cast
      field_simp [hnC]
  split_ifs with hdvd
  · have hζ : ζ = 1 := hζ_one.mpr hdvd
    simp [hζ]
  · have hζ : ζ ≠ 1 := fun h ↦ hdvd (hζ_one.mp h)
    rw [geom_sum_eq hζ]
    have hζn : ζ ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζn, sub_self, zero_div]

private lemma periodicTrapezoidal_fourierMode_aux {n : ℕ} (hn : n ≠ 0) (m : ℤ) (a b : ℝ) :
    periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b =
      if (n : ℤ) ∣ m then
        ((b - a : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * a / (b - a))
      else 0 := by
  by_cases hab : b = a
  · subst hab
    simp [periodicTrapezoidal_self]
  · have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h_factor : ∀ k : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            ((a + (k : ℝ) * (b - a) / (n : ℝ) : ℝ) : ℂ) / ((b : ℂ) - (a : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (a : ℂ) / ((b : ℂ) - (a : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hba, hnC]
    rw [periodicTrapezoidal_def, Complex.real_smul]
    simp_rw [h_factor, ← Finset.mul_sum, sum_fin_exp_fourier_eq_ite hn m]
    split_ifs
    · rw [Complex.ofReal_sub]
      push_cast
      field_simp [hnC]
    · rw [mul_zero, mul_zero]

/-- Exactness of `Quadrature.periodicTrapezoidal` on non-aliased Fourier modes:
if `¬ (n : ℤ) ∣ m`, the $n$-point periodic trapezoidal rule annihilates
$x \mapsto \exp(2\pi i m x / (b - a))$. -/
theorem periodicTrapezoidal_fourierMode_eq_zero {n : ℕ} {m : ℤ} (a b : ℝ)
    (hm : ¬ (n : ℤ) ∣ m) :
    periodicTrapezoidal n
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact periodicTrapezoidal_zero_steps _ a b
  · rw [periodicTrapezoidal_fourierMode_aux hn m a b, ite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- Exact evaluation of `Quadrature.periodicTrapezoidal` on aliased Fourier modes:
if `n ≠ 0` and `(n : ℤ) ∣ m`, the $n$-point periodic trapezoidal rule evaluates
$x \mapsto \exp(2\pi i m x / (b - a))$ to $(b - a)\exp(2\pi i m a / (b - a))$. -/
theorem periodicTrapezoidal_fourierMode_of_dvd {n : ℕ} (hn : n ≠ 0) {m : ℤ} (a b : ℝ)
    (hm : (n : ℤ) ∣ m) :
    periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b =
      ((b - a : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * a / (b - a)) := by
  rw [periodicTrapezoidal_fourierMode_aux hn m a b, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Aliasing evaluation formula for `Quadrature.periodicTrapezoidal` on Fourier modes
for `n ≠ 0`. -/
theorem periodicTrapezoidal_fourierMode_eq_ite {n : ℕ} (hn : n ≠ 0) (m : ℤ) (a b : ℝ) :
    periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b =
      if (n : ℤ) ∣ m then
        ((b - a : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * a / (b - a))
      else 0 :=
  periodicTrapezoidal_fourierMode_aux hn m a b

/-- Exact integral of a $(b - a)$-periodic Fourier mode over $[a, b]$. -/
theorem integral_fourierMode_eq_ite (m : ℤ) (a b : ℝ) :
    (∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) =
      if m = 0 then ((b - a : ℝ) : ℂ) else 0 := by
  by_cases hab : b = a
  · subst hab
    simp
  · split_ifs with hm
    · subst hm
      simp [Complex.real_smul]
    · have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
      have hc : 2 * Real.pi * Complex.I * (m : ℂ) / ((b : ℂ) - (a : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hm, hba]
      let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / ((b : ℂ) - (a : ℂ))
      have hderiv : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / ((b : ℂ) - (a : ℂ))))
            x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℂ ↦ c * t) c (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_mul c
        have hexp := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ) hlin).div_const c
        have hcomp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (c * (x : ℂ)) * c / c) x := by
          simpa [Function.comp_def] using hexp.comp_ofReal
        refine hcomp.congr_deriv ?_
        rw [mul_div_cancel_right₀ _ hc]
        congr 1
        dsimp [c]
        ring
      have hint : IntervalIntegrable
          (fun x : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / ((b : ℂ) - (a : ℂ))))
          volume a b :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hper : Complex.exp (c * (b : ℂ)) = Complex.exp (c * (a : ℂ)) := by
        have harg : c * (b : ℂ) = c * (a : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c]
          field_simp [hba]
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self]

/-- Exactness of `Quadrature.periodicTrapezoidal` on Fourier modes whenever `m = 0` or
`¬ (n : ℤ) ∣ m` (with `n ≠ 0`). -/
theorem integral_fourierMode_eq_periodicTrapezoidal {n : ℕ} (hn : n ≠ 0) {m : ℤ} (a b : ℝ)
    (hm : m = 0 ∨ ¬ (n : ℤ) ∣ m) :
    (∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) =
      periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b := by
  rw [integral_fourierMode_eq_ite m a b, periodicTrapezoidal_fourierMode_eq_ite hn m a b]
  rcases hm with rfl | hndvd
  · simp
  · by_cases hm0 : m = 0
    · exfalso; exact hndvd (hm0 ▸ dvd_zero _)
    · simp [hm0, hndvd]

/-- Exactness of `Quadrature.periodicTrapezoidal` on all Fourier modes of frequency
`m.natAbs < n`. -/
theorem integral_fourierMode_eq_periodicTrapezoidal_of_natAbs_lt {n : ℕ} {m : ℤ} (a b : ℝ)
    (hm : m.natAbs < n) :
    (∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) =
      periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x / (b - a))) a b := by
  have hn : n ≠ 0 := by omega
  refine integral_fourierMode_eq_periodicTrapezoidal hn a b ?_
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · refine Or.inr ?_
    intro hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) (Int.natCast_dvd.mp hdvd)
    omega

end BridgeAndModes

/-! ### 3. Trefethen–Weideman (2014) Theorem 3.2: Exponential Convergence on Analytic Strips -/

section TrefethenTheorem

private lemma affine_rescale_mem_openStrip {a b d : ℝ} (hab : a < b) {w : ℂ}
    (hw : w ∈ openStrip (d / (b - a))) :
    (a : ℂ) + ((b - a : ℝ) : ℂ) * w ∈ openStrip d := by
  have hP : 0 < b - a := sub_pos.mpr hab
  rw [mem_openStrip_iff] at hw ⊢
  have him : ((a : ℂ) + ((b - a : ℝ) : ℂ) * w).im = (b - a) * w.im := by
    simp
  rw [him, abs_mul, abs_of_pos hP]
  exact (lt_div_iff₀' hP).mp hw

private lemma affine_rescale_mem_closedStrip {a b d : ℝ} (hab : a < b) {w : ℂ}
    (hw : w ∈ closedStrip (d / (b - a))) :
    (a : ℂ) + ((b - a : ℝ) : ℂ) * w ∈ closedStrip d := by
  have hP : 0 < b - a := sub_pos.mpr hab
  rw [mem_closedStrip_iff] at hw ⊢
  have him : ((a : ℂ) + ((b - a : ℝ) : ℂ) * w).im = (b - a) * w.im := by
    simp
  rw [him, abs_mul, abs_of_pos hP]
  exact (le_div_iff₀' hP).mp hw

private lemma periodic_add_one_of_rescale {E : Type*} {f : ℂ → E} {a b d : ℝ} (hab : a < b)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z) {w : ℂ}
    (hw : w ∈ closedStrip (d / (b - a))) :
    f ((a : ℂ) + ((b - a : ℝ) : ℂ) * (w + 1)) = f ((a : ℂ) + ((b - a : ℝ) : ℂ) * w) := by
  have hz : (a : ℂ) + ((b - a : ℝ) : ℂ) * w ∈ closedStrip d :=
    affine_rescale_mem_closedStrip hab hw
  have heq : (a : ℂ) + ((b - a : ℝ) : ℂ) * (w + 1) =
      ((a : ℂ) + ((b - a : ℝ) : ℂ) * w) + ((b : ℂ) - (a : ℂ)) := by
    push_cast
    ring
  rw [heq]
  exact hper _ hz

private lemma fourier_coeff_decay_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {δ M : ℝ} (hδ : 0 < δ)
    (hg_per : ∀ w ∈ closedStrip δ, g (w + 1) = g w)
    (hg_diff : DifferentiableOn ℂ g (openStrip δ))
    (hg_cont : ContinuousOn g (closedStrip δ))
    (hg_bound : ∀ w ∈ closedStrip δ, ‖g w‖ ≤ M) (k : ℤ) :
    ‖∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • g t‖ ≤
      M * Real.exp (-2 * Real.pi * |(k : ℝ)| * δ) := by
  let c : ℝ := if 0 ≤ k then -δ else δ
  have hc_abs : |c| = δ := by
    dsimp [c]
    split_ifs <;> simp [abs_of_pos hδ]
  have hkc : (k : ℝ) * c = -|(k : ℝ)| * δ := by
    dsimp [c]
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg hkR]
      ring
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      rw [abs_of_nonpos hkR]
      ring
  let F : ℂ → E := fun w ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * w) • g w
  have hrect_closed : ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), c]]) ⊆ closedStrip δ := by
    intro w hw
    rw [mem_closedStrip_iff]
    have hw_im : w.im ∈ uIcc 0 c := hw.2
    rw [uIcc_comm] at hw_im
    rcases le_total 0 c with hc0 | hc0
    · rw [uIcc_of_ge hc0] at hw_im
      rw [abs_of_nonneg hw_im.1]
      exact hw_im.2.trans (by rw [← hc_abs, abs_of_nonneg hc0])
    · rw [uIcc_of_le hc0] at hw_im
      rw [abs_of_nonpos hw_im.2, ← hc_abs, abs_of_nonpos hc0]
      linarith [hw_im.1]
  have hrect_open :
      (Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ℂ Ioo (min (0 : ℝ) c) (max (0 : ℝ) c)) ⊆
        openStrip δ := by
    intro w hw
    rw [mem_openStrip_iff]
    have hw_im : w.im ∈ Ioo (min 0 c) (max 0 c) := hw.2
    rcases le_total 0 c with hc0 | hc0
    · rw [min_eq_left hc0, max_eq_right hc0] at hw_im
      rw [abs_of_pos hw_im.1]
      exact hw_im.2.trans_le (by rw [← hc_abs, abs_of_nonneg hc0])
    · rw [min_eq_right hc0, max_eq_left hc0] at hw_im
      rw [abs_of_neg hw_im.2, ← hc_abs, abs_of_nonpos hc0]
      linarith [hw_im.1]
  have hF_cont : ContinuousOn F ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), c]]) := by
    refine ContinuousOn.smul ?_ (hg_cont.mono hrect_closed)
    exact (Continuous.continuousOn (by fun_prop))
  have hF_diff : DifferentiableOn ℂ F
      (Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) ×ℂ Ioo (min (0 : ℝ) c) (max (0 : ℝ) c)) := by
    refine DifferentiableOn.smul ?_ (hg_diff.mono hrect_open)
    exact Differentiable.differentiableOn (by fun_prop)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (0 : ℂ) ((1 : ℂ) + (c : ℂ) * Complex.I)
    (by simpa using hF_cont) (by simpa using hF_diff)
  simp only [zero_re, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, zero_im, add_im, one_im, mul_im, zero_add] at hcauchy
  have hvert : (∫ y in (0 : ℝ)..c, F ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in (0 : ℝ)..c, F ((y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy_strip : (y : ℂ) * Complex.I ∈ closedStrip δ := by
      have h0 : ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ [[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), c]] :=
        ⟨by simp, by simpa using hy⟩
      rw [Complex.ofReal_zero, zero_add] at h0
      exact hrect_closed h0
    have hper_y : g ((1 : ℂ) + (y : ℂ) * Complex.I) = g ((y : ℂ) * Complex.I) := by
      rw [add_comm]
      exact hg_per _ hy_strip
    have hexp_y :
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((y : ℂ) * Complex.I)) := by
      have harg : -2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I) =
          -2 * Real.pi * Complex.I * (k : ℂ) * ((y : ℂ) * Complex.I) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp [F]
    rw [hexp_y, hper_y]
  have heq : (∫ t in (0 : ℝ)..1, F (t : ℂ)) =
      ∫ t in (0 : ℝ)..1, F ((t : ℂ) + (c : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, zero_add] at hcauchy
    rw [hvert, add_sub_cancel_right] at hcauchy
    exact sub_eq_zero.mp hcauchy
  rw [show (∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • g t) =
      ∫ t in (0 : ℝ)..1, F (t : ℂ) from rfl, heq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * Real.exp (-2 * Real.pi * |(k : ℝ)| * δ)) fun t ht ↦ ?_).trans_eq (by simp)
  have ht_mem : (t : ℂ) + (c : ℂ) * Complex.I ∈ [[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), c]] :=
    ⟨by simpa using (uIoc_subset_uIcc ht), by simp [right_mem_uIcc]⟩
  have hstrip : (t : ℂ) + (c : ℂ) * Complex.I ∈ closedStrip δ := hrect_closed ht_mem
  have hnorm_g : ‖g ((t : ℂ) + (c : ℂ) * Complex.I)‖ ≤ M := hg_bound _ hstrip
  have hnorm_exp :
      ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I))‖ =
        Real.exp (-2 * Real.pi * |(k : ℝ)| * δ) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : (-2 * Real.pi * Complex.I * (k : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I)).re =
        2 * Real.pi * ((k : ℝ) * c) := by
      simp only [mul_re, mul_im, neg_re, neg_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
        I_re, I_im, intCast_re, intCast_im, add_re, add_im]
      ring
    rw [hre, hkc]
    ring
  dsimp [F]
  rw [norm_smul, hnorm_exp, mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm_g (Real.exp_pos _).le

private lemma hasSum_fourier_series_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {δ M : ℝ} (hδ : 0 < δ)
    (hg_per : ∀ w ∈ closedStrip δ, g (w + 1) = g w)
    (hg_diff : DifferentiableOn ℂ g (openStrip δ))
    (hg_cont : ContinuousOn g (closedStrip δ))
    (hg_bound : ∀ w ∈ closedStrip δ, ‖g w‖ ≤ M) :
    let c : ℤ → E := fun k ↦
      ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • g t
    (Summable fun k : ℤ ↦ ‖c k‖) ∧
      ∀ t : ℝ, HasSum
        (fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • c k) (g t) := by
  intro c
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hg_bound 0 (by simp [hδ.le]))
  have hdecay : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-2 * Real.pi * |(k : ℝ)| * δ) :=
    fourier_coeff_decay_strip hδ hg_per hg_diff hg_cont hg_bound
  have hr_lt : Real.exp (-2 * Real.pi * δ) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hδ])
  have h_geom_nat : Summable (fun j : ℕ ↦ M * Real.exp (-2 * Real.pi * (j : ℝ) * δ)) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left M).congr
      fun j ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have hsum_norm : Summable (fun k : ℤ ↦ ‖c k‖) := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) h_geom_nat
      have hj := hdecay (j : ℤ)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [Int.cast_natCast, abs_of_nonneg hj_nn] at hj
      exact hj
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (h_geom_nat.comp_injective Nat.succ_injective)
      have hj := hdecay (-((j : ℤ) + 1))
      have habs : |((-((j : ℤ) + 1) : ℤ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
      rw [habs] at hj
      exact hj
  refine ⟨hsum_norm, fun t ↦ ?_⟩
  have hreal_cont : ContinuousOn (fun x : ℝ ↦ g (x : ℂ)) (Icc 0 1) :=
    hg_cont.comp continuous_ofReal.continuousOn fun x _ ↦ by simp [hδ.le]
  have h01 : g ((0 : ℝ) : ℂ) = g ((1 : ℝ) : ℂ) := by
    simpa using (hg_per 0 (by simp [hδ.le])).symm
  let G : UnitAddCircle → E := AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ ↦ g (x : ℂ))
  have hG_cont : Continuous G := AddCircle.liftIco_zero_continuous h01 (by simpa using hreal_cont)
  have hsum_terms : ∀ s : ℝ,
      Summable (fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) • c k) :=
    fun s ↦ Summable.of_norm <| by
      refine hsum_norm.congr fun k ↦ ?_
      rw [norm_smul, show 2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ) =
          ((2 * Real.pi * (k : ℝ) * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  let S : ℝ → E := fun s ↦
    ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) • c k
  have h_dual : ∀ (ℓ : StrongDual ℂ E) (s : ℝ), ℓ (S s) = ℓ (g (s : ℂ)) := by
    intro ℓ s
    let φ : C(UnitAddCircle, ℂ) := ⟨fun u ↦ ℓ (G u), ℓ.continuous.comp hG_cont⟩
    have hφ_coeff : ∀ k : ℤ, _root_.fourierCoeff φ k = ℓ (c k) := by
      intro k
      rw [_root_.fourierCoeff_eq_intervalIntegral φ k 0, zero_add, one_div_one, one_smul]
      have h_int : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) • g x)
          volume 0 1 := by
        have hcont_exp : Continuous fun x : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by fun_prop
        exact (hcont_exp.continuousOn.smul hreal_cont).intervalIntegrable_of_Icc zero_le_one
      have hcomm := ℓ.intervalIntegral_comp_comm h_int
      rw [← hcomm]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
      change _root_.fourier (-k) (x : UnitAddCircle) • ℓ (G (x : UnitAddCircle)) =
        ℓ (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) • g (x : ℂ))
      rw [_root_.fourier_coe_apply, Complex.ofReal_one, div_one]
      dsimp [G]
      rw [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hx)]
      simp only [ℓ.map_smul, smul_eq_mul]
      congr 2
      push_cast
      ring
    have hφ_sum : Summable (_root_.fourierCoeff φ) := by
      refine Summable.of_norm ?_
      refine (hsum_norm.mul_left ‖ℓ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [hφ_coeff k]
      exact ℓ.le_opNorm (c k)
    have hpt := _root_.has_pointwise_sum_fourier_series_of_summable hφ_sum (s : UnitAddCircle)
    have hpt' : HasSum
        (fun k : ℤ ↦ ℓ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) • c k))
        (ℓ (g (s : ℂ))) := by
      have hG_per : Function.Periodic (fun x : ℝ ↦ g (x : ℂ)) 1 := fun x ↦ by
        simpa [Complex.ofReal_add] using hg_per (x : ℂ) (by simp [hδ.le])
      have hGs : G (s : UnitAddCircle) = g (s : ℂ) := by
        obtain ⟨q, hq, _⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one s 0
        have heq_u : ((s + q • (1 : ℝ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
          rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
        calc
          G (s : UnitAddCircle) = G ((s + q • (1 : ℝ) : ℝ) : UnitAddCircle) :=
            congrArg G heq_u.symm
          _ = g ((s + q • (1 : ℝ) : ℝ) : ℂ) :=
            AddCircle.liftIco_zero_coe_apply (by simpa using hq)
          _ = g (s : ℂ) := hG_per.zsmul q s
      rw [← hGs]
      refine hpt.congr_fun fun k ↦ ?_
      rw [hφ_coeff k, _root_.fourier_coe_apply, Complex.ofReal_one, div_one]
      simp only [ℓ.map_smul, smul_eq_mul, mul_comm]
    have hS : HasSum
        (fun k : ℤ ↦ ℓ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)) • c k))
        (ℓ (S s)) :=
      ℓ.hasSum (hsum_terms s).hasSum
    exact hS.unique hpt'
  have hS_eq : S t = g (t : ℂ) := by
    by_contra hne
    obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℂ (S t - g (t : ℂ))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : ℓ (S t - g (t : ℂ)) = 0 := by rw [map_sub, h_dual ℓ t, sub_self]
    have hnorm0 : ‖S t - g (t : ℂ)‖ = 0 := Complex.ofReal_eq_zero.mp (hℓ.symm.trans h0)
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne) hnorm0
  rw [← hS_eq]
  exact (hsum_terms t).hasSum

private lemma norm_sub_tsum_fourier_multiples_le
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {c : ℤ → E} {δ M : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n)
    (hc_sum : Summable (fun k : ℤ ↦ ‖c k‖))
    (hc_bound : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-2 * Real.pi * |(k : ℝ)| * δ)) :
    ‖c 0 - ∑' m : ℤ, c (m * (n : ℤ))‖ ≤
      (2 * M) / (Real.exp (2 * Real.pi * δ * (n : ℝ)) - 1) := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hM0 : 0 ≤ M := by
    have h0 := hc_bound 0
    simpa using (norm_nonneg (c 0)).trans h0
  have h_sub_sum : Summable (fun m : ℤ ↦ c (m * (n : ℤ))) :=
    (Summable.of_norm hc_sum).comp_injective (mul_left_injective₀ hn0)
  have h_sub_norm : Summable (fun m : ℤ ↦ ‖c (m * (n : ℤ))‖) :=
    hc_sum.comp_injective (mul_left_injective₀ hn0)
  have ha_pos : Summable (fun j : ℕ ↦ c (((j : ℤ) + 1) * (n : ℤ))) :=
    h_sub_sum.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have ha_neg : Summable (fun j : ℕ ↦ c ((-((j : ℤ) + 1)) * (n : ℤ))) :=
    h_sub_sum.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have ha_pos_norm : Summable (fun j : ℕ ↦ ‖c (((j : ℤ) + 1) * (n : ℤ))‖) :=
    h_sub_norm.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have ha_neg_norm : Summable (fun j : ℕ ↦ ‖c ((-((j : ℤ) + 1)) * (n : ℤ))‖) :=
    h_sub_norm.comp_injective
      ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have hsplit : c 0 - ∑' m : ℤ, c (m * (n : ℤ)) =
      -((∑' j : ℕ, c ((-((j : ℤ) + 1)) * (n : ℤ))) +
        ∑' j : ℕ, c (((j : ℤ) + 1) * (n : ℤ))) := by
    have hts := tsum_of_add_one_of_neg_add_one (f := fun m : ℤ ↦ c (m * (n : ℤ))) ha_pos ha_neg
    simp only [zero_mul] at hts
    rw [hts]
    abel
  rw [hsplit, norm_neg]
  let r : ℝ := Real.exp (-2 * Real.pi * δ * (n : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < 2 * Real.pi * δ * (n : ℝ) := by positivity
    linarith)
  have hr_sum : HasSum (fun j : ℕ ↦ M * (r * r ^ j)) (M * (r * (1 - r)⁻¹)) :=
    ((hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left r).mul_left M
  have h_term_eq : ∀ j : ℕ,
      M * (r * r ^ j) = M * Real.exp (-2 * Real.pi * (((j + 1 : ℕ) : ℝ) * (n : ℝ)) * δ) := by
    intro j
    dsimp [r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have h_pos_bound : ∀ j : ℕ, ‖c (((j : ℤ) + 1) * (n : ℤ))‖ ≤ M * (r * r ^ j) := by
    intro j
    rw [h_term_eq j]
    have h := hc_bound (((j : ℤ) + 1) * (n : ℤ))
    have habs : |((((j : ℤ) + 1) * (n : ℤ) : ℤ) : ℝ)| = ((j + 1 : ℕ) : ℝ) * (n : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [habs] at h
    exact h
  have h_neg_bound : ∀ j : ℕ, ‖c ((-((j : ℤ) + 1)) * (n : ℤ))‖ ≤ M * (r * r ^ j) := by
    intro j
    rw [h_term_eq j]
    have h := hc_bound ((-((j : ℤ) + 1)) * (n : ℤ))
    have habs : |(((-((j : ℤ) + 1)) * (n : ℤ) : ℤ) : ℝ)| = ((j + 1 : ℕ) : ℝ) * (n : ℝ) := by
      push_cast
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [habs] at h
    exact h
  have h1 : ‖∑' j : ℕ, c ((-((j : ℤ) + 1)) * (n : ℤ))‖ ≤ M * (r * (1 - r)⁻¹) :=
    (norm_tsum_le_tsum_norm ha_neg_norm).trans
      ((Summable.tsum_le_tsum h_neg_bound ha_neg_norm hr_sum.summable).trans_eq hr_sum.tsum_eq)
  have h2 : ‖∑' j : ℕ, c (((j : ℤ) + 1) * (n : ℤ))‖ ≤ M * (r * (1 - r)⁻¹) :=
    (norm_tsum_le_tsum_norm ha_pos_norm).trans
      ((Summable.tsum_le_tsum h_pos_bound ha_pos_norm hr_sum.summable).trans_eq hr_sum.tsum_eq)
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  have hinv_eq : r * (1 - r)⁻¹ = (Real.exp (2 * Real.pi * δ * (n : ℝ)) - 1)⁻¹ := by
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
    have hexp_inv : Real.exp (2 * Real.pi * δ * (n : ℝ)) = r⁻¹ := by
      dsimp [r]
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_inv]
    field_simp [hr_ne, h1r_ne]
  rw [hinv_eq, div_eq_mul_inv]
  ring

/-- **Trefethen–Weideman (2014) Theorem 3.2 (Banach-space form)**:
if $f : \mathbb{C} \to E$ takes values in a complex Banach space $E$, is $(b - a)$-periodic on the
closed horizontal strip $\overline{\mathcal{D}_d}$ ($d > 0$), holomorphic on the open strip
$\mathcal{D}_d$, continuous on $\overline{\mathcal{D}_d}$, and uniformly bounded by $M$ on
$\overline{\mathcal{D}_d}$, then for every $n \ge 1$,
$\left\|\int_a^b f(x)\,\mathrm{d}x - T_n(f; a, b)\right\| \le
\frac{2 (b - a) M}{\exp(2\pi d n / (b - a)) - 1}$. -/
theorem norm_integral_sub_periodicTrapezoidal_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {a b d M : ℝ} {n : ℕ}
    (hab : a < b) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M) :
    ‖(∫ x in a..b, f x) - periodicTrapezoidal n (fun x : ℝ ↦ f x) a b‖ ≤
      (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) := by
  let P : ℝ := b - a
  have hP : 0 < P := sub_pos.mpr hab
  have hδ : 0 < d / P := div_pos hd hP
  let g : ℂ → E := fun w ↦ f ((a : ℂ) + (P : ℂ) * w)
  have hg_per : ∀ w ∈ closedStrip (d / P), g (w + 1) = g w := fun w hw ↦
    periodic_add_one_of_rescale hab hper hw
  have haff_cont : Continuous (fun w : ℂ ↦ (a : ℂ) + (P : ℂ) * w) := by fun_prop
  have haff_diff : Differentiable ℂ (fun w : ℂ ↦ (a : ℂ) + (P : ℂ) * w) := by fun_prop
  have hg_diff : DifferentiableOn ℂ g (openStrip (d / P)) :=
    hdiff.comp haff_diff.differentiableOn fun _ hw ↦ affine_rescale_mem_openStrip hab hw
  have hg_cont : ContinuousOn g (closedStrip (d / P)) :=
    hcont.comp haff_cont.continuousOn fun _ hw ↦ affine_rescale_mem_closedStrip hab hw
  have hg_bound : ∀ w ∈ closedStrip (d / P), ‖g w‖ ≤ M := fun w hw ↦
    hbound _ (affine_rescale_mem_closedStrip hab hw)
  let c : ℤ → E := fun k ↦
    ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • g t
  obtain ⟨hc_sum, hg_hasSum⟩ := hasSum_fourier_series_strip hδ hg_per hg_diff hg_cont hg_bound
  have hc_decay : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-2 * Real.pi * |(k : ℝ)| * (d / P)) :=
    fourier_coeff_decay_strip hδ hg_per hg_diff hg_cont hg_bound
  have hc0_int : (∫ x in a..b, f x) = P • c 0 := by
    have hsub := intervalIntegral.smul_integral_comp_add_mul (fun x : ℝ ↦ f (x : ℂ)) P a
      (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one] at hsub
    have haP : a + P = b := by dsimp [P]; ring
    rw [haP] at hsub
    have hc0_eq : c 0 = ∫ t in (0 : ℝ)..1, f ((a + P * t : ℝ) : ℂ) := by
      simp only [c, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g]
      push_cast
      rfl
    rw [hc0_eq, hsub]
  have htrap_eq : periodicTrapezoidal n (fun x : ℝ ↦ f x) a b =
      P • ∑' m : ℤ, c (m * (n : ℤ)) := by
    have hn0 : n ≠ 0 := by omega
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hfin_sum : HasSum (fun k : ℤ ↦
        (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) • c k)
        (∑ j : Fin n, g (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
      have h := hasSum_sum (s := Finset.univ) fun (j : Fin n) _ ↦
        hg_hasSum ((j : ℝ) / (n : ℝ))
      refine h.congr_fun fun k ↦ ?_
      rw [← Finset.sum_smul]
    have hcoeff_simp : (fun k : ℤ ↦
        (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) • c k) =
        fun k : ℤ ↦ if (n : ℤ) ∣ k then (n : ℂ) • c k else 0 := by
      ext k
      have hs : (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
            (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
          if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
        simpa [Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc] using
          sum_fin_exp_fourier_eq_ite hn0 k
      rw [hs]
      split_ifs <;> simp
    rw [hcoeff_simp] at hfin_sum
    have hscaled := hfin_sum.const_smul ((n : ℝ)⁻¹)
    have hscaled' : HasSum (fun k : ℤ ↦ if (n : ℤ) ∣ k then c k else 0)
        ((n : ℝ)⁻¹ • ∑ j : Fin n, g (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
      refine hscaled.congr_fun fun k ↦ ?_
      split_ifs
      · rw [← Complex.ofReal_natCast, Complex.coe_smul, smul_smul, inv_mul_cancel₀ hnR, one_smul]
      · simp
    have h_bij : HasSum (fun m : ℤ ↦ c (m * (n : ℤ)))
        ((n : ℝ)⁻¹ • ∑ j : Fin n, g (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
      have hinj : Function.Injective (fun m : ℤ ↦ m * (n : ℤ)) :=
        mul_left_injective₀ (by omega : (n : ℤ) ≠ 0)
      have h_iff := (hinj.hasSum_iff (f := fun k : ℤ ↦ if (n : ℤ) ∣ k then c k else 0)
        (a := (n : ℝ)⁻¹ • ∑ j : Fin n, g (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) ?_).mpr hscaled'
      · refine h_iff.congr_fun fun m ↦ ?_
        simp [dvd_mul_left]
      · intro k hk
        have hndvd : ¬ (n : ℤ) ∣ k := by
          intro ⟨m, hm⟩
          exact hk ⟨m, by dsimp; rw [mul_comm, hm]⟩
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hndvd
    rw [h_bij.tsum_eq, periodicTrapezoidal_def]
    have hgrid : (∑ j : Fin n, g (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        ∑ j : Fin n, f ((a + (j : ℝ) * (b - a) / (n : ℝ) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g, P]
      congr 2
      push_cast
      ring
    rw [hgrid, smul_smul, div_eq_mul_inv]
  rw [hc0_int, htrap_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hP.le]
  have htail := norm_sub_tsum_fourier_multiples_le hδ hn hc_sum hc_decay
  refine (mul_le_mul_of_nonneg_left htail hP.le).trans_eq ?_
  dsimp [P]
  rw [mul_div_assoc', show (b - a) * (2 * M) = 2 * (b - a) * M by ring,
    show 2 * Real.pi * (d / (b - a)) * (n : ℝ) = 2 * Real.pi * d * (n : ℝ) / (b - a) by ring]

/-- Continuous $\mathbb{R}$-linear projection corollary of
`Quadrature.norm_integral_sub_periodicTrapezoidal_le`: for any real Banach space $F$ and
continuous $\mathbb{R}$-linear map $L : E \to_{\mathbb{R}} F$, if $g : \mathbb{R} \to F$ agrees
with $L \circ f$ on $[a, b]$, then
$\left\|\int_a^b g(x)\,\mathrm{d}x - T_n(g; a, b)\right\| \le
\|L\|\,\frac{2 (b - a) M}{\exp(2\pi d n / (b - a)) - 1}$. -/
theorem norm_integral_sub_periodicTrapezoidal_clm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℂ → E} {g : ℝ → F} {a b d M : ℝ} {n : ℕ}
    (hab : a < b) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M)
    (hg : ∀ x ∈ Set.Icc a b, L (f x) = g x) :
    ‖(∫ x in a..b, g x) - periodicTrapezoidal n g a b‖ ≤
      ‖L‖ * ((2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1)) := by
  have hf_cont : ContinuousOn (fun x : ℝ ↦ f x) (Icc a b) :=
    hcont.comp continuous_ofReal.continuousOn fun x _ ↦ by simp [hd.le]
  have hf_int : IntervalIntegrable (fun x : ℝ ↦ f x) volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab.le
  have hint_eq : (∫ x in a..b, g x) = L (∫ x in a..b, f x) := by
    rw [← L.intervalIntegral_comp_comm hf_int]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    exact (hg x hx).symm
  have htrap_eq : periodicTrapezoidal n g a b =
      L (periodicTrapezoidal n (fun x : ℝ ↦ f x) a b) := by
    have hmap : L (periodicTrapezoidal n (fun x : ℝ ↦ f x) a b) =
        periodicTrapezoidal n (fun x : ℝ ↦ L (f x)) a b :=
      map_periodicTrapezoidal L.toLinearMap n (fun x : ℝ ↦ f x) a b
    rw [hmap]
    refine periodicTrapezoidal_congr fun k ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hk_mem : a + (k : ℝ) * (b - a) / (n : ℝ) ∈ Icc a b := by
      refine ⟨?_, ?_⟩
      · have h0 : 0 ≤ (k : ℝ) * (b - a) / (n : ℝ) := by positivity
        linarith
      · have hk_lt : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr k.isLt.le
        have hle : (k : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hn_pos]
          nlinarith [sub_pos.mpr hab]
        linarith
    exact (hg _ hk_mem).symm
  rw [hint_eq, htrap_eq, ← map_sub]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left
      (norm_integral_sub_periodicTrapezoidal_le hab hd hn hper hdiff hcont hbound)
      (norm_nonneg L))

/-- **Trefethen–Weideman (2014) Theorem 3.2 (real-valued corollary)**:
if $f : \mathbb{C} \to \mathbb{C}$ satisfies the strip-analyticity and $(b - a)$-periodicity
hypotheses with bound $M$ on $\overline{\mathcal{D}_d}$, and $g : \mathbb{R} \to \mathbb{R}$
agrees with $\mathrm{Re}\, f$ on $[a, b]$, then
$\left|\int_a^b g(x)\,\mathrm{d}x - T_n(g; a, b)\right| \le
\frac{2 (b - a) M}{\exp(2\pi d n / (b - a)) - 1}$. -/
theorem abs_integral_sub_periodicTrapezoidal_le
    {f : ℂ → ℂ} {g : ℝ → ℝ} {a b d M : ℝ} {n : ℕ}
    (hab : a < b) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M)
    (hre : ∀ x ∈ Set.Icc a b, (f x).re = g x) :
    |(∫ x in a..b, g x) - periodicTrapezoidal n g a b| ≤
      (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) := by
  have hclm := norm_integral_sub_periodicTrapezoidal_clm_le Complex.reCLM hab hd hn hper hdiff
    hcont hbound (fun x hx ↦ hre x hx)
  have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hbound 0 (by simp [hd.le]))
  have hP0 : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hden0 : 0 < Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hbound_nn : 0 ≤ (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) :=
    div_nonneg (by positivity) hden0.le
  rw [Real.norm_eq_abs] at hclm
  exact hclm.trans (mul_le_of_le_one_left hbound_nn hnorm_re)

/-- Exponential convergence of `intervalIntegral.compositeTrapezoidal` for real-valued periodic
analytic integrands on $[a, b]$. -/
theorem abs_integral_sub_compositeTrapezoidal_analytic_le
    {f : ℂ → ℂ} {g : ℝ → ℝ} {a b d M : ℝ} {n : ℕ}
    (hab : a < b) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M)
    (hre : ∀ x ∈ Set.Icc a b, (f x).re = g x) :
    |(∫ x in a..b, g x) - intervalIntegral.compositeTrapezoidal g a b n| ≤
      (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) := by
  have hg_per : g a = g b := by
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
    have hf_ab : f (b : ℂ) = f (a : ℂ) := by
      have h := hper (a : ℂ) (by simp [hd.le])
      simpa [← Complex.ofReal_sub, ← Complex.ofReal_add] using h
    rw [← hre a ha_mem, ← hre b hb_mem, hf_ab]
  rw [compositeTrapezoidal_eq_periodicTrapezoidal (by omega : n ≠ 0) hg_per]
  exact abs_integral_sub_periodicTrapezoidal_le hab hd hn hper hdiff hcont hbound hre

/-- Vector-valued (`Fin m → ℝ`) corollary of
`Quadrature.norm_integral_sub_periodicTrapezoidal_le`: if $f : \mathbb{C} \to \mathbb{C}^m$
satisfies the strip-analyticity and $(b - a)$-periodicity hypotheses with bound $M$ on
$\overline{\mathcal{D}_d}$, and $g : \mathbb{R} \to \mathbb{R}^m$ agrees componentwise with
$\mathrm{Re}\, f$ on $[a, b]$, then
$\left\|\int_a^b g(x)\,\mathrm{d}x - T_n(g; a, b)\right\| \le
\frac{2 (b - a) M}{\exp(2\pi d n / (b - a)) - 1}$. -/
theorem norm_integral_sub_periodicTrapezoidal_real_le {m : ℕ}
    {f : ℂ → Fin m → ℂ} {g : ℝ → Fin m → ℝ} {a b d M : ℝ} {n : ℕ}
    (hab : a < b) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + (b - a)) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M)
    (hre : ∀ x ∈ Set.Icc a b, ∀ i : Fin m, (f x i).re = g x i) :
    ‖(∫ x in a..b, g x) - periodicTrapezoidal n g a b‖ ≤
      (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) := by
  let L : (Fin m → ℂ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have hnorm_L : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    have hi : ‖(v i).re‖ ≤ ‖v i‖ := by simpa using Complex.abs_re_le_norm (v i)
    exact hi.trans (norm_le_pi_norm v i)
  have hclm := norm_integral_sub_periodicTrapezoidal_clm_le L hab hd hn hper hdiff hcont hbound
    fun x hx ↦ funext fun i ↦ hre x hx i
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hbound 0 (by simp [hd.le]))
  have hden0 : 0 < Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hbound_nn : 0 ≤ (2 * (b - a) * M) / (Real.exp (2 * Real.pi * d * (n : ℝ) / (b - a)) - 1) :=
    div_nonneg (by have := sub_pos.mpr hab; positivity) hden0.le
  exact hclm.trans (mul_le_of_le_one_left hbound_nn hnorm_L)

/-! ### 4. Symmetric Interval $[-L, L]$ Specializations -/

/-- Symmetric interval $[-L, L]$ specialization of Trefethen–Weideman (2014) Theorem 3.2
(Banach-space form): for $L > 0$, $d > 0$, $n \ge 1$, and a $2L$-periodic function
$f : \mathbb{C} \to E$ analytic on $\mathcal{D}_d$, continuous on $\overline{\mathcal{D}_d}$,
and bounded by $M$ on $\overline{\mathcal{D}_d}$,
$\left\|\int_{-L}^L f(x)\,\mathrm{d}x - T_n(f; -L, L)\right\| \le
\frac{4 L M}{\exp(\pi d n / L) - 1}$. -/
theorem norm_integral_sub_periodicTrapezoidal_symm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {L d M : ℝ} {n : ℕ}
    (hL : 0 < L) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + 2 * L) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M) :
    ‖(∫ x in -L..L, f x) - periodicTrapezoidal n (fun x : ℝ ↦ f x) (-L) L‖ ≤
      (4 * L * M) / (Real.exp (Real.pi * d / L * (n : ℝ)) - 1) := by
  have hper' : ∀ z ∈ closedStrip d, f (z + ((L : ℂ) - ((-L : ℝ) : ℂ))) = f z := by
    intro z hz
    have heq : (L : ℂ) - ((-L : ℝ) : ℂ) = 2 * (L : ℂ) := by push_cast; ring
    rw [heq]
    exact hper z hz
  have h := norm_integral_sub_periodicTrapezoidal_le (by linarith : -L < L) hd hn
    hper' hdiff hcont hbound
  refine h.trans_eq ?_
  have hL0 : L ≠ 0 := hL.ne'
  rw [show L - -L = 2 * L by ring,
    show 2 * (2 * L) * M = 4 * L * M by ring,
    show 2 * Real.pi * d * (n : ℝ) / (2 * L) = Real.pi * d / L * (n : ℝ) by field_simp [hL0] ]

/-- Symmetric interval $[-L, L]$ specialization of Trefethen–Weideman (2014) Theorem 3.2
(real-valued form). -/
theorem abs_integral_sub_periodicTrapezoidal_symm_le
    {f : ℂ → ℂ} {g : ℝ → ℝ} {L d M : ℝ} {n : ℕ}
    (hL : 0 < L) (hd : 0 < d) (hn : 1 ≤ n)
    (hper : ∀ z ∈ closedStrip d, f (z + 2 * L) = f z)
    (hdiff : DifferentiableOn ℂ f (openStrip d))
    (hcont : ContinuousOn f (closedStrip d))
    (hbound : ∀ z ∈ closedStrip d, ‖f z‖ ≤ M)
    (hre : ∀ x ∈ Set.Icc (-L) L, (f x).re = g x) :
    |(∫ x in -L..L, g x) - periodicTrapezoidal n g (-L) L| ≤
      (4 * L * M) / (Real.exp (Real.pi * d / L * (n : ℝ)) - 1) := by
  have hper' : ∀ z ∈ closedStrip d, f (z + ((L : ℂ) - ((-L : ℝ) : ℂ))) = f z := by
    intro z hz
    have heq : (L : ℂ) - ((-L : ℝ) : ℂ) = 2 * (L : ℂ) := by push_cast; ring
    rw [heq]
    exact hper z hz
  have h := abs_integral_sub_periodicTrapezoidal_le (by linarith : -L < L) hd hn
    hper' hdiff hcont hbound hre
  refine h.trans_eq ?_
  have hL0 : L ≠ 0 := hL.ne'
  rw [show L - -L = 2 * L by ring,
    show 2 * (2 * L) * M = 4 * L * M by ring,
    show 2 * Real.pi * d * (n : ℝ) / (2 * L) = Real.pi * d / L * (n : ℝ) by field_simp [hL0] ]

end TrefethenTheorem

/-! ### 5. Non-Vacuity and Asymptotic Sharpness Witnesses -/

section Witnesses

private lemma norm_cos_mul_closedStrip_le {d : ℝ} (hd : 0 ≤ d) (k : ℕ) {z : ℂ}
    (hz : z ∈ closedStrip d) :
    ‖Complex.cos (2 * Real.pi * (k : ℂ) * z)‖ ≤ Real.cosh (2 * Real.pi * (k : ℝ) * d) := by
  rw [Complex.cos]
  have him : |z.im| ≤ d := mem_closedStrip_iff.mp hz
  have h1 : ‖Complex.exp (2 * Real.pi * (k : ℂ) * z * Complex.I)‖ =
      Real.exp (-(2 * Real.pi * (k : ℝ) * z.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, natCast_re,
      natCast_im, I_re, I_im]
    ring
  have h2 : ‖Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)‖ =
      Real.exp (2 * Real.pi * (k : ℝ) * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [neg_re, neg_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      natCast_re, natCast_im, I_re, I_im]
    ring
  have hsum_le : Real.exp (-(2 * Real.pi * (k : ℝ) * z.im)) +
      Real.exp (2 * Real.pi * (k : ℝ) * z.im) ≤
      Real.exp (2 * Real.pi * (k : ℝ) * d) + Real.exp (-(2 * Real.pi * (k : ℝ) * d)) := by
    have hcosh_z : Real.cosh (2 * Real.pi * (k : ℝ) * z.im) ≤
        Real.cosh (2 * Real.pi * (k : ℝ) * d) := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ) * d), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ))]
      exact mul_le_mul_of_nonneg_left him (by positivity)
    rw [Real.cosh_eq, Real.cosh_eq] at hcosh_z
    linarith
  calc
    ‖(Complex.exp (2 * Real.pi * (k : ℂ) * z * Complex.I) +
        Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)) / 2‖
        = ‖Complex.exp (2 * Real.pi * (k : ℂ) * z * Complex.I) +
            Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (2 * Real.pi * (k : ℂ) * z * Complex.I)‖ +
          ‖Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)‖) / 2 := by
          gcongr
          exact norm_add_le _ _
    _ = (Real.exp (-(2 * Real.pi * (k : ℝ) * z.im)) +
          Real.exp (2 * Real.pi * (k : ℝ) * z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp (2 * Real.pi * (k : ℝ) * d) +
          Real.exp (-(2 * Real.pi * (k : ℝ) * d))) / 2 := by linarith
    _ = Real.cosh (2 * Real.pi * (k : ℝ) * d) := (Real.cosh_eq _).symm

/-- Non-vacuity witness for `Quadrature.abs_integral_sub_periodicTrapezoidal_le` on
$f(z) = \cos(2\pi z)$ over $[0, 1]$ and any strip half-width $d > 0$. -/
theorem abs_integral_sub_periodicTrapezoidal_cos_two_pi_le
    {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) :
    |(∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x)) -
        periodicTrapezoidal n (fun x ↦ Real.cos (2 * Real.pi * x)) 0 1| ≤
      (2 * Real.cosh (2 * Real.pi * d)) / (Real.exp (2 * Real.pi * d * (n : ℝ)) - 1) := by
  have h := abs_integral_sub_periodicTrapezoidal_le
    (f := fun z : ℂ ↦ Complex.cos (2 * Real.pi * z))
    (g := fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) zero_lt_one hd hn
    (fun z _ ↦ by
      rw [show ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) = 1 by simp, mul_add, mul_one,
        Complex.cos_add_two_pi])
    (Differentiable.differentiableOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (fun z hz ↦ by
      simpa using norm_cos_mul_closedStrip_le hd.le 1 hz)
    (fun x _ ↦ by
      have hcast : Complex.cos (2 * Real.pi * (x : ℂ)) =
          ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re])
  simpa using h

/-- Concrete evaluation at $n = 1$: the 1-point periodic trapezoidal rule evaluates
$x \mapsto \cos(2\pi x)$ on $[0, 1]$ to $1$, whereas the exact integral is $0$. -/
theorem periodicTrapezoidal_cos_two_pi_one :
    periodicTrapezoidal 1 (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 0 1 = 1 ∧
      (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x)) = 0 := by
  refine ⟨by simp, ?_⟩
  have h := integral_fourierMode_eq_ite 1 0 1
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one,
    one_ne_zero, ↓reduceIte] at h
  have hre : (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))).re =
      ∫ x in (0 : ℝ)..1, (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))).re := by
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))
        volume 0 1 := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have heq : (fun x : ℝ ↦ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))).re) =
      fun x : ℝ ↦ Real.cos (2 * Real.pi * x) := by
    ext x
    rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [← heq, ← hre, h, Complex.zero_re]

/-- Exactness witness for $x \mapsto \cos(2\pi x)$ on $[0, 1]$ for every $n \ge 2$. -/
theorem periodicTrapezoidal_cos_two_pi_exact {n : ℕ} (hn : 2 ≤ n) :
    periodicTrapezoidal n (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 0 1 = 0 := by
  have hm1 : ¬ (n : ℤ) ∣ (1 : ℤ) := by
    intro h
    have := Int.le_of_dvd zero_lt_one h
    omega
  have h1 := periodicTrapezoidal_fourierMode_eq_zero 0 1 hm1
  have hre := congrArg Complex.re h1
  rw [Complex.zero_re] at hre
  have hmap : (periodicTrapezoidal n
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
        ((1 : ℝ) - (0 : ℝ)))) 0 1).re =
      periodicTrapezoidal n (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 0 1 := by
    have hL := map_periodicTrapezoidal Complex.reCLM.toLinearMap n
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
        ((1 : ℝ) - (0 : ℝ)))) 0 1
    have hL' : (periodicTrapezoidal n
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
          ((1 : ℝ) - (0 : ℝ)))) 0 1).re =
        periodicTrapezoidal n
          (fun x : ℝ ↦ (Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
            ((1 : ℝ) - (0 : ℝ)))).re) 0 1 := by
      simpa using hL
    refine hL'.trans (periodicTrapezoidal_congr fun k ↦ ?_)
    simp only [Int.cast_one, mul_one, zero_add, Complex.ofReal_one, Complex.ofReal_zero, sub_zero,
      div_one]
    rw [show 2 * Real.pi * Complex.I * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * ((k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [← hmap]
  exact hre

/-- Sharpness witness for the prefactor $2$ in Trefethen (2014) Theorem 3.2:
for every $n \ge 1$ and $f_n(z) = \cos(2\pi n z)$ on $[0, 1]$, the exact quadrature error is
$\left|\int_0^1 \cos(2\pi n x)\,\mathrm{d}x - T_n(\cos(2\pi n\,\cdot\,); 0, 1)\right| = 1$,
while the theorem yields the upper bound
$\frac{2 \cosh(2\pi n d)}{\exp(2\pi d n) - 1} \to 1$ as $d \to +\infty$. -/
theorem integral_sub_periodicTrapezoidal_cos_two_pi_mul_nat {n : ℕ} (hn : 1 ≤ n) :
    |(∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x)) -
        periodicTrapezoidal n (fun x ↦ Real.cos (2 * Real.pi * (n : ℝ) * x)) 0 1| = 1 ∧
      ∀ d : ℝ, 0 < d →
        (1 : ℝ) ≤ (2 * Real.cosh (2 * Real.pi * (n : ℝ) * d)) /
          (Real.exp (2 * Real.pi * d * (n : ℝ)) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have htrap : periodicTrapezoidal n
      (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x)) 0 1 = 1 := by
    rw [periodicTrapezoidal_def, sub_zero, smul_eq_mul, one_div]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hsum : (∑ k : Fin n, Real.cos (2 * Real.pi * (n : ℝ) *
        (0 + (k : ℝ) * 1 / (n : ℝ)))) = (n : ℝ) := by
      have hterm : ∀ k : Fin n, Real.cos (2 * Real.pi * (n : ℝ) *
          (0 + (k : ℝ) * 1 / (n : ℝ))) = 1 := fun k ↦ by
        rw [show 2 * Real.pi * (n : ℝ) * (0 + (k : ℝ) * 1 / (n : ℝ)) =
            ((k : ℕ) : ℝ) * (2 * Real.pi) by field_simp [hnR]; ring]
        exact Real.cos_nat_mul_two_pi k
      calc
        ∑ k : Fin n, Real.cos (2 * Real.pi * (n : ℝ) * (0 + (k : ℝ) * 1 / (n : ℝ)))
            = ∑ _k : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (n : ℝ) := by simp
    simp only [zero_add, mul_one] at hsum ⊢
    rw [hsum, inv_mul_cancel₀ hnR]
  have hint : (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x)) = 0 := by
    have h := integral_fourierMode_eq_ite (n : ℤ) 0 1
    have hnZ : (n : ℤ) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnZ)] at h
    have hint_c : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) /
          (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))))
        volume 0 1 := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hre := (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
    simp only [Complex.reCLM_apply] at hre
    have hre_fun : (fun x : ℝ ↦
        (Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) /
          (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))).re) =
        fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x) := by
      ext x
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one]
      rw [show 2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [← hre_fun, ← hre, h, Complex.zero_re]
  refine ⟨by rw [hint, htrap, zero_sub, abs_neg, abs_one], fun d hd ↦ ?_⟩
  have hbound := abs_integral_sub_periodicTrapezoidal_le
    (f := fun z : ℂ ↦ Complex.cos (2 * Real.pi * (n : ℂ) * z))
    (g := fun x : ℝ ↦ Real.cos (2 * Real.pi * (n : ℝ) * x)) zero_lt_one hd hn
    (fun z _ ↦ by
      have harg : 2 * Real.pi * (n : ℂ) * (z + ((1 : ℝ) - (0 : ℝ))) =
          2 * Real.pi * (n : ℂ) * z + (n : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg, Complex.cos_add_nat_mul_two_pi])
    (Differentiable.differentiableOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
    (fun z hz ↦ norm_cos_mul_closedStrip_le hd.le n hz)
    (fun x _ ↦ by
      have hcast : Complex.cos (2 * Real.pi * (n : ℂ) * (x : ℂ)) =
          ((Real.cos (2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re])
  rw [hint, htrap, zero_sub, abs_neg, abs_one] at hbound
  simpa using hbound

/-- Asymptotic limit of the Trefethen Theorem 3.2 bound for $f_n(z) = \cos(2\pi n z)$ on
$[0, 1]$ as $d \to +\infty$, verifying asymptotic tightness of the factor $2$ against the unit
error in `Quadrature.integral_sub_periodicTrapezoidal_cos_two_pi_mul_nat`. -/
theorem tendsto_periodicTrapezoidal_cos_bound {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun d : ℝ ↦ (2 * Real.cosh (2 * Real.pi * (n : ℝ) * d)) /
        (Real.exp (2 * Real.pi * d * (n : ℝ)) - 1))
      atTop (𝓝 1) := by
  have h_eq : (fun d : ℝ ↦ (2 * Real.cosh (2 * Real.pi * (n : ℝ) * d)) /
        (Real.exp (2 * Real.pi * d * (n : ℝ)) - 1)) =ᶠ[atTop]
      (fun d : ℝ ↦ (1 + Real.exp (-4 * Real.pi * (n : ℝ) * d)) /
        (1 - Real.exp (-2 * Real.pi * (n : ℝ) * d))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _
    let u : ℝ := 2 * Real.pi * (n : ℝ) * d
    have heu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hcosh : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by rw [Real.cosh_eq]; ring
    have he2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_inv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show 2 * Real.pi * d * (n : ℝ) = u by dsimp [u]; ring,
      show -4 * Real.pi * (n : ℝ) * d = -2 * u by dsimp [u]; ring,
      show -2 * Real.pi * (n : ℝ) * d = -u by dsimp [u]; ring,
      hcosh, he2]
    have hnum : Real.exp u + Real.exp (-u) =
        Real.exp u * (1 + Real.exp (-u) * Real.exp (-u)) := by
      calc
        Real.exp u + Real.exp (-u) = Real.exp u + 1 * Real.exp (-u) := by rw [one_mul]
        _ = Real.exp u + (Real.exp u * Real.exp (-u)) * Real.exp (-u) := by rw [he_inv]
        _ = Real.exp u * (1 + Real.exp (-u) * Real.exp (-u)) := by ring
    have hden : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
      calc
        Real.exp u - 1 = Real.exp u - Real.exp u * Real.exp (-u) := by rw [he_inv]
        _ = Real.exp u * (1 - Real.exp (-u)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ heu]
  refine Tendsto.congr' h_eq.symm ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : Tendsto (fun d : ℝ ↦ Real.exp (-4 * Real.pi * (n : ℝ) * d)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun d : ℝ ↦ 4 * Real.pi * (n : ℝ) * d) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    convert tendsto_neg_atTop_atBot.comp hmul using 1
    ext d
    dsimp only [Function.comp_def]
    ring
  have h2 : Tendsto (fun d : ℝ ↦ Real.exp (-2 * Real.pi * (n : ℝ) * d)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun d : ℝ ↦ 2 * Real.pi * (n : ℝ) * d) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    convert tendsto_neg_atTop_atBot.comp hmul using 1
    ext d
    dsimp only [Function.comp_def]
    ring
  have hlim : Tendsto (fun d : ℝ ↦ (1 + Real.exp (-4 * Real.pi * (n : ℝ) * d)) /
        (1 - Real.exp (-2 * Real.pi * (n : ℝ) * d)))
      atTop (𝓝 ((1 + 0) / (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add h1).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h2) (by norm_num)
  simpa using hlim

end Witnesses

end Quadrature

end
