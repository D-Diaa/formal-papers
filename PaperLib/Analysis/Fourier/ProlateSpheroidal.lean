/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slepian Prolate Spheroidal Matrix and Uniform Frequency-Sampling Deviation

For `N : ℕ` and half-bandwidth `W : ℝ`, the *Slepian prolate spheroidal matrix* is the real
symmetric Toeplitz matrix `A(N, W)_{m, n} = 2 W · sinc (2 π W (m - n))`, whose quadratic form
evaluates the `L²` energy of `trigPoly φ f = ∑ n : Fin N, φ n * exp (2 π i n f)` over `[-W, W]`.

## Main declarations

* `Fourier.trigPoly`, `Fourier.integral_exp_two_pi_I_mul_int`,
  `Fourier.integral_conj_mul_trigPoly`, `Fourier.integral_norm_trigPoly_sq`.
* `Fourier.prolateEntry`, `Fourier.prolateMatrix`, `Fourier.prolateMatrixComplex`,
  `Fourier.prolateMatrix_quadForm_eq_integral`, `Fourier.prolateMatrix_posSemidef`.
* `Fourier.prolateMaxEigenvalue`, `Fourier.prolateMaxEigenvalue_ge_rayleigh`,
  `Fourier.exists_prolateMaxEigenvector`, `Fourier.prolateMaxEigenvalue_sq_le_trace_sq`,
  `Fourier.prolateMaxEigenvalue_two_quarter`.
* `Fourier.discrete_parseval_trigPoly`, `Fourier.sum_out_of_band_sampling_le`.

## References

* D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V:
  The discrete case*, Bell System Technical Journal 57 (1978), 1371–1430.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace Fourier

private lemma continuous_ii {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private lemma integral_subinterval_le {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    {a u v b : ℝ} (hau : a ≤ u) (hvb : v ≤ b) : ∫ x in u..v, f x ≤ ∫ x in a..b, f x := by
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hf a u) (continuous_ii hf u v)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hf a v) (continuous_ii hf v b)
  have hl : 0 ≤ ∫ x in a..u, f x := intervalIntegral.integral_nonneg hau fun x _ ↦ hnn x
  have hr : 0 ≤ ∫ x in v..b, f x := intervalIntegral.integral_nonneg hvb fun x _ ↦ hnn x
  linarith

/-! ### 1. Finite Trigonometric Polynomials and Parseval–Plancherel -/

section TrigPoly

/-- The finite trigonometric polynomial `∑ n : Fin N, φ n * exp (2 π i n f)`. -/
noncomputable def trigPoly {N : ℕ} (φ : Fin N → ℂ) (f : ℝ) : ℂ :=
  ∑ n : Fin N, φ n * Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (f : ℂ))

/-- Unfolding formula for `trigPoly`. -/
theorem trigPoly_def {N : ℕ} (φ : Fin N → ℂ) (f : ℝ) :
    trigPoly φ f =
      ∑ n : Fin N, φ n * Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (f : ℂ)) := rfl

/-- The trigonometric polynomial with zero coefficients vanishes identically. -/
@[simp] theorem trigPoly_zero {N : ℕ} (f : ℝ) : trigPoly (0 : Fin N → ℂ) f = 0 := by simp [trigPoly]

/-- Additivity of `trigPoly` in its coefficient vector. -/
@[simp] theorem trigPoly_add {N : ℕ} (φ ψ : Fin N → ℂ) (f : ℝ) :
    trigPoly (φ + ψ) f = trigPoly φ f + trigPoly ψ f := by
  simp [trigPoly, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `trigPoly` in its coefficient vector. -/
@[simp] theorem trigPoly_smul {N : ℕ} (c : ℂ) (φ : Fin N → ℂ) (f : ℝ) :
    trigPoly (c • φ) f = c * trigPoly φ f := by simp [trigPoly, Finset.mul_sum, mul_assoc]

/-- Every finite trigonometric polynomial `trigPoly φ` is `1`-periodic. -/
theorem trigPoly_periodic {N : ℕ} (φ : Fin N → ℂ) (f : ℝ) :
    trigPoly φ (f + 1) = trigPoly φ f :=
  Finset.sum_congr rfl fun n _ ↦ by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (n.val : ℂ) * ((f + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n.val : ℂ) * (f : ℂ) +
        ((n.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every finite trigonometric polynomial `trigPoly φ` is continuous on `ℝ`. -/
theorem continuous_trigPoly {N : ℕ} (φ : Fin N → ℂ) : Continuous (trigPoly φ) := by
  unfold trigPoly; fun_prop

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  convert (h1.const_mul c).cexp using 1; ring

/-- Exact derivative of the finite trigonometric polynomial `trigPoly φ` at every `f : ℝ`. -/
theorem trigPoly_hasDerivAt {N : ℕ} (φ : Fin N → ℂ) (f : ℝ) :
    HasDerivAt (trigPoly φ)
      (∑ n : Fin N, (2 * Real.pi * Complex.I * (n.val : ℂ)) * φ n *
        Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (f : ℂ))) f :=
  HasDerivAt.fun_sum fun n _ ↦ by
    convert (hasDerivAt_cexp_mul (2 * Real.pi * Complex.I * (n.val : ℂ)) f).const_mul (φ n)
      using 1; ring

private lemma integral_cexp_mul {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ f in a..b, Complex.exp (c * (f : ℂ)) =
      (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ by convert (hasDerivAt_cexp_mul c x).div_const c using 1; field_simp [hc])
    (continuous_ii (by fun_prop) a b), sub_div]

/-- Orthogonality of integer complex exponentials `f ↦ exp (2 π i k f)` over `[a, a + 1]`. -/
theorem integral_exp_two_pi_I_mul_int (k : ℤ) (a : ℝ) :
    ∫ f in a..(a + 1), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (f : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    rw [integral_cexp_mul (by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]),
      show c * ((a + 1 : ℝ) : ℂ) = c * (a : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
        simp only [c]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma star_trigPoly_mul_trigPoly {N : ℕ} (ψ φ : Fin N → ℂ) (f : ℝ) :
    star (trigPoly ψ f) * trigPoly φ f = ∑ m : Fin N, ∑ n : Fin N, (star (ψ m) * φ n) *
      Complex.exp (2 * Real.pi * Complex.I * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) * (f : ℂ)) := by
  simp only [trigPoly, star_sum, star_mul]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set am : ℂ := 2 * Real.pi * Complex.I * (m.val : ℂ) * (f : ℂ)
  set an : ℂ := 2 * Real.pi * Complex.I * (n.val : ℂ) * (f : ℂ)
  have hstar : star (Complex.exp am) = Complex.exp (-am) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [am, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  rw [hstar, show Complex.exp (-am) * star (ψ m) * (φ n * Complex.exp an) =
      (star (ψ m) * φ n) * (Complex.exp (-am) * Complex.exp an) by ring, ← Complex.exp_add]
  congr 2; simp only [am, an]; push_cast; ring

/-- Shifted Parseval–Plancherel inner product identity on `[a, a + 1]`. -/
theorem integral_conj_mul_trigPoly_shift {N : ℕ} (ψ φ : Fin N → ℂ) (a : ℝ) :
    ∫ f in a..(a + 1), star (trigPoly ψ f) * trigPoly φ f = ∑ n : Fin N, star (ψ n) * φ n := by
  simp_rw [star_trigPoly_mul_trigPoly]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ continuous_ii (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ continuous_ii (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul_int]
  rw [Finset.sum_eq_single m (fun n _ hnm ↦ by
    simp [show (n.val : ℤ) - (m.val : ℤ) ≠ 0 from fun h ↦ hnm (Fin.ext (by omega))])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp

/-- Exact Parseval–Plancherel inner product identity on `[-1/2, 1/2]`. -/
theorem integral_conj_mul_trigPoly {N : ℕ} (ψ φ : Fin N → ℂ) :
    ∫ f in (-1 / 2 : ℝ)..(1 / 2), star (trigPoly ψ f) * trigPoly φ f =
      ∑ n : Fin N, star (ψ n) * φ n := by
  simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    integral_conj_mul_trigPoly_shift ψ φ (-1 / 2)

private lemma ofReal_norm_sq_eq_star_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Shifted Parseval–Plancherel `L²` norm identity on `[a, a + 1]`. -/
theorem integral_norm_trigPoly_sq_shift {N : ℕ} (φ : Fin N → ℂ) (a : ℝ) :
    ∫ f in a..(a + 1), ‖trigPoly φ f‖ ^ 2 = ∑ n : Fin N, ‖φ n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [ofReal_norm_sq_eq_star_mul]; exact integral_conj_mul_trigPoly_shift φ φ a

/-- Exact Parseval–Plancherel `L²` norm identity on `[-1/2, 1/2]`. -/
theorem integral_norm_trigPoly_sq {N : ℕ} (φ : Fin N → ℂ) :
    ∫ f in (-1 / 2 : ℝ)..(1 / 2), ‖trigPoly φ f‖ ^ 2 = ∑ n : Fin N, ‖φ n‖ ^ 2 := by
  simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    integral_norm_trigPoly_sq_shift φ (-1 / 2)

end TrigPoly

/-! ### 2. Slepian Prolate Matrix and Spectral Properties -/

section ProlateMatrix

/-- The `(m, n)`-th entry `2 W · sinc (2 π W (m - n))` of the Slepian prolate matrix. -/
noncomputable def prolateEntry (W : ℝ) (m n : ℕ) : ℝ :=
  2 * W * Real.sinc (2 * Real.pi * W * ((m : ℝ) - (n : ℝ)))

/-- Unfolding formula for `prolateEntry`. -/
theorem prolateEntry_def (W : ℝ) (m n : ℕ) :
    prolateEntry W m n = 2 * W * Real.sinc (2 * Real.pi * W * ((m : ℝ) - (n : ℝ))) := rfl

/-- Every diagonal entry of the Slepian prolate matrix equals `2 W`. -/
@[simp] theorem prolateEntry_self (W : ℝ) (n : ℕ) : prolateEntry W n n = 2 * W := by
  simp [prolateEntry]

/-- Off-diagonal closed form `sin (2 π W (m - n)) / (π (m - n))` for `prolateEntry`. -/
theorem prolateEntry_of_ne (W : ℝ) {m n : ℕ} (hmn : m ≠ n) :
    prolateEntry W m n =
      Real.sin (2 * Real.pi * W * ((m : ℝ) - (n : ℝ))) / (Real.pi * ((m : ℝ) - (n : ℝ))) := by
  by_cases hW : W = 0
  · subst hW; simp [prolateEntry]
  · have hdiff : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    rw [prolateEntry, Real.sinc_of_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hW) hdiff)]
    field_simp [hW, Real.pi_ne_zero, hdiff]

/-- Symmetry of the Slepian prolate kernel in its integer indices. -/
theorem prolateEntry_symm (W : ℝ) (m n : ℕ) : prolateEntry W m n = prolateEntry W n m := by
  simp only [prolateEntry]
  rw [show 2 * Real.pi * W * ((m : ℝ) - (n : ℝ)) = -(2 * Real.pi * W * ((n : ℝ) - (m : ℝ))) by
    ring, Real.sinc_neg]

/-- Integral representation of `prolateEntry W m n` over the frequency band `[-W, W]`. -/
theorem prolateEntry_eq_integral (W : ℝ) (m n : ℕ) :
    (prolateEntry W m n : ℂ) =
      ∫ f in (-W)..W, Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) - (m : ℝ)) * (f : ℂ)) := by
  by_cases hmn : m = n
  · subst hmn
    simp only [prolateEntry_self, sub_self, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · rw [prolateEntry_of_ne W hmn]
    set d : ℝ := (n : ℝ) - (m : ℝ)
    have hd : d ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hmn))
    set c : ℂ := 2 * Real.pi * Complex.I * (d : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hd]
    set θ : ℝ := 2 * Real.pi * W * d
    have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      linear_combination -(Complex.exp (-(θ : ℂ) * Complex.I) -
        Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_mul_I
    rw [show ∫ f in (-W)..W, Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) - (m : ℝ)) * (f : ℂ)) =
        (Complex.exp (c * (W : ℂ)) - Complex.exp (c * ((-W : ℝ) : ℂ))) / c by
          simpa only [c, d, Complex.ofReal_sub] using integral_cexp_mul hc (-W) W,
      show c * (W : ℂ) = (θ : ℂ) * Complex.I by simp only [c, θ]; push_cast; ring,
      show c * ((-W : ℝ) : ℂ) = -(θ : ℂ) * Complex.I by simp only [c, θ]; push_cast; ring, hsin,
      show Real.sin (2 * Real.pi * W * ((m : ℝ) - (n : ℝ))) = -Real.sin θ by
        rw [show 2 * Real.pi * W * ((m : ℝ) - (n : ℝ)) = -θ by simp only [θ, d]; ring,
          Real.sin_neg],
      show (m : ℝ) - (n : ℝ) = -d by simp only [d]; ring]
    simp only [c, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hd,
      Complex.I_ne_zero]

/-- The `N × N` real Slepian prolate matrix with half-bandwidth `W`. -/
noncomputable def prolateMatrix (N : ℕ) (W : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ prolateEntry W m.val n.val

/-- Unfolding formula for `prolateMatrix`. -/
theorem prolateMatrix_def (N : ℕ) (W : ℝ) :
    prolateMatrix N W = Matrix.of fun m n ↦ prolateEntry W m.val n.val := rfl

/-- Entrywise evaluation of `prolateMatrix`. -/
@[simp] theorem prolateMatrix_apply (N : ℕ) (W : ℝ) (m n : Fin N) :
    prolateMatrix N W m n = prolateEntry W m.val n.val := rfl

/-- The real Slepian prolate matrix is symmetric (Hermitian). -/
theorem prolateMatrix_isHermitian (N : ℕ) (W : ℝ) : (prolateMatrix N W).IsHermitian := by
  ext m n; simp [Matrix.conjTranspose_apply, prolateEntry_symm]

/-- The `N × N` complexified Slepian prolate matrix with half-bandwidth `W`. -/
noncomputable def prolateMatrixComplex (N : ℕ) (W : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (prolateMatrix N W).map Complex.ofReal

/-- Unfolding formula for `prolateMatrixComplex`. -/
theorem prolateMatrixComplex_def (N : ℕ) (W : ℝ) :
    prolateMatrixComplex N W = (prolateMatrix N W).map Complex.ofReal := rfl

/-- Entrywise evaluation of `prolateMatrixComplex`. -/
@[simp] theorem prolateMatrixComplex_apply (N : ℕ) (W : ℝ) (m n : Fin N) :
    prolateMatrixComplex N W m n = (prolateEntry W m.val n.val : ℂ) := rfl

/-- The complexified Slepian prolate matrix is Hermitian. -/
theorem prolateMatrixComplex_isHermitian (N : ℕ) (W : ℝ) :
    (prolateMatrixComplex N W).IsHermitian := by
  ext m n; simp [Matrix.conjTranspose_apply, prolateEntry_symm]

/-- The trace of the `N × N` Slepian prolate matrix equals `2 N W`. -/
theorem prolateMatrix_trace (N : ℕ) (W : ℝ) :
    Matrix.trace (prolateMatrix N W) = 2 * (N : ℝ) * W := by simp [Matrix.trace, Matrix.diag]; ring

/-- The complex Hermitian quadratic form of `prolateMatrix` equals the band-limited `L²` energy
of `trigPoly φ` on `[-W, W]`. -/
theorem prolateMatrix_quadForm_eq_integral {N : ℕ} (W : ℝ) (φ : Fin N → ℂ) :
    ∑ m : Fin N, ∑ n : Fin N, star (φ m) * (prolateEntry W m.val n.val : ℂ) * φ n =
      ((∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2 : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [ofReal_norm_sq_eq_star_mul, star_trigPoly_mul_trigPoly]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ continuous_ii (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ continuous_ii (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, prolateEntry_eq_integral]
  simp_rw [show (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) = ((n.val : ℝ) - (m.val : ℝ) : ℂ) by
    push_cast; ring]; ring

/-- The real quadratic form of `prolateMatrix` equals the band-limited `L²` energy on `[-W, W]`. -/
theorem prolateMatrix_real_quadForm_eq_integral {N : ℕ} (W : ℝ) (φ : Fin N → ℝ) :
    ∑ m : Fin N, ∑ n : Fin N, φ m * prolateEntry W m.val n.val * φ n =
      ∫ f in (-W)..W, ‖trigPoly (fun n ↦ (φ n : ℂ)) f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← prolateMatrix_quadForm_eq_integral W (fun n ↦ (φ n : ℂ))]; push_cast; simp

private lemma dotProduct_prolateMatrix_mulVec {N : ℕ} (W : ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (prolateMatrix N W *ᵥ x) =
      ∑ m : Fin N, ∑ n : Fin N, x m * prolateEntry W m.val n.val * x n := by
  simp only [dotProduct, Matrix.mulVec, prolateMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- For `0 ≤ W`, the real Slepian prolate matrix is positive semidefinite. -/
theorem prolateMatrix_posSemidef (N : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (prolateMatrix N W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨prolateMatrix_isHermitian N W, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_prolateMatrix_mulVec, prolateMatrix_real_quadForm_eq_integral]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- For `W ≤ 1/2`, the band-limited integral on `[-W, W]` does not exceed `∑ n, ‖φ n‖ ^ 2`. -/
theorem prolateMatrix_quadForm_le_norm_sq {N : ℕ} {W : ℝ} (hW : W ≤ 1 / 2) (φ : Fin N → ℂ) :
    ∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2 ≤ ∑ n : Fin N, ‖φ n‖ ^ 2 := by
  rw [← integral_norm_trigPoly_sq φ]
  exact integral_subinterval_le (((continuous_trigPoly φ).norm).pow 2) (fun _ ↦ sq_nonneg _)
    (by linarith) hW

/-- The largest eigenvalue of the `N × N` Slepian prolate matrix for `N > 0`. -/
noncomputable def prolateMaxEigenvalue (N : ℕ) (hN : 0 < N) (W : ℝ) : ℝ :=
  (prolateMatrix_isHermitian N W).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩

/-- Unfolding formula for `prolateMaxEigenvalue`. -/
theorem prolateMaxEigenvalue_def (N : ℕ) (hN : 0 < N) (W : ℝ) :
    prolateMaxEigenvalue N hN W =
      (prolateMatrix_isHermitian N W).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ := rfl

/-- For `0 ≤ W`, the largest prolate eigenvalue is nonnegative. -/
theorem prolateMaxEigenvalue_nonneg {N : ℕ} (hN : 0 < N) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ prolateMaxEigenvalue N hN W := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  simpa [prolateMaxEigenvalue, Matrix.IsHermitian.eigenvalues, e] using
    (prolateMatrix_posSemidef N hW).eigenvalues_nonneg (e ⟨0, by rw [Fintype.card_fin]; exact hN⟩)

private lemma real_quadForm_le_prolateMaxEigenvalue {N : ℕ} (hN : 0 < N) (W : ℝ) (x : Fin N → ℝ) :
    ∑ m : Fin N, ∑ n : Fin N, x m * prolateEntry W m.val n.val * x n ≤
      prolateMaxEigenvalue N hN W * ∑ n : Fin N, x n ^ 2 := by
  set hA := prolateMatrix_isHermitian N W; let b := hA.eigenvectorBasis
  set u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have hquad : ∑ m : Fin N, ∑ n : Fin N, x m * prolateEntry W m.val n.val * x n =
      @inner ℝ _ _ u ((prolateMatrix N W).toEuclideanLin u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← dotProduct_prolateMatrix_mulVec]
    change x ⬝ᵥ (prolateMatrix N W *ᵥ x) = star (prolateMatrix N W *ᵥ x) ⬝ᵥ x
    rw [star_trivial, dotProduct_comm]
  have hAv : (prolateMatrix N W).toEuclideanLin u =
      ∑ i : Fin N, (b.repr u i * hA.eigenvalues i) • b i := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, mul_smul]; congr 1
    exact PiLp.ext fun j ↦ by
      simpa only [b, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply] using
        congrFun (hA.mulVec_eigenvectorBasis i) j
  have hinner : @inner ℝ _ _ u ((prolateMatrix N W).toEuclideanLin u) =
      ∑ i : Fin N, hA.eigenvalues i * (b.repr u i) ^ 2 := by
    rw [hAv, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_right, OrthonormalBasis.repr_apply_apply, real_inner_comm]; ring
  have hnorm_sq : ∑ i : Fin N, (b.repr u i) ^ 2 = ∑ n : Fin N, x n ^ 2 := by
    have h1 : ‖b.repr u‖ ^ 2 = ‖u‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa only [Real.norm_eq_abs, sq_abs, u, WithLp.ofLp_toLp] using h1
  rw [hquad, hinner, ← hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) (sq_nonneg _)

/-- Variational Rayleigh-quotient upper bound for `prolateMaxEigenvalue` over nonzero `φ ∈ ℂ^N`. -/
theorem prolateMaxEigenvalue_ge_rayleigh {N : ℕ} (hN : 0 < N) (W : ℝ) (φ : Fin N → ℂ)
    (hφ : 0 < ∑ n : Fin N, ‖φ n‖ ^ 2) :
    (∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2) / (∑ n : Fin N, ‖φ n‖ ^ 2) ≤
      prolateMaxEigenvalue N hN W := by
  rw [div_le_iff₀ hφ]
  have hre : ∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2 =
      (∑ m : Fin N, ∑ n : Fin N, (φ m).re * prolateEntry W m.val n.val * (φ n).re) +
        (∑ m : Fin N, ∑ n : Fin N, (φ m).im * prolateEntry W m.val n.val * (φ n).im) := by
    have h := congrArg Complex.re (prolateMatrix_quadForm_eq_integral W φ).symm
    rw [Complex.ofReal_re] at h; rw [h, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnorm : ∑ n : Fin N, ‖φ n‖ ^ 2 =
      (∑ n : Fin N, (φ n).re ^ 2) + (∑ n : Fin N, (φ n).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, hnorm]
  linarith [real_quadForm_le_prolateMaxEigenvalue hN W (fun n ↦ (φ n).re),
    real_quadForm_le_prolateMaxEigenvalue hN W (fun n ↦ (φ n).im)]

/-- Band-limited energy bound for unit-norm complex vectors `φ ∈ ℂ^N`. -/
theorem prolateMaxEigenvalue_ge_unit {N : ℕ} (hN : 0 < N) (W : ℝ) (φ : Fin N → ℂ)
    (hφ : ∑ n : Fin N, ‖φ n‖ ^ 2 = 1) :
    ∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2 ≤ prolateMaxEigenvalue N hN W := by
  simpa only [hφ, div_one] using prolateMaxEigenvalue_ge_rayleigh hN W φ (by linarith)

/-- Existence of a real unit eigenvector attaining `prolateMaxEigenvalue N hN W`. -/
theorem exists_prolateMaxEigenvector {N : ℕ} (hN : 0 < N) (W : ℝ) :
    ∃ v : Fin N → ℝ, (∑ n : Fin N, v n ^ 2 = 1) ∧
      prolateMatrix N W *ᵥ v = prolateMaxEigenvalue N hN W • v ∧
      ∫ f in (-W)..W, ‖trigPoly (fun n ↦ (v n : ℂ)) f‖ ^ 2 = prolateMaxEigenvalue N hN W := by
  set hA := prolateMatrix_isHermitian N W
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let i₀ : Fin N := e ⟨0, by rw [Fintype.card_fin]; exact hN⟩
  let v : Fin N → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have hv_norm : ∑ n : Fin N, v n ^ 2 = 1 := by
    have hsq : ‖hA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa only [Real.norm_eq_abs, sq_abs, v] using hsq
  have hv_eig : prolateMatrix N W *ᵥ v = prolateMaxEigenvalue N hN W • v := by
    simpa only [i₀, prolateMaxEigenvalue, Matrix.IsHermitian.eigenvalues, e, v,
      Equiv.symm_apply_apply] using hA.mulVec_eigenvectorBasis i₀
  refine ⟨v, hv_norm, hv_eig, ?_⟩
  rw [← prolateMatrix_real_quadForm_eq_integral, ← dotProduct_prolateMatrix_mulVec, hv_eig,
    dotProduct_smul, smul_eq_mul,
    show v ⬝ᵥ v = 1 by simpa only [dotProduct, pow_two] using hv_norm, mul_one]

/-- For `W ≤ 1/2`, the largest prolate eigenvalue is at most `1`. -/
theorem prolateMaxEigenvalue_le_one {N : ℕ} (hN : 0 < N) {W : ℝ} (hW : W ≤ 1 / 2) :
    prolateMaxEigenvalue N hN W ≤ 1 := by
  obtain ⟨v, hv_norm, _, hv_energy⟩ := exists_prolateMaxEigenvector hN W
  have hnorm : ∑ n : Fin N, ‖(v n : ℂ)‖ ^ 2 = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv_norm
  linarith [prolateMatrix_quadForm_le_norm_sq hW (fun n ↦ (v n : ℂ))]

/-- Frobenius trace-square upper bound on `(prolateMaxEigenvalue N hN W) ^ 2`. -/
theorem prolateMaxEigenvalue_sq_le_trace_sq {N : ℕ} (hN : 0 < N) (W : ℝ) :
    (prolateMaxEigenvalue N hN W) ^ 2 ≤
      ∑ m : Fin N, ∑ n : Fin N, (prolateEntry W m.val n.val) ^ 2 := by
  obtain ⟨v, hv_norm, hv_eig, _⟩ := exists_prolateMaxEigenvector hN W
  set lam : ℝ := prolateMaxEigenvalue N hN W
  have hrow (m : Fin N) : (lam * v m) ^ 2 ≤ ∑ n : Fin N, (prolateEntry W m.val n.val) ^ 2 := by
    have hm := congrFun hv_eig m
    simp only [Matrix.mulVec, dotProduct, prolateMatrix_apply, Pi.smul_apply, smul_eq_mul] at hm
    rw [← hm]; simpa only [hv_norm, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n : Fin N ↦ prolateEntry W m.val n.val) v
  have hlhs : ∑ m : Fin N, (lam * v m) ^ 2 = lam ^ 2 := by
    simp_rw [mul_pow]; rw [← Finset.mul_sum, hv_norm, mul_one]
  linarith [Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hrow m]

/-- Exact concrete evaluation for `N = 2` and `W = 1 / 4`: `prolateMaxEigenvalue = 1/2 + 1/π`. -/
theorem prolateMaxEigenvalue_two_quarter :
    prolateMaxEigenvalue 2 (by norm_num) (1 / 4) = 1 / 2 + 1 / Real.pi := by
  have h00 : prolateEntry (1 / 4) 0 0 = 1 / 2 := by norm_num [prolateEntry_self]
  have h11 : prolateEntry (1 / 4) 1 1 = 1 / 2 := by norm_num [prolateEntry_self]
  have h01 : prolateEntry (1 / 4) 0 1 = 1 / Real.pi := by
    rw [prolateEntry_of_ne (1 / 4) (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) * (0 - 1) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]; norm_num
  have h10 : prolateEntry (1 / 4) 1 0 = 1 / Real.pi := by rw [prolateEntry_symm, h01]
  apply le_antisymm
  · obtain ⟨v, hv_norm, _, hv_energy⟩ := exists_prolateMaxEigenvector (N := 2) (by norm_num) (1 / 4)
    rw [← hv_energy, ← prolateMatrix_real_quadForm_eq_integral]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h00, h01, h10, h11] at hv_norm ⊢
    nlinarith [sq_nonneg (v 0 - v 1), div_nonneg zero_le_one Real.pi_pos.le]
  · have hray := real_quadForm_le_prolateMaxEigenvalue (N := 2) (by norm_num) (1 / 4) (fun _ ↦ 1)
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h00, h01, h10, h11] at hray; linarith

end ProlateMatrix

/-! ### 3. Discrete Parseval and Uniform Frequency-Sampling Deviation -/

section SamplingDeviation

private lemma geom_sum_exp_two_pi_I_div {N : ℕ} (hN : 0 < N) (m n : Fin N) :
    ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I *
        (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) ^ k =
      if m = n then (N : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    set d : ℤ := (n.val : ℤ) - (m.val : ℤ)
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hζ_ne : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) ≠ 1 := fun h1 ↦ by
      obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hclear := congrArg (· * (N : ℂ)) (mul_left_cancel₀ h2piI
        (show (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ)) = (2 * Real.pi * Complex.I) * (l : ℂ)
          by linear_combination hl))
      simp only [div_mul_cancel₀ _ hNc] at hclear
      have hint : d = l * (N : ℤ) := by exact_mod_cast hclear
      rcases lt_or_gt_of_ne (fun hl0 : l = 0 ↦ hmn (Fin.ext (by simp [hl0] at hint; omega)))
        with h | h
      · nlinarith [show -(N : ℤ) < d from by omega]
      · nlinarith [show d < (N : ℤ) from by omega]
    rw [geom_sum_eq hζ_ne, ← Complex.exp_nat_mul,
      show (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNc],
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Discrete Parseval identity for `trigPoly φ` on any shifted uniform `N`-point grid. -/
theorem discrete_parseval_trigPoly {N : ℕ} (hN : 0 < N) (φ : Fin N → ℂ) (Δ : ℝ) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ‖trigPoly φ (Δ + (k : ℝ) / (N : ℝ))‖ ^ 2 =
      ∑ n : Fin N, ‖φ n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [ofReal_norm_sq_eq_star_mul, star_trigPoly_mul_trigPoly]
  rw [Finset.sum_comm]
  have hinner (m : Fin N) :
      ∑ k ∈ Finset.range N, ∑ n : Fin N, (star (φ m) * φ n) *
          Complex.exp (2 * Real.pi * Complex.I * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) *
            ((Δ + (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) = (N : ℂ) * (star (φ m) * φ m) := by
    rw [Finset.sum_comm]
    have hterm (n : Fin N) :
        let α : ℂ := 2 * Real.pi * Complex.I * (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ)
        ∑ k ∈ Finset.range N, (star (φ m) * φ n) *
            Complex.exp (α * ((Δ + (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (star (φ m) * φ n * Complex.exp (α * (Δ : ℂ))) *
            ∑ k ∈ Finset.range N, Complex.exp (α / (N : ℂ)) ^ k := by
      intro α; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Complex.exp_nat_mul, show α * ((Δ + (k : ℝ) / (N : ℝ) : ℝ) : ℂ) =
            α * (Δ : ℂ) + (k : ℂ) * (α / (N : ℂ)) by push_cast; ring, Complex.exp_add]; ring
    simp_rw [hterm, geom_sum_exp_two_pi_I_div hN m]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Ne.symm hnm])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp [mul_comm]
  simp_rw [hinner, ← Finset.mul_sum]; field_simp [hNc]

private lemma point_le_avg_add_variation {g g' : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    (hx₀ : x₀ ∈ Set.Icc a b) (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    (b - a) * g x₀ ≤ (∫ t in a..b, g t) + (b - a) * ∫ s in a..b, |g' s| := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hpoint : ∀ t ∈ Set.Icc a b, g x₀ ≤ g t + ∫ s in a..b, |g' s| := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (continuous_ii hg' t x₀)
    have hdiff : g x₀ - g t ≤ ∫ s in a..b, |g' s| := by
      rw [← hftc]
      rcases le_total t x₀ with htx | hxt
      · exact (intervalIntegral.integral_mono_on htx (continuous_ii hg' t x₀)
          (continuous_ii hg'.abs t x₀) fun _ _ ↦ le_abs_self _).trans
          (integral_subinterval_le hg'.abs (fun _ ↦ abs_nonneg _) ht.1 hx₀.2)
      · rw [intervalIntegral.integral_symm x₀ t, ← intervalIntegral.integral_neg]
        exact (intervalIntegral.integral_mono_on hxt (continuous_ii hg'.neg x₀ t)
          (continuous_ii hg'.abs x₀ t) fun _ _ ↦ neg_le_abs _).trans
          (integral_subinterval_le hg'.abs (fun _ ↦ abs_nonneg _) hx₀.1 ht.2)
    linarith
  have hint := intervalIntegral.integral_mono_on hab (continuous_ii continuous_const a b)
    (continuous_ii (by fun_prop : Continuous fun t ↦ g t + ∫ s in a..b, |g' s|) a b) hpoint
  rwa [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (continuous_ii hg a b) (continuous_ii continuous_const a b),
    intervalIntegral.integral_const, smul_eq_mul] at hint

private lemma integral_mul_le_sqrt_mul_sqrt {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : Continuous u) (hv : Continuous v) :
    ∫ t in a..b, u t * v t ≤
      Real.sqrt (∫ t in a..b, u t ^ 2) * Real.sqrt (∫ t in a..b, v t ^ 2) := by
  set A : ℝ := ∫ t in a..b, u t ^ 2; set B : ℝ := ∫ t in a..b, u t * v t
  set C : ℝ := ∫ t in a..b, v t ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad (lam : ℝ) : 0 ≤ lam ^ 2 * A - 2 * lam * B + C := by
    have hnn : 0 ≤ ∫ t in a..b, (lam * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hi1 := continuous_ii (by fun_prop : Continuous fun t ↦ lam ^ 2 * u t ^ 2) a b
    have hi2 := continuous_ii (by fun_prop : Continuous fun t ↦ 2 * lam * (u t * v t)) a b
    have hi3 := continuous_ii (by fun_prop : Continuous fun t ↦ v t ^ 2) a b
    rwa [show (fun t : ℝ ↦ (lam * u t - v t) ^ 2) =
        fun t : ℝ ↦ (lam ^ 2 * u t ^ 2 - 2 * lam * (u t * v t)) + v t ^ 2 by funext t; ring,
      intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  by_cases hB : B ≤ 0
  · exact hB.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · push Not at hB
    by_cases hA0 : A = 0
    · have hbad := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub,
        show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [hB.ne']] at hbad; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (B / A)
      rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A by
        field_simp [hApos.ne']; ring] at hmin
      rw [← Real.sqrt_mul hA]
      exact Real.le_sqrt_of_sq_le (by rw [mul_comm, ← div_le_iff₀ hApos]; linarith)

private lemma bernstein_centered_deriv_le {N : ℕ} (φ : Fin N → ℂ)
    (hφ : ∑ n : Fin N, ‖φ n‖ ^ 2 = 1) :
    let φ' : Fin N → ℂ := fun n ↦
      (2 * Real.pi * Complex.I * (((n.val : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ)) * φ n
    ∫ s in (0 : ℝ)..1, ‖trigPoly φ' s‖ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
  intro φ'
  rw [show ∫ s in (0 : ℝ)..1, ‖trigPoly φ' s‖ ^ 2 = ∑ n : Fin N, ‖φ' n‖ ^ 2 by
    simpa only [zero_add] using integral_norm_trigPoly_sq_shift φ' 0]
  calc
    ∑ n : Fin N, ‖φ' n‖ ^ 2 ≤ ∑ n : Fin N, (Real.pi * (N : ℝ)) ^ 2 * ‖φ n‖ ^ 2 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [show ‖φ' n‖ = 2 * Real.pi * |(n.val : ℝ) - ((N : ℝ) - 1) / 2| * ‖φ n‖ by
        simp only [φ', norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos], mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hlt : (n.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast n.isLt
      have habs : |(n.val : ℝ) - ((N : ℝ) - 1) / 2| ≤ (N : ℝ) / 2 :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n.val], by linarith⟩
      have hnn : 0 ≤ 2 * Real.pi * |(n.val : ℝ) - ((N : ℝ) - 1) / 2| := by positivity
      have hfac : 2 * Real.pi * |(n.val : ℝ) - ((N : ℝ) - 1) / 2| ≤ Real.pi * (N : ℝ) := by
        nlinarith [Real.pi_pos]
      nlinarith
    _ = (Real.pi * (N : ℝ)) ^ 2 := by rw [← Finset.mul_sum, hφ, mul_one]

private lemma discrete_out_of_band_eq_tail {N K : ℕ} (hN : 0 < N) (hK : 2 * K + 1 ≤ N)
    (φ : Fin N → ℂ) (hφ : ∑ n : Fin N, ‖φ n‖ ^ 2 = 1) (Δ : ℝ) :
    1 - (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖trigPoly φ (Δ + (j : ℝ) / (N : ℝ))‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ r ∈ Finset.range (N - (2 * K + 1)),
        ‖trigPoly φ ((2 * (K : ℝ) + 1) / (2 * (N : ℝ)) + (Δ + 1 / (2 * (N : ℝ))) +
          (r : ℝ) / (N : ℝ))‖ ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hdp := discrete_parseval_trigPoly hN φ (Δ - (K : ℝ) / (N : ℝ)); rw [hφ] at hdp
  have hsplit := Finset.sum_range_add
    (fun k : ℕ ↦ ‖trigPoly φ (Δ - (K : ℝ) / (N : ℝ) + (k : ℝ) / (N : ℝ))‖ ^ 2)
    (2 * K + 1) (N - (2 * K + 1))
  rw [show 2 * K + 1 + (N - (2 * K + 1)) = N by omega] at hsplit
  have hhead : ∑ k ∈ Finset.range (2 * K + 1),
      ‖trigPoly φ (Δ - (K : ℝ) / (N : ℝ) + (k : ℝ) / (N : ℝ))‖ ^ 2 =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖trigPoly φ (Δ + (j : ℝ) / (N : ℝ))‖ ^ 2 :=
    Finset.sum_bij (fun k _ ↦ (k : ℤ) - (K : ℤ))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨(j + K).toNat, by rw [Finset.mem_range]; omega, by omega⟩)
      (fun k _ ↦ congrArg (fun x ↦ ‖trigPoly φ x‖ ^ 2) (by push_cast; rw [sub_div]; ring))
  have htail : ∑ r ∈ Finset.range (N - (2 * K + 1)),
      ‖trigPoly φ (Δ - (K : ℝ) / (N : ℝ) + (((2 * K + 1 + r : ℕ) : ℝ)) / (N : ℝ))‖ ^ 2 =
      ∑ r ∈ Finset.range (N - (2 * K + 1)),
        ‖trigPoly φ ((2 * (K : ℝ) + 1) / (2 * (N : ℝ)) + (Δ + 1 / (2 * (N : ℝ))) +
          (r : ℝ) / (N : ℝ))‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (fun x ↦ ‖trigPoly φ x‖ ^ 2) (by
      push_cast; field_simp [hNne, mul_ne_zero two_ne_zero hNne]; ring)
  rw [hsplit, hhead, htail, mul_add] at hdp; linarith

/-- Uniform frequency-sampling deviation inequality: for unit-norm `φ : Fin N → ℂ`,
`2 K + 1 ≤ N`, `W = (2 K + 1) / (2 N)`, `η = 1 - ∫_{-W}^{W} ‖trigPoly φ f‖² df`, and
`|Δ| ≤ 1 / (2 N)`, the discrete out-of-band leakage is at most `η + 2 π √η`. -/
theorem sum_out_of_band_sampling_le
    {N K : ℕ} (hN : 0 < N) (hK : 2 * K + 1 ≤ N)
    (φ : Fin N → ℂ) (hφ : ∑ n : Fin N, ‖φ n‖ ^ 2 = 1)
    {Δ : ℝ} (hΔ : |Δ| ≤ 1 / (2 * (N : ℝ))) :
    let W : ℝ := (2 * (K : ℝ) + 1) / (2 * (N : ℝ))
    let η : ℝ := 1 - ∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2
    1 - (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖trigPoly φ (Δ + (j : ℝ) / (N : ℝ))‖ ^ 2 ≤
      η + 2 * Real.pi * Real.sqrt η := by
  intro W η
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set M : ℕ := N - (2 * K + 1)
  have hW_pos : 0 ≤ W := by positivity
  have hW_half : W ≤ 1 / 2 := by
    have hK' : 2 * (K : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hK
    dsimp only [W]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hW_le : W ≤ 1 - W := by linarith
  have hW_step : W + (M : ℝ) / (N : ℝ) = 1 - W := by
    have hMN' : 2 * (K : ℝ) + 1 + (M : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : 2 * K + 1 + M = N)
    dsimp only [W]; field_simp [hNne]; linarith
  set c₀ : ℂ := ((-Real.pi * ((N : ℝ) - 1) : ℝ) : ℂ) * Complex.I
  set φ' : Fin N → ℂ := fun n ↦
    (2 * Real.pi * Complex.I * (((n.val : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ)) * φ n
  set phase : ℝ → ℂ := fun t ↦ Complex.exp (c₀ * (t : ℂ))
  set ψ : ℝ → ℂ := fun t ↦ phase t * trigPoly φ t
  set ψ' : ℝ → ℂ := fun t ↦ phase t * trigPoly φ' t
  have hphase_norm (t : ℝ) : ‖phase t‖ = 1 := by
    rw [show phase t = Complex.exp ((((-Real.pi * ((N : ℝ) - 1) * t : ℝ) : ℂ)) * Complex.I) by
      simp only [phase, c₀]; congr 1; push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
    convert (hasDerivAt_cexp_mul c₀ t).mul (trigPoly_hasDerivAt φ t) using 1
    simp only [ψ', trigPoly, φ', c₀, phase, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  set g : ℝ → ℝ := fun t ↦ ‖ψ t‖ ^ 2; set g' : ℝ → ℝ := fun t ↦ 2 * (star (ψ t) * ψ' t).re
  have hg_eq (t : ℝ) : g t = ‖trigPoly φ t‖ ^ 2 := by simp [g, ψ, hphase_norm]
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have hre : HasDerivAt (fun s ↦ (ψ s).re) (ψ' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)
    have him : HasDerivAt (fun s ↦ (ψ s).im) (ψ' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)
    have hsum := (hre.pow 2).add (him.pow 2)
    rw [show ((fun s ↦ (ψ s).re) ^ 2 + (fun s ↦ (ψ s).im) ^ 2) = g by
      funext s; simp only [Pi.add_apply, Pi.pow_apply, g]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring] at hsum
    convert hsum using 1
    simp only [g', Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hphase_cont : Continuous phase := by unfold phase; fun_prop
  have hψ_cont : Continuous ψ := hphase_cont.mul (continuous_trigPoly φ)
  have hψ'_cont : Continuous ψ' := hphase_cont.mul (continuous_trigPoly φ')
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg'_cont : Continuous g' :=
    continuous_const.mul (Complex.continuous_re.comp (hψ_cont.star.mul hψ'_cont))
  set pts : ℕ → ℝ := fun r ↦ W + (r : ℝ) / (N : ℝ)
  set xs : ℕ → ℝ := fun r ↦ W + (Δ + 1 / (2 * (N : ℝ))) + (r : ℝ) / (N : ℝ)
  have hsum_le : (1 / (N : ℝ)) * ∑ r ∈ Finset.range M, g (xs r) ≤
      (∫ t in W..(1 - W), g t) + (1 / (N : ℝ)) * ∫ s in W..(1 - W), |g' s| := by
    have hstep (r : ℕ) (_ : r ∈ Finset.range M) : (1 / (N : ℝ)) * g (xs r) ≤
        (∫ t in pts r..pts (r + 1), g t) + (1 / (N : ℝ)) * ∫ s in pts r..pts (r + 1), |g' s| := by
      have hba : pts (r + 1) - pts r = 1 / (N : ℝ) := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; field_simp [hNne]; ring
      have hx₀ : xs r ∈ Set.Icc (pts r) (pts (r + 1)) := by
        have hΔ' := abs_le.mp hΔ
        refine ⟨by simp only [pts, xs]; linarith, ?_⟩
        simp only [pts, xs, Nat.cast_add, Nat.cast_one]
        have : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by field_simp [hNne]; ring
        linarith [show ((r : ℝ) + 1) / (N : ℝ) = (r : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]
      simpa only [hba] using point_le_avg_add_variation
        (by rw [← sub_nonneg, hba]; positivity) hx₀ hg_deriv hg'_cont
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ continuous_ii hg_cont _ _),
      intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ continuous_ii hg'_cont.abs _ _)]
    simp only [pts, Nat.cast_zero, zero_div, add_zero, hW_step]
  have hint_g : ∫ t in W..(1 - W), g t = η := by
    have hshift := integral_norm_trigPoly_sq_shift φ (-W)
    rw [hφ, show -W + 1 = 1 - W by ring] at hshift
    have hcont : Continuous fun t : ℝ ↦ ‖trigPoly φ t‖ ^ 2 := (continuous_trigPoly φ).norm.pow 2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_ii hcont (-W) W) (continuous_ii hcont W (1 - W))
    rw [intervalIntegral.integral_congr fun t _ ↦ hg_eq t]; dsimp only [η]; linarith
  have hψ'_band : ∫ s in W..(1 - W), ‖ψ' s‖ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
    have hcongr : ∫ s in (0 : ℝ)..1, ‖ψ' s‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖trigPoly φ' s‖ ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [ψ', hphase_norm]
    exact (integral_subinterval_le (hψ'_cont.norm.pow 2) (fun _ ↦ sq_nonneg _) hW_pos
      (by linarith)).trans (hcongr.trans_le (bernstein_centered_deriv_le φ hφ))
  have hvar : (1 / (N : ℝ)) * ∫ s in W..(1 - W), |g' s| ≤ 2 * Real.pi * Real.sqrt η := by
    have hint_g' : ∫ s in W..(1 - W), |g' s| ≤ 2 * ∫ s in W..(1 - W), ‖ψ s‖ * ‖ψ' s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hW_le (continuous_ii hg'_cont.abs _ _)
        (continuous_ii (by fun_prop) _ _) fun s _ ↦ ?_
      have hre : |(star (ψ s) * ψ' s).re| ≤ ‖star (ψ s) * ψ' s‖ := Complex.abs_re_le_norm _
      rw [norm_mul, norm_star] at hre; simp only [g', abs_mul, Nat.abs_ofNat]; linarith
    have hcs := integral_mul_le_sqrt_mul_sqrt hW_le hψ_cont.norm hψ'_cont.norm
    rw [show (∫ t in W..(1 - W), ‖ψ t‖ ^ 2) = η from hint_g] at hcs
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hψ'_band).trans_eq (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _))
    have h2 : (1 / (N : ℝ)) * ∫ s in W..(1 - W), |g' s| ≤
        (1 / (N : ℝ)) * (2 * (Real.sqrt η * (Real.pi * (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hint_g'.trans (mul_le_mul_of_nonneg_left h1 zero_le_two))
        (by positivity)
    rwa [show (1 / (N : ℝ)) * (2 * (Real.sqrt η * (Real.pi * (N : ℝ)))) =
      2 * Real.pi * Real.sqrt η by field_simp [hNne]] at h2
  rw [discrete_out_of_band_eq_tail hN hK φ hφ Δ,
    show ∑ r ∈ Finset.range M, ‖trigPoly φ (xs r)‖ ^ 2 = ∑ r ∈ Finset.range M, g (xs r) from
      Finset.sum_congr rfl fun r _ ↦ (hg_eq _).symm]; linarith

end SamplingDeviation

end Fourier
