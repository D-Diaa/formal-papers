module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Monic Chebyshev Polynomials: Recurrences, Orthogonality, Derivatives, and Bases

Develops the algebraic, $L^2$-orthogonal, differential, power-series, and polynomial-basis theory
of the monic Chebyshev polynomials of the first kind `Polynomial.Chebyshev.monicChebyshevT`
(defined in `ChebyshevKinds`). All results are proved under standard Lean axioms.

1. **Three-term recurrence and endpoint evaluations**: closed form in degree `2`
   (`monicChebyshevT_two`), shifted and unshifted three-term recurrences
   (`monicChebyshevT_add_three`, `monicChebyshevT_rec`), endpoint values at `±1`
   (`eval_monicChebyshevT_one`, `eval_monicChebyshevT_neg_one`), and the degree-`2` recurrence
   sharpness witness (`monicChebyshevT_two_ne_rec`).
2. **Weighted $L^2([-1, 1])$ orthogonality**: orthogonality and exact squared $L^2$ norms of
   `Polynomial.Chebyshev.monicChebyshevT ℝ` with respect to `measureT` and the explicit interval
   weight `(1 - z ^ 2) ^ (-(1 / 2 : ℝ))` on `[-1, 1]`.
3. **Derivative recurrences**: algebraic derivative recurrences for `T` and
   `Polynomial.Chebyshev.monicChebyshevT` over characteristic-zero fields
   (`two_mul_T_eq_deriv_sub`, `monicChebyshevT_eq_deriv_sub`) and pointwise real analytic
   derivatives (`eval_monicChebyshevT_eq_deriv_sub`).
4. **Power-series and $m$-th iterated derivative expansions**: explicit power-series coefficients
   `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff`, their real Gamma representation
   (`monicChebyshevPowerCoeff_real_eq_gamma`), polynomial power-series expansion
   (`monicChebyshevT_eq_sum`), formal and real-analytic $m$-th iterated derivative expansions
   (`iterate_derivative_monicChebyshevT_eq_sum`,
   `iterate_derivative_monicChebyshevT_eq_sum_gamma`, `iteratedDeriv_eval_monicChebyshevT_eq_sum`,
   `iteratedDeriv_eval_monicChebyshevT_eq_sum_gamma`), and the floor index-set identity
   `floor_sub_div_two_eq`.
5. **Polynomial basis of `Polynomial.degreeLE K N`**: membership in `Polynomial.degreeLE K n`
   (`monicChebyshevT_mem_degreeLE`), linear independence (`linearIndependent_monicChebyshevT`),
   span of `Polynomial.degreeLE K N` (`span_monicChebyshevT_eq_degreeLE`), and unique coordinate
   expansion (`existsUnique_monicChebyshevT_expansion`).

## Main definitions

* `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff`: explicit monomial power-series
  coefficient of `X ^ (n - 2 * k)` in `Polynomial.Chebyshev.monicChebyshevT K n`.

## Main results

* Recurrence, field-map, and endpoint formulas:
  `PaperLib.Polynomial.Chebyshev.eval_monicChebyshevT_one`,
  `PaperLib.Polynomial.Chebyshev.eval_monicChebyshevT_neg_one`,
  `PaperLib.Polynomial.Chebyshev.eval_monicChebyshevT_one_zpow`,
  `PaperLib.Polynomial.Chebyshev.eval_monicChebyshevT_neg_one_zpow`,
  `PaperLib.Polynomial.Chebyshev.map_monicChebyshevT`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_two`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_add_three`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_rec`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_two_ne_rec`.
* Weighted $L^2$ orthogonality:
  `PaperLib.Polynomial.Chebyshev.integral_eval_monicChebyshevT_mul_measureT_of_ne`,
  `PaperLib.Polynomial.Chebyshev.integral_eval_monicChebyshevT_mul_self_measureT_zero`,
  `PaperLib.Polynomial.Chebyshev.integral_eval_monicChebyshevT_mul_self_measureT_of_ne_zero`,
  `PaperLib.Polynomial.Chebyshev.intervalIntegral_eval_monicChebyshevT_mul_weight`.
* Derivative recurrences:
  `PaperLib.Polynomial.Chebyshev.two_mul_T_eq_deriv_sub`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_eq_deriv_sub`,
  `PaperLib.Polynomial.Chebyshev.eval_monicChebyshevT_eq_deriv_sub`.
* Power-series and iterated-derivative expansions:
  `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff_def`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff_zero_left`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff_zero_right`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff_two_mul_self`,
  `PaperLib.Polynomial.Chebyshev.map_monicChebyshevPowerCoeff`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevPowerCoeff_real_eq_gamma`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.iterate_derivative_monicChebyshevT_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.iterate_derivative_monicChebyshevT_eq_sum_gamma`,
  `PaperLib.Polynomial.Chebyshev.iteratedDeriv_eval_monicChebyshevT_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.iteratedDeriv_eval_monicChebyshevT_eq_sum_gamma`,
  `PaperLib.Polynomial.Chebyshev.floor_sub_div_two_eq`.
* Polynomial basis, unique expansion, and concrete identities:
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_mem_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_mem_degreeLE_of_le`,
  `PaperLib.Polynomial.Chebyshev.linearIndependent_monicChebyshevT`,
  `PaperLib.Polynomial.Chebyshev.span_monicChebyshevT_eq_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.existsUnique_monicChebyshevT_expansion`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_three`,
  `PaperLib.Polynomial.Chebyshev.X_sq_eq_monicChebyshevT_two_add_half`,
  `PaperLib.Polynomial.Chebyshev.monicChebyshevT_zero_ne_sum`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, ISBN 978-0-8493-0355-5, doi:10.1201/9781420036114.
* G. Szegő, *Orthogonal Polynomials*, Colloquium Publications, American Mathematical Society,
  1939, doi:10.1090/coll/023.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, doi:10.1093/oso/9780198506720.001.0001.
-/

public section

noncomputable section

open scoped Polynomial

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial
open _root_.Polynomial.Chebyshev

/-! ### Section 1: Three-Term Recurrence and Endpoint Evaluations -/

section RecurrenceAndEndpoints

variable (K : Type*) [Field K]

/-- Right-endpoint evaluation of `monicChebyshevT K n` at `1`:
`(monicChebyshevT K n).eval 1 = ((2 : K) ^ (n - 1))⁻¹`. -/
@[simp]
theorem eval_monicChebyshevT_one (n : ℕ) :
    (monicChebyshevT K n).eval 1 = ((2 : K) ^ (n - 1))⁻¹ := by
  rw [monicChebyshevT_def, eval_mul, eval_C, T_eval_one, mul_one]

/-- Left-endpoint evaluation of `monicChebyshevT K n` at `-1`:
`(monicChebyshevT K n).eval (-1) = (-1 : K) ^ n * ((2 : K) ^ (n - 1))⁻¹`. -/
@[simp]
theorem eval_monicChebyshevT_neg_one (n : ℕ) :
    (monicChebyshevT K n).eval (-1) = (-1 : K) ^ n * ((2 : K) ^ (n - 1))⁻¹ := by
  rw [monicChebyshevT_def, eval_mul, eval_C, T_eval_neg_one, Int.cast_negOnePow_natCast, mul_comm]

/-- Integer-power right-endpoint evaluation of `monicChebyshevT K n` at `1` for `n ≥ 1`:
`(monicChebyshevT K n).eval 1 = (2 : K) ^ (1 - (n : ℤ))`. -/
theorem eval_monicChebyshevT_one_zpow {n : ℕ} (hn : 1 ≤ n) :
    (monicChebyshevT K n).eval 1 = (2 : K) ^ (1 - (n : ℤ)) := by
  rw [eval_monicChebyshevT_one, ← zpow_natCast (2 : K) (n - 1), ← zpow_neg,
    Nat.cast_sub hn, Nat.cast_one, neg_sub]

/-- Integer-power left-endpoint evaluation of `monicChebyshevT K n` at `-1` for `n ≥ 1`:
`(monicChebyshevT K n).eval (-1) = (-1 : K) ^ n * (2 : K) ^ (1 - (n : ℤ))`. -/
theorem eval_monicChebyshevT_neg_one_zpow {n : ℕ} (hn : 1 ≤ n) :
    (monicChebyshevT K n).eval (-1) = (-1 : K) ^ n * (2 : K) ^ (1 - (n : ℤ)) := by
  rw [eval_monicChebyshevT_neg_one, ← zpow_natCast (2 : K) (n - 1), ← zpow_neg,
    Nat.cast_sub hn, Nat.cast_one, neg_sub]

/-- Compatibility of `monicChebyshevT` with field homomorphisms. -/
@[simp]
theorem map_monicChebyshevT {L : Type*} [Field L] (f : K →+* L) (n : ℕ) :
    Polynomial.map f (monicChebyshevT K n) = monicChebyshevT L n := by
  simp [monicChebyshevT_def, map_ofNat]

section CharNeTwo

variable [NeZero (2 : K)]

private lemma four_ne_zero : (4 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

/-- Explicit degree-`2` monic Chebyshev polynomial over any field with `2 ≠ 0`:
`monicChebyshevT K 2 = X ^ 2 - Polynomial.C (2 : K)⁻¹`. -/
theorem monicChebyshevT_two :
    monicChebyshevT K 2 = X ^ 2 - Polynomial.C (2 : K)⁻¹ := by
  rw [monicChebyshevT_def, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    show ((2 : ℕ) : ℤ) = 2 by rfl, T_two]
  have h2 : Polynomial.C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul, inv_mul_cancel₀ (NeZero.ne (2 : K)), map_one]
  linear_combination X ^ 2 * h2

/-- Shifted three-term recurrence for `monicChebyshevT` over any field with `2 ≠ 0`:
`monicChebyshevT K (n + 3) = X * monicChebyshevT K (n + 2) -
C (4 : K)⁻¹ * monicChebyshevT K (n + 1)`. -/
theorem monicChebyshevT_add_three (n : ℕ) :
    monicChebyshevT K (n + 3) =
      X * monicChebyshevT K (n + 2) - Polynomial.C (4 : K)⁻¹ * monicChebyshevT K (n + 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero K
  have hC : Polynomial.C ((2 : K) ^ (n + 2)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ h2)
  apply mul_left_cancel₀ hC
  have hL : Polynomial.C ((2 : K) ^ (n + 2)) * monicChebyshevT K (n + 3) =
      T K ((n + 3 : ℕ) : ℤ) := by
    simpa [Nat.add_sub_cancel] using C_two_pow_mul_monicChebyshevT K (n + 3)
  have hR1 : Polynomial.C ((2 : K) ^ (n + 2)) * (X * monicChebyshevT K (n + 2)) =
      2 * X * T K ((n + 2 : ℕ) : ℤ) := by
    have hpow : (2 : K) ^ (n + 2) = 2 * (2 : K) ^ (n + 1) := by rw [pow_succ']
    have hmul := C_two_pow_mul_monicChebyshevT K (n + 2)
    rw [show n + 2 - 1 = n + 1 by rfl] at hmul
    calc Polynomial.C ((2 : K) ^ (n + 2)) * (X * monicChebyshevT K (n + 2))
        = 2 * X * (Polynomial.C ((2 : K) ^ (n + 1)) * monicChebyshevT K (n + 2)) := by
          rw [hpow, map_mul, Polynomial.C_ofNat]; ring
      _ = 2 * X * T K ((n + 2 : ℕ) : ℤ) := by rw [hmul]
  have hR2 : Polynomial.C ((2 : K) ^ (n + 2)) *
      (Polynomial.C (4 : K)⁻¹ * monicChebyshevT K (n + 1)) = T K ((n + 1 : ℕ) : ℤ) := by
    have hpow : (2 : K) ^ (n + 2) * (4 : K)⁻¹ = (2 : K) ^ n := by
      have hsq : (2 : K) ^ 2 = 4 := by norm_num
      rw [pow_add, hsq, mul_assoc, mul_inv_cancel₀ h4, mul_one]
    have hmul := C_two_pow_mul_monicChebyshevT K (n + 1)
    rw [show n + 1 - 1 = n by rfl] at hmul
    calc Polynomial.C ((2 : K) ^ (n + 2)) *
          (Polynomial.C (4 : K)⁻¹ * monicChebyshevT K (n + 1))
        = Polynomial.C ((2 : K) ^ (n + 2) * (4 : K)⁻¹) * monicChebyshevT K (n + 1) := by
          rw [← mul_assoc, ← map_mul]
      _ = Polynomial.C ((2 : K) ^ n) * monicChebyshevT K (n + 1) := by rw [hpow]
      _ = T K ((n + 1 : ℕ) : ℤ) := hmul
  rw [hL, mul_sub, hR1, hR2]
  have hT := T_add_two K ((n + 1 : ℕ) : ℤ)
  rwa [show ((n + 1 : ℕ) : ℤ) + 2 = ((n + 3 : ℕ) : ℤ) by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring] at hT

/-- Three-term recurrence for `monicChebyshevT K n` (`n ≥ 3`) over any field with `2 ≠ 0`:
`monicChebyshevT K n = X * monicChebyshevT K (n - 1) -
C (4 : K)⁻¹ * monicChebyshevT K (n - 2)`. -/
theorem monicChebyshevT_rec {n : ℕ} (hn : 3 ≤ n) :
    monicChebyshevT K n =
      X * monicChebyshevT K (n - 1) - Polynomial.C (4 : K)⁻¹ * monicChebyshevT K (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact monicChebyshevT_add_three K m

end CharNeTwo

/-- Sharpness witness for `monicChebyshevT_rec`: at `n = 2`, the three-term recurrence formula
produces `X ^ 2 - 1 / 4`, which differs from `monicChebyshevT ℝ 2 = X ^ 2 - 1 / 2`. -/
theorem monicChebyshevT_two_ne_rec :
    monicChebyshevT ℝ 2 ≠
      X * monicChebyshevT ℝ 1 - Polynomial.C (4 : ℝ)⁻¹ * monicChebyshevT ℝ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  rw [monicChebyshevT_two] at hev
  simp at hev

end RecurrenceAndEndpoints

/-! ### Section 2: Weighted $L^2([-1, 1])$ Orthogonality -/

section WeightedOrthogonality

open MeasureTheory

/-- Off-diagonal orthogonality of distinct real monic Chebyshev polynomials with respect to
`measureT`: `∫ z, Q_i(z) * Q_j(z) ∂measureT = 0` for `i ≠ j`. -/
theorem integral_eval_monicChebyshevT_mul_measureT_of_ne {i j : ℕ} (hij : i ≠ j) :
    ∫ z, (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ j).eval z ∂measureT = 0 := by
  have hfun : (fun z : ℝ ↦ (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ j).eval z) =
      fun z : ℝ ↦ (((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (j - 1))⁻¹) *
        ((T ℝ (i : ℤ)).eval z * (T ℝ (j : ℤ)).eval z) := by
    funext z
    simp only [monicChebyshevT_def, eval_mul, eval_C]
    ring
  rw [hfun, integral_const_mul, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij, mul_zero]

/-- Squared $L^2$ norm of `monicChebyshevT ℝ 0` with respect to `measureT`:
`∫ z, Q_0(z) * Q_0(z) ∂measureT = π`. -/
theorem integral_eval_monicChebyshevT_mul_self_measureT_zero :
    ∫ z, (monicChebyshevT ℝ 0).eval z * (monicChebyshevT ℝ 0).eval z ∂measureT = Real.pi := by
  simpa [monicChebyshevT_zero] using integral_eval_T_real_mul_self_measureT_zero

/-- Squared $L^2$ norm of `monicChebyshevT ℝ i` (`i ≠ 0`) with respect to `measureT`:
`∫ z, Q_i(z) * Q_i(z) ∂measureT = 2 ^ (1 - 2 * i) * π`. -/
theorem integral_eval_monicChebyshevT_mul_self_measureT_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    ∫ z, (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ i).eval z ∂measureT =
      (2 : ℝ) ^ (1 - 2 * (i : ℤ)) * Real.pi := by
  have hfun : (fun z : ℝ ↦ (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ i).eval z) =
      fun z : ℝ ↦ (((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (i - 1))⁻¹) *
        ((T ℝ (i : ℤ)).eval z * (T ℝ (i : ℤ)).eval z) := by
    funext z
    simp only [monicChebyshevT_def, eval_mul, eval_C]
    ring
  rw [hfun, integral_const_mul, integral_T_real_mul_self_measureT_of_ne_zero hi]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
  have hpow : ((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (i - 1))⁻¹ * (Real.pi / 2) =
      (2 : ℝ) ^ (1 - 2 * (i : ℤ)) * Real.pi := by
    have hcoeff : ((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (i - 1))⁻¹ * (2 : ℝ)⁻¹ =
        (2 : ℝ) ^ (1 - 2 * (i : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (i - 1), ← zpow_neg, ← zpow_neg_one (2 : ℝ),
        ← zpow_add₀ h2, ← zpow_add₀ h2]
      congr 1
      have hsub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by rw [Nat.cast_sub hi1]; norm_num
      omega
    calc ((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (i - 1))⁻¹ * (Real.pi / 2)
        = (((2 : ℝ) ^ (i - 1))⁻¹ * ((2 : ℝ) ^ (i - 1))⁻¹ * (2 : ℝ)⁻¹) * Real.pi := by ring
      _ = (2 : ℝ) ^ (1 - 2 * (i : ℤ)) * Real.pi := by rw [hcoeff]
  exact hpow

/-- Weighted $L^2([-1, 1])$ orthogonality of `monicChebyshevT ℝ` with respect to the explicit
Chebyshev weight `(1 - z ^ 2) ^ (-(1 / 2 : ℝ))`. -/
theorem intervalIntegral_eval_monicChebyshevT_mul_weight (i j : ℕ) :
    ∫ z in (-1 : ℝ)..1,
      (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ j).eval z *
        (1 - z ^ 2) ^ (-(1 / 2 : ℝ)) =
      if i ≠ j then 0 else if i = 0 then Real.pi else (2 : ℝ) ^ (1 - 2 * (i : ℤ)) * Real.pi := by
  have hcongr :
      ∫ z in (-1 : ℝ)..1,
        (monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ j).eval z *
          (1 - z ^ 2) ^ (-(1 / 2 : ℝ)) =
      ∫ z in (-1 : ℝ)..1,
        ((monicChebyshevT ℝ i).eval z * (monicChebyshevT ℝ j).eval z) * √(1 - z ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hnonneg : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hnonneg, ← Real.rpow_neg hnonneg]
  rw [hcongr, ← integral_measureT]
  split_ifs with hij hi0
  · exact integral_eval_monicChebyshevT_mul_measureT_of_ne hij
  · subst i
    obtain rfl := not_ne_iff.mp hij
    exact integral_eval_monicChebyshevT_mul_self_measureT_zero
  · obtain rfl := not_ne_iff.mp hij
    exact integral_eval_monicChebyshevT_mul_self_measureT_of_ne_zero hi0

end WeightedOrthogonality

/-! ### Section 3: Derivative Recurrences -/

section DerivativeRecurrences

/-- Derivative difference identity for `T_n` (`n ≥ 2`) over any characteristic-zero field `K`:
`2 * T K n = C (n + 1)⁻¹ * derivative (T K (n + 1)) - C (n - 1)⁻¹ * derivative (T K (n - 1))`. -/
theorem two_mul_T_eq_deriv_sub (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    2 * T K (n : ℤ) =
      Polynomial.C ((n + 1 : K))⁻¹ * derivative (T K ((n + 1 : ℕ) : ℤ)) -
        Polynomial.C ((n - 1 : K))⁻¹ * derivative (T K ((n - 1 : ℕ) : ℤ)) := by
  have hn1_ne : (n + 1 : K) ≠ 0 := by
    have h : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; rfl
    rw [← h]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : (n - 1 : K) ≠ 0 := by
    have h : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← h]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h1 : Polynomial.C ((n + 1 : K))⁻¹ * derivative (T K ((n + 1 : ℕ) : ℤ)) =
      U K (n : ℤ) := by
    rw [T_derivative_eq_U]
    have hcast : (((((n + 1 : ℕ) : ℤ) : K[X]))) = Polynomial.C (n + 1 : K) := by
      simp
    have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [hcast, hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn1_ne, map_one, one_mul]
  have h2 : Polynomial.C ((n - 1 : K))⁻¹ * derivative (T K ((n - 1 : ℕ) : ℤ)) =
      U K ((n : ℤ) - 2) := by
    rw [T_derivative_eq_U]
    have hcast : (((((n - 1 : ℕ) : ℤ) : K[X]))) = Polynomial.C (n - 1 : K) := by
      rw [Int.cast_natCast, Nat.cast_sub (by omega)]
      simp
    have hsub : ((n - 1 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 := by
      rw [Int.ofNat_sub (by omega)]
      push_cast
      ring
    rw [hcast, hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnm1_ne, map_one, one_mul]
  rw [h1, h2]
  have hU := two_mul_T_eq_U_sub_U K ((n : ℤ) - 2)
  rwa [show (n : ℤ) - 2 + 2 = (n : ℤ) by ring] at hU

/-- Derivative difference identity for `monicChebyshevT K n` (`n ≥ 2`) over any characteristic-zero
field `K`:
`monicChebyshevT K n = C (n + 1)⁻¹ * derivative (monicChebyshevT K (n + 1)) -
C (4 * (n - 1))⁻¹ * derivative (monicChebyshevT K (n - 1))`. -/
theorem monicChebyshevT_eq_deriv_sub (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    monicChebyshevT K n =
      Polynomial.C ((n + 1 : K))⁻¹ * derivative (monicChebyshevT K (n + 1)) -
        Polynomial.C (4 * (n - 1 : K))⁻¹ * derivative (monicChebyshevT K (n - 1)) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hterm1 : Polynomial.C ((n + 1 : K))⁻¹ * derivative (monicChebyshevT K (n + 1)) =
      Polynomial.C ((2 : K) ^ n)⁻¹ *
        (Polynomial.C ((n + 1 : K))⁻¹ * derivative (T K ((n + 1 : ℕ) : ℤ))) := by
    rw [monicChebyshevT_def K (n + 1), show n + 1 - 1 = n by rfl, derivative_C_mul]
    simp only [← mul_assoc, ← map_mul]
    congr 2
    ring
  have hterm2 : Polynomial.C (4 * (n - 1 : K))⁻¹ * derivative (monicChebyshevT K (n - 1)) =
      Polynomial.C ((2 : K) ^ n)⁻¹ *
        (Polynomial.C ((n - 1 : K))⁻¹ * derivative (T K ((n - 1 : ℕ) : ℤ))) := by
    rw [monicChebyshevT_def K (n - 1), show n - 1 - 1 = n - 2 by omega, derivative_C_mul]
    simp only [← mul_assoc, ← map_mul]
    congr 2
    have hpow : (2 : K) ^ n = (2 : K) ^ (n - 2) * 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [show m + 2 - 2 = m by rfl, pow_add]
      norm_num
    rw [hpow, mul_inv, mul_inv]
    ring
  rw [hterm1, hterm2, ← mul_sub, ← two_mul_T_eq_deriv_sub K hn, monicChebyshevT_def]
  have hpow : (2 : K) ^ n = 2 * (2 : K) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by rfl, pow_succ']
  rw [← mul_assoc, ← Polynomial.C_ofNat, ← map_mul]
  congr 2
  rw [hpow]
  field_simp [h2]

/-- Pointwise real-analytic derivative difference identity for `monicChebyshevT ℝ n` (`n ≥ 2`):
`(monicChebyshevT ℝ n).eval z =
(n + 1)⁻¹ * deriv (fun x ↦ (monicChebyshevT ℝ (n + 1)).eval x) z -
(4 * (n - 1))⁻¹ * deriv (fun x ↦ (monicChebyshevT ℝ (n - 1)).eval x) z`. -/
theorem eval_monicChebyshevT_eq_deriv_sub {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    (monicChebyshevT ℝ n).eval z =
      ((n + 1 : ℝ))⁻¹ * deriv (fun x : ℝ ↦ (monicChebyshevT ℝ (n + 1)).eval x) z -
        (4 * (n - 1 : ℝ))⁻¹ * deriv (fun x : ℝ ↦ (monicChebyshevT ℝ (n - 1)).eval x) z := by
  rw [(monicChebyshevT ℝ (n + 1)).deriv, (monicChebyshevT ℝ (n - 1)).deriv]
  have hev := congrArg (Polynomial.eval z) (monicChebyshevT_eq_deriv_sub ℝ hn)
  simpa [eval_sub, eval_mul, eval_C] using hev

end DerivativeRecurrences

/-! ### Section 4: Power-Series and $m$-th Iterated Derivative Expansions -/

section PowerSeriesAndIteratedDerivatives

/-- Power-series coefficient of `X ^ (n - 2 * k)` in `monicChebyshevT K n` (`n ≥ 1`, `2 * k ≤ n`):
`b_{n,k} = (-1)^k * 2^(-2k) * n * (n - k - 1)! / (k! * (n - 2k)!)`. -/
def monicChebyshevPowerCoeff (K : Type*) [Field K] (n k : ℕ) : K :=
  (-1 : K) ^ k * (2 : K) ^ (-2 * (k : ℤ)) * (n : K) * (((n - k - 1).factorial : ℕ) : K) /
    (((k.factorial : ℕ) : K) * (((n - 2 * k).factorial : ℕ) : K))

/-- Definitional unfolding of `monicChebyshevPowerCoeff`. -/
theorem monicChebyshevPowerCoeff_def (K : Type*) [Field K] (n k : ℕ) :
    monicChebyshevPowerCoeff K n k =
      (-1 : K) ^ k * (2 : K) ^ (-2 * (k : ℤ)) * (n : K) * (((n - k - 1).factorial : ℕ) : K) /
        (((k.factorial : ℕ) : K) * (((n - 2 * k).factorial : ℕ) : K)) :=
  by rfl

@[simp]
theorem monicChebyshevPowerCoeff_zero_left (K : Type*) [Field K] (k : ℕ) :
    monicChebyshevPowerCoeff K 0 k = 0 := by
  simp [monicChebyshevPowerCoeff_def]

private lemma natCast_factorial_eq_mul_pred (K : Type*) [Semiring K] {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
  have hnat : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hnat, Nat.cast_mul]

@[simp]
theorem monicChebyshevPowerCoeff_zero_right (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevPowerCoeff K n 0 = 1 := by
  rw [monicChebyshevPowerCoeff_def]
  simp only [pow_zero, mul_one, Int.ofNat_zero, mul_zero, zpow_zero, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [← natCast_factorial_eq_mul_pred K hn]
  have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact div_self hne

/-- Constant-term power-series coefficient of `monicChebyshevT K (2 * m)` for `m ≥ 1`:
`monicChebyshevPowerCoeff K (2 * m) m = (-1) ^ m * 2 ^ (1 - 2 * m)`. -/
theorem monicChebyshevPowerCoeff_two_mul_self (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    monicChebyshevPowerCoeff K (2 * m) m = (-1 : K) ^ m * (2 : K) ^ (1 - 2 * (m : ℤ)) := by
  rw [monicChebyshevPowerCoeff_def, show 2 * m - m - 1 = m - 1 by omega,
    show 2 * m - 2 * m = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2_ne : (2 : K) ≠ 0 := by norm_num
  have hnum : ((2 * m : ℕ) : K) * (((m - 1).factorial : ℕ) : K) = 2 * (m.factorial : K) := by
    rw [natCast_factorial_eq_mul_pred K hm]
    push_cast
    ring
  rw [mul_assoc _ ((2 * m : ℕ) : K) _, hnum]
  have hpow : (2 : K) ^ (-2 * (m : ℤ)) * 2 = (2 : K) ^ (1 - 2 * (m : ℤ)) := by
    nth_rw 2 [← zpow_one (2 : K)]
    rw [← zpow_add₀ h2_ne]
    congr 1
    omega
  calc (-1 : K) ^ m * (2 : K) ^ (-2 * (m : ℤ)) *
        (2 * (m.factorial : K)) / (m.factorial : K)
      = (-1 : K) ^ m * ((2 : K) ^ (-2 * (m : ℤ)) * 2) *
          ((m.factorial : K) / (m.factorial : K)) := by
        ring
    _ = (-1 : K) ^ m * (2 : K) ^ (1 - 2 * (m : ℤ)) := by
        rw [hpow, div_self hm_ne, mul_one]

/-- Compatibility of `monicChebyshevPowerCoeff` with field homomorphisms. -/
@[simp]
theorem map_monicChebyshevPowerCoeff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (n k : ℕ) :
    f (monicChebyshevPowerCoeff K n k) = monicChebyshevPowerCoeff L n k := by
  simp [monicChebyshevPowerCoeff_def, map_ofNat]

private lemma real_gamma_sub_eq_factorial {a b : ℕ} (h : b < a) :
    Real.Gamma ((a - b : ℕ) : ℝ) = (((a - b - 1).factorial : ℕ) : ℝ) := by
  have hsub : ((a - b : ℕ) : ℝ) = ((a - b - 1 : ℕ) : ℝ) + 1 := by
    have : a - b = (a - b - 1) + 1 := by omega
    exact_mod_cast this
  rw [hsub, Real.Gamma_nat_eq_factorial]

/-- Gamma-function representation of `monicChebyshevPowerCoeff ℝ n k` for `n ≥ 1` and `2 * k ≤ n`:
`b_{n,k} = (-1)^k * 2^(-2k) * n * Γ(n - k) / (Γ(k + 1) * Γ(n - 2k + 1))`. -/
theorem monicChebyshevPowerCoeff_real_eq_gamma {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    monicChebyshevPowerCoeff ℝ n k =
      (-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) * (n : ℝ) * Real.Gamma ((n - k : ℕ) : ℝ) /
        (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma ((n - 2 * k + 1 : ℕ) : ℝ)) := by
  rw [monicChebyshevPowerCoeff_def]
  have hg1 : Real.Gamma ((n - k : ℕ) : ℝ) = (((n - k - 1).factorial : ℕ) : ℝ) :=
    real_gamma_sub_eq_factorial (by omega)
  have hg2 : Real.Gamma ((k + 1 : ℕ) : ℝ) = ((k.factorial : ℕ) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial k
  have hg3 : Real.Gamma ((n - 2 * k + 1 : ℕ) : ℝ) = (((n - 2 * k).factorial : ℕ) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial (n - 2 * k)
  rw [hg1, hg2, hg3]

private lemma monicChebyshevPowerCoeff_real_eq_chebyshevPowerCoeff {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    monicChebyshevPowerCoeff ℝ n k = ((2 : ℝ) ^ (n - 1))⁻¹ * chebyshevPowerCoeff n k := by
  rw [monicChebyshevPowerCoeff_def, chebyshevPowerCoeff_def]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : ((2 : ℝ) ^ (n - 1))⁻¹ * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (n - 2 * k) =
      (2 : ℝ) ^ (-2 * (k : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (n - 1), ← zpow_neg, ← zpow_neg_one (2 : ℝ),
      ← zpow_natCast (2 : ℝ) (n - 2 * k), ← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub hn]; norm_num
    have h2' : ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) := by
      rw [Nat.cast_sub hk]; push_cast; rfl
    omega
  calc (-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) * (n : ℝ) *
        (((n - k - 1).factorial : ℕ) : ℝ) /
        (((k.factorial : ℕ) : ℝ) * (((n - 2 * k).factorial : ℕ) : ℝ))
      = (-1 : ℝ) ^ k * (((2 : ℝ) ^ (n - 1))⁻¹ * (2 : ℝ)⁻¹ * (2 : ℝ) ^ (n - 2 * k)) *
          (n : ℝ) * (((n - k - 1).factorial : ℕ) : ℝ) /
          (((k.factorial : ℕ) : ℝ) * (((n - 2 * k).factorial : ℕ) : ℝ)) := by
        rw [hpow]
    _ = ((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) / 2 * (-1 : ℝ) ^ k *
          (((n - k - 1).factorial : ℝ) /
            ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
          (2 : ℝ) ^ (n - 2 * k)) := by
        ring

private lemma monicChebyshevT_eq_sum_real {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevT ℝ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C (monicChebyshevPowerCoeff ℝ n k) * X ^ (n - 2 * k) := by
  rw [monicChebyshevT_def, T_eq_sum_chebyshevPowerCoeff hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [← mul_assoc, ← map_mul, monicChebyshevPowerCoeff_real_eq_chebyshevPowerCoeff hn hk']

private lemma monicChebyshevT_eq_sum_rat {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevT ℚ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C (monicChebyshevPowerCoeff ℚ n k) * X ^ (n - 2 * k) := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _)
  rw [map_monicChebyshevT, monicChebyshevT_eq_sum_real hn, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_monicChebyshevPowerCoeff]

/-- Explicit power-basis expansion of `monicChebyshevT K n` (`n ≥ 1`) over any characteristic-zero
field `K`:
`monicChebyshevT K n =
∑ k ∈ Finset.range (n / 2 + 1), C (monicChebyshevPowerCoeff K n k) * X ^ (n - 2 * k)`. -/
theorem monicChebyshevT_eq_sum (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevT K n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C (monicChebyshevPowerCoeff K n k) * X ^ (n - 2 * k) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ K)) (monicChebyshevT_eq_sum_rat hn)
  rw [map_monicChebyshevT, Polynomial.map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_monicChebyshevPowerCoeff]

private lemma descFactorial_eq_prod_range_cast (K : Type*) [CommRing K]
    {d m : ℕ} (hm : m ≤ d) :
    ((d.descFactorial m : ℕ) : K) = ∏ l ∈ Finset.range m, ((d : K) - (l : K)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl' : l ≤ d := (Finset.mem_range.mp hl).le.trans hm
  rw [Nat.cast_sub hl']

/-- Explicit formal $m$-th iterated derivative expansion of `monicChebyshevT K n` (`n ≥ 1`, `m ≥ 1`)
over any characteristic-zero field `K`. -/
theorem iterate_derivative_monicChebyshevT_eq_sum (K : Type*) [Field K] [CharZero K]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    derivative^[m] (monicChebyshevT K n) =
      ∑ k ∈ Finset.range ((n + 2 - m) / 2),
        Polynomial.C (monicChebyshevPowerCoeff K n k *
          ∏ l ∈ Finset.range m, ((n : K) - 2 * (k : K) - (l : K))) *
          X ^ (n - 2 * k - m) := by
  rw [monicChebyshevT_eq_sum K hn, iterate_derivative_sum]
  have hsub : Finset.range ((n + 2 - m) / 2) ⊆ Finset.range (n / 2 + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : 2 * k + m ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← map_mul,
      descFactorial_eq_prod_range_cast K (by omega : m ≤ n - 2 * k)]
    have hcast : (((n - 2 * k : ℕ) : K)) = (n : K) - 2 * (k : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    simp_rw [hcast]
  · intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    have hlt : n - 2 * k < m := by omega
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_of_lt hlt, Nat.cast_zero, map_zero, zero_mul, mul_zero]

/-- Gamma-function form of the formal $m$-th iterated derivative of `monicChebyshevT ℝ n`
(`n ≥ 1`, `m ≥ 1`). -/
theorem iterate_derivative_monicChebyshevT_eq_sum_gamma {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    derivative^[m] (monicChebyshevT ℝ n) =
      ∑ k ∈ Finset.range ((n + 2 - m) / 2),
        Polynomial.C ((-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) * (n : ℝ) *
          Real.Gamma ((n - k : ℕ) : ℝ) /
          (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma ((n - 2 * k - m + 1 : ℕ) : ℝ))) *
          X ^ (n - 2 * k - m) := by
  rw [iterate_derivative_monicChebyshevT_eq_sum ℝ hn hm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : 2 * k + m ≤ n := by have := Finset.mem_range.mp hk; omega
  congr 2
  have hprod : (∏ l ∈ Finset.range m, ((n : ℝ) - 2 * (k : ℝ) - (l : ℝ))) =
      (((n - 2 * k).descFactorial m : ℕ) : ℝ) := by
    rw [descFactorial_eq_prod_range_cast ℝ (by omega : m ≤ n - 2 * k)]
    have hcast : (((n - 2 * k : ℕ) : ℝ)) = (n : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    simp_rw [hcast]
  rw [monicChebyshevPowerCoeff_def, hprod]
  have hfac : (((n - 2 * k - m).factorial : ℕ) : ℝ) *
      (((n - 2 * k).descFactorial m : ℕ) : ℝ) =
      (((n - 2 * k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : m ≤ n - 2 * k)
  have hg1 : Real.Gamma ((n - k : ℕ) : ℝ) = (((n - k - 1).factorial : ℕ) : ℝ) :=
    real_gamma_sub_eq_factorial (by omega)
  have hg2 : Real.Gamma ((k + 1 : ℕ) : ℝ) = ((k.factorial : ℕ) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial k
  have hg3 : Real.Gamma ((n - 2 * k - m + 1 : ℕ) : ℝ) =
      (((n - 2 * k - m).factorial : ℕ) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial (n - 2 * k - m)
  rw [hg1, hg2, hg3, ← hfac]
  have hne1 : (((k.factorial : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (((n - 2 * k - m).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (((n - 2 * k).descFactorial m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
  field_simp [hne1, hne2, hne3]

/-- Real analytic $m$-th iterated derivative of `monicChebyshevT ℝ n` (`n ≥ 1`, `m ≥ 1`) in
terms of `monicChebyshevPowerCoeff` and the falling-factorial factor. -/
theorem iteratedDeriv_eval_monicChebyshevT_eq_sum {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (z : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ (monicChebyshevT ℝ n).eval x) z =
      ∑ k ∈ Finset.range ((n + 2 - m) / 2),
        monicChebyshevPowerCoeff ℝ n k *
          (∏ l ∈ Finset.range m, ((n : ℝ) - 2 * (k : ℝ) - (l : ℝ))) *
          z ^ (n - 2 * k - m) := by
  rw [Polynomial.iteratedDeriv_eval, iterate_derivative_monicChebyshevT_eq_sum ℝ hn hm,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Gamma-function form of the real analytic $m$-th iterated derivative of `monicChebyshevT ℝ n`
(`n ≥ 1`, `m ≥ 1`). -/
theorem iteratedDeriv_eval_monicChebyshevT_eq_sum_gamma {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (z : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ (monicChebyshevT ℝ n).eval x) z =
      ∑ k ∈ Finset.range ((n + 2 - m) / 2),
        ((-1 : ℝ) ^ k * (2 : ℝ) ^ (-2 * (k : ℤ)) * (n : ℝ) *
          Real.Gamma ((n - k : ℕ) : ℝ) /
          (Real.Gamma ((k + 1 : ℕ) : ℝ) * Real.Gamma ((n - 2 * k - m + 1 : ℕ) : ℝ))) *
          z ^ (n - 2 * k - m) := by
  rw [Polynomial.iteratedDeriv_eval, iterate_derivative_monicChebyshevT_eq_sum_gamma hn hm,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Floor-index set equivalence identifying `{k : ℕ | (k : ℤ) ≤ ⌊((n : ℝ) - m) / 2⌋}` with
`(Finset.range ((n + 2 - m) / 2) : Set ℕ)`. -/
theorem floor_sub_div_two_eq (n m : ℕ) :
    {k : ℕ | (k : ℤ) ≤ ⌊((n : ℝ) - m) / 2⌋} = (Finset.range ((n + 2 - m) / 2) : Set ℕ) := by
  ext k
  simp only [Set.mem_ofPred_eq, Int.le_floor, Int.cast_natCast, Finset.mem_coe,
    Finset.mem_range]
  have hreal : (k : ℝ) ≤ ((n : ℝ) - m) / 2 ↔ 2 * k + m ≤ n := by
    have hcast : ((2 * k + m : ℕ) : ℝ) = 2 * (k : ℝ) + m := by push_cast; ring
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← Nat.cast_le (α := ℝ), hcast]
    constructor <;> intro h <;> linarith
  rw [hreal]
  omega

end PowerSeriesAndIteratedDerivatives

/-! ### Section 5: Polynomial Basis and Unique Expansion on `Polynomial.degreeLE K N` -/

section PolynomialBasis

/-- Every `monicChebyshevT K n` belongs to `Polynomial.degreeLE K n`. -/
theorem monicChebyshevT_mem_degreeLE (K : Type*) [Field K] (n : ℕ) :
    monicChebyshevT K n ∈ Polynomial.degreeLE K n := by
  rw [Polynomial.mem_degreeLE, monicChebyshevT_def]
  refine (Polynomial.degree_mul_le _ _).trans ?_
  simpa using add_le_add (Polynomial.degree_C_le (a := ((2 : K) ^ (n - 1))⁻¹)) (degree_T_le n)

/-- Whenever `n ≤ N`, `monicChebyshevT K n` belongs to `Polynomial.degreeLE K N`. -/
theorem monicChebyshevT_mem_degreeLE_of_le (K : Type*) [Field K] {n N : ℕ} (hn : n ≤ N) :
    monicChebyshevT K n ∈ Polynomial.degreeLE K N :=
  Polynomial.degreeLE_mono (by exact_mod_cast hn) (monicChebyshevT_mem_degreeLE K n)

private noncomputable def monicChebyshevTSequence (K : Type*) [Field K] [NeZero (2 : K)] :
    Polynomial.Sequence K where
  elems' := monicChebyshevT K
  degree_eq' n := by
    rw [Polynomial.degree_eq_natDegree (monic_monicChebyshevT K n).ne_zero,
      natDegree_monicChebyshevT]

/-- The family `monicChebyshevT K : ℕ → K[X]` is linearly independent over any field `K` with
`2 ≠ 0`. -/
theorem linearIndependent_monicChebyshevT (K : Type*) [Field K] [NeZero (2 : K)] :
    LinearIndependent K (monicChebyshevT K) :=
  (monicChebyshevTSequence K).linearIndependent

/-- The first `N + 1` monic Chebyshev polynomials `(monicChebyshevT K 0, ..., monicChebyshevT K N)`
span `Polynomial.degreeLE K N` over any field `K` with `2 ≠ 0`. -/
theorem span_monicChebyshevT_eq_degreeLE (K : Type*) [Field K] [NeZero (2 : K)] (N : ℕ) :
    Submodule.span K (Set.range (fun i : Fin (N + 1) ↦ monicChebyshevT K i)) =
      Polynomial.degreeLE K N := by
  have hcoeff : ∀ i ≤ N, IsUnit ((monicChebyshevTSequence K i).leadingCoeff) := fun i _ ↦ by
    change IsUnit (monicChebyshevT K i).leadingCoeff
    rw [(monic_monicChebyshevT K i).leadingCoeff]
    exact isUnit_one
  have hspan := (monicChebyshevTSequence K).span_degreeLE hcoeff
  convert hspan using 2
  ext p
  simp only [monicChebyshevTSequence, Set.mem_range, Fin.exists_iff, Nat.lt_succ_iff,
    Set.mem_image, Set.mem_Iic, exists_prop]

/-- Every polynomial `p ∈ Polynomial.degreeLE K N` has a unique expansion
`p = ∑ i : Fin (N + 1), A i • monicChebyshevT K i` over any field `K` with `2 ≠ 0`. -/
theorem existsUnique_monicChebyshevT_expansion (K : Type*) [Field K] [NeZero (2 : K)] (N : ℕ)
    {p : K[X]} (hp : p ∈ Polynomial.degreeLE K N) :
    ∃! A : Fin (N + 1) → K, p = ∑ i : Fin (N + 1), A i • monicChebyshevT K i := by
  rw [← span_monicChebyshevT_eq_degreeLE K N, Submodule.mem_span_range_iff_exists_fun] at hp
  rcases hp with ⟨A, rfl⟩
  refine ⟨A, rfl, fun B hB ↦ ?_⟩
  have hli : LinearIndependent K (fun i : Fin (N + 1) ↦ monicChebyshevT K i) :=
    (linearIndependent_monicChebyshevT K).comp (Fin.val : Fin (N + 1) → ℕ) Fin.val_injective
  have hdiff : ∑ i : Fin (N + 1), (A i - B i) • monicChebyshevT K i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hB, sub_self]
  have hzero := linearIndependent_iff'.mp hli Finset.univ (fun i ↦ A i - B i) hdiff
  ext i
  exact (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm

end PolynomialBasis

/-! ### Section 6: Concrete Witnesses and Sharpness -/

section Witnesses

/-- Explicit degree-`3` monic Chebyshev polynomial over any field with `2 ≠ 0`:
`monicChebyshevT K 3 = X ^ 3 - Polynomial.C (3 / 4 : K) * X`. -/
theorem monicChebyshevT_three (K : Type*) [Field K] [NeZero (2 : K)] :
    monicChebyshevT K 3 = X ^ 3 - Polynomial.C (3 / 4 : K) * X := by
  have h := monicChebyshevT_add_three K 0
  rw [monicChebyshevT_two, monicChebyshevT_one] at h
  have h34 : Polynomial.C (2 : K)⁻¹ + Polynomial.C (4 : K)⁻¹ = Polynomial.C (3 / 4 : K) := by
    rw [← map_add]
    congr 1
    have h4 : (4 : K) ≠ 0 := four_ne_zero K
    field_simp [NeZero.ne (2 : K), h4]
    norm_num
  linear_combination h - X * h34

/-- Concrete expansion of `X ^ 2` in the monic Chebyshev basis over `ℝ`:
`X ^ 2 = (1 / 2) • monicChebyshevT ℝ 0 + 1 • monicChebyshevT ℝ 2`. -/
theorem X_sq_eq_monicChebyshevT_two_add_half :
    (X : ℝ[X]) ^ 2 =
      (1 / 2 : ℝ) • monicChebyshevT ℝ 0 + (1 : ℝ) • monicChebyshevT ℝ 2 := by
  rw [monicChebyshevT_zero, monicChebyshevT_two, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  norm_num

/-- Sharpness witness at `n = 0` for `monicChebyshevT_eq_sum`: the power-basis sum vanishes at
`n = 0`, whereas `monicChebyshevT ℝ 0 = 1`. -/
theorem monicChebyshevT_zero_ne_sum :
    monicChebyshevT ℝ 0 ≠
      ∑ k ∈ Finset.range (0 / 2 + 1),
        Polynomial.C (monicChebyshevPowerCoeff ℝ 0 k) * X ^ (0 - 2 * k) := by
  simp

end Witnesses

end PaperLib.Polynomial.Chebyshev
