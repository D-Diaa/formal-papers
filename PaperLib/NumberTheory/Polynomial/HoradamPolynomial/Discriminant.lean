module

public import PaperLib.NumberTheory.Polynomial.HoradamPolynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.RingTheory.Polynomial.Resultant.Normalization
import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates

/-!
# Discriminants and Separability of Horadam Polynomials

This module establishes the affine composition law for polynomial discriminants, closed-form
discriminants for the rescaled Chebyshev polynomials `Polynomial.Chebyshev.C` and
`Polynomial.Chebyshev.S` over arbitrary commutative rings, the Flórez–Higuita–Ramírez discriminant
formulas for the Horadam polynomials `PaperLib.Polynomial.horadamPolyW (C a * X + C c) (C b) m` and
`PaperLib.Polynomial.horadamPolyw (C a * X + C c) (C b) m` over integral domains, exact
discriminants for `Polynomial.fibonacciPoly`, and field-level separability and squarefreeness
criteria.

## Main results

* `PaperLib.Polynomial.discr_comp_C_mul_X_add_C`, `PaperLib.Polynomial.discr_comp_C_mul_X`: affine
  composition laws
  `(p.comp (C a * X + C c)).discr = a ^ (p.natDegree * (p.natDegree - 1)) * p.discr` over any
  integral domain.
* `PaperLib.Polynomial.Chebyshev.derivative_C`,
  `PaperLib.Polynomial.Chebyshev.derivative_C_natCast`,
  `PaperLib.Polynomial.Chebyshev.X_sq_sub_four_mul_derivative_S_int`,
  `PaperLib.Polynomial.Chebyshev.X_sq_sub_four_mul_derivative_S`,
  `PaperLib.Polynomial.Chebyshev.resultant_S_succ_S`,
  `PaperLib.Polynomial.Chebyshev.resultant_C_S`: derivative and resultant identities for the
  rescaled Chebyshev polynomials `Chebyshev.C` and `Chebyshev.S`.
* `PaperLib.Polynomial.Chebyshev.discr_C_natCast`,
  `PaperLib.Polynomial.Chebyshev.mul_sq_discr_S_natCast`,
  `PaperLib.Polynomial.Chebyshev.discr_S_natCast`: exact discriminants of `Chebyshev.C R m`
  (`1 ≤ m`) and `Chebyshev.S R (m - 1)` (`1 ≤ m` in `m ^ 2`-scaled form and `3 ≤ m` directly) over
  any commutative ring `R`.
* `PaperLib.Polynomial.mul_sq_discr_horadamPolyW_linear`,
  `PaperLib.Polynomial.discr_horadamPolyW_linear`,
  `PaperLib.Polynomial.discr_horadamPolyw_linear`: Flórez–Higuita–Ramírez discriminant formulas for
  linear `f = C a * X + C c` and constant `g = C b` over integral domains.
* `PaperLib.Polynomial.mul_sq_discr_fibonacciPoly`, `PaperLib.Polynomial.discr_fibonacciPoly`:
  exact discriminants of `fibonacciPoly R m` over any commutative ring `R`.
* `PaperLib.Polynomial.separable_horadamPolyW_linear`,
  `PaperLib.Polynomial.squarefree_horadamPolyW_linear`,
  `PaperLib.Polynomial.separable_horadamPolyw_linear`,
  `PaperLib.Polynomial.squarefree_horadamPolyw_linear`,
  `PaperLib.Polynomial.separable_fibonacciPoly`, `PaperLib.Polynomial.squarefree_fibonacciPoly`:
  separability and squarefreeness over fields when `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `m ≠ 0` in `K`,
  together with `CharP` specializations
  `PaperLib.Polynomial.separable_horadamPolyW_linear_of_charP`,
  `PaperLib.Polynomial.squarefree_horadamPolyW_linear_of_charP`,
  `PaperLib.Polynomial.separable_horadamPolyw_linear_of_charP`,
  `PaperLib.Polynomial.squarefree_horadamPolyw_linear_of_charP`,
  `PaperLib.Polynomial.separable_fibonacciPoly_of_charP`, and
  `PaperLib.Polynomial.squarefree_fibonacciPoly_of_charP`.

## References

* R. Flórez, R. A. Higuita, and A. Ramírez, *The resultant, the discriminant, and the derivative
  of generalized Fibonacci polynomials* (2018).
* A. F. Horadam, *Basic Properties of a Certain Generalized Sequence of Numbers*,
  The Fibonacci Quarterly **3** (1965), 161–176, DOI `10.1080/00150517.1965.12431416`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, John Wiley & Sons, New York, 2001,
  DOI `10.1002/9781118033067`.
-/

public section

namespace PaperLib.Polynomial

/-! ### Affine composition law for discriminants -/

section AffineDiscr

open _root_.Polynomial

private lemma comp_C_mul_X_eq_C_mul_scaleRoots {K : Type*} [Field K] (p : K[X])
    {a : K} (ha : a ≠ 0) :
    p.comp (C a * X) = C (a ^ p.natDegree) * p.scaleRoots a⁻¹ := by
  ext i
  rw [coeff_C_mul, coeff_scaleRoots]
  have hcomp : (p.comp (C a * X)).coeff i = p.coeff i * a ^ i := by
    rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
    simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i
        (fun j _ hji ↦ ite_eq_right fun h ↦ absurd h.symm hji)
        (fun h ↦ absurd hi h), ite_eq_left rfl]
    · rw [notMem_support_iff.mp hi, zero_mul, Finset.sum_eq_zero]
      intro j hj
      exact ite_eq_right fun h ↦ absurd (h ▸ hj) hi
  rw [hcomp]
  by_cases hi : i ≤ p.natDegree
  · calc
      p.coeff i * a ^ i
          = p.coeff i * (a ^ i * (a ^ (p.natDegree - i) * a⁻¹ ^ (p.natDegree - i))) := by
            rw [← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
      _ = a ^ p.natDegree * (p.coeff i * a⁻¹ ^ (p.natDegree - i)) := by
            rw [← mul_assoc (a ^ i), ← pow_add, Nat.add_sub_of_le hi]
            ring
  · have hcoeff : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp hi)
    simp [hcoeff]

private lemma discr_comp_C_mul_X_add_C_field {K : Type*} [Field K] (p : K[X])
    {a : K} (ha : a ≠ 0) (c : K) :
    (p.comp (C a * X + C c)).discr = a ^ (p.natDegree * (p.natDegree - 1)) * p.discr := by
  have hlin : C a * X + C c = (C a * X).comp (X + C (c / a)) := by
    rw [mul_comp, C_comp, X_comp, mul_add, ← C_mul, mul_div_cancel₀ c ha]
  rw [hlin, ← comp_assoc, discr_comp_X_add_C, comp_C_mul_X_eq_C_mul_scaleRoots p ha,
    TauCeti.discr_C_mul (a ^ p.natDegree) (pow_ne_zero _ ha), natDegree_scaleRoots,
    discr_scaleRoots]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · simp [h0]
  · have h2 : 2 * p.natDegree - 2 = 2 * (p.natDegree - 1) := by omega
    rw [h2, ← pow_mul, ← mul_assoc]
    have hpow : a ^ (p.natDegree * (2 * (p.natDegree - 1))) *
        a⁻¹ ^ (p.natDegree * (p.natDegree - 1)) =
        a ^ (p.natDegree * (p.natDegree - 1)) := by
      have hexp : p.natDegree * (2 * (p.natDegree - 1)) =
          p.natDegree * (p.natDegree - 1) + p.natDegree * (p.natDegree - 1) := by ring
      rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
    rw [hpow]

/-- **Affine composition law for discriminants.** Over any integral domain `R`, precomposing a
polynomial `p` with `C a * X + C c` (`a ≠ 0`) multiplies its discriminant by
`a ^ (p.natDegree * (p.natDegree - 1))`. -/
theorem discr_comp_C_mul_X_add_C {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    {a : R} (ha : a ≠ 0) (c : R) :
    (p.comp (C a * X + C c)).discr = a ^ (p.natDegree * (p.natDegree - 1)) * p.discr := by
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  apply hinj
  have haK : ι a ≠ 0 := (map_ne_zero_iff ι hinj).mpr ha
  have hdeg1 : ((p.comp (C a * X + C c)).map ι).natDegree = (p.comp (C a * X + C c)).natDegree :=
    natDegree_map_eq_of_injective hinj _
  have hdeg2 : (p.map ι).natDegree = p.natDegree := natDegree_map_eq_of_injective hinj _
  simp only [← discr_map_of_natDegree_eq ι hdeg1, map_comp, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, discr_comp_C_mul_X_add_C_field (p.map ι) haK (ι c), hdeg2,
    discr_map_of_natDegree_eq ι hdeg2, map_mul, map_pow]

/-- **Linear scaling composition law for discriminants.** Over any integral domain `R`,
`(p.comp (C a * X)).discr = a ^ (p.natDegree * (p.natDegree - 1)) * p.discr` for `a ≠ 0`. -/
theorem discr_comp_C_mul_X {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    {a : R} (ha : a ≠ 0) :
    (p.comp (C a * X)).discr = a ^ (p.natDegree * (p.natDegree - 1)) * p.discr := by
  simpa using discr_comp_C_mul_X_add_C p ha 0

end AffineDiscr

/-! ### Discriminants of rescaled Chebyshev polynomials `C` and `S` -/

namespace Chebyshev

open _root_.Polynomial hiding C map_C
open _root_.Polynomial.Chebyshev

section Helpers

private lemma natDegree_S_le (R : Type*) [CommRing R] (n : ℕ) : (S R n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using natDegree_X_le
  | more n ih0 ih1 =>
    push_cast at ih0 ih1 ⊢
    rw [S_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (ih0.trans (by omega)))
    refine natDegree_mul_le.trans ?_
    exact (add_le_add natDegree_X_le ih1).trans (by omega)

private lemma monic_and_natDegree_S_int (n : ℕ) : (S ℤ n).Monic ∧ (S ℤ n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨by simp, by simp⟩
  | one => exact ⟨by simp [monic_X], by simp⟩
  | more n ih0 ih1 =>
    push_cast at ih0 ih1 ⊢
    rw [S_add_two]
    have hX : (X * S ℤ ((n : ℤ) + 1)).Monic := monic_X.mul ih1.1
    have hXdeg : (X * S ℤ ((n : ℤ) + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul ih1.1, natDegree_X, ih1.2]; omega
    have hlt : (S ℤ (n : ℤ)).natDegree < (X * S ℤ ((n : ℤ) + 1)).natDegree := by
      rw [ih0.2, hXdeg]; omega
    exact ⟨hX.sub_of_left (degree_lt_degree hlt), by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXdeg]⟩

private lemma monic_and_natDegree_C_int {m : ℕ} (hm : 1 ≤ m) :
    (C ℤ m).Monic ∧ (C ℤ m).natDegree = m := by
  cases m with
  | zero => omega
  | succ k =>
    induction k using Nat.twoStepInduction with
    | zero => exact ⟨by simp [monic_X], by simp⟩
    | one =>
      have h2 : C ℤ 2 = X ^ 2 - 2 := C_two ℤ
      rw [show (1 + 1 : ℕ) = 2 from rfl]
      push_cast
      rw [h2]
      have hlt : (2 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        rw [← map_ofNat Polynomial.C 2, degree_X_pow]
        exact degree_C_le.trans_lt (by norm_num)
      exact ⟨(monic_X_pow 2).sub_of_left hlt, by
        rw [natDegree, degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]; rfl⟩
    | more k ih0 ih1 =>
      have h1 : 1 ≤ k + 1 := by omega
      have h2 : 1 ≤ k + 2 := by omega
      have h0' := ih0 h1
      have h1' := ih1 h2
      push_cast at h0' h1' ⊢
      rw [show (k : ℤ) + 2 + 1 = (k : ℤ) + 1 + 2 from by ring, C_add_two]
      have hX : (X * C ℤ ((k : ℤ) + 1 + 1)).Monic := monic_X.mul h1'.1
      have hXdeg : (X * C ℤ ((k : ℤ) + 1 + 1)).natDegree = k + 3 := by
        rw [monic_X.natDegree_mul h1'.1, natDegree_X, h1'.2]; omega
      have hlt : (C ℤ ((k : ℤ) + 1)).natDegree < (X * C ℤ ((k : ℤ) + 1 + 1)).natDegree := by
        rw [h0'.2, hXdeg]; omega
      exact ⟨hX.sub_of_left (degree_lt_degree hlt), by
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXdeg]⟩

private lemma coeff_S_natCast (R : Type*) [CommRing R] (n : ℕ) : (S R n).coeff n = 1 := by
  have hS : S R n = (S ℤ n).map (Int.castRingHom R) := by simp
  have h1 : (S ℤ n).coeff n = 1 := by
    have hc := (monic_and_natDegree_S_int n).1.coeff_natDegree
    rwa [(monic_and_natDegree_S_int n).2] at hc
  rw [hS, coeff_map, h1, map_one]

private lemma comp_two_mul_X_injective_rat :
    Function.Injective (fun p : ℚ[X] ↦ p.comp (2 * X)) := by
  intro p q hpq
  have h := congrArg (·.comp (Polynomial.C (2⁻¹ : ℚ) * X)) hpq
  have h2 : (2 * X : ℚ[X]).comp (Polynomial.C (2⁻¹ : ℚ) * X) = X := by
    rw [mul_comp, ofNat_comp, X_comp, ← mul_assoc, ← C_eq_natCast, ← Polynomial.C_mul]
    norm_num
  simpa only [comp_assoc, h2, comp_X] using h

private lemma derivative_C_int (n : ℤ) : derivative (C ℤ n) = (n : ℤ[X]) * S ℤ (n - 1) := by
  have hrat : derivative (C ℚ n) = (n : ℚ[X]) * S ℚ (n - 1) := by
    apply comp_two_mul_X_injective_rat
    apply mul_right_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
    have hcomp := congrArg derivative (C_comp_two_mul_X ℚ n)
    rw [derivative_comp, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_X, mul_one, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      T_derivative_eq_U, ← S_comp_two_mul_X] at hcomp
    dsimp only
    rw [mul_comp, intCast_comp]
    linear_combination hcomp
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [← derivative_map, map_C, Polynomial.map_mul, Polynomial.map_intCast, map_S]
  exact hrat

private lemma X_sq_sub_four_mul_derivative_S_aux (n : ℤ) :
    (X ^ 2 - 4) * derivative (S ℤ n) = ((n : ℤ[X]) + 1) * C ℤ (n + 1) - X * S ℤ n := by
  have hrat : (X ^ 2 - 4) * derivative (S ℚ n) =
      ((n : ℚ[X]) + 1) * C ℚ (n + 1) - X * S ℚ n := by
    apply comp_two_mul_X_injective_rat
    have hS' : (derivative (S ℚ n)).comp (2 * X) * 2 = derivative (U ℚ n) := by
      have h := congrArg derivative (S_comp_two_mul_X ℚ n)
      rw [derivative_comp, derivative_mul, derivative_ofNat, zero_mul, zero_add,
        derivative_X, mul_one] at h
      linear_combination h
    have hU := add_one_mul_T_eq_poly_in_U (R := ℚ) n
    have hLHS : ((X ^ 2 - 4) * derivative (S ℚ n)).comp (2 * X) =
        2 * ((X ^ 2 - 1) * derivative (U ℚ n)) := by
      rw [mul_comp, sub_comp, pow_comp, X_comp, ofNat_comp]
      calc
        ((2 * X) ^ 2 - 4) * (derivative (S ℚ n)).comp (2 * X)
            = 2 * (X ^ 2 - 1) * ((derivative (S ℚ n)).comp (2 * X) * 2) := by ring
        _ = 2 * ((X ^ 2 - 1) * derivative (U ℚ n)) := by rw [hS']; ring
    dsimp only
    rw [hLHS]
    have hT' : (X ^ 2 - 1) * derivative (U ℚ n) =
        ((n : ℚ[X]) + 1) * T ℚ (n + 1) - X * U ℚ n := by
      linear_combination -hU
    rw [hT', sub_comp, mul_comp, mul_comp, add_comp, intCast_comp, one_comp, X_comp,
      C_comp_two_mul_X, S_comp_two_mul_X]
    ring
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, ← derivative_map, map_S, Polynomial.map_intCast,
    Polynomial.map_one, map_C]
  exact hrat

end Helpers

section ChebyshevResults

variable {R : Type*} [CommRing R]

/-- Derivative of the rescaled Chebyshev polynomial of the first kind `Chebyshev.C R n` for
`n : ℤ`: `derivative (Chebyshev.C R n) = (n : R[X]) * Chebyshev.S R (n - 1)`. -/
theorem derivative_C (n : ℤ) :
    derivative (C R n) = (n : R[X]) * S R (n - 1) := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (derivative_C_int n)
  rwa [← derivative_map, map_C, Polynomial.map_mul, Polynomial.map_intCast, map_S] at h

/-- Derivative of the rescaled Chebyshev polynomial of the first kind `Chebyshev.C R m` for
`m : ℕ`: `derivative (Chebyshev.C R m) = (m : R[X]) * Chebyshev.S R (m - 1)`. -/
theorem derivative_C_natCast (m : ℕ) :
    derivative (C R m) = (m : R[X]) * S R (m - 1) := by
  have h := derivative_C (R := R) (m : ℤ)
  rw [Int.cast_natCast] at h
  cases m with
  | zero => simp
  | succ k =>
    simpa [Nat.cast_add, Nat.cast_one] using h

/-- First-order polynomial ODE relating `Chebyshev.S R n` and `Chebyshev.C R (n + 1)` for
`n : ℤ`: `(X ^ 2 - 4) * derivative (Chebyshev.S R n) =`
`((n : R[X]) + 1) * Chebyshev.C R (n + 1) - X * Chebyshev.S R n`. -/
theorem X_sq_sub_four_mul_derivative_S_int (n : ℤ) :
    (X ^ 2 - 4) * derivative (S R n) = ((n : R[X]) + 1) * C R (n + 1) - X * S R n := by
  have h := congrArg (Polynomial.map (Int.castRingHom R))
    (X_sq_sub_four_mul_derivative_S_aux n)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, ← derivative_map, map_S, Polynomial.map_intCast,
    Polynomial.map_one, map_C] at h
  exact h

/-- First-order polynomial ODE relating `Chebyshev.S R n` and `Chebyshev.C R (n + 1)`:
`(X ^ 2 - 4) * derivative (Chebyshev.S R n) =`
`(n + 1 : R[X]) * Chebyshev.C R (n + 1) - X * Chebyshev.S R n`. -/
theorem X_sq_sub_four_mul_derivative_S (n : ℕ) :
    (X ^ 2 - 4) * derivative (S R n) = (n + 1 : R[X]) * C R (n + 1) - X * S R n := by
  simpa [Nat.cast_add, Nat.cast_one] using X_sq_sub_four_mul_derivative_S_int (R := R) (n : ℤ)

/-- Resultant of consecutive rescaled Chebyshev polynomials of the second kind:
`resultant (Chebyshev.S R (n + 1)) (Chebyshev.S R n) (n + 1) n = (-1) ^ (n * (n + 1) / 2)`. -/
theorem resultant_S_succ_S (n : ℕ) :
    resultant (S R (n + 1)) (S R n) (n + 1) n = (-1) ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdeg_X : (X : R[X]).natDegree + (n + 1) ≤ n + 2 := by
      have hx := natDegree_X_le (R := R)
      omega
    have hdeg_S1 : (S R (n + 1)).natDegree ≤ n + 1 := natDegree_S_le R (n + 1)
    have hdeg_S0 : (S R n).natDegree ≤ n := natDegree_S_le R n
    rw [show (n + 1 + 1 : ℕ) = n + 2 from rfl]
    have hstep :
        resultant (S R ((n : ℤ) + 2)) (S R ((n : ℤ) + 1)) (n + 2) (n + 1) =
          (-1) ^ (n + 1) * resultant (S R (n + 1)) (S R n) (n + 1) n := by
      have hrec' : S R ((n : ℤ) + 2) = Polynomial.C (-1 : R) * S R (n : ℤ) +
          S R ((n : ℤ) + 1) * X := by
        rw [S_add_two]
        simp only [map_neg, map_one, neg_mul, one_mul]
        ring
      rw [hrec', resultant_add_mul_left _ _ _ _ _ hdeg_X (by simpa using hdeg_S1),
        resultant_C_mul_left,
        resultant_add_left_deg _ _ _ _ _ (by simpa using hdeg_S0),
        show (n + 1) * 2 = 2 * (n + 1) from mul_comm _ _, pow_mul, neg_one_sq, one_pow, one_mul,
        show (S R ((n : ℤ) + 1)).coeff (n + 1) = 1 from by
          simpa using coeff_S_natCast R (n + 1),
        one_pow, one_mul, resultant_comm,
        (Nat.even_mul_succ_self n).neg_one_pow, one_mul]
    have htri : (n + 1) * (n + 2) / 2 = n + 1 + n * (n + 1) / 2 := by
      have hsum : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [hsum, Nat.add_mul_div_left _ _ (by decide), add_comm]
    push_cast at hstep ⊢
    rw [show ((n : ℤ) + 1 + 1) = (n : ℤ) + 2 from by ring]
    rw [hstep, ih, ← pow_add, ← htri]

/-- Resultant of `Chebyshev.C R m` and `Chebyshev.S R (m - 1)` for `1 ≤ m`:
`resultant (Chebyshev.C R m) (Chebyshev.S R (m - 1)) m (m - 1) =`
`2 ^ (m - 1) * (-1) ^ (m * (m - 1) / 2)`. -/
theorem resultant_C_S {m : ℕ} (hm : 1 ≤ m) :
    resultant (C R m) (S R (m - 1)) m (m - 1) = 2 ^ (m - 1) * (-1) ^ (m * (m - 1) / 2) := by
  cases m with
  | zero => omega
  | succ n =>
    have hC : C R ((n : ℤ) + 1) = Polynomial.C (2 : R) * S R ((n : ℤ) + 1) + S R n * (-X) := by
      have h := C_eq_S_sub_X_mul_S R ((n : ℤ) + 1)
      rw [Int.add_sub_cancel] at h
      rw [h]
      simp only [map_ofNat]
      ring
    have hdeg_X : (-X : R[X]).natDegree + n ≤ n + 1 := by
      have hx : (-X : R[X]).natDegree ≤ 1 := by
        rw [natDegree_neg]
        exact natDegree_X_le
      omega
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) from by ring, hC,
      resultant_add_mul_left _ _ _ _ _ hdeg_X (natDegree_S_le R n), resultant_C_mul_left]
    have hS := resultant_S_succ_S (R := R) n
    rw [hS, show (n + 1) * n / 2 = n * (n + 1) / 2 from by rw [mul_comm]]

/-- **Discriminant of `Chebyshev.C R m`** over any commutative ring `R` for `1 ≤ m`:
`(Chebyshev.C R m).discr = 2 ^ (m - 1) * (m : R) ^ m`. -/
theorem discr_C_natCast {m : ℕ} (hm : 1 ≤ m) :
    (C R m).discr = 2 ^ (m - 1) * (m : R) ^ m := by
  have hint : (C ℤ m).discr = 2 ^ (m - 1) * (m : ℤ) ^ m := by
    obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_C_int hm
    have hres := hmon.resultant_deriv
    rw [hdeg, derivative_C_natCast, ← Polynomial.C_eq_natCast, resultant_C_mul_right,
      resultant_C_S hm] at hres
    have hsq : ((-1 : ℤ) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (C ℤ m).discr = ((-1 : ℤ) ^ (m * (m - 1) / 2)) ^ 2 * (C ℤ m).discr := by rw [hsq, one_mul]
      _ = (-1) ^ (m * (m - 1) / 2) * ((-1) ^ (m * (m - 1) / 2) * (C ℤ m).discr) := by ring
      _ = (-1) ^ (m * (m - 1) / 2) *
            ((m : ℤ) ^ m * (2 ^ (m - 1) * (-1) ^ (m * (m - 1) / 2))) := by rw [← hres]
      _ = ((-1 : ℤ) ^ (m * (m - 1) / 2)) ^ 2 * (2 ^ (m - 1) * (m : ℤ) ^ m) := by ring
      _ = 2 ^ (m - 1) * (m : ℤ) ^ m := by rw [hsq, one_mul]
  have hmap := (monic_and_natDegree_C_int hm).1.discr_map (Int.castRingHom R)
  rw [map_C, hint, map_mul, map_pow, map_pow, map_ofNat, map_natCast] at hmap
  exact hmap

/-- **Scaled discriminant of `Chebyshev.S R (m - 1)`** over any commutative ring `R` for `1 ≤ m`:
`(m : R) ^ 2 * (Chebyshev.S R (m - 1)).discr = 2 ^ (m - 1) * (m : R) ^ (m - 1)`. -/
theorem mul_sq_discr_S_natCast {m : ℕ} (hm : 1 ≤ m) :
    (m : R) ^ 2 * (S R (m - 1)).discr = 2 ^ (m - 1) * (m : R) ^ (m - 1) := by
  have hint : (m : ℤ) ^ 2 * (S ℤ (m - 1)).discr = 2 ^ (m - 1) * (m : ℤ) ^ (m - 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa using discr_C (R := ℤ) 1
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega]
      obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_S_int (n + 1)
      have hode := X_sq_sub_four_mul_derivative_S (R := ℤ) (n + 1)
      have hres_eq :=
        congrArg (fun p : ℤ[X] ↦ resultant (S ℤ ((n + 1 : ℕ) : ℤ)) p (n + 1) (n + 2)) hode
      have hderiv_deg : (derivative (S ℤ ((n + 1 : ℕ) : ℤ))).natDegree = n := by
        refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
        · exact (natDegree_derivative_le _).trans (by rw [hdeg]; omega)
        · have hcoeff : (S ℤ ((n + 1 : ℕ) : ℤ)).coeff (n + 1) = 1 := by
            simpa using coeff_S_natCast ℤ (n + 1)
          rw [coeff_derivative, hcoeff, one_mul]
          omega
      have h2_deg : ((X : ℤ[X]) ^ 2 - 4).natDegree = 2 := by compute_degree!
      have hLHS :
          resultant (S ℤ ((n + 1 : ℕ) : ℤ))
              ((X ^ 2 - 4) * derivative (S ℤ ((n + 1 : ℕ) : ℤ))) (n + 1) (n + 2) =
            (-1) ^ (n + 1) * ((n + 2 : ℤ) ^ 2) *
              ((-1) ^ ((n + 1) * n / 2) * (S ℤ ((n + 1 : ℕ) : ℤ)).discr) := by
        have hsum : n + 2 =
            (X ^ 2 - 4 : ℤ[X]).natDegree +
              (derivative (S ℤ ((n + 1 : ℕ) : ℤ))).natDegree := by
          rw [h2_deg, hderiv_deg]
          omega
        rw [hsum]
        rw [resultant_mul_right (S ℤ ((n + 1 : ℕ) : ℤ)) (X ^ 2 - 4)
          (derivative (S ℤ ((n + 1 : ℕ) : ℤ))) (n + 1) hdeg.le]
        have hfac : (X ^ 2 - 4 : ℤ[X]) = (X - Polynomial.C 2) * (X + Polynomial.C 2) := by
          simp only [map_ofNat]
          ring
        have hdeg_m : (X - Polynomial.C 2 : ℤ[X]).natDegree = 1 := by compute_degree!
        have hdeg_p : (X + Polynomial.C 2 : ℤ[X]).natDegree = 1 := by compute_degree!
        have h2' : (X ^ 2 - 4 : ℤ[X]).natDegree =
            (X - Polynomial.C 2 : ℤ[X]).natDegree + (X + Polynomial.C 2 : ℤ[X]).natDegree := by
          rw [h2_deg, hdeg_m, hdeg_p]
        have hres4 :
            resultant (S ℤ ((n + 1 : ℕ) : ℤ)) (X ^ 2 - 4) (n + 1)
              (X ^ 2 - 4 : ℤ[X]).natDegree = (-1) ^ (n + 1) * (n + 2 : ℤ) ^ 2 := by
          rw [h2', hfac, resultant_mul_right _ _ _ _ hdeg.le, hdeg_m, hdeg_p,
            resultant_X_sub_C_right _ _ _ hdeg.le, resultant_X_add_C_right _ _ _ hdeg.le]
          have hneg : (((n + 1 : ℕ) : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ (n + 1) :=
            Int.coe_negOnePow_natCast (n + 1)
          rw [S_eval_two, S_eval_neg_two, hneg]
          have hsq' : ((-1 : ℤ) ^ (n + 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          calc
            (-1) ^ (n + 1) * (((n + 1 : ℕ) : ℤ) + 1) *
                ((-1) ^ (n + 1) * ((-1) ^ (n + 1) * (((n + 1 : ℕ) : ℤ) + 1)))
                = ((-1 : ℤ) ^ (n + 1)) ^ 2 * (-1) ^ (n + 1) * ((n : ℤ) + 2) ^ 2 := by
                  push_cast; ring
            _ = (-1) ^ (n + 1) * (n + 2 : ℤ) ^ 2 := by rw [hsq', one_mul]
        have hresD :
            resultant (S ℤ ((n + 1 : ℕ) : ℤ)) (derivative (S ℤ ((n + 1 : ℕ) : ℤ))) (n + 1)
              (derivative (S ℤ ((n + 1 : ℕ) : ℤ))).natDegree =
              (-1) ^ ((n + 1) * n / 2) * (S ℤ ((n + 1 : ℕ) : ℤ)).discr := by
          have h := hmon.resultant_deriv
          rw [hdeg, Nat.add_sub_cancel] at h
          rwa [hderiv_deg]
        rw [hres4, hresD]
      have hRHS :
          resultant (S ℤ ((n + 1 : ℕ) : ℤ))
              (((n + 1 : ℕ) + 1 : ℤ[X]) * C ℤ (((n + 1 : ℕ) : ℤ) + 1) -
                X * S ℤ ((n + 1 : ℕ) : ℤ)) (n + 1) (n + 2) =
            (n + 2 : ℤ) ^ (n + 1) * (2 ^ (n + 1) * (-1) ^ ((n + 2) * (n + 1) / 2)) := by
        have hrew :
            ((n + 1 : ℕ) + 1 : ℤ[X]) * C ℤ (((n + 1 : ℕ) : ℤ) + 1) - X * S ℤ ((n + 1 : ℕ) : ℤ) =
              Polynomial.C (n + 2 : ℤ) * C ℤ ((n + 2 : ℕ) : ℤ) +
                S ℤ ((n + 1 : ℕ) : ℤ) * (-X) := by
          rw [show ((n + 1 : ℕ) + 1 : ℤ[X]) = ((n + 2 : ℕ) : ℤ[X]) by push_cast; ring,
            ← Polynomial.C_eq_natCast,
            show (((n + 1 : ℕ) : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) by omega,
            show (n + 2 : ℤ) = ((n + 2 : ℕ) : ℤ) by omega]
          ring
        have hdeg_X : (-X : ℤ[X]).natDegree + (n + 1) ≤ n + 2 := by
          have hx : (-X : ℤ[X]).natDegree ≤ 1 := by
            rw [natDegree_neg]
            exact natDegree_X_le
          omega
        rw [hrew, resultant_add_mul_right _ _ _ _ _ hdeg_X hdeg.le, resultant_C_mul_right,
          resultant_comm, (Nat.even_mul_succ_self (n + 1)).neg_one_pow, one_mul]
        have hCS := resultant_C_S (R := ℤ) (m := n + 2) (by omega)
        rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega,
          show n + 2 - 1 = n + 1 by omega] at hCS
        rw [hCS]
      have htri : (n + 2) * (n + 1) / 2 = (n + 1) + (n + 1) * n / 2 := by
        have hsum : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
        rw [hsum, Nat.add_mul_div_left _ _ (by decide), add_comm]
      have hmain :
          (-1 : ℤ) ^ ((n + 1) + (n + 1) * n / 2) *
              ((n + 2 : ℤ) ^ 2 * (S ℤ ((n + 1 : ℕ) : ℤ)).discr) =
            (-1 : ℤ) ^ ((n + 1) + (n + 1) * n / 2) * (2 ^ (n + 1) * (n + 2 : ℤ) ^ (n + 1)) := by
        calc
          (-1 : ℤ) ^ ((n + 1) + (n + 1) * n / 2) *
              ((n + 2 : ℤ) ^ 2 * (S ℤ ((n + 1 : ℕ) : ℤ)).discr)
              = (-1) ^ (n + 1) * (n + 2 : ℤ) ^ 2 *
                  ((-1) ^ ((n + 1) * n / 2) * (S ℤ ((n + 1 : ℕ) : ℤ)).discr) := by
                rw [pow_add]; ring
          _ = resultant (S ℤ ((n + 1 : ℕ) : ℤ))
                ((X ^ 2 - 4) * derivative (S ℤ ((n + 1 : ℕ) : ℤ))) (n + 1) (n + 2) := hLHS.symm
          _ = resultant (S ℤ ((n + 1 : ℕ) : ℤ))
                (((n + 1 : ℕ) + 1 : ℤ[X]) * C ℤ (((n + 1 : ℕ) : ℤ) + 1) -
                  X * S ℤ ((n + 1 : ℕ) : ℤ)) (n + 1) (n + 2) := hres_eq
          _ = (n + 2 : ℤ) ^ (n + 1) * (2 ^ (n + 1) * (-1) ^ ((n + 2) * (n + 1) / 2)) := hRHS
          _ = (-1 : ℤ) ^ ((n + 1) + (n + 1) * n / 2) * (2 ^ (n + 1) * (n + 2 : ℤ) ^ (n + 1)) := by
                rw [htri]; ring
      have hres_cancel := mul_left_cancel₀ (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) hmain
      push_cast at hres_cancel ⊢
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_right] using
        hres_cancel
  have hsub : ((m : ℤ) - 1) = ↑(m - 1) := by omega
  have hmap := (monic_and_natDegree_S_int (m - 1)).1.discr_map (Int.castRingHom R)
  have h := congrArg (Int.castRingHom R) hint
  simp only [map_mul, map_pow, map_natCast, map_ofNat] at h
  rw [map_S, ← hsub] at hmap
  rw [← hmap] at h
  exact h

/-- **Discriminant of `Chebyshev.S R (m - 1)`** over any commutative ring `R` for `3 ≤ m`:
`(Chebyshev.S R (m - 1)).discr = 2 ^ (m - 1) * (m : R) ^ (m - 3)`. -/
theorem discr_S_natCast {m : ℕ} (hm : 3 ≤ m) :
    (S R (m - 1)).discr = 2 ^ (m - 1) * (m : R) ^ (m - 3) := by
  have hint : (S ℤ (m - 1)).discr = 2 ^ (m - 1) * (m : ℤ) ^ (m - 3) := by
    have hmul := mul_sq_discr_S_natCast (R := ℤ) (m := m) (by omega)
    have hpow : (m : ℤ) ^ (m - 1) = (m : ℤ) ^ 2 * (m : ℤ) ^ (m - 3) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow] at hmul
    apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : (m : ℤ) ≠ 0))
    linear_combination hmul
  have hsub : ((m : ℤ) - 1) = ↑(m - 1) := by omega
  have hmap := (monic_and_natDegree_S_int (m - 1)).1.discr_map (Int.castRingHom R)
  rw [map_S, ← hsub] at hmap
  rw [hmap, hint, map_mul, map_pow, map_pow, map_ofNat, map_natCast]

end ChebyshevResults

end Chebyshev

open _root_.Polynomial

/-! ### Flórez–Higuita–Ramírez discriminant formulas for linear parameters -/

section HoradamDiscriminant

private abbrev UnivCoeff₀ : Type := MvPolynomial (Fin 2) ℤ

private abbrev UnivCoeff₁ : Type := UnivCoeff₀[X]

private lemma comp_neg_X_sq_injective :
    Function.Injective (compRingHom (-X ^ 2 : UnivCoeff₁)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [coe_compRingHom_apply, comp_eq_zero_iff] at hp
  rcases hp with rfl | ⟨_, hC⟩
  · rfl
  · exfalso
    have hdeg := congrArg natDegree hC
    have h2 : (-X ^ 2 : UnivCoeff₁).natDegree = 2 := by
      rw [natDegree_neg, natDegree_X_pow]
    rw [h2, natDegree_C] at hdeg
    omega

private lemma horadamPolyW_linear_eq_chebyshevS {F : Type*} [Field F]
    (a c : F) {u : F} (hu : u ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    horadamPolyW (C a * X + C c) (C (-u ^ 2)) m =
      C (u ^ (m - 1)) * (Chebyshev.S F (m - 1)).comp (C (a / u) * X + C (c / u)) := by
  cases m with
  | zero => omega
  | succ k =>
    clear hm
    rw [Nat.add_sub_cancel]
    set z : F[X] := C (a / u) * X + C (c / u)
    have hfz : C a * X + C c = C u * z := by
      dsimp [z]
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_div_cancel₀ _ hu, mul_div_cancel₀ _ hu]
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one =>
      rw [show (1 + 1 : ℕ) = 2 from rfl, horadamPolyW_two]
      simp [hfz]
    | more k ih0 ih1 =>
      rw [show k + 2 + 1 = (k + 1) + 2 from rfl, horadamPolyW_add_two, ih1, ih0, hfz]
      have hk1 : ((k + 1 + 1 : ℕ) : ℤ) - 1 = (k : ℤ) + 1 := by omega
      have hk0 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hk2 : ((k + 2 + 1 : ℕ) : ℤ) - 1 = (k : ℤ) + 2 := by omega
      rw [hk1, hk0, hk2, Chebyshev.S_add_two, sub_comp, mul_comp, X_comp]
      have h1 : C (u ^ (k + 2)) = C u * C (u ^ (k + 1)) := by rw [← C_mul, pow_succ']
      have h2 : C (-u ^ 2) * C (u ^ k) = -C (u ^ (k + 2)) := by
        rw [← C_mul, ← C_neg]
        congr 2
        ring
      calc
        C u * z * (C (u ^ (k + 1)) * (Chebyshev.S F ((k : ℤ) + 1)).comp z) +
            C (-u ^ 2) * (C (u ^ k) * (Chebyshev.S F (k : ℤ)).comp z)
            = (C u * C (u ^ (k + 1))) * (z * (Chebyshev.S F ((k : ℤ) + 1)).comp z) +
                (C (-u ^ 2) * C (u ^ k)) * (Chebyshev.S F (k : ℤ)).comp z := by ring
        _ = C (u ^ (k + 2)) * (z * (Chebyshev.S F ((k : ℤ) + 1)).comp z -
              (Chebyshev.S F (k : ℤ)).comp z) := by rw [← h1, h2]; ring

private lemma horadamPolyw_linear_eq_chebyshevC {F : Type*} [Field F]
    (a c : F) {u : F} (hu : u ≠ 0) (m : ℕ) :
    horadamPolyw (C a * X + C c) (C (-u ^ 2)) m =
      C (u ^ m) * (Chebyshev.C F m).comp (C (a / u) * X + C (c / u)) := by
  set z : F[X] := C (a / u) * X + C (c / u)
  have hfz : C a * X + C c = C u * z := by
    dsimp [z]
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_div_cancel₀ _ hu, mul_div_cancel₀ _ hu]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [hfz]
  | more m ih0 ih1 =>
    rw [horadamPolyw_add_two, ih1, ih0, hfz]
    push_cast
    rw [Chebyshev.C_add_two, sub_comp, mul_comp, X_comp]
    have h1 : C (u ^ (m + 2)) = C u * C (u ^ (m + 1)) := by rw [← C_mul, pow_succ']
    have h2 : C (-u ^ 2) * C (u ^ m) = -C (u ^ (m + 2)) := by
      rw [← C_mul, ← C_neg]
      congr 2
      ring
    calc
      C u * z * (C (u ^ (m + 1)) * (Chebyshev.C F ((m : ℤ) + 1)).comp z) +
          C (-u ^ 2) * (C (u ^ m) * (Chebyshev.C F (m : ℤ)).comp z)
          = (C u * C (u ^ (m + 1))) * (z * (Chebyshev.C F ((m : ℤ) + 1)).comp z) +
              (C (-u ^ 2) * C (u ^ m)) * (Chebyshev.C F (m : ℤ)).comp z := by ring
      _ = C (u ^ (m + 2)) * (z * (Chebyshev.C F ((m : ℤ) + 1)).comp z -
            (Chebyshev.C F (m : ℤ)).comp z) := by rw [← h1, h2]; ring

private lemma natDegree_C_mul_X_add_C_one {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (c : K) :
    (C a * X + C c).natDegree = 1 := by
  have h1 : (C a * (X : K[X])).degree = 1 := degree_C_mul_X ha
  have hlt : (C c : K[X]).degree < (C a * X).degree := by
    rw [h1]
    exact degree_C_le.trans_lt (by norm_num)
  exact natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt hlt, h1]; rfl)

private lemma univ_pow_u_cancel {K : Type*} [Field K] (a : K) {u : K} (hu : u ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    (u ^ d) ^ (2 * d - 2) * (a / u) ^ (d * (d - 1)) =
      (u ^ 2) ^ (d * (d - 1) / 2) * a ^ (d * (d - 1)) := by
  have h2d : 2 * d - 2 = 2 * (d - 1) := by omega
  have hdiv : 2 * (d * (d - 1) / 2) = d * (d - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  have hu_pow_ne : u ^ (d * (d - 1)) ≠ 0 := pow_ne_zero _ hu
  rw [h2d, div_pow]
  field_simp [hu_pow_ne]
  rw [← pow_mul, ← pow_mul, mul_comm 2, hdiv, mul_assoc (a ^ (d * (d - 1))), ← pow_add,
    show d * ((d - 1) * 2) = d * (d - 1) + d * (d - 1) by ring]
  ring

private lemma univ_discr_horadamPolyW_identities {m : ℕ} (hm : 1 ≤ m) :
    ((m : UnivCoeff₁) ^ 2 *
        (horadamPolyW (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).discr =
      (-X : UnivCoeff₁) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : UnivCoeff₁) ^ (m - 1) *
        (C (MvPolynomial.X 0 : UnivCoeff₀)) ^ ((m - 1) * (m - 2))) ∧
    (3 ≤ m →
      (horadamPolyW (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).discr =
      (-X : UnivCoeff₁) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : UnivCoeff₁) ^ (m - 3) *
        (C (MvPolynomial.X 0 : UnivCoeff₀)) ^ ((m - 1) * (m - 2))) := by
  let K := FractionRing UnivCoeff₁
  let ι : UnivCoeff₁ →+* K := algebraMap UnivCoeff₁ K
  let Φ : UnivCoeff₁ →+* K := ι.comp (compRingHom (-X ^ 2))
  have hΦ_inj : Function.Injective Φ :=
    (IsFractionRing.injective UnivCoeff₁ K).comp comp_neg_X_sq_injective
  let a₁ : UnivCoeff₁ := C (MvPolynomial.X 0 : UnivCoeff₀)
  let c₁ : UnivCoeff₁ := C (MvPolynomial.X 1 : UnivCoeff₀)
  have ha₁_ne : a₁ ≠ 0 := C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
  have hb_Φ : Φ (X : UnivCoeff₁) = -(ι X) ^ 2 := by simp [Φ]
  have haK : Φ a₁ ≠ 0 := (map_ne_zero_iff Φ hΦ_inj).mpr ha₁_ne
  have huK : ι X ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective UnivCoeff₁ K)).mpr X_ne_zero
  have hauK : Φ a₁ / ι X ≠ 0 := div_ne_zero haK huK
  set W₁ : UnivCoeff₁[X] := horadamPolyW (C a₁ * X + C c₁) (C (X : UnivCoeff₁)) m
  have hW₁_deg : W₁.natDegree = m - 1 := natDegree_horadamPolyW_linear ha₁_ne c₁ X hm
  have hW₁_map : W₁.map Φ = horadamPolyW (C (Φ a₁) * X + C (Φ c₁)) (C (Φ X)) m := by
    simp [W₁]
  have hW₁_map_deg : (W₁.map Φ).natDegree = W₁.natDegree := by
    rw [hW₁_map, natDegree_horadamPolyW_linear haK (Φ c₁) (Φ X) hm, hW₁_deg]
  have hS_deg : (Chebyshev.S K (m - 1)).natDegree = m - 1 := by
    have hsub : ((m : ℤ) - 1) = ↑(m - 1) := by omega
    have hSmap : Chebyshev.S K (m - 1) = (Chebyshev.S ℤ (m - 1)).map (Int.castRingHom K) := by
      simp
    rw [hSmap, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom K)),
      hsub, (Chebyshev.monic_and_natDegree_S_int (m - 1)).2]
  have hScomp_deg :
      ((Chebyshev.S K (m - 1)).comp (C (Φ a₁ / ι X) * X + C (Φ c₁ / ι X))).natDegree = m - 1 := by
    rw [natDegree_comp, hS_deg, natDegree_C_mul_X_add_C_one hauK, mul_one]
  have hdiscr_K :
      (m : K) ^ 2 * Φ W₁.discr =
        (-Φ (X : UnivCoeff₁)) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : K) ^ (m - 1) *
          (Φ a₁) ^ ((m - 1) * (m - 2)) := by
    rw [← discr_map_of_natDegree_eq Φ hW₁_map_deg, hW₁_map, hb_Φ,
      horadamPolyW_linear_eq_chebyshevS (Φ a₁) (Φ c₁) huK hm,
      TauCeti.discr_C_mul _ (pow_ne_zero _ huK), hScomp_deg,
      discr_comp_C_mul_X_add_C _ hauK _, hS_deg, mul_left_comm ((m : K) ^ 2),
      mul_left_comm ((m : K) ^ 2) ((Φ a₁ / ι X) ^ ((m - 1) * (m - 1 - 1))),
      Chebyshev.mul_sq_discr_S_natCast hm, neg_neg]
    rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm3
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      simp
    · simp
    · rw [show m - 1 - 1 = m - 2 by omega]
      calc
        (ι X ^ (m - 1)) ^ (2 * (m - 1) - 2) *
            ((Φ a₁ / ι X) ^ ((m - 1) * (m - 2)) * (2 ^ (m - 1) * (m : K) ^ (m - 1)))
            = ((ι X ^ (m - 1)) ^ (2 * (m - 1) - 2) * (Φ a₁ / ι X) ^ ((m - 1) * (m - 2))) *
                (2 ^ (m - 1) * (m : K) ^ (m - 1)) := by ring
        _ = (ι X ^ 2) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : K) ^ (m - 1) *
              (Φ a₁) ^ ((m - 1) * (m - 2)) := by
            rw [← show m - 1 - 1 = m - 2 by omega, univ_pow_u_cancel (Φ a₁) huK (by omega)]
            simp only [show m - 1 - 1 = m - 2 by omega]
            ring
  refine ⟨?_, ?_⟩
  · apply hΦ_inj
    simpa only [map_mul, map_pow, map_neg, map_natCast, map_ofNat] using hdiscr_K
  · intro hm3
    apply hΦ_inj
    have hpowm : (m : K) ^ (m - 1) = (m : K) ^ 2 * (m : K) ^ (m - 3) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowm] at hdiscr_K
    have hm2_ne : (m : K) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      have hm_ne : (m : UnivCoeff₁) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using (map_ne_zero_iff Φ hΦ_inj).mpr hm_ne
    have hK : Φ W₁.discr =
        (-Φ (X : UnivCoeff₁)) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : K) ^ (m - 3) *
          (Φ a₁) ^ ((m - 1) * (m - 2)) := by
      apply mul_left_cancel₀ hm2_ne
      linear_combination hdiscr_K
    simpa only [map_mul, map_pow, map_neg, map_natCast, map_ofNat] using hK

private lemma univ_discr_horadamPolyw_identity {m : ℕ} (hm : 1 ≤ m) :
    (horadamPolyw (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
          C (C (MvPolynomial.X 1 : UnivCoeff₀)))
        (C (X : UnivCoeff₁)) m).discr =
      (-X : UnivCoeff₁) ^ (m * (m - 1) / 2) * 2 ^ (m - 1) * (m : UnivCoeff₁) ^ m *
        (C (MvPolynomial.X 0 : UnivCoeff₀)) ^ (m * (m - 1)) := by
  let K := FractionRing UnivCoeff₁
  let ι : UnivCoeff₁ →+* K := algebraMap UnivCoeff₁ K
  let Φ : UnivCoeff₁ →+* K := ι.comp (compRingHom (-X ^ 2))
  have hΦ_inj : Function.Injective Φ :=
    (IsFractionRing.injective UnivCoeff₁ K).comp comp_neg_X_sq_injective
  let a₁ : UnivCoeff₁ := C (MvPolynomial.X 0 : UnivCoeff₀)
  let c₁ : UnivCoeff₁ := C (MvPolynomial.X 1 : UnivCoeff₀)
  have ha₁_ne : a₁ ≠ 0 := C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
  have hb_Φ : Φ (X : UnivCoeff₁) = -(ι X) ^ 2 := by simp [Φ]
  have haK : Φ a₁ ≠ 0 := (map_ne_zero_iff Φ hΦ_inj).mpr ha₁_ne
  have huK : ι X ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective UnivCoeff₁ K)).mpr X_ne_zero
  have hauK : Φ a₁ / ι X ≠ 0 := div_ne_zero haK huK
  set w₁ : UnivCoeff₁[X] := horadamPolyw (C a₁ * X + C c₁) (C (X : UnivCoeff₁)) m
  have hw₁_deg : w₁.natDegree = m := natDegree_horadamPolyw_linear ha₁_ne c₁ X hm
  have hw₁_map : w₁.map Φ = horadamPolyw (C (Φ a₁) * X + C (Φ c₁)) (C (Φ X)) m := by
    simp [w₁]
  have hw₁_map_deg : (w₁.map Φ).natDegree = w₁.natDegree := by
    rw [hw₁_map, natDegree_horadamPolyw_linear haK (Φ c₁) (Φ X) hm, hw₁_deg]
  have hC_deg : (Chebyshev.C K m).natDegree = m := by
    have hCmap : Chebyshev.C K m = (Chebyshev.C ℤ m).map (Int.castRingHom K) := by simp
    rw [hCmap, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom K)),
      (Chebyshev.monic_and_natDegree_C_int hm).2]
  have hCcomp_deg :
      ((Chebyshev.C K m).comp (C (Φ a₁ / ι X) * X + C (Φ c₁ / ι X))).natDegree = m := by
    rw [natDegree_comp, hC_deg, natDegree_C_mul_X_add_C_one hauK, mul_one]
  apply hΦ_inj
  rw [← discr_map_of_natDegree_eq Φ hw₁_map_deg, hw₁_map, hb_Φ,
    horadamPolyw_linear_eq_chebyshevC (Φ a₁) (Φ c₁) huK m,
    TauCeti.discr_C_mul _ (pow_ne_zero _ huK), hCcomp_deg, discr_comp_C_mul_X_add_C _ hauK _,
    hC_deg, Chebyshev.discr_C_natCast hm]
  simp only [map_mul, map_pow, map_neg, map_natCast, map_ofNat]
  rw [show -Φ (X : UnivCoeff₁) = ι X ^ 2 by rw [hb_Φ, neg_neg]]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · calc
      (ι X ^ m) ^ (2 * m - 2) *
          ((Φ a₁ / ι X) ^ (m * (m - 1)) * (2 ^ (m - 1) * (m : K) ^ m))
          = ((ι X ^ m) ^ (2 * m - 2) * (Φ a₁ / ι X) ^ (m * (m - 1))) *
              (2 ^ (m - 1) * (m : K) ^ m) := by ring
      _ = (ι X ^ 2) ^ (m * (m - 1) / 2) * 2 ^ (m - 1) * (m : K) ^ m * (Φ a₁) ^ (m * (m - 1)) := by
            rw [univ_pow_u_cancel (Φ a₁) huK hm2]; ring

private noncomputable def evalLinearHom {R : Type*} [CommRing R] (a c b : R) :
    UnivCoeff₁ →+* R :=
  eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, c]) b

@[simp]
private lemma evalLinearHom_a {R : Type*} [CommRing R] (a c b : R) :
    evalLinearHom a c b (C (MvPolynomial.X 0 : UnivCoeff₀)) = a := by
  simp [evalLinearHom]

@[simp]
private lemma evalLinearHom_c {R : Type*} [CommRing R] (a c b : R) :
    evalLinearHom a c b (C (MvPolynomial.X 1 : UnivCoeff₀)) = c := by
  simp [evalLinearHom]

@[simp]
private lemma evalLinearHom_b {R : Type*} [CommRing R] (a c b : R) :
    evalLinearHom a c b (X : UnivCoeff₁) = b := by
  simp [evalLinearHom]

private lemma map_evalLinearHom_discr_horadamPolyW {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (c b : R) {m : ℕ} (hm : 1 ≤ m) :
    evalLinearHom a c b
        (horadamPolyW (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).discr =
      (horadamPolyW (C a * X + C c) (C b) m).discr := by
  let φ := evalLinearHom a c b
  have ha₁_ne : (C (MvPolynomial.X 0 : UnivCoeff₀) : UnivCoeff₁) ≠ 0 :=
    C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
  have hdeg :
      ((horadamPolyW (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).map φ).natDegree =
        (horadamPolyW (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).natDegree := by
    rw [map_horadamPolyW, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_C, map_X]
    simp only [φ, evalLinearHom_a, evalLinearHom_c, evalLinearHom_b]
    rw [natDegree_horadamPolyW_linear ha c b hm, natDegree_horadamPolyW_linear ha₁_ne _ _ hm]
  rw [← discr_map_of_natDegree_eq φ hdeg, map_horadamPolyW, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_C, map_C, map_X]
  simp only [φ, evalLinearHom_a, evalLinearHom_c, evalLinearHom_b]

/-- **Flórez–Higuita–Ramírez scaled discriminant formula for `horadamPolyW` with linear `f` and
constant `g`.** Over any integral domain `R`, for `a ≠ 0` and `1 ≤ m`,
`(m : R) ^ 2 * (horadamPolyW (C a * X + C c) (C b) m).discr =`
`(-b) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 1) * a ^ ((m - 1) * (m - 2))`. -/
theorem mul_sq_discr_horadamPolyW_linear {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (c b : R) {m : ℕ} (hm : 1 ≤ m) :
    (m : R) ^ 2 * (horadamPolyW (C a * X + C c) (C b) m).discr =
      (-b) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 1) *
        a ^ ((m - 1) * (m - 2)) := by
  have h := congrArg (evalLinearHom a c b) (univ_discr_horadamPolyW_identities hm).1
  simp only [map_mul, map_pow, map_neg, map_natCast, map_ofNat, evalLinearHom_a,
    evalLinearHom_b, map_evalLinearHom_discr_horadamPolyW ha c b hm] at h
  exact h

/-- **Flórez–Higuita–Ramírez discriminant formula for `horadamPolyW` with linear `f` and constant
`g`.** Over any integral domain `R`, for `a ≠ 0` and `3 ≤ m`,
`(horadamPolyW (C a * X + C c) (C b) m).discr =`
`(-b) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 3) * a ^ ((m - 1) * (m - 2))`. -/
theorem discr_horadamPolyW_linear {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (c b : R) {m : ℕ} (hm : 3 ≤ m) :
    (horadamPolyW (C a * X + C c) (C b) m).discr =
      (-b) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 3) *
        a ^ ((m - 1) * (m - 2)) := by
  have hm1 : 1 ≤ m := by omega
  have h := congrArg (evalLinearHom a c b) ((univ_discr_horadamPolyW_identities hm1).2 hm)
  simp only [map_mul, map_pow, map_neg, map_natCast, map_ofNat, evalLinearHom_a,
    evalLinearHom_b, map_evalLinearHom_discr_horadamPolyW ha c b hm1] at h
  exact h

/-- **Flórez–Higuita–Ramírez discriminant formula for `horadamPolyw` with linear `f` and constant
`g`.** Over any integral domain `R`, for `a ≠ 0` and `1 ≤ m`,
`(horadamPolyw (C a * X + C c) (C b) m).discr =`
`(-b) ^ (m * (m - 1) / 2) * 2 ^ (m - 1) * (m : R) ^ m * a ^ (m * (m - 1))`. -/
theorem discr_horadamPolyw_linear {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (c b : R) {m : ℕ} (hm : 1 ≤ m) :
    (horadamPolyw (C a * X + C c) (C b) m).discr =
      (-b) ^ (m * (m - 1) / 2) * 2 ^ (m - 1) * (m : R) ^ m * a ^ (m * (m - 1)) := by
  let φ := evalLinearHom a c b
  have ha₁_ne : (C (MvPolynomial.X 0 : UnivCoeff₀) : UnivCoeff₁) ≠ 0 :=
    C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
  have hdeg :
      ((horadamPolyw (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).map φ).natDegree =
        (horadamPolyw (C (C (MvPolynomial.X 0 : UnivCoeff₀)) * X +
            C (C (MvPolynomial.X 1 : UnivCoeff₀)))
          (C (X : UnivCoeff₁)) m).natDegree := by
    rw [map_horadamPolyw, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_C, map_X]
    simp only [φ, evalLinearHom_a, evalLinearHom_c, evalLinearHom_b]
    rw [natDegree_horadamPolyw_linear ha c b hm, natDegree_horadamPolyw_linear ha₁_ne _ _ hm]
  have h := congrArg φ (univ_discr_horadamPolyw_identity hm)
  simp only [map_mul, map_pow, map_neg, map_natCast, map_ofNat] at h
  rw [← discr_map_of_natDegree_eq φ hdeg, map_horadamPolyw, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_C, map_C, map_X] at h
  simpa [φ] using h

/-- **Scaled discriminant of the Fibonacci polynomial `fibonacciPoly R m`** over any commutative
ring `R` for `1 ≤ m`:
`(m : R) ^ 2 * (fibonacciPoly R m).discr =`
`(-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 1)`. -/
theorem mul_sq_discr_fibonacciPoly {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (m : R) ^ 2 * (fibonacciPoly R m).discr =
      (-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 1) := by
  have hint :
      (m : ℤ) ^ 2 * (fibonacciPoly ℤ m).discr =
        (-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : ℤ) ^ (m - 1) := by
    have h := mul_sq_discr_horadamPolyW_linear (R := ℤ) (a := 1) one_ne_zero 0 1 hm
    simpa [horadamPolyW_X_one_eq_fibonacciPoly] using h
  cases m with
  | zero => omega
  | succ k =>
    have hmap := (monic_fibonacciPoly ℤ k).discr_map (Int.castRingHom R)
    have hcast := congrArg (Int.castRingHom R) hint
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one, map_ofNat] at hcast
    rw [← hmap, map_fibonacciPoly] at hcast
    exact hcast

/-- **Discriminant of the Fibonacci polynomial `fibonacciPoly R m`** over any commutative ring `R`
for `3 ≤ m`:
`(fibonacciPoly R m).discr = (-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 3)`. -/
theorem discr_fibonacciPoly {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) :
    (fibonacciPoly R m).discr =
      (-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : R) ^ (m - 3) := by
  have hint :
      (fibonacciPoly ℤ m).discr =
        (-1) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : ℤ) ^ (m - 3) := by
    have h := discr_horadamPolyW_linear (R := ℤ) (a := 1) one_ne_zero 0 1 hm
    simpa [horadamPolyW_X_one_eq_fibonacciPoly] using h
  cases m with
  | zero => omega
  | succ k =>
    have hmap := (monic_fibonacciPoly ℤ k).discr_map (Int.castRingHom R)
    have hcast := congrArg (Int.castRingHom R) hint
    simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast] at hcast
    rw [← hmap, map_fibonacciPoly] at hcast
    exact hcast

end HoradamDiscriminant

/-! ### Separability and squarefreeness over fields -/

section Separability

private lemma two_ne_zero_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  · simp at hdvd

/-- Over a field `K`, if `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `(m : K) ≠ 0`, then
`horadamPolyW (C a * X + C c) (C b) m` is separable. -/
theorem separable_horadamPolyW_linear {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hm : (m : K) ≠ 0) :
    (horadamPolyW (C a * X + C c) (C b) m).Separable := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hm (by simp [h0])
  have hne : horadamPolyW (C a * X + C c) (C b) m ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_horadamPolyW_linear ha c b hm_pos
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero (m - 1) ha hlc.symm
  rw [← discr_ne_zero_iff hne]
  intro hdiscr
  have hmul := mul_sq_discr_horadamPolyW_linear ha c b hm_pos
  rw [hdiscr, mul_zero] at hmul
  have hrhs :
      (-b) ^ ((m - 1) * (m - 2) / 2) * 2 ^ (m - 1) * (m : K) ^ (m - 1) *
        a ^ ((m - 1) * (m - 2)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hb)) (pow_ne_zero _ h2))
        (pow_ne_zero _ hm))
      (pow_ne_zero _ ha)
  exact hrhs hmul.symm

/-- Over a field `K`, if `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `(m : K) ≠ 0`, then
`horadamPolyW (C a * X + C c) (C b) m` is squarefree. -/
theorem squarefree_horadamPolyW_linear {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hm : (m : K) ≠ 0) :
    Squarefree (horadamPolyW (C a * X + C c) (C b) m) :=
  (separable_horadamPolyW_linear h2 ha c hb hm).squarefree

/-- Over a field `K`, if `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `(m : K) ≠ 0`, then
`horadamPolyw (C a * X + C c) (C b) m` is separable. -/
theorem separable_horadamPolyw_linear {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hm : (m : K) ≠ 0) :
    (horadamPolyw (C a * X + C c) (C b) m).Separable := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hm (by simp [h0])
  have hne : horadamPolyw (C a * X + C c) (C b) m ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_horadamPolyw_linear ha c b hm_pos
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero m ha hlc.symm
  rw [← discr_ne_zero_iff hne, discr_horadamPolyw_linear ha c b hm_pos]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hb)) (pow_ne_zero _ h2))
      (pow_ne_zero _ hm))
    (pow_ne_zero _ ha)

/-- Over a field `K`, if `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `(m : K) ≠ 0`, then
`horadamPolyw (C a * X + C c) (C b) m` is squarefree. -/
theorem squarefree_horadamPolyw_linear {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hm : (m : K) ≠ 0) :
    Squarefree (horadamPolyw (C a * X + C c) (C b) m) :=
  (separable_horadamPolyw_linear h2 ha c hb hm).squarefree

/-- Over a field `K`, if `2 ≠ 0` and `(m : K) ≠ 0`, then `fibonacciPoly K m` is separable. -/
theorem separable_fibonacciPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : ℕ} (hm : (m : K) ≠ 0) :
    (fibonacciPoly K m).Separable := by
  have h := separable_horadamPolyW_linear h2 one_ne_zero (0 : K) one_ne_zero hm
  simpa [horadamPolyW_X_one_eq_fibonacciPoly] using h

/-- Over a field `K`, if `2 ≠ 0` and `(m : K) ≠ 0`, then `fibonacciPoly K m` is squarefree. -/
theorem squarefree_fibonacciPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : ℕ} (hm : (m : K) ≠ 0) :
    Squarefree (fibonacciPoly K m) :=
  (separable_fibonacciPoly h2 hm).squarefree

/-- Over a field `K` of characteristic `p ≠ 2`, if `a ≠ 0`, `b ≠ 0`, and `¬ p ∣ m`, then
`horadamPolyW (C a * X + C c) (C b) m` is separable. -/
theorem separable_horadamPolyW_linear_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hpm : ¬ p ∣ m) :
    (horadamPolyW (C a * X + C c) (C b) m).Separable :=
  separable_horadamPolyW_linear (two_ne_zero_of_charP hp2) ha c hb
    (mt (CharP.cast_eq_zero_iff K p m).mp hpm)

/-- Over a field `K` of characteristic `p ≠ 2`, if `a ≠ 0`, `b ≠ 0`, and `¬ p ∣ m`, then
`horadamPolyW (C a * X + C c) (C b) m` is squarefree. -/
theorem squarefree_horadamPolyW_linear_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hpm : ¬ p ∣ m) :
    Squarefree (horadamPolyW (C a * X + C c) (C b) m) :=
  (separable_horadamPolyW_linear_of_charP hp2 ha c hb hpm).squarefree

/-- Over a field `K` of characteristic `p ≠ 2`, if `a ≠ 0`, `b ≠ 0`, and `¬ p ∣ m`, then
`horadamPolyw (C a * X + C c) (C b) m` is separable. -/
theorem separable_horadamPolyw_linear_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hpm : ¬ p ∣ m) :
    (horadamPolyw (C a * X + C c) (C b) m).Separable :=
  separable_horadamPolyw_linear (two_ne_zero_of_charP hp2) ha c hb
    (mt (CharP.cast_eq_zero_iff K p m).mp hpm)

/-- Over a field `K` of characteristic `p ≠ 2`, if `a ≠ 0`, `b ≠ 0`, and `¬ p ∣ m`, then
`horadamPolyw (C a * X + C c) (C b) m` is squarefree. -/
theorem squarefree_horadamPolyw_linear_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {a : K} (ha : a ≠ 0) (c : K) {b : K} (hb : b ≠ 0) {m : ℕ} (hpm : ¬ p ∣ m) :
    Squarefree (horadamPolyw (C a * X + C c) (C b) m) :=
  (separable_horadamPolyw_linear_of_charP hp2 ha c hb hpm).squarefree

/-- Over a field `K` of characteristic `p ≠ 2`, if `¬ p ∣ m`, then `fibonacciPoly K m` is
separable. -/
theorem separable_fibonacciPoly_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {m : ℕ} (hpm : ¬ p ∣ m) :
    (fibonacciPoly K m).Separable :=
  separable_fibonacciPoly (two_ne_zero_of_charP hp2)
    (mt (CharP.cast_eq_zero_iff K p m).mp hpm)

/-- Over a field `K` of characteristic `p ≠ 2`, if `¬ p ∣ m`, then `fibonacciPoly K m` is
squarefree. -/
theorem squarefree_fibonacciPoly_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp2 : p ≠ 2) {m : ℕ} (hpm : ¬ p ∣ m) :
    Squarefree (fibonacciPoly K m) :=
  (separable_fibonacciPoly_of_charP hp2 hpm).squarefree

end Separability

/-! ### Concrete discriminant, separability, and sharpness witnesses -/

/-- Positive discriminant witnesses on `ℤ[X]` for `horadamPolyW`, `horadamPolyw`, `fibonacciPoly`,
`Chebyshev.C`, and `Chebyshev.S`. -/
example :
    (horadamPolyW (2 * X + 1 : ℤ[X]) 3 3).discr = -48 ∧
      (horadamPolyw (2 * X + 1 : ℤ[X]) 3 2).discr = -96 ∧
      (fibonacciPoly ℤ 4).discr = -32 ∧
      (Chebyshev.C ℤ 3).discr = 108 ∧
      (Chebyshev.S ℤ 3).discr = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hW := discr_horadamPolyW_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (m := 3) (by norm_num)
    simp only [map_ofNat, map_one] at hW
    rw [hW]
    norm_num
  · have hw := discr_horadamPolyw_linear (R := ℤ) (a := 2) (by norm_num) 1 3 (m := 2) (by norm_num)
    simp only [map_ofNat, map_one] at hw
    rw [hw]
    norm_num
  · rw [discr_fibonacciPoly (R := ℤ) (m := 4) (by norm_num)]
    norm_num
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      Chebyshev.discr_C_natCast (R := ℤ) (m := 3) (by norm_num)]
    norm_num
  · rw [show (3 : ℤ) = ((4 : ℕ) : ℤ) - 1 from rfl,
      Chebyshev.discr_S_natCast (R := ℤ) (m := 4) (by norm_num)]
    norm_num

/-- Positive separability and squarefreeness witnesses over `(ZMod 5)[X]` and `(ZMod 3)[X]`. -/
example :
    (fibonacciPoly (ZMod 5) 4).Separable ∧
      Squarefree (fibonacciPoly (ZMod 5) 4) ∧
      (horadamPolyW (2 * X + 1 : (ZMod 5)[X]) 3 3).Separable ∧
      (horadamPolyw (2 * X + 1 : (ZMod 5)[X]) 3 3).Separable ∧
      (fibonacciPoly (ZMod 3) 4).Separable ∧
      Squarefree (fibonacciPoly (ZMod 3) 4) := by
  have hp5 : (5 : ℕ) ≠ 2 := by decide
  have hp3 : (3 : ℕ) ≠ 2 := by decide
  have ha5 : (2 : ZMod 5) ≠ 0 := by decide
  have hb5 : (3 : ZMod 5) ≠ 0 := by decide
  have hd53 : ¬ 5 ∣ 3 := by decide
  have hd54 : ¬ 5 ∣ 4 := by decide
  have hd34 : ¬ 3 ∣ 4 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hW5 := separable_horadamPolyW_linear_of_charP (K := ZMod 5) hp5 ha5 1 hb5 hd53
  have hw5 := separable_horadamPolyw_linear_of_charP (K := ZMod 5) hp5 ha5 1 hb5 hd53
  simp only [map_ofNat, map_one] at hW5 hw5
  refine ⟨separable_fibonacciPoly_of_charP (K := ZMod 5) hp5 hd54,
    squarefree_fibonacciPoly_of_charP (K := ZMod 5) hp5 hd54,
    hW5, hw5,
    separable_fibonacciPoly_of_charP (K := ZMod 3) hp3 hd34,
    squarefree_fibonacciPoly_of_charP (K := ZMod 3) hp3 hd34⟩

/-- Sharpness witness 1 (`3 ≤ m` vs `mul_sq` at `m = 2`): `discr (fibonacciPoly ℤ 2) = 1 ≠ 2`,
while `mul_sq_discr_fibonacciPoly` yields `2 ^ 2 * 1 = 4`. -/
example :
    (fibonacciPoly ℤ 2).discr ≠
      (-1) ^ ((2 - 1) * (2 - 2) / 2) * 2 ^ (2 - 1) * (2 : ℤ) ^ (2 - 3) ∧
      (2 : ℤ) ^ 2 * (fibonacciPoly ℤ 2).discr =
        (-1) ^ ((2 - 1) * (2 - 2) / 2) * 2 ^ (2 - 1) * (2 : ℤ) ^ (2 - 1) := by
  have hmul := mul_sq_discr_fibonacciPoly (R := ℤ) (m := 2) (by norm_num)
  have hF2 : (fibonacciPoly ℤ 2).discr = 1 := by
    rw [fibonacciPoly_two]
    exact discr_of_degree_eq_one degree_X
  refine ⟨?_, hmul⟩
  rw [hF2]
  norm_num

/-- Sharpness witness 2 (`a ≠ 0` is necessary): over `ℚ`, taking `a = 0` yields `W_3(1, -1) = 0`
and `w_2(2, -2) = 0`, which are neither separable nor squarefree. -/
example :
    ¬(horadamPolyW (C (0 : ℚ) * X + C 1) (C (-1)) 3).Separable ∧
      ¬Squarefree (horadamPolyW (C (0 : ℚ) * X + C 1) (C (-1)) 3) ∧
      ¬(horadamPolyw (C (0 : ℚ) * X + C 2) (C (-2)) 2).Separable ∧
      ¬Squarefree (horadamPolyw (C (0 : ℚ) * X + C 2) (C (-2)) 2) := by
  have hW : horadamPolyW (C (0 : ℚ) * X + C 1) (C (-1)) 3 = 0 := by
    rw [horadamPolyW_three]
    simp
  have hw : horadamPolyw (C (0 : ℚ) * X + C 2) (C (-2)) 2 = 0 := by
    rw [horadamPolyw_two]
    simp only [map_zero, zero_mul, zero_add, map_ofNat, map_neg]
    norm_num
  rw [hW, hw]
  exact ⟨not_separable_zero, not_squarefree_zero, not_separable_zero, not_squarefree_zero⟩

/-- Sharpness witness 3 (`b ≠ 0` is necessary): over `ℚ`, `W_3(X, 0) = X ^ 2` and
`w_3(X, 0) = X ^ 3` are not squarefree and hence not separable. -/
example :
    ¬(horadamPolyW (X : ℚ[X]) 0 3).Separable ∧
      ¬Squarefree (horadamPolyW (X : ℚ[X]) 0 3) ∧
      ¬(horadamPolyw (X : ℚ[X]) 0 3).Separable ∧
      ¬Squarefree (horadamPolyw (X : ℚ[X]) 0 3) := by
  have hW : horadamPolyW (X : ℚ[X]) 0 3 = X ^ 2 := by rw [horadamPolyW_three, add_zero]
  have hw : horadamPolyw (X : ℚ[X]) 0 3 = X ^ 3 := by
    rw [horadamPolyw_three, mul_zero, add_zero]
  have hnot2 : ¬Squarefree (X ^ 2 : ℚ[X]) := fun h ↦ by
    have hu : IsUnit (X : ℚ[X]) := h X ⟨1, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  have hnot3 : ¬Squarefree (X ^ 3 : ℚ[X]) := fun h ↦ by
    have hu : IsUnit (X : ℚ[X]) := h X ⟨X, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  rw [hW, hw]
  exact ⟨fun hs ↦ hnot2 hs.squarefree, hnot2, fun hs ↦ hnot3 hs.squarefree, hnot3⟩

/-- Sharpness witness 4 (`(2 : K) ≠ 0` is necessary): over `ZMod 2`, `F_3(X) = (X + 1) ^ 2` and
`w_2(X, 1) = X ^ 2` are not squarefree or separable despite `(3 : ZMod 2) ≠ 0`. -/
example :
    ¬(fibonacciPoly (ZMod 2) 3).Separable ∧
      ¬Squarefree (fibonacciPoly (ZMod 2) 3) ∧
      ¬(horadamPolyw (X : (ZMod 2)[X]) 1 2).Separable ∧
      ¬Squarefree (horadamPolyw (X : (ZMod 2)[X]) 1 2) := by
  have hF3 : fibonacciPoly (ZMod 2) 3 = (X + 1) ^ 2 := by
    rw [fibonacciPoly_three]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    calc
      (X : (ZMod 2)[X]) ^ 2 + 1 = X ^ 2 + 2 * X + 1 := by rw [h2, zero_mul, add_zero]
      _ = (X + 1) ^ 2 := by ring
  have hw2 : horadamPolyw (X : (ZMod 2)[X]) 1 2 = X ^ 2 := by
    rw [horadamPolyw_two, mul_one]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from by decide, map_zero]
    rw [h2, add_zero]
  have hnot1 : ¬Squarefree ((X + 1 : (ZMod 2)[X]) ^ 2) := fun h ↦ by
    have hu : IsUnit (X + 1 : (ZMod 2)[X]) := h (X + 1) ⟨1, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  have hnot2 : ¬Squarefree (X ^ 2 : (ZMod 2)[X]) := fun h ↦ by
    have hu : IsUnit (X : (ZMod 2)[X]) := h X ⟨1, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  rw [hF3, hw2]
  exact ⟨fun hs ↦ hnot1 hs.squarefree, hnot1, fun hs ↦ hnot2 hs.squarefree, hnot2⟩

/-- Sharpness witness 5 (`(m : K) ≠ 0` is necessary): in `(ZMod 5)[X]` (`(5 : ZMod 5) = 0`),
`F_5(X) = (X ^ 2 + 4) ^ 2`; in `(ZMod 3)[X]` (`(3 : ZMod 3) = 0`),
`W_6(X, 1) = (X ^ 2 + 1) * X ^ 3` and `w_3(X, 1) = X ^ 3`; none are squarefree or separable. -/
example :
    ¬(fibonacciPoly (ZMod 5) 5).Separable ∧
      ¬Squarefree (fibonacciPoly (ZMod 5) 5) ∧
      ¬(horadamPolyW (X : (ZMod 3)[X]) 1 6).Separable ∧
      ¬Squarefree (horadamPolyW (X : (ZMod 3)[X]) 1 6) ∧
      ¬(horadamPolyw (X : (ZMod 3)[X]) 1 3).Separable ∧
      ¬Squarefree (horadamPolyw (X : (ZMod 3)[X]) 1 3) := by
  have h4z : (4 : ZMod 3) = 1 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF5 : fibonacciPoly (ZMod 5) 5 = (X ^ 2 + 4) ^ 2 := by
    rw [← horadamPolyW_X_one_eq_fibonacciPoly]
    have h := horadamPolyW_prime_pow_of_odd (R := ZMod 5) Nat.prime_five (by decide)
      (X : (ZMod 5)[X]) 1 1
    simpa using h
  have hW6 : horadamPolyW (X : (ZMod 3)[X]) 1 6 = (X ^ 2 + 1) * X ^ 3 := by
    have h := horadamPolyW_prime_pow_mul (R := ZMod 3) Nat.prime_three (X : (ZMod 3)[X]) 1 1 2
    have h3 := horadamPolyW_prime_pow_of_odd (R := ZMod 3) Nat.prime_three (by decide)
      (X : (ZMod 3)[X]) 1 1
    have h4 : (4 : (ZMod 3)[X]) = 1 := by
      rw [← map_ofNat C 4, h4z, map_one]
    rw [pow_one] at h h3
    rw [h3, h4, mul_one, show (3 - 1) / 2 = 1 from rfl, pow_one, horadamPolyW_two,
      show (3 * 2 : ℕ) = 6 from rfl] at h
    exact h
  have hw3 : horadamPolyw (X : (ZMod 3)[X]) 1 3 = X ^ 3 := by
    simpa using horadamPolyw_prime_pow (R := ZMod 3) Nat.prime_three (X : (ZMod 3)[X]) 1 1
  have hnot5 : ¬Squarefree ((X ^ 2 + 4 : (ZMod 5)[X]) ^ 2) := fun h ↦ by
    have hu : IsUnit (X ^ 2 + 4 : (ZMod 5)[X]) := h (X ^ 2 + 4) ⟨1, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    have hdeg : (X ^ 2 + 4 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
    omega
  have hnotX3 : ¬Squarefree ((X ^ 2 + 1 : (ZMod 3)[X]) * X ^ 3) := fun h ↦ by
    have hu : IsUnit (X : (ZMod 3)[X]) := h X ⟨(X ^ 2 + 1) * X, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  have hnotw3 : ¬Squarefree (X ^ 3 : (ZMod 3)[X]) := fun h ↦ by
    have hu : IsUnit (X : (ZMod 3)[X]) := h X ⟨X, by ring⟩
    have hd := natDegree_eq_zero_of_isUnit hu
    simp at hd
  rw [hF5, hW6, hw3]
  exact ⟨fun hs ↦ hnot5 hs.squarefree, hnot5,
    fun hs ↦ hnotX3 hs.squarefree, hnotX3,
    fun hs ↦ hnotw3 hs.squarefree, hnotw3⟩

end PaperLib.Polynomial
