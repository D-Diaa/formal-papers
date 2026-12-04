module

public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The Torus Differential Operator `ϑ = (1 + t) d/dt`, Stirling Identities, and Eigenfunctions

This module develops Katz's logarithmic torus differential operator `ϑ = (1 + t) d/dt` on formal
power series rings `R⟦X⟧`, its exact algebraic expansion in terms of Stirling numbers of the second
kind over an arbitrary commutative semiring `R`, and its action on binomial eigenfunctions
`PowerSeries.binomialSeries`:

1. **Torus derivation `PaperLib.SerreTate.torusTheta`**: defined via
   `PowerSeries.mahlerDerivation R`, with complete coefficient, Leibniz, polynomial-power, and
   base-change rules, including the exact eigenfunction law
   `(torusTheta R)^[k] (serreTateQ R ^ m) = ((m ^ k : ℕ) : R) • serreTateQ R ^ m`.
2. **Stirling-number expansion over any commutative semiring**:
   `(torusTheta R)^[k] F` as a Stirling sum of `(1 + t)^j * (d/dt)^[j] F` and the resulting
   constant-term moment identity
   `constantCoeff ((torusTheta R)^[k] F) = ∑ j ≤ k, (S(k, j) * j!) • F.coeff j`,
   together with compatibility with `PowerSeries.subst (exp - 1)` over `ℚ`-algebras.
3. **Binomial eigenfunctions over any `BinomialRing`**:
   `torusTheta A (binomialSeries A r) = (algebraMap R A r) • binomialSeries A r` and its iterates.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SerreTate.torusTheta`: torus derivation `ϑ = (1 + t) d/dt` on `R⟦X⟧`.

## Main results

* `PaperLib.SerreTate.iterate_torusTheta_serreTateQ_pow`: `ϑ^[k](q^m) = (m^k : R) • q^m`.
* `PaperLib.SerreTate.iterate_torusTheta_eq_sum_stirlingSecond`,
  `PaperLib.SerreTate.constantCoeff_iterate_torusTheta`: exact Stirling expansion and
  moment formula `(ϑ^[k] F)(0) = ∑ j ≤ k, (S(k, j) * j!) • F.coeff j`.
* `PaperLib.SerreTate.iterate_torusTheta_binomialSeries`: binomial eigenfunction law.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

open PowerSeries

section TorusThetaBasic

variable (R : Type*) [CommSemiring R]

/-- Katz's torus differential operator `ϑ = (1 + t) d/dt` on `R⟦X⟧`, wrapping
`PowerSeries.mahlerDerivation R`. -/
def torusTheta : Derivation R R⟦X⟧ R⟦X⟧ :=
  PowerSeries.mahlerDerivation R

/-- Defining formula for `PaperLib.SerreTate.torusTheta`. -/
theorem torusTheta_def : torusTheta R = PowerSeries.mahlerDerivation R := by rfl

variable {R}

/-- Explicit formula `PaperLib.SerreTate.torusTheta R F = (1 + X) * d⁄dX F`. -/
theorem torusTheta_apply (F : R⟦X⟧) : torusTheta R F = (1 + X) * d⁄dX F :=
  PowerSeries.mahlerDerivation_apply F

/-- Formulation of `PaperLib.SerreTate.torusTheta` in terms of `PaperLib.SerreTate.serreTateQ`. -/
theorem torusTheta_eq_serreTateQ_mul (F : R⟦X⟧) :
    torusTheta R F = serreTateQ R * d⁄dX F := by
  rw [torusTheta_apply, serreTateQ_def]

/-- Coefficient formula for `PaperLib.SerreTate.torusTheta`:
`coeff n (ϑ F) = (n + 1) * coeff (n + 1) F + n * coeff n F`. -/
@[simp, grind =]
theorem coeff_torusTheta (F : R⟦X⟧) (n : ℕ) :
    coeff n (torusTheta R F) = (n + 1) * coeff (n + 1) F + n * coeff n F :=
  PowerSeries.coeff_mahlerDerivation F n

/-- `PaperLib.SerreTate.torusTheta` vanishes on constants. -/
@[simp, grind =]
theorem torusTheta_C (r : R) : torusTheta R (C r) = 0 :=
  PowerSeries.mahlerDerivation_C r

/-- `PaperLib.SerreTate.torusTheta` sends `PowerSeries.X` to `PaperLib.SerreTate.serreTateQ R`. -/
@[simp, grind =]
theorem torusTheta_X : torusTheta R X = serreTateQ R := by
  rw [torusTheta_def, PowerSeries.mahlerDerivation_X, serreTateQ_def]

/-- `PaperLib.SerreTate.torusTheta` fixes `PaperLib.SerreTate.serreTateQ R`. -/
@[simp, grind =]
theorem torusTheta_serreTateQ : torusTheta R (serreTateQ R) = serreTateQ R := by
  rw [serreTateQ_def, Derivation.map_add, Derivation.map_one_eq_zero, torusTheta_X, zero_add,
    serreTateQ_def]

/-- Action of `PaperLib.SerreTate.torusTheta` on `(serreTateQ R) ^ m`:
`ϑ (q ^ m) = m • q ^ m`. -/
@[grind =]
theorem torusTheta_serreTateQ_pow (m : ℕ) :
    torusTheta R (serreTateQ R ^ m) = (m : R) • (serreTateQ R ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul, Derivation.map_one_eq_zero]
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, torusTheta_serreTateQ, ih, smul_eq_mul, smul_eq_mul]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_eq]
    ring

/-- Iterated action of `PaperLib.SerreTate.torusTheta` on `(serreTateQ R) ^ m`:
`ϑ^[k] (q ^ m) = (m ^ k) • q ^ m`. -/
@[simp, grind =]
theorem iterate_torusTheta_serreTateQ_pow (k m : ℕ) :
    (torusTheta R)^[k] (serreTateQ R ^ m) = ((m ^ k : ℕ) : R) • (serreTateQ R ^ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, torusTheta_serreTateQ_pow,
      smul_smul]
    congr 1
    rw [pow_succ']
    push_cast
    ring

/-- Coefficient base change commutes with `PaperLib.SerreTate.torusTheta`. -/
theorem map_torusTheta {S : Type*} [CommSemiring S] (f : R →+* S) (F : R⟦X⟧) :
    PowerSeries.map f (torusTheta R F) = torusTheta S (PowerSeries.map f F) :=
  PowerSeries.map_mahlerDerivation f F

/-- Coefficient base change commutes with iterates of `PaperLib.SerreTate.torusTheta`. -/
theorem map_iterate_torusTheta {S : Type*} [CommSemiring S] (f : R →+* S) (F : R⟦X⟧) (k : ℕ) :
    PowerSeries.map f ((torusTheta R)^[k] F) = (torusTheta S)^[k] (PowerSeries.map f F) :=
  PowerSeries.map_iterate_mahlerDerivation f F k

end TorusThetaBasic

section StirlingExpansion

variable (R : Type*) [CommSemiring R]

private theorem derivative_serreTateQ_pow (j : ℕ) :
    d⁄dX (serreTateQ R ^ (j + 1)) = ((j + 1 : ℕ) : R⟦X⟧) * serreTateQ R ^ j := by
  induction j with
  | zero =>
    simp [serreTateQ_def]
  | succ j ih =>
    rw [pow_succ (serreTateQ R) (j + 1), Derivation.leibniz, ih]
    have hq : d⁄dX (serreTateQ R) = (1 : R⟦X⟧) := by
      rw [serreTateQ_def, Derivation.map_add, Derivation.map_one_eq_zero, derivative_X, zero_add]
    rw [hq, smul_eq_mul, smul_eq_mul, mul_one, pow_succ (serreTateQ R) j]
    push_cast
    ring

variable {R}

private theorem torusTheta_serreTateQ_pow_mul (j : ℕ) (G : R⟦X⟧) :
    torusTheta R (serreTateQ R ^ j * G) =
      (j : R) • (serreTateQ R ^ j * G) + serreTateQ R ^ (j + 1) * d⁄dX G := by
  rcases j with _ | j
  · simp [torusTheta_eq_serreTateQ_mul]
  · rw [torusTheta_eq_serreTateQ_mul, Derivation.leibniz, derivative_serreTateQ_pow R j]
    simp only [smul_eq_mul]
    rw [Algebra.smul_def, algebraMap_eq, map_natCast, pow_succ (serreTateQ R) (j + 1)]
    push_cast
    ring

/-- **Exact Stirling expansion of `ϑ^[k]` over any commutative semiring `R`**:
`ϑ^[k] F = ∑ j ≤ k, S(k, j) • ((1 + t)^j * (d/dt)^[j] F)`. -/
theorem iterate_torusTheta_eq_sum_stirlingSecond (k : ℕ) (F : R⟦X⟧) :
    (torusTheta R)^[k] F =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j : R) • (serreTateQ R ^ j * (PowerSeries.derivative)^[j] F) := by
  let T : ℕ → R⟦X⟧ := fun j ↦ serreTateQ R ^ j * (PowerSeries.derivative)^[j] F
  have hT (j : ℕ) : torusTheta R (T j) = (j : R) • T j + T (j + 1) := by
    dsimp [T]
    rw [torusTheta_serreTateQ_pow_mul]
    congr 2
    exact (Function.iterate_succ_apply' (PowerSeries.derivative (R := R)) j F).symm.trans
      (Function.iterate_succ_apply (PowerSeries.derivative (R := R)) j F)
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep :
        (∑ j ∈ Finset.range (k + 1), torusTheta R ((Nat.stirlingSecond k j : R) • T j)) =
          (∑ j ∈ Finset.range (k + 1), (j * Nat.stirlingSecond k j : R) • T j) +
            ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : R) • T (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.map_smul, hT j, smul_add, smul_smul]
      congr 1
      rw [mul_comm, ← Nat.cast_mul]
    rw [hstep]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1), (j * Nat.stirlingSecond k j : R) • T j) =
          ∑ j ∈ Finset.range (k + 2), (j * Nat.stirlingSecond k j : R) • T j := by
      have hzero : ((k + 1 : ℕ) * (Nat.stirlingSecond k (k + 1) : R)) • T (k + 1) = 0 := by
        rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      rw [Finset.sum_range_succ (fun j ↦ (j * Nat.stirlingSecond k j : R) • T j) (k + 1),
        hzero, add_zero]
    have hsum2 :
        (∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : R) • T (j + 1)) =
          ∑ j ∈ Finset.range (k + 2),
            (if j = 0 then (0 : R) else (Nat.stirlingSecond k (j - 1) : R)) • T j := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | j
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul]
      congr 1
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      rfl

/-- Exact coefficient formula for iterated ordinary derivatives over any commutative semiring `R`:
`coeff n ((d⁄dX)^[j] F) = (n + j).descFactorial j • coeff (n + j) F`. -/
theorem coeff_iterate_derivative (n j : ℕ) (F : R⟦X⟧) :
    coeff n ((PowerSeries.derivative)^[j] F) =
      ((n + j).descFactorial j : R) * coeff (n + j) F := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih (n + 1)]
    have hdesc : (n + (j + 1)).descFactorial (j + 1) =
        (n + 1) * (n + 1 + j).descFactorial j := by
      rw [Nat.descFactorial_succ, show n + (j + 1) - j = n + 1 by omega,
        show n + (j + 1) = n + 1 + j by omega]
    rw [hdesc, show n + (j + 1) = n + 1 + j by omega]
    push_cast
    ring

/-- Constant coefficient of `j`-th derivative: `constantCoeff ((d⁄dX)^[j] F) = j! * coeff j F`. -/
theorem constantCoeff_iterate_derivative (j : ℕ) (F : R⟦X⟧) :
    PowerSeries.constantCoeff ((PowerSeries.derivative)^[j] F) =
      (j.factorial : R) * coeff j F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self]

/-- **Stirling-factorial moment formula over any commutative semiring `R`**:
`constantCoeff ((torusTheta R)^[k] F) = ∑ j ≤ k, (S(k, j) * j!) • F.coeff j`. -/
theorem constantCoeff_iterate_torusTheta (k : ℕ) (F : R⟦X⟧) :
    PowerSeries.constantCoeff ((torusTheta R)^[k] F) =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j * j.factorial : R) * coeff j F := by
  rw [iterate_torusTheta_eq_sum_stirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, algebraMap_eq, map_mul, constantCoeff_C, map_mul, map_pow,
    constantCoeff_serreTateQ, one_pow, one_mul, constantCoeff_iterate_derivative, mul_assoc]

/-- Over a `ℚ`-algebra `A`, substituting `exp X - 1` conjugates `PaperLib.SerreTate.torusTheta A`
to the ordinary derivative and equates `constantCoeff ((torusTheta A)^[k] F)` with
`k! * coeff k (F (exp - 1))`. -/
theorem constantCoeff_iterate_torusTheta_eq_factorial_coeff_subst_exp {A : Type*} [CommRing A]
    [Algebra ℚ A] (F : A⟦X⟧) (k : ℕ) :
    PowerSeries.constantCoeff ((torusTheta A)^[k] F) =
      (k.factorial : A) * coeff k (F.subst (PowerSeries.exp A - 1)) := by
  rw [torusTheta_def]
  exact PowerSeries.constantCoeff_iterate_mahlerDerivation F k

end StirlingExpansion

section BinomialEigenfunction

private theorem succ_nsmul_choose_add_nsmul_choose {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (n : ℕ) :
    (n + 1) • Ring.choose r (n + 1) + n • Ring.choose r n = r * Ring.choose r n := by
  rcases n with _ | m
  · simp
  · have h1 := Ring.choose_add_smul_choose (r - 1) (m + 1) 1
    have h2 := Ring.choose_add_smul_choose (r - 1) m 1
    have h3 := Ring.choose_succ_succ (r - 1) m
    simp only [Nat.cast_one, sub_add_cancel] at h1 h2 h3
    simp only [Nat.choose_one_right, Ring.choose_one_right] at h1 h2
    change (m + 2) • Ring.choose r (m + 2) = r * Ring.choose (r - 1) (m + 1) at h1
    change (m + 1) • Ring.choose r (m + 1) = r * Ring.choose (r - 1) m at h2
    rw [h1, h2, ← mul_add, add_comm (Ring.choose (r - 1) (m + 1)), ← h3]

/-- **Binomial eigenfunction identity**: over any commutative `BinomialRing R` and any `R`-algebra
`A`, `PaperLib.SerreTate.torusTheta A` acts on `PowerSeries.binomialSeries A r` by scalar
multiplication with `algebraMap R A r`. -/
@[simp, grind =]
theorem torusTheta_binomialSeries {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A]
    [Algebra R A] (r : R) :
    torusTheta A (PowerSeries.binomialSeries A r) =
      (algebraMap R A r) • PowerSeries.binomialSeries A r := by
  ext n
  rw [coeff_torusTheta, coeff_smul, smul_eq_mul]
  simp only [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one]
  rw [show (n : A) + 1 = ((n + 1 : ℕ) : A) by push_cast; rfl,
    ← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← map_add,
    succ_nsmul_choose_add_nsmul_choose r n, map_mul]

/-- Iterated binomial eigenfunction identity:
`(torusTheta A)^[k] (binomialSeries A r) = algebraMap R A (r ^ k) • binomialSeries A r`. -/
@[simp, grind =]
theorem iterate_torusTheta_binomialSeries {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A]
    [Algebra R A] (r : R) (k : ℕ) :
    (torusTheta A)^[k] (PowerSeries.binomialSeries A r) =
      (algebraMap R A (r ^ k)) • PowerSeries.binomialSeries A r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, torusTheta_binomialSeries, smul_smul]
    congr 1
    rw [← map_mul, pow_succ]

end BinomialEigenfunction

end PaperLib.SerreTate
