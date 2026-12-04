/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Degree-4 Symplectic Spinor Hecke Polynomials, Satake Factorization, and Weil Purity

This module develops the algebraic and analytic theory of degree-4 symplectic spinor Hecke
polynomials over arbitrary commutative rings, their universal realization as characteristic
polynomials of `GSp_4` similitude matrices, their factorization over symplectic Satake quadruples,
and punctual Weil purity / Ramanujan--Petersson temperedness.

## Main definitions

* `siegelMotivicWeight`: the genus-2 motivic weight `w = 2 * m + 2` at half-weight parameter `m`.
* `spinorHeckePolySimilitude`, `spinorHeckePolyWeight`, `spinorHeckePoly`: the monic quartic
  spinor Hecke polynomial `X^4 - A(q) X^3 + B(q) X^2 - ν(q) A(q) X + ν(q)^2` in general
  similitude and motivic weight `w = 2 * m + 2` forms, together with the inverse spinor Euler
  factor `spinorInvLFactor`.
* `IsSymplecticSatakePair`, `IsUnitSymplecticSatake`, `satakeTrace`, `satakeExtTrace2`: genus-2
  symplectic Satake quadruples `(β₀, β₁, β₂, β₃)` with `β₀ β₃ = β₁ β₂` and their elementary
  symmetric trace formulas.
* `symplecticJ4`, `IsSymplecticSimilitude4`, `pfaffian4`, `exteriorTrace2`: anti-diagonal
  `4 × 4` symplectic similitude form, Cayley Pfaffian polynomial, and second exterior trace.
* `IsQuarticWeilPure`: punctual Weil purity of weight `2 * m + 2` for the complex roots of a
  quartic spinor Hecke polynomial under an embedding `ι : K →+* ℂ`.
* `temperedSpinorMatrix5`, `saitoKurokawaPoly`: concrete tempered `GSp_4(ℤ)` realization at
  `q = 5, m = 0` and general Saito--Kurokawa CAP spinor polynomial family.
* `cycleMin5`, `cycleLen5`, `cycleWord5`, `taylorPermProd5`, `taylorPseudoChar5`: Taylor's
  degree-$4$ alternating $S_5$-sum identity operator on functions $G \to R$.

## Main results

* **Palindromic self-duality**: `palindromic_reflect_spinorHeckePolySimilitude`,
  `palindromic_reflect_spinorHeckePoly`, and `palindromic_eval_units_spinorHeckePolySimilitude`.
* **Symplectic Satake factorization and Joukowsky resolvent**:
  `spinorHeckePolySimilitude_eq_prod_of_satake`, `spinorHeckePoly_eq_prod_of_unit_satake`, and
  `exists_symplectic_roots_spinorHeckePolySimilitude`.
* **Universal `GSp_4` characteristic polynomial**: `det_eq_pfaffian4_conj_symplecticJ4`,
  `charpoly_of_isSymplecticSimilitude4`, and `symplectic_inv_traces` over any commutative ring.
* **Punctual Weil purity and Ramanujan--Petersson temperedness**:
  `ramanujan_satake_of_isQuarticWeilPure`, `isQuarticWeilPure_iff_exists_unit_satake`, and
  `isIntegral_trace_of_isIntegral_spinor_roots`.
* **Tempered realization and Saito--Kurokawa CAP counterexamples**:
  `temperedSpinorMatrix5_properties`, `saitoKurokawaPoly_eq_mul`, `saitoKurokawa_not_weilPure`,
  and `exists_saitoKurokawa_ramanujan_counterexample`.
* **Taylor degree-$4$ $S_5 = 0$ identity**: `taylorPseudoChar5_matrixTrace_eq_zero`, proving
  universally over any commutative ring that the trace of any $4$-dimensional matrix representation
  satisfies Taylor's $S_5$ vanishing identity.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften, Vol. 286, Springer-Verlag (1987).
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 22, Springer-Verlag (1990).
* R. Weissauer, *Four dimensional Galois representations*, Astérisque 302 (2005), 67--150.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke
  Math. J. 63 (1991), 281--332.
-/

public section

open Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic

/-! ### 1. Spinor Hecke Quartic Polynomials and Palindromic Self-Duality -/

section SpinorHeckePolynomial

/-- Genus-2 Siegel motivic weight `w = 2 * m + 2` at half-weight parameter `m`. -/
@[expose] def siegelMotivicWeight (m : ℕ) : ℕ :=
  2 * m + 2

/-- Definitional expansion of `siegelMotivicWeight`. -/
theorem siegelMotivicWeight_eq (m : ℕ) : siegelMotivicWeight m = 2 * m + 2 :=
  rfl

/-- Degree-4 spinor Hecke polynomial in general similitude form:
`Q(a, b, ν; X) = X^4 - a X^3 + b X^2 - (ν * a) X + ν^2` over a commutative ring `R`. -/
@[expose] noncomputable def spinorHeckePolySimilitude {R : Type*} [CommRing R]
    (a b ν : R) : R[X] :=
  X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C (ν * a) * X + C (ν ^ 2)

/-- Degree-4 spinor Hecke polynomial at motivic weight `w` and integer `q`:
`Q_{q, w}(X) = X^4 - A(q) X^3 + B(q) X^2 - q^w A(q) X + q^{2w}`. -/
@[expose] noncomputable def spinorHeckePolyWeight {R : Type*} [CommRing R]
    (A B : ℕ → R) (w q : ℕ) : R[X] :=
  spinorHeckePolySimilitude (A q) (B q) ((q : R) ^ w)

/-- Degree-4 spinor Hecke polynomial at Siegel motivic weight `w = 2 * m + 2`:
`Q_q(X) = X^4 - A(q) X^3 + B(q) X^2 - q^{2m+2} A(q) X + q^{4m+4}`. -/
@[expose] noncomputable def spinorHeckePoly {R : Type*} [CommRing R]
    (A B : ℕ → R) (m q : ℕ) : R[X] :=
  spinorHeckePolyWeight A B (siegelMotivicWeight m) q

/-- Reversed (inverse Euler) degree-4 spinor polynomial
`1 - a X + b X^2 - (ν * a) X^3 + ν^2 X^4`. -/
@[expose] noncomputable def spinorInvLFactor {R : Type*} [CommRing R]
    (a b ν : R) : R[X] :=
  1 - C a * X + C b * X ^ 2 - C (ν * a) * X ^ 3 + C (ν ^ 2) * X ^ 4

/-- Expansion of `spinorHeckePoly` into `spinorHeckePolySimilitude`. -/
theorem spinorHeckePoly_eq_similitude {R : Type*} [CommRing R]
    (A B : ℕ → R) (m q : ℕ) :
    spinorHeckePoly A B m q =
      spinorHeckePolySimilitude (A q) (B q) ((q : R) ^ siegelMotivicWeight m) :=
  rfl

@[simp]
theorem coeff_spinorHeckePolySimilitude {R : Type*} [CommRing R] (a b ν : R) (k : ℕ) :
    (spinorHeckePolySimilitude a b ν).coeff k =
      match k with
      | 0 => ν ^ 2
      | 1 => -(ν * a)
      | 2 => b
      | 3 => -a
      | 4 => 1
      | _ => 0 := by
  unfold spinorHeckePolySimilitude
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
  | n + 5 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h2 : n + 5 ≠ 2 := by omega
    have h3 : n + 5 ≠ 3 := by omega
    have h4 : n + 5 ≠ 4 := by omega
    simp [h2, h3, h4]

@[simp]
theorem coeff_spinorInvLFactor {R : Type*} [CommRing R] (a b ν : R) (k : ℕ) :
    (spinorInvLFactor a b ν).coeff k =
      match k with
      | 0 => 1
      | 1 => -a
      | 2 => b
      | 3 => -(ν * a)
      | 4 => ν ^ 2
      | _ => 0 := by
  unfold spinorInvLFactor
  match k with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    simp
  | n + 5 =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    have h2 : n + 5 ≠ 2 := by omega
    have h3 : n + 5 ≠ 3 := by omega
    have h4 : n + 5 ≠ 4 := by omega
    simp [h2, h3, h4]

theorem natDegree_spinorHeckePolySimilitude_le {R : Type*} [CommRing R] (a b ν : R) :
    (spinorHeckePolySimilitude a b ν).natDegree ≤ 4 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_spinorHeckePolySimilitude]
  match k with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => rfl

theorem monic_spinorHeckePolySimilitude {R : Type*} [CommRing R] (a b ν : R) :
    (spinorHeckePolySimilitude a b ν).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hle := natDegree_spinorHeckePolySimilitude_le a b ν
    rcases eq_or_lt_of_le hle with h | h
    · rw [h, coeff_spinorHeckePolySimilitude]
      rfl
    · exfalso
      have h0 : (spinorHeckePolySimilitude a b ν).coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt h
      rw [coeff_spinorHeckePolySimilitude] at h0
      exact one_ne_zero h0

theorem monic_spinorHeckePolyWeight {R : Type*} [CommRing R] (A B : ℕ → R) (w q : ℕ) :
    (spinorHeckePolyWeight A B w q).Monic :=
  monic_spinorHeckePolySimilitude _ _ _

theorem monic_spinorHeckePoly {R : Type*} [CommRing R] (A B : ℕ → R) (m q : ℕ) :
    (spinorHeckePoly A B m q).Monic :=
  monic_spinorHeckePolyWeight A B (siegelMotivicWeight m) q

@[simp]
theorem natDegree_spinorHeckePolySimilitude {R : Type*} [CommRing R] [Nontrivial R]
    (a b ν : R) : (spinorHeckePolySimilitude a b ν).natDegree = 4 := by
  have hle := natDegree_spinorHeckePolySimilitude_le a b ν
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exfalso
    have h0 : (spinorHeckePolySimilitude a b ν).coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt h
    rw [coeff_spinorHeckePolySimilitude] at h0
    exact one_ne_zero h0

@[simp]
theorem natDegree_spinorHeckePoly {R : Type*} [CommRing R] [Nontrivial R]
    (A B : ℕ → R) (m q : ℕ) : (spinorHeckePoly A B m q).natDegree = 4 :=
  natDegree_spinorHeckePolySimilitude _ _ _

@[simp]
theorem eval_spinorHeckePolySimilitude {R : Type*} [CommRing R] (a b ν x : R) :
    (spinorHeckePolySimilitude a b ν).eval x =
      x ^ 4 - a * x ^ 3 + b * x ^ 2 - ν * a * x + ν ^ 2 := by
  unfold spinorHeckePolySimilitude
  simp

theorem map_spinorHeckePolySimilitude {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b ν : R) :
    (spinorHeckePolySimilitude a b ν).map φ = spinorHeckePolySimilitude (φ a) (φ b) (φ ν) := by
  unfold spinorHeckePolySimilitude
  simp [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

theorem map_spinorHeckePolyWeight {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (A B : ℕ → R) (w q : ℕ) :
    (spinorHeckePolyWeight A B w q).map φ =
      spinorHeckePolyWeight (fun n ↦ φ (A n)) (fun n ↦ φ (B n)) w q := by
  unfold spinorHeckePolyWeight
  rw [map_spinorHeckePolySimilitude, map_pow, map_natCast]

theorem map_spinorHeckePoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (A B : ℕ → R) (m q : ℕ) :
    (spinorHeckePoly A B m q).map φ =
      spinorHeckePoly (fun n ↦ φ (A n)) (fun n ↦ φ (B n)) m q :=
  map_spinorHeckePolyWeight φ A B (siegelMotivicWeight m) q

/-- Operator form of the quartic Eichler--Shimura congruence relation `Q(a, b, ν; F) = 0`. -/
theorem aeval_spinorHeckePolySimilitude_eq_zero_iff {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (a b ν : R) (F : S) :
    Polynomial.aeval F (spinorHeckePolySimilitude a b ν) = 0 ↔
      F ^ 4 - a • F ^ 3 + b • F ^ 2 - (ν * a) • F + (ν ^ 2) • (1 : S) = 0 := by
  unfold spinorHeckePolySimilitude
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, smul_pow, one_pow]

/-- Exact reflection between `spinorInvLFactor` and `spinorHeckePolySimilitude`. -/
theorem reflect_spinorInvLFactor {R : Type*} [CommRing R] (a b ν : R) :
    (spinorInvLFactor a b ν).reflect 4 = spinorHeckePolySimilitude a b ν := by
  ext k
  rw [Polynomial.coeff_reflect, coeff_spinorHeckePolySimilitude]
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp [Polynomial.revAt_le]
  | n + 5 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega), coeff_spinorInvLFactor]
    rfl

/-- Exact reflection of `spinorHeckePolySimilitude` yields `spinorInvLFactor`. -/
theorem reflect_spinorHeckePolySimilitude {R : Type*} [CommRing R] (a b ν : R) :
    (spinorHeckePolySimilitude a b ν).reflect 4 = spinorInvLFactor a b ν := by
  ext k
  rw [Polynomial.coeff_reflect, coeff_spinorInvLFactor]
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp [Polynomial.revAt_le]
  | n + 5 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega), coeff_spinorHeckePolySimilitude]
    rfl

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (c : R) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow p]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ p.support,
      ((C (p.coeff j) * X ^ j).comp (C c * X)).coeff k =
        if j = k then p.coeff k * c ^ k else 0 := fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · exact fun h ↦ absurd hk h
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
    rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

/-- **Palindromic self-duality (general similitude)**: reflecting `Q(a, b, ν; ν X)` at degree `4`
recovers `ν^2 * Q(a, b, ν; X)` over any commutative ring `R`. -/
theorem palindromic_reflect_spinorHeckePolySimilitude {R : Type*} [CommRing R] (a b ν : R) :
    ((spinorHeckePolySimilitude a b ν).comp (C ν * X)).reflect 4 =
      C (ν ^ 2) * spinorHeckePolySimilitude a b ν := by
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, coeff_spinorHeckePolySimilitude]
  match k with
  | 0 | 1 | 2 | 3 => rw [Polynomial.revAt_le (by omega), coeff_comp_C_mul_X]; simp; ring
  | 4 => rw [Polynomial.revAt_le (by omega), coeff_comp_C_mul_X]; simp
  | n + 5 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega), coeff_comp_C_mul_X,
      coeff_spinorHeckePolySimilitude]
    simp

/-- **Palindromic self-duality at Siegel motivic weight `w = 2 * m + 2`**:
reflecting `Q_q(q^w X)` at degree `4` equals `q^{2w} Q_q(X)`. -/
theorem palindromic_reflect_spinorHeckePoly {R : Type*} [CommRing R]
    (A B : ℕ → R) (m q : ℕ) :
    ((spinorHeckePoly A B m q).comp (C ((q : R) ^ siegelMotivicWeight m) * X)).reflect 4 =
      C ((q : R) ^ (2 * siegelMotivicWeight m)) * spinorHeckePoly A B m q := by
  have hpow : ((q : R) ^ siegelMotivicWeight m) ^ 2 = (q : R) ^ (2 * siegelMotivicWeight m) := by
    rw [← pow_mul, mul_comm]
  rw [← hpow]
  exact palindromic_reflect_spinorHeckePolySimilitude (A q) (B q) ((q : R) ^ siegelMotivicWeight m)

/-- **Symplectic unit-evaluation functional equation**: when `ν = s^2`, evaluating at `s * u` and
`s * u⁻¹` for any unit `u : Rˣ` satisfies `u⁻² Q(s u) = u² Q(s u⁻¹)`. -/
theorem palindromic_eval_units_spinorHeckePolySimilitude {R : Type*} [CommRing R]
    (a b s : R) (u : Rˣ) :
    (((u⁻¹ : Rˣ) : R) ^ 2) * (spinorHeckePolySimilitude a b (s ^ 2)).eval (s * (u : R)) =
      ((u : R) ^ 2) * (spinorHeckePolySimilitude a b (s ^ 2)).eval (s * ((u⁻¹ : Rˣ) : R)) := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [eval_spinorHeckePolySimilitude]
  calc (((u⁻¹ : Rˣ) : R) ^ 2) *
        ((s * (u : R)) ^ 4 - a * (s * (u : R)) ^ 3 + b * (s * (u : R)) ^ 2 -
          s ^ 2 * a * (s * (u : R)) + (s ^ 2) ^ 2)
      = s ^ 4 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 * (u : R) ^ 2 -
          a * s ^ 3 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 * (u : R) +
          b * s ^ 2 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 -
          a * s ^ 3 * ((u : R) * ((u⁻¹ : Rˣ) : R)) * ((u⁻¹ : Rˣ) : R) +
          s ^ 4 * ((u⁻¹ : Rˣ) : R) ^ 2 := by ring
    _ = s ^ 4 * (u : R) ^ 2 - a * s ^ 3 * (u : R) + b * s ^ 2 -
          a * s ^ 3 * ((u⁻¹ : Rˣ) : R) + s ^ 4 * ((u⁻¹ : Rˣ) : R) ^ 2 := by
        rw [hu]; ring
    _ = s ^ 4 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 -
          a * s ^ 3 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 * ((u⁻¹ : Rˣ) : R) +
          b * s ^ 2 * ((u : R) * ((u⁻¹ : Rˣ) : R)) ^ 2 -
          a * s ^ 3 * ((u : R) * ((u⁻¹ : Rˣ) : R)) * (u : R) +
          s ^ 4 * (u : R) ^ 2 := by rw [hu]; ring
    _ = ((u : R) ^ 2) *
        ((s * ((u⁻¹ : Rˣ) : R)) ^ 4 - a * (s * ((u⁻¹ : Rˣ) : R)) ^ 3 +
          b * (s * ((u⁻¹ : Rˣ) : R)) ^ 2 - s ^ 2 * a * (s * ((u⁻¹ : Rˣ) : R)) +
          (s ^ 2) ^ 2) := by ring

end SpinorHeckePolynomial

/-! ### 2. Symplectic Satake Factorization, Joukowsky Resolvent, and `GSp_4` Realization -/

section SatakeAndSymplecticMatrices

/-- Symplectic pairing condition `β₀ β₃ = c` and `β₁ β₂ = c` on a quadruple `β : Fin 4 → R`. -/
@[expose] def IsSymplecticSatakePair {R : Type*} [CommRing R] (β : Fin 4 → R) (c : R) : Prop :=
  β 0 * β 3 = c ∧ β 1 * β 2 = c

/-- Unit-circle symplectic Satake predicate `β₀ β₃ = β₁ β₂` with `‖β j‖ = 1` for all `j`. -/
@[expose] def IsUnitSymplecticSatake (β : Fin 4 → ℂ) : Prop :=
  β 0 * β 3 = β 1 * β 2 ∧ ∀ j : Fin 4, ‖β j‖ = 1

/-- Linear spinor trace `s * (β₀ + β₁ + β₂ + β₃)` attached to Satake parameters `β`. -/
@[expose] def satakeTrace {R : Type*} [CommRing R] (s : R) (β : Fin 4 → R) : R :=
  s * ∑ j : Fin 4, β j

/-- Second exterior symmetric trace `s^2 * e₂(β₀, β₁, β₂, β₃)` attached to Satake parameters `β`. -/
@[expose] def satakeExtTrace2 {R : Type*} [CommRing R] (s : R) (β : Fin 4 → R) : R :=
  s ^ 2 * (β 0 * β 1 + β 0 * β 2 + β 0 * β 3 + β 1 * β 2 + β 1 * β 3 + β 2 * β 3)

/-- **Universal symplectic Satake factorization (general similitude `ν = s^2 * c`)**:
whenever `β₀ β₃ = β₁ β₂ = c`, the degree-4 spinor polynomial factors as
`∏ j : Fin 4, (X - C (s * β j))`. -/
theorem spinorHeckePolySimilitude_eq_prod_of_satake {R : Type*} [CommRing R]
    (s c : R) (β : Fin 4 → R) (hβ : IsSymplecticSatakePair β c) :
    spinorHeckePolySimilitude (satakeTrace s β) (satakeExtTrace2 s β) (s ^ 2 * c) =
      ∏ j : Fin 4, (X - C (s * β j)) := by
  rcases hβ with ⟨h03, h12⟩
  rw [Fin.prod_univ_four]
  unfold spinorHeckePolySimilitude satakeTrace satakeExtTrace2
  rw [Fin.sum_univ_four]
  have hc03 : C (β 0) * C (β 3) = C c := by rw [← C_mul, h03]
  have hc12 : C (β 1) * C (β 2) = C c := by rw [← C_mul, h12]
  simp only [map_add, map_mul, map_pow]
  linear_combination
    (C s ^ 3 * (C (β 1) + C (β 2)) * X - C s ^ 4 * C c) * hc03 +
    (C s ^ 3 * (C (β 0) + C (β 3)) * X - C s ^ 4 * C (β 0) * C (β 3)) * hc12

/-- **Unit-similitude symplectic Satake factorization at weight `w = 2 * m + 2`**:
if `β₀ β₃ = β₁ β₂ = 1`, `A(q) = q^{m+1} ∑ β_j`, and `B(q) = q^{2m+2} e₂(β)`, then
`Q_q(X) = ∏ j : Fin 4, (X - C (q^{m+1} * β j))`. -/
theorem spinorHeckePoly_eq_prod_of_unit_satake {R : Type*} [CommRing R]
    (A B : ℕ → R) (m q : ℕ) (β : Fin 4 → R) (hβ : IsSymplecticSatakePair β 1)
    (hA : A q = satakeTrace ((q : R) ^ (m + 1)) β)
    (hB : B q = satakeExtTrace2 ((q : R) ^ (m + 1)) β) :
    spinorHeckePoly A B m q = ∏ j : Fin 4, (X - C ((q : R) ^ (m + 1) * β j)) := by
  have hpow : ((q : R) ^ (m + 1)) ^ 2 * 1 = (q : R) ^ siegelMotivicWeight m := by
    rw [mul_one, ← pow_mul, siegelMotivicWeight]
    congr 1; omega
  unfold spinorHeckePoly spinorHeckePolyWeight
  rw [hA, hB, ← hpow]
  exact spinorHeckePolySimilitude_eq_prod_of_satake ((q : R) ^ (m + 1)) 1 β hβ

private lemma exists_quadratic_roots_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    (p q : L) :
    ∃ r₁ r₂ : L,
      X ^ 2 - C p * X + C q = (X - C r₁) * (X - C r₂) ∧ r₁ + r₂ = p ∧ r₁ * r₂ = q := by
  classical
  let f : L[X] := X ^ 2 - C p * X + C q
  have hdeg : f.natDegree = 2 := by
    have hle : f.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      dsimp only [f]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      have h0 : k ≠ 0 := by omega
      have h1 : 1 ≠ k := by omega
      have h2 : k ≠ 2 := by omega
      simp [h0, h1, h2]
    rcases eq_or_lt_of_le hle with h | h
    · exact h
    · exfalso
      have hc2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt h
      simp [f] at hc2
  have hmon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [f]
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = 2 := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  let s := f.roots.erase r₁
  have hs_card : s.card = 1 := by
    rw [Multiset.card_erase_of_mem hr₁, hcard]
    rfl
  obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  have ht_card : (s.erase r₂).card = 0 := by
    rw [Multiset.card_erase_of_mem hr₂, hs_card]
    rfl
  have hs_eq : s = {r₂} := by
    rw [← Multiset.cons_erase hr₂, Multiset.card_eq_zero.mp ht_card]
    rfl
  have hroots : f.roots = {r₁, r₂} := by
    rw [← Multiset.cons_erase hr₁]
    exact congrArg (r₁ ::ₘ ·) hs_eq
  have hprod : f = (X - C r₁) * (X - C r₂) := by
    rw [hsplit.eq_prod_roots_of_monic hmon, hroots]
    simp
  have hsum : r₁ + r₂ = p := by
    have hc1 := congrArg (fun g : L[X] ↦ g.coeff 1) hprod
    have hL : f.coeff 1 = -p := by simp [f]
    have hR : ((X - C r₁) * (X - C r₂)).coeff 1 = -(r₁ + r₂) := by
      rw [show (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
        simp only [map_add, map_mul]; ring]
      simp
    rw [hL, hR] at hc1
    exact neg_inj.mp hc1.symm
  have hmul : r₁ * r₂ = q := by
    have hc0 := congrArg (fun g : L[X] ↦ g.coeff 0) hprod
    have hL : f.coeff 0 = q := by simp [f]
    have hR : ((X - C r₁) * (X - C r₂)).coeff 0 = r₁ * r₂ := by simp
    rw [hL, hR] at hc0
    exact hc0.symm
  exact ⟨r₁, r₂, hprod, hsum, hmul⟩

/-- **Joukowsky quadratic-resolvent factorization**: over any algebraically closed field `L`,
every degree-4 spinor polynomial `spinorHeckePolySimilitude a b ν` splits into a symplectic root
quadruple `α : Fin 4 → L` with `α 0 * α 3 = ν = α 1 * α 2`, `∑ α j = a`, and `e₂(α) = b`. -/
theorem exists_symplectic_roots_spinorHeckePolySimilitude {L : Type*} [Field L] [IsAlgClosed L]
    (a b ν : L) :
    ∃ α : Fin 4 → L,
      spinorHeckePolySimilitude a b ν = ∏ j : Fin 4, (X - C (α j)) ∧
      IsSymplecticSatakePair α ν ∧
      (∑ j : Fin 4, α j) = a ∧
      satakeExtTrace2 1 α = b := by
  obtain ⟨y₁, y₂, -, hy_sum, hy_mul⟩ := exists_quadratic_roots_of_isAlgClosed a (b - 2 * ν)
  obtain ⟨α₀, α₃, -, h03_sum, h03_mul⟩ := exists_quadratic_roots_of_isAlgClosed y₁ ν
  obtain ⟨α₁, α₂, -, h12_sum, h12_mul⟩ := exists_quadratic_roots_of_isAlgClosed y₂ ν
  let α : Fin 4 → L := ![α₀, α₁, α₂, α₃]
  have hpair : IsSymplecticSatakePair α ν := ⟨h03_mul, h12_mul⟩
  have hsum : ∑ j : Fin 4, α j = a := by
    rw [Fin.sum_univ_four]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h03_sum + h12_sum + hy_sum
  have hext : satakeExtTrace2 1 α = b := by
    unfold satakeExtTrace2
    simp only [α, one_pow, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : α₀ * α₁ + α₀ * α₂ + α₀ * α₃ + α₁ * α₂ + α₁ * α₃ + α₂ * α₃ =
        (α₀ + α₃) * (α₁ + α₂) + α₀ * α₃ + α₁ * α₂ := by ring
    rw [h1, h03_sum, h12_sum, h03_mul, h12_mul, hy_mul]
    ring
  have hprod : spinorHeckePolySimilitude a b ν = ∏ j : Fin 4, (X - C (α j)) := by
    have hfac := spinorHeckePolySimilitude_eq_prod_of_satake (1 : L) ν α hpair
    unfold satakeTrace at hfac
    simpa [one_mul, one_pow, hsum, hext] using hfac
  exact ⟨α, hprod, hpair, hsum, hext⟩

/-- Anti-diagonal `4 × 4` symplectic form `J_4` pairing `(0, 3)` and `(1, 2)`. -/
@[expose] def symplecticJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]

/-- Symplectic similitude predicate `M^T J_4 M = ν J_4` on `4 × 4` matrices over `R`. -/
@[expose] def IsSymplecticSimilitude4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (ν : R) : Prop :=
  M.transpose * symplecticJ4 R * M = ν • symplecticJ4 R

/-- Skew-symmetric `4 × 4` Pfaffian `S_{01} S_{23} - S_{02} S_{13} + S_{03} S_{12}`. -/
@[expose] def pfaffian4 {R : Type*} [CommRing R] (S : Matrix (Fin 4) (Fin 4) R) : R :=
  S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2

/-- Second exterior trace `∑_{i < j} (M_{ii} M_{jj} - M_{ij} M_{ji})` of a `4 × 4` matrix. -/
@[expose] def exteriorTrace2 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
  (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
  (M 0 0 * M 3 3 - M 0 3 * M 3 0) +
  (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
  (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
  (M 2 2 * M 3 3 - M 2 3 * M 3 2)

/-- **Cayley's `4 × 4` Pfaffian identity**: `det(N) = Pf(N^T J_4 N)` over any commutative ring. -/
theorem det_eq_pfaffian4_conj_symplecticJ4 {R : Type*} [CommRing R]
    (N : Matrix (Fin 4) (Fin 4) R) :
    N.det = pfaffian4 (N.transpose * symplecticJ4 R * N) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, pfaffian4, symplecticJ4, Matrix.mul_apply,
    Fin.sum_univ_four, Fin.succAbove]
  ring

/-- Every `4 × 4` symplectic similitude matrix `M^T J_4 M = ν J_4` satisfies `det(M) = ν^2`. -/
theorem det_of_isSymplecticSimilitude4 {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : R} (hM : IsSymplecticSimilitude4 M ν) :
    M.det = ν ^ 2 := by
  rw [det_eq_pfaffian4_conj_symplecticJ4, hM]
  simp [pfaffian4, symplecticJ4, pow_two]

/-- The identity matrix is a symplectic similitude with factor `1`. -/
theorem isSymplecticSimilitude4_one (R : Type*) [CommRing R] :
    IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  unfold IsSymplecticSimilitude4
  simp

/-- The product of two symplectic similitude matrices is a symplectic similitude with multiplied
factor. -/
theorem isSymplecticSimilitude4_mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 4) (Fin 4) R} {ν₁ ν₂ : R}
    (hM : IsSymplecticSimilitude4 M ν₁) (hN : IsSymplecticSimilitude4 N ν₂) :
    IsSymplecticSimilitude4 (M * N) (ν₁ * ν₂) := by
  unfold IsSymplecticSimilitude4 at hM hN ⊢
  calc (M * N).transpose * symplecticJ4 R * (M * N)
      = N.transpose * (M.transpose * symplecticJ4 R * M) * N := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = N.transpose * (ν₁ • symplecticJ4 R) * N := by rw [hM]
    _ = ν₁ • (N.transpose * symplecticJ4 R * N) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ν₁ • (ν₂ • symplecticJ4 R) := by rw [hN]
    _ = (ν₁ * ν₂) • symplecticJ4 R := smul_smul ν₁ ν₂ _

/-- The inverse of a unit symplectic similitude matrix is a symplectic similitude with inverted
factor. -/
theorem isSymplecticSimilitude4_inv {R : Type*} [CommRing R]
    (M : (Matrix (Fin 4) (Fin 4) R)ˣ) (ν : Rˣ)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) R) (ν : R)) :
    IsSymplecticSimilitude4
      ((M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R)
      ((ν⁻¹ : Rˣ) : R) := by
  let A : Matrix (Fin 4) (Fin 4) R := (M : Matrix (Fin 4) (Fin 4) R)
  let B : Matrix (Fin 4) (Fin 4) R :=
    ((M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R)
  have hAB : A * B = 1 := by
    change ((M * M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R) = 1
    rw [mul_inv_cancel, Units.val_one]
  have hBtAt : B.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  have hν : ((ν⁻¹ : Rˣ) : R) * (ν : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  unfold IsSymplecticSimilitude4 at hM ⊢
  calc B.transpose * symplecticJ4 R * B
      = ((ν⁻¹ : Rˣ) : R) • ((ν : R) • (B.transpose * symplecticJ4 R * B)) := by
        rw [smul_smul, hν, one_smul]
    _ = ((ν⁻¹ : Rˣ) : R) • (B.transpose * ((ν : R) • symplecticJ4 R) * B) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((ν⁻¹ : Rˣ) : R) • (B.transpose * (A.transpose * symplecticJ4 R * A) * B) := by
        rw [← hM]
    _ = ((ν⁻¹ : Rˣ) : R) • ((B.transpose * A.transpose) * symplecticJ4 R * (A * B)) := by
        simp only [Matrix.mul_assoc]
    _ = ((ν⁻¹ : Rˣ) : R) • symplecticJ4 R := by
        rw [hBtAt, hAB, Matrix.one_mul, Matrix.mul_one]

/-- The second exterior trace of the `4 × 4` identity matrix equals `6`. -/
theorem exteriorTrace2_one (R : Type*) [CommRing R] :
    exteriorTrace2 (1 : Matrix (Fin 4) (Fin 4) R) = 6 := by
  unfold exteriorTrace2
  simp
  norm_num

/-- Quadratic Newton identity `(M^2).trace = M.trace^2 - 2 * exteriorTrace2 M` for any `4 × 4`
matrix over any commutative ring `R`. -/
theorem trace_sq_eq_sub_two_exteriorTrace2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    (M ^ 2).trace = M.trace ^ 2 - 2 * exteriorTrace2 M := by
  rw [pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, exteriorTrace2, Fin.sum_univ_four]
  ring

/-- Conjugation invariance of `exteriorTrace2`: `exteriorTrace2 (M * N) = exteriorTrace2 (N * M)`.
-/
theorem exteriorTrace2_mul_comm {R : Type*} [CommRing R]
    (M N : Matrix (Fin 4) (Fin 4) R) :
    exteriorTrace2 (M * N) = exteriorTrace2 (N * M) := by
  simp only [exteriorTrace2, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Universal `X^2`-coefficient of the characteristic polynomial of any `4 × 4` matrix. -/
theorem coeff_two_charpoly_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly.coeff 2 = exteriorTrace2 M := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    Fin.succAbove, Fin.isValue, Matrix.diagonal_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceLT, Fin.reduceEq, ↓reduceIte,
    pow_zero, pow_succ, one_mul, neg_one_mul, mul_neg_one, neg_neg, zero_sub]
  simp only [mul_sub, sub_mul, mul_add, mul_neg, neg_mul, neg_neg, mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_C]
  simp [exteriorTrace2, coeff_X]
  ring

/-- **Universal `GSp_4` characteristic polynomial theorem**: over any commutative ring `R`, every
matrix satisfying `M^T J_4 M = ν J_4` has palindromic spinor characteristic polynomial
`M.charpoly = X^4 - tr(M) X^3 + tr(∧^2 M) X^2 - ν tr(M) X + ν^2`. -/
theorem charpoly_of_isSymplecticSimilitude4 {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : R} (hM : IsSymplecticSimilitude4 M ν) :
    M.charpoly = spinorHeckePolySimilitude M.trace (exteriorTrace2 M) ν := by
  let MX : Matrix (Fin 4) (Fin 4) R[X] := M.map C
  have hMX : MX.transpose * symplecticJ4 R[X] * MX = C ν • symplecticJ4 R[X] := by
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ C (A i j)) hM
    fin_cases i <;> fin_cases j <;>
      simp only [MX, symplecticJ4, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_mul, map_neg, map_zero, map_one] at hij ⊢ <;>
      simpa using hij
  have hcm : M.charmatrix = (X : R[X]) • (1 : Matrix (Fin 4) (Fin 4) R[X]) - MX := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [MX, hij]
  let H : Matrix (Fin 4) (Fin 4) R[X] :=
    MX.transpose * symplecticJ4 R[X] + symplecticJ4 R[X] * MX
  have hconj : M.charmatrix.transpose * symplecticJ4 R[X] * M.charmatrix =
      ((X : R[X]) ^ 2 + C ν) • symplecticJ4 R[X] - (X : R[X]) • H := by
    rw [hcm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hMX]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, ← pow_two, add_smul, H, smul_add]
    abel
  have hpf : M.charpoly = (X ^ 2 + C ν) ^ 2 - (H 0 3 + H 1 2) * X * (X ^ 2 + C ν) +
      (H 0 1 * H 2 3 - H 0 2 * H 1 3 + H 0 3 * H 1 2) * X ^ 2 := by
    rw [Matrix.charpoly, det_eq_pfaffian4_conj_symplecticJ4, hconj]
    simp [pfaffian4, symplecticJ4]
    ring
  have htr : H 0 3 + H 1 2 = C M.trace := by
    simp only [H, MX, symplecticJ4, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add]
    ring
  have hquad_const : ∃ c₂ : R, H 0 1 * H 2 3 - H 0 2 * H 1 3 + H 0 3 * H 1 2 = C c₂ := by
    refine ⟨(M 3 1 - M 2 0) * (M 0 2 - M 1 3) - (M 1 0 + M 3 2) * (M 0 1 + M 2 3) +
      (M 0 0 + M 3 3) * (M 1 1 + M 2 2), ?_⟩
    simp only [H, MX, symplecticJ4, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_mul]
    ring
  obtain ⟨c₂, hc₂⟩ := hquad_const
  rw [htr, hc₂] at hpf
  have hshape : M.charpoly = X ^ 4 - C M.trace * X ^ 3 + C (2 * ν + c₂) * X ^ 2 -
      C (ν * M.trace) * X + C (ν ^ 2) := by
    rw [hpf]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have h2eq : 2 * ν + c₂ = exteriorTrace2 M := by
    have h2 := congrArg (fun p : R[X] ↦ p.coeff 2) hshape
    rw [coeff_two_charpoly_fin4] at h2
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2
    simpa using h2.symm
  rw [hshape, h2eq]
  rfl

/-- Symplectic inverse duality for traces and exterior traces of a unit matrix `M ∈ GSp_4(R)`. -/
theorem symplectic_inv_traces {R : Type*} [CommRing R]
    (M : (Matrix (Fin 4) (Fin 4) R)ˣ) (ν : Rˣ)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) R) (ν : R)) :
    (ν : R) * ((M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R).trace =
        (M : Matrix (Fin 4) (Fin 4) R).trace ∧
      (ν : R) ^ 2 *
        exteriorTrace2 ((M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R) =
        exteriorTrace2 (M : Matrix (Fin 4) (Fin 4) R) := by
  let A : Matrix (Fin 4) (Fin 4) R := (M : Matrix (Fin 4) (Fin 4) R)
  let B : Matrix (Fin 4) (Fin 4) R :=
    ((M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R)
  have hAB : A * B = 1 := by
    change ((M * M⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R) = 1
    rw [mul_inv_cancel, Units.val_one]
  have hJsq : symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticJ4, Matrix.mul_apply, Fin.sum_univ_four]
  have hnuB : (ν : R) • B = -(symplecticJ4 R * A.transpose * symplecticJ4 R) := by
    have h1 : A.transpose * symplecticJ4 R * A * B = ((ν : R) • symplecticJ4 R) * B :=
      congrArg (· * B) hM
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hAB, Matrix.mul_one, Matrix.smul_mul] at h1
    have h2 := congrArg (fun X ↦ -(symplecticJ4 R * X)) h1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc (symplecticJ4 R) (symplecticJ4 R) B, hJsq,
      Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_neg] at h2
    rw [← h2, Matrix.mul_assoc]
  have htr : (ν : R) * B.trace = A.trace := by
    have h1 : ((ν : R) • B).trace = (-(symplecticJ4 R * A.transpose * symplecticJ4 R)).trace :=
      congrArg Matrix.trace hnuB
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_neg, Matrix.trace_mul_cycle, hJsq,
      Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, neg_neg, Matrix.trace_transpose] at h1
    exact h1
  have hext : (ν : R) ^ 2 * exteriorTrace2 B = exteriorTrace2 A := by
    have h1 : exteriorTrace2 ((ν : R) • B) =
        exteriorTrace2 (-(symplecticJ4 R * A.transpose * symplecticJ4 R)) :=
      congrArg exteriorTrace2 hnuB
    have hL : exteriorTrace2 ((ν : R) • B) = (ν : R) ^ 2 * exteriorTrace2 B := by
      simp only [exteriorTrace2, Matrix.smul_apply, smul_eq_mul]
      ring
    have hR : exteriorTrace2 (-(symplecticJ4 R * A.transpose * symplecticJ4 R)) =
        exteriorTrace2 A := by
      simp only [exteriorTrace2, symplecticJ4, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hL, hR] at h1
    exact h1
  exact ⟨htr, hext⟩

end SatakeAndSymplecticMatrices

/-! ### 3. Punctual Weil Purity and Ramanujan--Petersson Temperedness -/

section WeilPurityAndRamanujan

/-- Punctual Weil purity of weight `2 * m + 2` for a quartic spinor polynomial under a complex
embedding `ι : K →+* ℂ`: every complex root has modulus `q^{m + 1}`. -/
@[expose] def IsQuarticWeilPure {K : Type*} [CommRing K] (ι : K →+* ℂ)
    (m q : ℕ) (a b : K) : Prop :=
  ∀ z : ℂ, ((spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι).IsRoot z →
    ‖z‖ = (q : ℝ) ^ (m + 1)

/-- **Punctual Weil purity implies Ramanujan--Petersson temperedness and unit-circle symplectic
Satake pairing**: for `q ≥ 1`, if every complex root of `Q_q.map ι` has norm `q^{m + 1}`, then
`Q_q.map ι` factors over normalized unit-circle symplectic Satake parameters `β₀ β₃ = β₁ β₂ = 1`
with `‖β_j‖ = 1`, `ι(a) = q^{m+1} ∑ β_j`, `‖ι(a)‖ ≤ 4 q^{m+1}`, and `‖ι(b)‖ ≤ 6 q^{2m+2}`. -/
theorem ramanujan_satake_of_isQuarticWeilPure {K : Type*} [CommRing K]
    (ι : K →+* ℂ) {m q : ℕ} (hq : 1 ≤ q) {a b : K}
    (hpure : IsQuarticWeilPure ι m q a b) :
    ∃ β : Fin 4 → ℂ,
      IsSymplecticSatakePair β 1 ∧
      IsUnitSymplecticSatake β ∧
      (spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι =
        ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) ∧
      ι a = (q : ℂ) ^ (m + 1) * ∑ j : Fin 4, β j ∧
      ‖ι a‖ ≤ 4 * (q : ℝ) ^ (m + 1) ∧
      ‖ι b‖ ≤ 6 * (q : ℝ) ^ siegelMotivicWeight m := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (q : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hqC_ne
  have hs_norm : ‖(q : ℂ) ^ (m + 1)‖ = (q : ℝ) ^ (m + 1) := by
    rw [norm_pow, Complex.norm_natCast]
  have hs_norm_pos : (0 : ℝ) < (q : ℝ) ^ (m + 1) := pow_pos hq_pos (m + 1)
  have hmap : (spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι =
      spinorHeckePolySimilitude (ι a) (ι b) ((q : ℂ) ^ siegelMotivicWeight m) := by
    rw [map_spinorHeckePolySimilitude, map_pow, map_natCast]
  obtain ⟨α, hα_prod, hα_pair, hα_sum, hα_ext⟩ :=
    exists_symplectic_roots_spinorHeckePolySimilitude (ι a) (ι b) ((q : ℂ) ^ siegelMotivicWeight m)
  have hα_root : ∀ j : Fin 4,
      ((spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι).IsRoot (α j) := by
    intro j
    rw [Polynomial.IsRoot.def, hmap, hα_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hα_norm : ∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1) := fun j ↦ hpure (α j) (hα_root j)
  let β : Fin 4 → ℂ := fun j ↦ α j / (q : ℂ) ^ (m + 1)
  have hα_eq : ∀ j : Fin 4, α j = (q : ℂ) ^ (m + 1) * β j := fun j ↦
    (mul_div_cancel₀ (α j) hs_ne).symm
  have hsq : ((q : ℂ) ^ (m + 1)) ^ 2 = (q : ℂ) ^ siegelMotivicWeight m := by
    rw [← pow_mul, siegelMotivicWeight]; congr 1; omega
  have hβ_pair : IsSymplecticSatakePair β 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [β]
      rw [div_mul_div_comm, ← pow_two, hsq, hα_pair.1, div_self (pow_ne_zero _ hqC_ne)]
    · dsimp only [β]
      rw [div_mul_div_comm, ← pow_two, hsq, hα_pair.2, div_self (pow_ne_zero _ hqC_ne)]
  have hβ_norm : ∀ j : Fin 4, ‖β j‖ = 1 := fun j ↦ by
    dsimp only [β]
    rw [norm_div, hα_norm j, hs_norm, div_self hs_norm_pos.ne']
  have hβ_unit : IsUnitSymplecticSatake β := ⟨hβ_pair.1.trans hβ_pair.2.symm, hβ_norm⟩
  have hprod : (spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι =
      ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) := by
    rw [hmap, hα_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← hα_eq j]
  have htr : ι a = (q : ℂ) ^ (m + 1) * ∑ j : Fin 4, β j := by
    rw [← hα_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hα_eq j
  have hbound_a : ‖ι a‖ ≤ 4 * (q : ℝ) ^ (m + 1) := by
    rw [htr, norm_mul, hs_norm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hs_norm_pos.le
    calc ‖∑ j : Fin 4, β j‖
        ≤ ∑ j : Fin 4, ‖β j‖ := norm_sum_le _ _
      _ = 4 := by simp [hβ_norm]
  have hbound_b : ‖ι b‖ ≤ 6 * (q : ℝ) ^ siegelMotivicWeight m := by
    rw [← hα_ext]
    unfold satakeExtTrace2
    rw [one_pow, one_mul]
    have hpw : ∀ i j : Fin 4, ‖α i * α j‖ = (q : ℝ) ^ siegelMotivicWeight m := fun i j ↦ by
      rw [norm_mul, hα_norm i, hα_norm j, ← pow_add, siegelMotivicWeight]
      congr 1; omega
    calc ‖α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3‖
        ≤ ‖α 0 * α 1‖ + ‖α 0 * α 2‖ + ‖α 0 * α 3‖ +
            ‖α 1 * α 2‖ + ‖α 1 * α 3‖ + ‖α 2 * α 3‖ := by
          have h1 := norm_add_le (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3)
            (α 2 * α 3)
          have h2 := norm_add_le (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2) (α 1 * α 3)
          have h3 := norm_add_le (α 0 * α 1 + α 0 * α 2 + α 0 * α 3) (α 1 * α 2)
          have h4 := norm_add_le (α 0 * α 1 + α 0 * α 2) (α 0 * α 3)
          have h5 := norm_add_le (α 0 * α 1) (α 0 * α 2)
          linarith
      _ = 6 * (q : ℝ) ^ siegelMotivicWeight m := by simp only [hpw]; ring
  exact ⟨β, hβ_pair, hβ_unit, hprod, htr, hbound_a, hbound_b⟩

/-- Characterization of punctual Weil purity via normalized unit-circle symplectic Satake
parameters. -/
theorem isQuarticWeilPure_iff_exists_unit_satake {K : Type*} [CommRing K]
    (ι : K →+* ℂ) {m q : ℕ} (hq : 1 ≤ q) (a b : K) :
    IsQuarticWeilPure ι m q a b ↔
      ∃ β : Fin 4 → ℂ,
        IsSymplecticSatakePair β 1 ∧ (∀ j : Fin 4, ‖β j‖ = 1) ∧
        (spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map ι =
          ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) := by
  constructor
  · intro hpure
    obtain ⟨β, hpair, hunit, hprod, -, -, -⟩ := ramanujan_satake_of_isQuarticWeilPure ι hq hpure
    exact ⟨β, hpair, hunit.2, hprod⟩
  · rintro ⟨β, -, hnorm, hprod⟩ z hz
    rw [Polynomial.IsRoot.def, hprod, Polynomial.eval_prod] at hz
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj, norm_mul, norm_pow, Complex.norm_natCast, hnorm j, mul_one]

/-- Integrality of spinor Hecke traces from algebraic integrality of the quartic roots. -/
theorem isIntegral_trace_of_isIntegral_spinor_roots {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m q : ℕ} {a b : K} {α : Fin 4 → L}
    (hprod : (spinorHeckePolySimilitude a b ((q : K) ^ siegelMotivicWeight m)).map
        (algebraMap K L) = ∏ j : Fin 4, (X - C (α j)))
    (hint : ∀ j : Fin 4, IsIntegral ℤ (α j)) :
    IsIntegral ℤ a ∧ IsIntegral ℤ b := by
  have hexp : ∏ j : Fin 4, (X - C (α j)) =
      X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3 +
        C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 -
        C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X +
        C (α 0 * α 1 * α 2 * α 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul]
    ring
  have hsumL : algebraMap K L a = α 0 + α 1 + α 2 + α 3 := by
    have h3 := congrArg (fun p : L[X] ↦ p.coeff 3) hprod
    rw [map_spinorHeckePolySimilitude, coeff_spinorHeckePolySimilitude, hexp] at h3
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3
    have h3' : -(algebraMap K L a) = -(α 0 + α 1 + α 2 + α 3) := by simpa using h3
    exact neg_inj.mp h3'
  have hextL : algebraMap K L b =
      α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 := by
    have h2 := congrArg (fun p : L[X] ↦ p.coeff 2) hprod
    rw [map_spinorHeckePolySimilitude, coeff_spinorHeckePolySimilitude, hexp] at h2
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2
    simpa using h2
  have haL : IsIntegral ℤ (algebraMap K L a) := by
    rw [hsumL]
    exact (((hint 0).add (hint 1)).add (hint 2)).add (hint 3)
  have hbL : IsIntegral ℤ (algebraMap K L b) := by
    rw [hextL]
    exact ((((((hint 0).mul (hint 1)).add ((hint 0).mul (hint 2))).add
      ((hint 0).mul (hint 3))).add ((hint 1).mul (hint 2))).add
      ((hint 1).mul (hint 3))).add ((hint 2).mul (hint 3))
  exact ⟨isIntegral_algebraMap_iff.mp haL, isIntegral_algebraMap_iff.mp hbL⟩

end WeilPurityAndRamanujan

/-! ### 4. Concrete Tempered Realization and Saito--Kurokawa CAP Counterexamples -/

section ConcreteRealizationsAndCounterexamples

/-- Explicit integral `4 × 4` symplectic similitude matrix `M_temp ∈ GSp_4(ℤ)` at `q = 5, m = 0`
(`w = 2`) with distinct non-real Weil `5`-number eigenvalues `3 ± 4i, 4 ± 3i` of modulus `5`,
trace `14`, exterior trace `98`, and similitude `25 = 5^2`. -/
@[expose] def temperedSpinorMatrix5 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![3, 0, 0, 4], ![0, 4, 3, 0], ![0, -3, 4, 0], ![-4, 0, 0, 3]]

/-- **Concrete tempered quartic realization**: `temperedSpinorMatrix5` is a symplectic similitude
with `ν = 25 = 5^2`, characteristic polynomial `X^4 - 14 X^3 + 98 X^2 - 350 X + 625`, punctual
Weil purity at `q = 5, m = 0`, unit-circle Satake quadruple
`(3/5 + 4i/5, 4/5 + 3i/5, 4/5 - 3i/5, 3/5 - 4i/5)`, and strict Ramanujan margin `14 < 20`. -/
theorem temperedSpinorMatrix5_properties :
    IsSymplecticSimilitude4 (temperedSpinorMatrix5 ℚ) 25 ∧
    (temperedSpinorMatrix5 ℚ).charpoly = spinorHeckePolySimilitude (14 : ℚ) 98 25 ∧
    IsQuarticWeilPure (algebraMap ℚ ℂ) 0 5 (14 : ℚ) 98 ∧
    (∃ β : Fin 4 → ℂ, IsSymplecticSatakePair β 1 ∧ IsUnitSymplecticSatake β ∧
      (spinorHeckePolySimilitude (14 : ℚ) 98 25).map (algebraMap ℚ ℂ) =
        ∏ j : Fin 4, (X - C (5 * β j))) ∧
    ‖algebraMap ℚ ℂ 14‖ ≤ 4 * (5 : ℝ) ^ 1 := by
  have hsymp : IsSymplecticSimilitude4 (temperedSpinorMatrix5 ℚ) 25 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [temperedSpinorMatrix5, symplecticJ4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htr : (temperedSpinorMatrix5 ℚ).trace = 14 := by
    simp [temperedSpinorMatrix5, Matrix.trace, Fin.sum_univ_four]; norm_num
  have hext : exteriorTrace2 (temperedSpinorMatrix5 ℚ) = 98 := by
    simp [temperedSpinorMatrix5, exteriorTrace2]; norm_num
  have hchar : (temperedSpinorMatrix5 ℚ).charpoly = spinorHeckePolySimilitude (14 : ℚ) 98 25 := by
    rw [charpoly_of_isSymplecticSimilitude4 hsymp, htr, hext]
  let β : Fin 4 → ℂ :=
    ![(3 + 4 * Complex.I) / 5, (4 + 3 * Complex.I) / 5,
      (4 - 3 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]
  have hβ_pair : IsSymplecticSatakePair β 1 := by
    refine ⟨?_, ?_⟩
    · simp only [β, Matrix.cons_val_zero, Matrix.cons_val]
      ring_nf; rw [Complex.I_sq]; norm_num
    · simp only [β, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; rw [Complex.I_sq]; norm_num
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ_norm : ∀ j : Fin 4, ‖β j‖ = 1 := fun j ↦ by
    have hnormSq : ∀ x y : ℝ, Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I) = x ^ 2 + y ^ 2 := by
      intro x y
      simp [Complex.normSq_apply]
      ring
    fin_cases j
    · change ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1
      rw [norm_div, Complex.norm_def, show (3 : ℂ) + 4 * Complex.I =
        ((3 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * Complex.I by norm_num, hnormSq 3 4,
        show (3 : ℝ) ^ 2 + 4 ^ 2 = 25 by norm_num, hsqrt25]
      norm_num
    · change ‖((4 : ℂ) + 3 * Complex.I) / 5‖ = 1
      rw [norm_div, Complex.norm_def, show (4 : ℂ) + 3 * Complex.I =
        ((4 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.I by norm_num, hnormSq 4 3,
        show (4 : ℝ) ^ 2 + 3 ^ 2 = 25 by norm_num, hsqrt25]
      norm_num
    · change ‖((4 : ℂ) - 3 * Complex.I) / 5‖ = 1
      rw [norm_div, Complex.norm_def, show (4 : ℂ) - 3 * Complex.I =
        ((4 : ℝ) : ℂ) + ((-3 : ℝ) : ℂ) * Complex.I by push_cast; ring, hnormSq 4 (-3),
        show (4 : ℝ) ^ 2 + (-3) ^ 2 = 25 by norm_num, hsqrt25]
      norm_num
    · change ‖((3 : ℂ) - 4 * Complex.I) / 5‖ = 1
      rw [norm_div, Complex.norm_def, show (3 : ℂ) - 4 * Complex.I =
        ((3 : ℝ) : ℂ) + ((-4 : ℝ) : ℂ) * Complex.I by push_cast; ring, hnormSq 3 (-4),
        show (3 : ℝ) ^ 2 + (-4) ^ 2 = 25 by norm_num, hsqrt25]
      norm_num
  have hprod : (spinorHeckePolySimilitude (14 : ℚ) 98 25).map (algebraMap ℚ ℂ) =
      ∏ j : Fin 4, (X - C (5 * β j)) := by
    have hfac := spinorHeckePolySimilitude_eq_prod_of_satake (5 : ℂ) 1 β hβ_pair
    have htrC : satakeTrace (5 : ℂ) β = 14 := by
      unfold satakeTrace; rw [Fin.sum_univ_four]
      simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hextC : satakeExtTrace2 (5 : ℂ) β = 98 := by
      unfold satakeExtTrace2
      simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [htrC, hextC, show (5 : ℂ) ^ 2 * 1 = 25 by norm_num] at hfac
    rw [map_spinorHeckePolySimilitude]
    simpa using hfac
  have hpure : IsQuarticWeilPure (algebraMap ℚ ℂ) 0 5 (14 : ℚ) 98 := by
    rw [isQuarticWeilPure_iff_exists_unit_satake (algebraMap ℚ ℂ) (by norm_num : 1 ≤ 5)]
    refine ⟨β, hβ_pair, hβ_norm, ?_⟩
    have hpow5 : ((5 : ℕ) : ℚ) ^ siegelMotivicWeight 0 = 25 := by
      unfold siegelMotivicWeight; norm_num
    rw [hpow5]
    simpa using hprod
  refine ⟨hsymp, hchar, hpure, ⟨β, hβ_pair, ⟨hβ_pair.1.trans hβ_pair.2.symm, hβ_norm⟩, hprod⟩, ?_⟩
  norm_num

/-- **Saito--Kurokawa CAP spinor polynomial**:
`Q_SK(a_f, m, q; X) = (X - q^{m+2})(X - q^m)(X^2 - a_f X + q^{2m+2})`, which is palindromic of
motivic weight `2 * m + 2` with `A_SK(q) = a_f + q^{m+2} + q^m` and
`B_SK(q) = 2 q^{2m+2} + a_f (q^{m+2} + q^m)`. -/
@[expose] noncomputable def saitoKurokawaPoly {R : Type*} [CommRing R]
    (a_f : R) (m q : ℕ) : R[X] :=
  spinorHeckePolySimilitude
    (a_f + (q : R) ^ (m + 2) + (q : R) ^ m)
    (2 * (q : R) ^ siegelMotivicWeight m + a_f * ((q : R) ^ (m + 2) + (q : R) ^ m))
    ((q : R) ^ siegelMotivicWeight m)

/-- Exact factorization of the Saito--Kurokawa CAP spinor polynomial into its elliptic factor and
non-tempered zeta shifts `(X - q^{m+2})(X - q^m)`. -/
theorem saitoKurokawaPoly_eq_mul {R : Type*} [CommRing R] (a_f : R) (m q : ℕ) :
    saitoKurokawaPoly a_f m q =
      (X - C ((q : R) ^ (m + 2))) * (X - C ((q : R) ^ m)) *
        (X ^ 2 - C a_f * X + C ((q : R) ^ siegelMotivicWeight m)) := by
  unfold saitoKurokawaPoly spinorHeckePolySimilitude siegelMotivicWeight
  have hpow : (C (q : R)) ^ (m + 2) * (C (q : R)) ^ m = (C (q : R)) ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [map_add, map_mul, map_ofNat, map_pow]
  linear_combination
    (C a_f * X - X ^ 2 - (C (q : R)) ^ (2 * m + 2)) * hpow

/-- **Failure of punctual Weil purity for every Saito--Kurokawa CAP lift**: for every `q ≥ 2`,
every `m : ℕ`, every `a_f : K`, and every complex embedding `ι : K →+* ℂ`, the Saito--Kurokawa
polynomial fails `IsQuarticWeilPure` because `q^{m+2}` is a root of modulus `q^{m+2} ≠ q^{m+1}`. -/
theorem saitoKurokawa_not_weilPure {K : Type*} [CommRing K] (ι : K →+* ℂ)
    {m q : ℕ} (hq : 2 ≤ q) (a_f : K) :
    ¬ IsQuarticWeilPure ι m q
        (a_f + (q : K) ^ (m + 2) + (q : K) ^ m)
        (2 * (q : K) ^ siegelMotivicWeight m + a_f * ((q : K) ^ (m + 2) + (q : K) ^ m)) := by
  intro hpure
  have hroot : ((saitoKurokawaPoly a_f m q).map ι).IsRoot ((q : ℂ) ^ (m + 2)) := by
    rw [Polynomial.IsRoot.def, saitoKurokawaPoly_eq_mul]
    simp
  have hnorm := hpure ((q : ℂ) ^ (m + 2)) hroot
  rw [norm_pow, Complex.norm_natCast] at hnorm
  have hlt : (q : ℝ) ^ (m + 1) < (q : ℝ) ^ (m + 2) := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    exact pow_lt_pow_right₀ hq1 (by omega)
  linarith

/-- **Concrete Saito--Kurokawa CAP matrix counterexample**: at `q = 5, m = 0` (`w = 2`) with
elliptic factor `X^2 - 8 X + 25` (roots `4 ± 3i` of norm `5`), the integral symplectic matrix
`M_SK ∈ GSp_4(ℤ)` has similitude `25 = 5^2`, palindromic spinor characteristic polynomial
`saitoKurokawaPoly 8 0 5`, symplectic Satake pairing `β₀ β₃ = β₁ β₂ = 1`, yet fails punctual Weil
purity and strictly violates the Ramanujan bound: `|A_SK(5)| = 34 > 20 = 4 · 5^{0+1}`. -/
theorem exists_saitoKurokawa_ramanujan_counterexample :
    ∃ M : Matrix (Fin 4) (Fin 4) ℚ,
      IsSymplecticSimilitude4 M 25 ∧
      M.charpoly = saitoKurokawaPoly (8 : ℚ) 0 5 ∧
      M.trace = 34 ∧
      ¬ IsQuarticWeilPure (algebraMap ℚ ℂ) 0 5 M.trace (exteriorTrace2 M) ∧
      4 * (5 : ℝ) ^ 1 < ‖algebraMap ℚ ℂ M.trace‖ := by
  let M : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of ![![25, 0, 0, 0], ![0, 4, 3, 0], ![0, -3, 4, 0], ![0, 0, 0, 1]]
  have hsymp : IsSymplecticSimilitude4 M 25 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, symplecticJ4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htr : M.trace = 34 := by
    simp [M, Matrix.trace, Fin.sum_univ_four]; norm_num
  have hext : exteriorTrace2 M = 258 := by
    simp [M, exteriorTrace2]; norm_num
  have hchar : M.charpoly = saitoKurokawaPoly (8 : ℚ) 0 5 := by
    rw [charpoly_of_isSymplecticSimilitude4 hsymp, htr, hext]
    unfold saitoKurokawaPoly siegelMotivicWeight
    norm_num
  have hnot : ¬ IsQuarticWeilPure (algebraMap ℚ ℂ) 0 5 M.trace (exteriorTrace2 M) := by
    rw [htr, hext]
    have h := saitoKurokawa_not_weilPure (algebraMap ℚ ℂ) (m := 0) (q := 5) (by norm_num) (8 : ℚ)
    have ha : (8 : ℚ) + ((5 : ℕ) : ℚ) ^ (0 + 2) + ((5 : ℕ) : ℚ) ^ 0 = 34 := by norm_num
    have hb : 2 * ((5 : ℕ) : ℚ) ^ siegelMotivicWeight 0 +
        (8 : ℚ) * (((5 : ℕ) : ℚ) ^ (0 + 2) + ((5 : ℕ) : ℚ) ^ 0) = 258 := by
      unfold siegelMotivicWeight; norm_num
    rw [ha, hb] at h
    exact h
  refine ⟨M, hsymp, hchar, htr, hnot, ?_⟩
  rw [htr]
  norm_num

end ConcreteRealizationsAndCounterexamples

/-! ### 5. Taylor's Degree-4 Antisymmetrized Pseudocharacter Identity (`S₅ = 0`) -/

section TaylorDegree4Identity

/-- Minimal element in the `σ`-orbit of `k : Fin 5`. -/
@[expose] def cycleMin5 (σ : Equiv.Perm (Fin 5)) (k : Fin 5) : Fin 5 :=
  min k (min (σ k) (min ((σ ^ 2) k) (min ((σ ^ 3) k) ((σ ^ 4) k))))

/-- Length `1 ≤ r ≤ 5` of the `σ`-cycle containing `k : Fin 5`. -/
@[expose] def cycleLen5 (σ : Equiv.Perm (Fin 5)) (k : Fin 5) : ℕ :=
  if σ k = k then 1
  else if (σ ^ 2) k = k then 2
  else if (σ ^ 3) k = k then 3
  else if (σ ^ 4) k = k then 4
  else 5

/-- Ordered cycle product `g k * g (σ k) * ... * g ((σ ^ (r - 1)) k)` along the `σ`-cycle of `k`. -/
@[expose] def cycleWord5 {G : Type*} [Monoid G] (σ : Equiv.Perm (Fin 5)) (g : Fin 5 → G)
    (k : Fin 5) : G :=
  match cycleLen5 σ k with
  | 1 => g k
  | 2 => g k * g (σ k)
  | 3 => g k * g (σ k) * g ((σ ^ 2) k)
  | 4 => g k * g (σ k) * g ((σ ^ 2) k) * g ((σ ^ 3) k)
  | _ => g k * g (σ k) * g ((σ ^ 2) k) * g ((σ ^ 3) k) * g ((σ ^ 4) k)

/-- Taylor's permutation trace product `t_σ(g₀, …, g₄)` taken over the minimal representative of
each cycle of `σ ∈ S₅`. -/
@[expose] def taylorPermProd5 {G R : Type*} [Monoid G] [CommRing R] (t : G → R)
    (σ : Equiv.Perm (Fin 5)) (g : Fin 5 → G) : R :=
  ∏ k : Fin 5, if cycleMin5 σ k = k then t (cycleWord5 σ g k) else 1

/-- **Taylor's degree-4 antisymmetrized 5-variable pseudocharacter polynomial**
`S₅(t; g₀, …, g₄) = ∑_{σ ∈ S₅} sgn(σ) t_σ(g₀, …, g₄)` (Taylor 1991, §1; Rouquier 1996, §2). -/
@[expose] def taylorPseudoChar5 {G R : Type*} [Monoid G] [CommRing R] (t : G → R)
    (g : Fin 5 → G) : R :=
  ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℤ) • taylorPermProd5 t σ g

theorem cycleMin5_eq (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    cycleMin5 σ k = min k (min (σ k) (min ((σ ^ 2) k) (min ((σ ^ 3) k) ((σ ^ 4) k)))) := rfl

theorem cycleLen5_eq (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    cycleLen5 σ k = if σ k = k then 1 else if (σ ^ 2) k = k then 2
      else if (σ ^ 3) k = k then 3 else if (σ ^ 4) k = k then 4 else 5 := rfl

theorem cycleWord5_eq {G : Type*} [Monoid G] (σ : Equiv.Perm (Fin 5)) (g : Fin 5 → G)
    (k : Fin 5) :
    cycleWord5 σ g k = match cycleLen5 σ k with
      | 1 => g k
      | 2 => g k * g (σ k)
      | 3 => g k * g (σ k) * g ((σ ^ 2) k)
      | 4 => g k * g (σ k) * g ((σ ^ 2) k) * g ((σ ^ 3) k)
      | _ => g k * g (σ k) * g ((σ ^ 2) k) * g ((σ ^ 3) k) * g ((σ ^ 4) k) := rfl

theorem taylorPermProd5_eq {G R : Type*} [Monoid G] [CommRing R] (t : G → R)
    (σ : Equiv.Perm (Fin 5)) (g : Fin 5 → G) :
    taylorPermProd5 t σ g =
      ∏ k : Fin 5, if cycleMin5 σ k = k then t (cycleWord5 σ g k) else 1 := rfl

theorem taylorPseudoChar5_eq {G R : Type*} [Monoid G] [CommRing R] (t : G → R)
    (g : Fin 5 → G) :
    taylorPseudoChar5 t g =
      ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℤ) • taylorPermProd5 t σ g := rfl

private theorem perm_pow_cycleLen5 (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    (σ ^ cycleLen5 σ k) k = k := by
  unfold cycleLen5
  split_ifs with h1 h2 h3 h4
  · simpa using h1
  · exact h2
  · exact h3
  · exact h4
  · have hstep : ∀ a b : ℕ, a < b → b - a ≤ 4 → (σ ^ a) k ≠ (σ ^ b) k := fun a b hab hle heq ↦ by
      have hba : (σ ^ a) ((σ ^ (b - a)) k) = (σ ^ a) k := by
        change ((σ ^ a) * (σ ^ (b - a))) k = (σ ^ a) k
        rw [← pow_add, Nat.add_sub_cancel' hab.le]; exact heq.symm
      have hfix : (σ ^ (b - a)) k = k := (σ ^ a).injective hba
      have hpos : 1 ≤ b - a := by omega
      interval_cases (b - a)
      · exact h1 (by simpa using hfix)
      · exact h2 hfix
      · exact h3 hfix
      · exact h4 hfix
    let f : Fin 5 → Fin 5 := fun t ↦ (σ ^ t.1) k
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hstep a.1 b.1 hlt (by omega) hab
      · exact hstep b.1 a.1 hgt (by omega) hab.symm
    obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.mp hf_inj ((σ ^ 5) k)
    rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
    · simpa [f, ht0] using ht.symm
    · exact absurd ht (hstep t.1 5 t.2 (by omega))

private theorem perm_pow_mod_cycleLen5 (σ : Equiv.Perm (Fin 5)) (k : Fin 5) (m : ℕ) :
    (σ ^ m) k = (σ ^ (m % cycleLen5 σ k)) k := by
  set r := cycleLen5 σ k
  have hr : (σ ^ r) k = k := perm_pow_cycleLen5 σ k
  have hmul : ∀ q : ℕ, (σ ^ (r * q)) k = k := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add]
      change (σ ^ (r * q)) ((σ ^ r) k) = k
      rw [hr, ih]
  conv_lhs => rw [← Nat.div_add_mod m r, pow_add]
  change (σ ^ (r * (m / r))) ((σ ^ (m % r)) k) = (σ ^ (m % r)) k
  rw [show (σ ^ (r * (m / r))) ((σ ^ (m % r)) k) = (σ ^ (m % r)) ((σ ^ (r * (m / r))) k) by
    change ((σ ^ (r * (m / r))) * (σ ^ (m % r))) k = ((σ ^ (m % r)) * (σ ^ (r * (m / r)))) k
    rw [← pow_add, ← pow_add, add_comm], hmul]

private theorem cycleLen5_bounds (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    1 ≤ cycleLen5 σ k ∧ cycleLen5 σ k ≤ 5 := by
  unfold cycleLen5; split_ifs <;> omega

private theorem cycleMin5_le_pow (σ : Equiv.Perm (Fin 5)) (k : Fin 5) (m : ℕ) :
    cycleMin5 σ k ≤ (σ ^ m) k := by
  rw [perm_pow_mod_cycleLen5]
  have ⟨hr1, hr5⟩ := cycleLen5_bounds σ k
  have hlt : m % cycleLen5 σ k < 5 := lt_of_lt_of_le (Nat.mod_lt m (by omega)) hr5
  set t := m % cycleLen5 σ k
  unfold cycleMin5
  interval_cases t
  · simp
  · simp
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))

private theorem cycleMin5_apply_eq (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    cycleMin5 σ (σ k) = cycleMin5 σ k := by
  have hstep : ∀ x : Fin 5, cycleMin5 σ x ≤ cycleMin5 σ (σ x) := fun x ↦ by
    change cycleMin5 σ x ≤
      min (σ x) (min (σ (σ x)) (min ((σ ^ 2) (σ x)) (min ((σ ^ 3) (σ x)) ((σ ^ 4) (σ x)))))
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    · exact cycleMin5_le_pow σ x 1
    · exact cycleMin5_le_pow σ x 2
    · exact cycleMin5_le_pow σ x 3
    · exact cycleMin5_le_pow σ x 4
    · exact cycleMin5_le_pow σ x 5
  refine le_antisymm ?_ (hstep k)
  have hpow : ∀ m : ℕ, cycleMin5 σ (σ k) ≤ cycleMin5 σ ((σ ^ (m + 1)) k) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_trans ih ?_
      have heq : (σ ^ (m + 1 + 1)) k = σ ((σ ^ (m + 1)) k) := by rw [pow_succ']; rfl
      rw [heq]; exact hstep _
  have hr := perm_pow_cycleLen5 σ k
  have ⟨hr1, _⟩ := cycleLen5_bounds σ k
  have h := hpow (cycleLen5 σ k - 1)
  rwa [Nat.sub_add_cancel hr1, hr] at h

private theorem cycleMin5_pow_eq (σ : Equiv.Perm (Fin 5)) (k : Fin 5) (m : ℕ) :
    cycleMin5 σ ((σ ^ m) k) = cycleMin5 σ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : (σ ^ (m + 1)) k = σ ((σ ^ m) k) := by rw [pow_succ']; rfl
    rw [heq, cycleMin5_apply_eq, ih]

private theorem cycleMin5_mem_orbit (σ : Equiv.Perm (Fin 5)) (x : Fin 5) :
    ∃ j < 5, (σ ^ j) x = cycleMin5 σ x := by
  unfold cycleMin5
  rcases min_choice x (min (σ x) (min ((σ ^ 2) x) (min ((σ ^ 3) x) ((σ ^ 4) x)))) with h | h
  · exact ⟨0, by omega, by simpa using h.symm⟩
  · rw [h]
    rcases min_choice (σ x) (min ((σ ^ 2) x) (min ((σ ^ 3) x) ((σ ^ 4) x))) with h1 | h1
    · exact ⟨1, by omega, by simpa using h1.symm⟩
    · rw [h1]
      rcases min_choice ((σ ^ 2) x) (min ((σ ^ 3) x) ((σ ^ 4) x)) with h2 | h2
      · exact ⟨2, by omega, h2.symm⟩
      · rw [h2]
        rcases min_choice ((σ ^ 3) x) ((σ ^ 4) x) with h3 | h3
        · exact ⟨3, by omega, h3.symm⟩
        · exact ⟨4, by omega, h3.symm⟩

private theorem cycleMin5_idem (σ : Equiv.Perm (Fin 5)) (x : Fin 5) :
    cycleMin5 σ (cycleMin5 σ x) = cycleMin5 σ x := by
  obtain ⟨j, _, hj⟩ := cycleMin5_mem_orbit σ x
  rw [← hj, cycleMin5_pow_eq, hj]

private noncomputable def cycleOrbitEquiv (σ : Equiv.Perm (Fin 5)) (k : Fin 5)
    (hk : cycleMin5 σ k = k) :
    Fin (cycleLen5 σ k) ≃ {x : Fin 5 // cycleMin5 σ x = k} :=
  Equiv.ofBijective
    (fun t ↦ ⟨(σ ^ t.1) k, (cycleMin5_pow_eq σ k t.1).trans hk⟩)
    ⟨fun a b hab ↦ by
      have hval : (σ ^ a.1) k = (σ ^ b.1) k := congrArg Subtype.val hab
      by_contra hne
      have hne_d : ∀ d : ℕ, 1 ≤ d → d < cycleLen5 σ k → (σ ^ d) k ≠ k := fun d hd1 hdlt ↦ by
        have hd5 : d ≤ 4 := by have := (cycleLen5_bounds σ k).2; omega
        unfold cycleLen5 at hdlt
        by_cases h1 : σ k = k
        · rw [ite_eq_left h1] at hdlt; omega
        · rw [ite_eq_right h1] at hdlt
          by_cases h2 : (σ ^ 2) k = k
          · rw [ite_eq_left h2] at hdlt
            have : d = 1 := by omega
            subst this; simpa using h1
          · rw [ite_eq_right h2] at hdlt
            by_cases h3 : (σ ^ 3) k = k
            · rw [ite_eq_left h3] at hdlt
              interval_cases d
              · simpa using h1
              · exact h2
            · rw [ite_eq_right h3] at hdlt
              by_cases h4 : (σ ^ 4) k = k
              · rw [ite_eq_left h4] at hdlt
                interval_cases d
                · simpa using h1
                · exact h2
                · exact h3
              · interval_cases d
                · simpa using h1
                · exact h2
                · exact h3
                · exact h4
      have hlt : ∀ u v : Fin (cycleLen5 σ k), u.1 < v.1 → (σ ^ u.1) k ≠ (σ ^ v.1) k := by
        intro u v huv heq
        have hfix : (σ ^ (v.1 - u.1)) k = k := (σ ^ u.1).injective <| by
          change ((σ ^ u.1) * (σ ^ (v.1 - u.1))) k = (σ ^ u.1) k
          rw [← pow_add, Nat.add_sub_cancel' huv.le]; exact heq.symm
        exact hne_d (v.1 - u.1) (by omega) (by omega) hfix
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hlt a b h hval
      · exact hlt b a h hval.symm,
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨j, hj5, hj⟩ := cycleMin5_mem_orbit σ x
      rw [hx] at hj
      have ⟨hr1, _⟩ := cycleLen5_bounds σ k
      set r := cycleLen5 σ k
      have hpow_back : (σ ^ (5 * r - j)) k = x := by
        apply (σ ^ j).injective
        change ((σ ^ j) * (σ ^ (5 * r - j))) k = (σ ^ j) x
        rw [← pow_add, Nat.add_sub_cancel' (by nlinarith), hj, perm_pow_mod_cycleLen5,
          Nat.mul_mod_left, pow_zero]; rfl
      refine ⟨⟨(5 * r - j) % r, Nat.mod_lt _ (by omega)⟩, Subtype.ext ?_⟩
      change (σ ^ ((5 * r - j) % r)) k = x
      rw [← perm_pow_mod_cycleLen5, hpow_back]⟩

private def matChain4 {R : Type*} [CommRing R] (B : ℕ → Matrix (Fin 4) (Fin 4) R) :
    ℕ → Matrix (Fin 4) (Fin 4) R
  | 0 => B 0
  | m + 1 => matChain4 B m * B (m + 1)

private theorem matChain4_apply {R : Type*} [CommRing R] (B : ℕ → Matrix (Fin 4) (Fin 4) R) :
    ∀ (m : ℕ) (a b : Fin 4),
      matChain4 B m a b =
        ∑ v : Fin m → Fin 4,
          ∏ t : Fin (m + 1), B t.1
            (if ht0 : t.1 = 0 then a else v ⟨t.1 - 1, by omega⟩)
            (if htm : t.1 = m then b else v ⟨t.1, by omega⟩)
  | 0, a, b => by
      simp [matChain4]
  | m + 1, a, b => by
      rw [matChain4, Matrix.mul_apply]
      have hih := fun c ↦ matChain4_apply B m a c
      simp_rw [hih, Finset.sum_mul]
      rw [Finset.sum_comm]
      let e : (Fin (m + 1) → Fin 4) ≃ (Fin m → Fin 4) × Fin 4 :=
        { toFun := fun v ↦ (fun j ↦ v ⟨j.1, by omega⟩, v ⟨m, by omega⟩)
          invFun := fun p t ↦ if ht : t.1 < m then p.1 ⟨t.1, ht⟩ else p.2
          left_inv := fun v ↦ funext fun t ↦ by
            by_cases ht : t.1 < m
            · simp [ht]
            · have htm : t = ⟨m, Nat.lt_succ_self m⟩ := by
                ext; simp only; have := t.2; omega
              simp [htm]
          right_inv := fun ⟨v, c⟩ ↦ Prod.ext
            (funext fun j ↦ by simp [j.2])
            (by simp) }
      rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e.symm _ _ fun p ↦ rfl]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_castSucc]
      dsimp only [e, Equiv.coe_fn_symm_mk]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [Fin.val_castSucc]
        have hlt : t.1 < m + 1 := t.2
        split_ifs <;> first | rfl | omega
      · simp

private theorem trace_matChain4 {R : Type*} [CommRing R] (B : ℕ → Matrix (Fin 4) (Fin 4) R)
    (m : ℕ) :
    (matChain4 B m).trace =
      ∑ w : Fin (m + 1) → Fin 4,
        ∏ t : Fin (m + 1), B t.1 (w t) (w ⟨(t.1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
  change ∑ a : Fin 4, matChain4 B m a a = _
  simp_rw [matChain4_apply]
  let e : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) :=
    { toFun := fun w ↦ (w ⟨0, by omega⟩, fun j ↦ w ⟨j.1 + 1, by omega⟩)
      invFun := fun p t ↦ if ht : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩
      left_inv := fun w ↦ funext fun t ↦ by
        by_cases ht : t.1 = 0
        · have ht0 : t = ⟨0, by omega⟩ := Fin.ext ht; simp [ht0]
        · have hsub : t.1 - 1 + 1 = t.1 := by omega
          simp [ht, hsub]
      right_inv := fun ⟨a, v⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e.symm _ _ fun p ↦ rfl]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_symm_mk]
  by_cases ht0 : t.1 = 0 <;> by_cases htm : t.1 = m
  · have hm0 : m = 0 := by omega
    subst hm0
    have ht' : t = ⟨0, by omega⟩ := Fin.ext ht0
    simp [ht']
  · have h0m : (0 : ℕ) ≠ m := by omega
    have h1m : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have ht' : t = ⟨0, by omega⟩ := Fin.ext ht0
    simp [ht', h0m, h1m]
  · simp [htm]
  · have hmod : (t.1 + 1) % (m + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [ht0, htm, hmod]

private theorem trace_cycleWord5 {R : Type*} [CommRing R]
    (A : Fin 5 → Matrix (Fin 4) (Fin 4) R) (σ : Equiv.Perm (Fin 5)) (k : Fin 5)
    (hk : cycleMin5 σ k = k) :
    (cycleWord5 σ A k).trace =
      ∑ f : {x : Fin 5 // cycleMin5 σ x = k} → Fin 4,
        ∏ x : {x : Fin 5 // cycleMin5 σ x = k},
          A x.1 (f x) (f ⟨σ x.1, (cycleMin5_apply_eq σ x.1).trans x.2⟩) := by
  set r := cycleLen5 σ k with hr_def
  have hr1 : 1 ≤ r := (cycleLen5_bounds σ k).1
  have hr5 : r ≤ 5 := (cycleLen5_bounds σ k).2
  have hword : cycleWord5 σ A k = matChain4 (fun t ↦ A ((σ ^ t) k)) (r - 1) := by
    unfold cycleWord5
    rw [← hr_def]
    interval_cases r <;> simp [matChain4]
  rw [hword, trace_matChain4]
  let eFin : Fin ((r - 1) + 1) ≃ {x : Fin 5 // cycleMin5 σ x = k} :=
    (finCongr (Nat.sub_add_cancel hr1)).trans (cycleOrbitEquiv σ k hk)
  let eFun : (Fin ((r - 1) + 1) → Fin 4) ≃ ({x : Fin 5 // cycleMin5 σ x = k} → Fin 4) :=
    Equiv.arrowCongr eFin (Equiv.refl (Fin 4))
  refine Fintype.sum_equiv eFun _ _ fun w ↦ ?_
  refine Fintype.prod_equiv eFin _ _ fun t ↦ ?_
  have h1 : ∀ u : Fin ((r - 1) + 1), (eFin u).1 = (σ ^ u.1) k := fun u ↦ by
    simp only [eFin, cycleOrbitEquiv, Equiv.trans_apply, finCongr_apply]
    rfl
  have h2 : ∀ u : Fin ((r - 1) + 1), eFun w (eFin u) = w u := fun u ↦ by
    simp [eFun]
  have hnext : ⟨σ (eFin t).1, (cycleMin5_apply_eq σ (eFin t).1).trans (eFin t).2⟩ =
      eFin ⟨(t.1 + 1) % ((r - 1) + 1), Nat.mod_lt _ (by omega)⟩ := by
    apply Subtype.ext
    change σ (eFin t).1 = (eFin ⟨(t.1 + 1) % ((r - 1) + 1), _⟩).1
    rw [h1 t, h1]
    simp only
    have hmod_r : (t.1 + 1) % (r - 1 + 1) = (t.1 + 1) % cycleLen5 σ k := by
      congr 1; omega
    rw [hmod_r, ← perm_pow_mod_cycleLen5, pow_succ']; rfl
  rw [hnext, h2 t, h2, h1 t]

private theorem taylorPermProd5_matrixTrace {R : Type*} [CommRing R]
    (A : Fin 5 → Matrix (Fin 4) (Fin 4) R) (σ : Equiv.Perm (Fin 5)) :
    taylorPermProd5 Matrix.trace σ A =
      ∑ i : Fin 5 → Fin 4, ∏ x : Fin 5, A x (i x) (i (σ x)) := by
  unfold taylorPermProd5
  let M := {k : Fin 5 // cycleMin5 σ k = k}
  have hprod_sub :
      (∏ k : Fin 5, if cycleMin5 σ k = k then (cycleWord5 σ A k).trace else 1) =
        ∏ k : M, (cycleWord5 σ A k.1).trace := by
    rw [← Finset.prod_filter (p := fun k : Fin 5 ↦ cycleMin5 σ k = k)]
    exact Finset.prod_subtype (p := fun k : Fin 5 ↦ cycleMin5 σ k = k)
      (Finset.univ.filter fun k : Fin 5 ↦ cycleMin5 σ k = k)
      (fun x ↦ by simp) (fun k : Fin 5 ↦ (cycleWord5 σ A k).trace)
  rw [hprod_sub]
  simp_rw [fun k : M ↦ trace_cycleWord5 A σ k.1 k.2]
  rw [Fintype.prod_sum]
  let ePart : (Fin 5 → Fin 4) ≃ ((k : M) → ({x : Fin 5 // cycleMin5 σ x = k.1} → Fin 4)) :=
    { toFun := fun i k x ↦ i x.1
      invFun := fun F x ↦ F ⟨cycleMin5 σ x, cycleMin5_idem σ x⟩ ⟨x, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun F ↦ funext fun k ↦ funext fun x ↦ by
        have hcongr : ∀ {k₁ k₂ : M} (hk : k₁ = k₂)
            (x₁ : {y : Fin 5 // cycleMin5 σ y = k₁.1})
            (x₂ : {y : Fin 5 // cycleMin5 σ y = k₂.1}),
            x₁.1 = x₂.1 → F k₁ x₁ = F k₂ x₂ := by
          rintro k₁ _ rfl ⟨y, hy1⟩ ⟨_, hy2⟩ rfl; rfl
        exact hcongr (Subtype.ext x.2) ⟨x.1, rfl⟩ x rfl }
  refine (Fintype.sum_equiv ePart _ _ fun i ↦ ?_).symm
  let eSig : (Σ k : M, {x : Fin 5 // cycleMin5 σ x = k.1}) ≃ Fin 5 :=
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨⟨cycleMin5 σ x, cycleMin5_idem σ x⟩, ⟨x, rfl⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨x, hx⟩⟩ ↦ by
        dsimp only at hx ⊢
        cases hx
        rfl
      right_inv := fun _ ↦ rfl }
  refine (Fintype.prod_equiv eSig _ _ (fun p ↦ rfl)).symm.trans ?_
  rw [Fintype.prod_sigma]
  rfl

/-- **Taylor's degree-4 pseudocharacter identity on `4 × 4` matrices**: for every commutative ring
`R` and every 5-tuple of `4 × 4` matrices `A : Fin 5 → Matrix (Fin 4) (Fin 4) R`,
`taylorPseudoChar5 Matrix.trace A = 0` (by pigeonhole `4 < 5` and sign-reversing swap involution
on `S₅`). -/
theorem taylorPseudoChar5_matrixTrace_eq_zero {R : Type*} [CommRing R]
    (A : Fin 5 → Matrix (Fin 4) (Fin 4) R) :
    taylorPseudoChar5 Matrix.trace A = 0 := by
  unfold taylorPseudoChar5
  simp_rw [taylorPermProd5_matrixTrace, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hlt : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by simp
  obtain ⟨a, b, hab, hiab⟩ := Fintype.exists_ne_map_eq_of_card_lt i hlt
  refine Finset.sum_involution (fun σ _ ↦ Equiv.swap a b * σ) ?_ ?_ ?_ ?_
  · intro σ _
    have hprod : (∏ x : Fin 5, A x (i x) (i ((Equiv.swap a b * σ) x))) =
        ∏ x : Fin 5, A x (i x) (i (σ x)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      change A x (i x) (i (Equiv.swap a b (σ x))) = A x (i x) (i (σ x))
      by_cases h1 : σ x = a
      · rw [h1, Equiv.swap_apply_left, hiab]
      · by_cases h2 : σ x = b
        · rw [h2, Equiv.swap_apply_right, hiab]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hprod, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, neg_smul, add_neg_cancel]
  · intro σ _ _ heq
    have hsw : Equiv.swap a b = 1 := mul_right_cancel (heq.trans (one_mul σ).symm)
    exact hab (by simpa using (Equiv.congr_fun hsw a).symm)
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

end TaylorDegree4Identity

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
