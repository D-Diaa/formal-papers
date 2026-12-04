/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Killing

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-!
# Restricted Lie Algebras and $p$-Mappings

This module develops the foundational theory of $p$-mappings and restricted Lie algebras over
fields of prime characteristic $p$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Jacobson (*Lie Algebras*, Chapter V, §7) and Strade--Farnsteiner
(*Modular Lie Algebras and Their Representations*, Chapter 2):

1. **Associative commutator identities in prime characteristic**:
   the binomial expansion of iterated adjoint operators
   `(ad R A x ^ m) y = ∑ i ∈ range (m + 1), (-1) ^ (m - i) * m.choose i • (x ^ i * y * x ^ (m - i))`
   (`LieAlgebra.ad_pow_apply_eq_sum`), the Frobenius-adjoint identity
   `(ad R A x) ^ p = ad R A (x ^ p)` (`LieAlgebra.ad_pow_prime_eq`), and Jacobson's commutator
   formula for `(a + b) ^ p` in an associative algebra (`LieAlgebra.jacobsonCoeff`,
   `LieAlgebra.add_pow_prime_eq_add_sum_jacobsonCoeff`,
   `LieAlgebra.ad_X_mul_add_pow_pred_eq_sum_jacobsonCoeff`).
2. **General Lie-algebra Jacobson polynomials**:
   extraction of the Jacobson coefficients `LieAlgebra.lieJacobsonCoeff p F L a b i : L` inside
   `F[X] ⊗[F] L`, their naturality under Lie algebra homomorphisms, and agreement with
   `LieAlgebra.jacobsonCoeff` on associative algebras
   (`LieAlgebra.lieJacobsonCoeff_ofAssociative_eq`).
3. **$p$-mappings and restricted Lie algebras**:
   the predicate `LieAlgebra.IsPMap` and typeclass `LieAlgebra.RestrictedLieAlgebra`,
   $p$-semilinear maps (`LieAlgebra.IsPSemilinear`), the canonical $p$-th power mapping on any
   associative algebra (`LieAlgebra.isPMap_pow_of_associative`), centerless uniqueness of
   $p$-mappings (`LieAlgebra.isPMap_subsingleton_of_center_eq_bot`), and Jacobson's existence and
   uniqueness theorem for finite-dimensional Lie algebras with non-degenerate Killing form
   (`LieAlgebra.existsUnique_isPMap_of_isKilling`).

## Main definitions

* `LieAlgebra.jacobsonCoeff`: `i`-th Jacobson commutator coefficient in an associative ring.
* `LieAlgebra.polyCoeffLinear`: `F`-linear extraction of the `k`-th coefficient from `F[X] ⊗[F] L`.
* `LieAlgebra.lieJacobsonCoeff`: `i`-th Jacobson polynomial coefficient in a general Lie algebra.
* `LieAlgebra.IsPMap`, `LieAlgebra.IsPSemilinear`: $p$-mapping and $p$-semilinearity predicates.
* `LieAlgebra.RestrictedLieAlgebra`: typeclass equipping a Lie algebra with a $p$-mapping.

## Main results

* `LieAlgebra.ad_pow_apply_eq_sum`, `LieAlgebra.ad_pow_prime_eq`: binomial expansion of
  `(ad R A x) ^ m` and Frobenius identity `(ad R A x) ^ p = ad R A (x ^ p)`.
* `LieAlgebra.add_pow_prime_eq_add_sum_jacobsonCoeff`,
  `LieAlgebra.ad_X_mul_add_pow_pred_eq_sum_jacobsonCoeff`: Jacobson's commutator expansion for
  `(a + b) ^ p` and its derivative identity in `A[X]`.
* `LieAlgebra.map_lieJacobsonCoeff`, `LieAlgebra.lieJacobsonCoeff_ofAssociative_eq`: naturality
  and agreement with `LieAlgebra.jacobsonCoeff` on associative algebras.
* `LieAlgebra.isPMap_pow_of_associative`, `LieAlgebra.isPMap_subsingleton_of_center_eq_bot`:
  associative $p$-mapping and uniqueness when the center is trivial.
* `LieAlgebra.derivation_pow_prime_isDerivation`, `LieAlgebra.existsUnique_isPMap_of_isKilling`:
  $p$-th iterates of derivations and Jacobson's theorem for non-degenerate Killing forms.

## References

* N. Jacobson, *Lie Algebras*, Interscience Tracts in Pure and Applied Mathematics, No. 10,
  Interscience Publishers, New York--London, 1962 (reprinted Dover, 1979), Chapter V, §7,
  ISBN 0-486-63832-4.
* H. Strade and R. Farnsteiner, *Modular Lie Algebras and Their Representations*, Monographs and
  Textbooks in Pure and Applied Mathematics, Vol. 116, Marcel Dekker, New York, 1988, Chapter 2,
  ISBN 0-8247-7594-5.

## Tags

Lie algebra, restricted Lie algebra, p-mapping, Jacobson polynomial, Killing form
-/

public section

namespace LieAlgebra

open Polynomial TensorProduct
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma prime_choose_succ_cast_eq_zero {p : ℕ} (hp : p.Prime)
    (R : Type*) [Semiring R] [CharP R p] {i : ℕ} (hi : i < p - 1) :
    (p.choose (i + 1) : R) = 0 := by
  have hpos := hp.pos
  have hdvd : p ∣ p.choose (i + 1) := hp.dvd_choose_self (by omega) (by omega)
  obtain ⟨k, hk⟩ := hdvd
  simp [hk, CharP.cast_eq_zero]

private lemma sum_range_pred_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    (p : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.range (p - 1), f (k + 1)) = ∑ i ∈ Finset.Icc 1 (p - 1), f i := by
  rw [Finset.range_eq_Ico]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨i - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
  · intro _ _
    rfl

section AssociativeAdjoint

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- Binomial expansion of the `m`-th iterate of `ad R A x` in an associative `R`-algebra `A`:
`(ad x)^m (y) = ∑ i = 0..m, (-1)^(m - i) * choose(m, i) • (x^i * y * x^(m - i))`. -/
theorem ad_pow_apply_eq_sum (x y : A) (m : ℕ) :
    ((ad R A x) ^ m) y =
      ∑ i ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - i) * (m.choose i : R)) • (x ^ i * y * x ^ (m - i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hsum :
        (∑ i ∈ Finset.range (m + 1),
          ad R A x (((-1 : R) ^ (m - i) * (m.choose i : R)) • (x ^ i * y * x ^ (m - i)))) =
        (∑ i ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - i) * (m.choose i : R)) • (x ^ (i + 1) * y * x ^ (m - i))) +
        (∑ i ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m + 1 - i) * (m.choose i : R)) • (x ^ i * y * x ^ (m + 1 - i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_smul, ad_apply, Ring.lie_def]
      have h1 : x * (x ^ i * y * x ^ (m - i)) = x ^ (i + 1) * y * x ^ (m - i) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      have h2 : x ^ i * y * x ^ (m - i) * x = x ^ i * y * x ^ (m + 1 - i) := by
        rw [mul_assoc (x ^ i * y), ← pow_succ, ← hsub]
      rw [h1, h2, hsub]
      simp only [smul_add, smul_neg, sub_eq_add_neg, pow_succ, mul_neg, mul_one, neg_mul, neg_smul]
    rw [hsum, Finset.sum_range_succ,
      Finset.sum_range_succ'
        (fun i ↦ ((-1 : R) ^ (m + 1 - i) * (m.choose i : R)) • (x ^ i * y * x ^ (m + 1 - i))),
      Finset.sum_range_succ (n := m + 1),
      Finset.sum_range_succ'
        (fun i ↦ ((-1 : R) ^ (m + 1 - i) * ((m + 1).choose i : R)) •
          (x ^ i * y * x ^ (m + 1 - i)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, one_mul,
      Nat.choose_self, Nat.sub_self, one_smul]
    have hgroup (a b c d : A) : (a + b) + (c + d) = (a + c) + d + b := by abel
    rw [hgroup]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : m + 1 - (i + 1) = m - i := by omega
    rw [hsub, Nat.choose_succ_succ, Nat.cast_add, mul_add, add_smul, add_comm]

/-- In prime characteristic `p`, the `p`-th power of the adjoint operator `ad R A x` equals
`ad R A (x ^ p)` for every element `x` of an associative `R`-algebra `A`. -/
theorem ad_pow_prime_eq (p : ℕ) [Fact p.Prime] [CharP R p] (x : A) :
    (ad R A x) ^ p = ad R A (x ^ p) := by
  have hp : p.Prime := Fact.out
  ext y
  rw [ad_pow_apply_eq_sum, ad_apply, Ring.lie_def]
  rw [Finset.sum_range_succ]
  have hp_succ : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  conv_lhs =>
    arg 1
    rw [hp_succ]
  rw [Finset.sum_range_succ']
  have hmid :
      (∑ i ∈ Finset.range (p - 1),
        ((-1 : R) ^ ((p - 1 + 1) - (i + 1)) * ((p - 1 + 1).choose (i + 1) : R)) •
          (x ^ (i + 1) * y * x ^ ((p - 1 + 1) - (i + 1)))) = 0 := by
    rw [← hp_succ]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [prime_choose_succ_cast_eq_zero hp R (Finset.mem_range.mp hi), mul_zero, zero_smul]
  rw [hmid]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, one_mul,
    Nat.choose_self, Nat.sub_self, one_smul]
  rw [← hp_succ]
  have hneg : (-1 : R) ^ p = -1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · simp [CharTwo.neg_eq]
    · exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
  rw [hneg, neg_one_smul, zero_add, add_comm, ← sub_eq_add_neg]

end AssociativeAdjoint

section JacobsonAssociative

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- The `i`-th Jacobson commutator polynomial `s_i(a, b)` in an associative ring `A`, defined as
the coefficient of `X ^ i` in `(C a * X + C b) ^ p ∈ A[X]`. -/
@[expose] noncomputable def jacobsonCoeff (p : ℕ) (a b : A) (i : ℕ) : A :=
  ((C a * X + C b) ^ p).coeff i

lemma jacobsonCoeff_def (p : ℕ) (a b : A) (i : ℕ) :
    jacobsonCoeff p a b i = ((C a * X + C b) ^ p).coeff i :=
  rfl

private lemma natDegree_C_mul_X_add_C_le_one (a b : A) :
    (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  refine max_le ?_ (by simp)
  exact (natDegree_mul_le).trans (by simp [natDegree_X_le])

private lemma poly_expand_X_mul_add_pow (a b : A) (p : ℕ) :
    (C a * X + C b) ^ p =
      ∑ i ∈ Finset.range (p + 1), monomial i (((C a * X + C b) ^ p).coeff i) := by
  have hdeg : ((C a * X + C b) ^ p).natDegree ≤ p := by
    calc
      ((C a * X + C b) ^ p).natDegree ≤ p * (C a * X + C b).natDegree :=
        natDegree_pow_le
      _ ≤ p * 1 := Nat.mul_le_mul_left p (natDegree_C_mul_X_add_C_le_one a b)
      _ = p := mul_one p
  have hsub : ((C a * X + C b) ^ p).support ⊆ Finset.range (p + 1) := by
    intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ ((C a * X + C b) ^ p).natDegree := le_natDegree_of_mem_supp _ hi
    exact Nat.lt_succ_of_le (hle.trans hdeg)
  exact (sum_monomial_eq ((C a * X + C b) ^ p)).symm.trans
    (Finset.sum_subset hsub fun i _ hi ↦ by
      rw [mem_support_iff, not_not] at hi
      simp [hi])

private lemma coeff_X_mul_add_pow_zero (a b : A) (p : ℕ) :
    ((C a * X + C b) ^ p).coeff 0 = b ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, mul_add, coeff_add, ← mul_assoc, coeff_mul_X_zero, zero_add, coeff_mul_C,
      ih, pow_succ]

private lemma coeff_X_mul_add_pow_self (a b : A) (p : ℕ) :
    ((C a * X + C b) ^ p).coeff p = a ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, mul_add, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul_C]
    have hgt : ((C a * X + C b) ^ p).coeff (p + 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      calc
        ((C a * X + C b) ^ p).natDegree ≤ p * (C a * X + C b).natDegree :=
          natDegree_pow_le
        _ ≤ p * 1 := Nat.mul_le_mul_left p (natDegree_C_mul_X_add_C_le_one a b)
        _ < p + 1 := by omega
    rw [ih, hgt, zero_mul, add_zero, pow_succ]

/-- Expansion of `(a + b) ^ p` in an associative ring `A` in terms of the Jacobson coefficients
`jacobsonCoeff p a b i` (`1 ≤ i ≤ p - 1`). -/
theorem add_pow_prime_eq_add_sum_jacobsonCoeff (p : ℕ) [Fact p.Prime] (a b : A) :
    (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonCoeff p a b i := by
  have hp : p.Prime := Fact.out
  have hpoly := poly_expand_X_mul_add_pow a b p
  have hevalC (q : A[X]) (c : A) :
      eval₂ (RingHom.id A) (1 : A) (q * C c) = eval₂ (RingHom.id A) (1 : A) q * c := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [add_mul, eval₂_add, hp₁, hp₂]
    | monomial n d => simp [monomial_mul_C, eval₂_monomial]
  have heval1 (q : A[X]) :
      eval₂ (RingHom.id A) (1 : A) (q * (C a * X + C b)) =
        eval₂ (RingHom.id A) (1 : A) q * (a + b) := by
    rw [mul_add, eval₂_add, ← mul_assoc, eval₂_mul_X, hevalC, hevalC]
    simp only [mul_one, mul_add]
  have hlhs (n : ℕ) : eval₂ (RingHom.id A) (1 : A) ((C a * X + C b) ^ n) = (a + b) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, heval1, ih, pow_succ]
  have hrhs (s : Finset ℕ) (g : ℕ → A[X]) :
      eval₂ (RingHom.id A) (1 : A) (∑ i ∈ s, g i) =
        ∑ i ∈ s, eval₂ (RingHom.id A) (1 : A) (g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, eval₂_add, ih]
  have heval := congrArg (eval₂ (RingHom.id A) (1 : A)) hpoly
  rw [hlhs, hrhs] at heval
  simp only [eval₂_monomial, RingHom.id_apply, one_pow, mul_one] at heval
  rw [heval, Finset.sum_range_succ]
  have hp_succ : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  conv_lhs =>
    arg 1
    rw [hp_succ]
  rw [Finset.sum_range_succ', coeff_X_mul_add_pow_zero, coeff_X_mul_add_pow_self, ← hp_succ]
  have hIcc := sum_range_pred_succ_eq_sum_Icc p (fun i ↦ ((C a * X + C b) ^ p).coeff i)
  rw [hIcc]
  change (∑ i ∈ Finset.Icc 1 (p - 1), jacobsonCoeff p a b i) + b ^ p + a ^ p = _
  abel

private lemma derivative_X_mul_add_pow (a b : A) (n : ℕ) :
    derivative ((C a * X + C b) ^ n) =
      ∑ i ∈ Finset.range n, (C a * X + C b) ^ i * C a * (C a * X + C b) ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', derivative_mul, ih]
    have hd : derivative (C a * X + C b) = C a := by
      simp [derivative_add, derivative_mul]
    rw [hd, Finset.mul_sum]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1),
          (C a * X + C b) ^ i * C a * (C a * X + C b) ^ (n + 1 - 1 - i)) =
        C a * (C a * X + C b) ^ n +
          ∑ i ∈ Finset.range n,
            (C a * X + C b) ^ (i + 1) * C a * (C a * X + C b) ^ (n - 1 - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : n - (i + 1) = n - 1 - i := by omega
      rw [hsub]
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (C a * X + C b) * ((C a * X + C b) ^ i * C a * (C a * X + C b) ^ (n - 1 - i))
          = ((C a * X + C b) * (C a * X + C b) ^ i) * C a * (C a * X + C b) ^ (n - 1 - i) := by
            simp only [mul_assoc]
      _ = (C a * X + C b) ^ (i + 1) * C a * (C a * X + C b) ^ (n - 1 - i) := by
            rw [← pow_succ']

private lemma choose_pred_identity (m i : ℕ) (hi : i < m) :
    (i + 1) * m.choose (i + 1) = (m - i) * m.choose i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      simp [Nat.choose_one_right]
    | succ i =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with hm | h_lt
      · subst hm
        simp [Nat.choose_self]
      · rw [Nat.choose_succ_succ, mul_add]
        have h1 := ih (i + 1) h_lt
        have h2 := ih i (by omega)
        have hsub : m + 1 - (i + 1) = m - i := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
        have h3 : (i + 1 + 1) * m.choose (i + 1) = (i + 1) * m.choose (i + 1) + m.choose (i + 1) :=
          by ring
        have h4 :
            (m - i) * m.choose (i + 1) = (m - (i + 1)) * m.choose (i + 1) + m.choose (i + 1) := by
          have hm : m - i = (m - (i + 1)) + 1 := by omega
          rw [hm]
          ring
        linarith

private lemma neg_one_pow_mul_choose_pred_prime (p : ℕ) [Fact p.Prime] [CharP R p]
    {i : ℕ} (hi : i < p) :
    ((-1 : R) ^ (p - 1 - i) * ((p - 1).choose i : R)) = 1 := by
  have hp : p.Prime := Fact.out
  induction i with
  | zero =>
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases hp.eq_two_or_odd with rfl | hodd
    · simp [CharTwo.neg_eq]
    · have heven : Even (p - 1) := Nat.Prime.even_sub_one hp (by omega)
      exact heven.neg_one_pow
  | succ i ih =>
    have hih := ih (by omega)
    have hchoose := choose_pred_identity (p - 1) i (by omega)
    have hcast := congrArg (fun n : ℕ ↦ (n : R)) hchoose
    simp only [Nat.cast_mul] at hcast
    have hp_cast : ((p - 1 - i : ℕ) : R) = -((i + 1 : ℕ) : R) := by
      have hsum : (p - 1 - i) + (i + 1) = p := by omega
      have hsum' := congrArg (fun n : ℕ ↦ (n : R)) hsum
      rw [Nat.cast_add, CharP.cast_eq_zero R p] at hsum'
      exact eq_neg_of_add_eq_zero_left hsum'
    rw [hp_cast] at hcast
    have hsub : p - 1 - i = (p - 1 - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one, neg_mul] at hih
    have hmul :
        ((i + 1 : ℕ) : R) * ((-1 : R) ^ (p - 1 - (i + 1)) * ((p - 1).choose (i + 1) : R)) =
          ((i + 1 : ℕ) : R) * 1 := by
      calc
        ((i + 1 : ℕ) : R) * ((-1 : R) ^ (p - 1 - (i + 1)) * ((p - 1).choose (i + 1) : R))
            = (-1 : R) ^ (p - 1 - (i + 1)) * (((i + 1 : ℕ) : R) * ((p - 1).choose (i + 1) : R)) :=
              by ring
        _ = (-1 : R) ^ (p - 1 - (i + 1)) * (-((i + 1 : ℕ) : R) * ((p - 1).choose i : R)) := by
              rw [hcast]
        _ = ((i + 1 : ℕ) : R) * (-((-1 : R) ^ (p - 1 - (i + 1)) * ((p - 1).choose i : R))) := by
              ring
        _ = ((i + 1 : ℕ) : R) * 1 := by rw [hih]
    have hnotdvd : ¬ p ∣ (i + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hi
    have hunit : IsUnit ((i + 1 : ℕ) : ZMod p) := by
      rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact hnotdvd
    have hunitR : IsUnit ((i + 1 : ℕ) : R) := by
      simpa using hunit.map (ZMod.castHom (dvd_refl p) R)
    exact hunitR.mul_left_cancel hmul

/-- **Jacobson's commutator identity** in prime characteristic `p`:
`(ad (a * X + b))^(p - 1) (a) = ∑ i = 1..p - 1, (i • s_i(a, b)) * X^(i - 1)` in `A[X]`. -/
theorem ad_X_mul_add_pow_pred_eq_sum_jacobsonCoeff
    (p : ℕ) [Fact p.Prime] [CharP R p] (a b : A) :
    ((ad R A[X] (C a * X + C b)) ^ (p - 1)) (C a) =
      ∑ i ∈ Finset.Icc 1 (p - 1), monomial (i - 1) ((i : R) • jacobsonCoeff p a b i) := by
  have hp : p.Prime := Fact.out
  have h1 :
      ((ad R A[X] (C a * X + C b)) ^ (p - 1)) (C a) =
        derivative ((C a * X + C b) ^ p) := by
    rw [ad_pow_apply_eq_sum, derivative_X_mul_add_pow]
    have h_succ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [h_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < p := Finset.mem_range.mp hi
    rw [neg_one_pow_mul_choose_pred_prime p hi', one_smul]
  rw [h1, poly_expand_X_mul_add_pow a b p, map_sum]
  rw [Finset.sum_range_succ]
  have hp_succ : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  conv_lhs =>
    arg 1
    rw [hp_succ]
  rw [Finset.sum_range_succ']
  simp only [monomial_zero_left, derivative_C, derivative_monomial, add_zero]
  have hp_zero : (p : A) = 0 := by
    rw [← map_natCast (algebraMap R A) p, CharP.cast_eq_zero R p, map_zero]
  rw [hp_zero, mul_zero, monomial_zero_right, add_zero, ← hp_succ]
  have hIcc := sum_range_pred_succ_eq_sum_Icc p
    (fun i ↦ monomial (i - 1) (((C a * X + C b) ^ p).coeff i * (i : A)))
  rw [hIcc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [jacobsonCoeff_def, Algebra.smul_def, Algebra.commutes]
  rw [map_natCast (algebraMap R A)]

end JacobsonAssociative

section GeneralLie

universe u v

/-- The `F`-linear map extracting the `k`-th polynomial coefficient from `F[X] ⊗[F] L`. -/
@[expose] noncomputable def polyCoeffLinear (F : Type u) (L : Type v) [Field F] [AddCommGroup L]
    [Module F L] (k : ℕ) : F[X] ⊗[F] L →ₗ[F] L :=
  (TensorProduct.lid F L).toLinearMap ∘ₗ LinearMap.rTensor L (Polynomial.lcoeff F k)

@[simp]
lemma polyCoeffLinear_tmul {F : Type u} {L : Type v} [Field F] [AddCommGroup L] [Module F L]
    (k : ℕ) (q : F[X]) (x : L) :
    polyCoeffLinear F L k (q ⊗ₜ[F] x) = q.coeff k • x := by
  simp [polyCoeffLinear]

/-- The `i`-th Jacobson polynomial coefficient `s_i(a, b) ∈ L` for a Lie algebra `L` over a field
`F` of prime characteristic `p`, defined via `(ad (X ⊗ a + 1 ⊗ b))^(p - 1) (1 ⊗ a)` in
`F[X] ⊗[F] L`. -/
@[expose] noncomputable def lieJacobsonCoeff (p : ℕ) (F : Type u) (L : Type v) [Field F]
    [LieRing L] [LieAlgebra F L] (a b : L) (i : ℕ) : L :=
  (i : F)⁻¹ •
    polyCoeffLinear F L (i - 1)
      (((ad F (F[X] ⊗[F] L) (X ⊗ₜ[F] a + (1 : F[X]) ⊗ₜ[F] b)) ^ (p - 1)) ((1 : F[X]) ⊗ₜ[F] a))

lemma lieJacobsonCoeff_def (p : ℕ) (F : Type u) (L : Type v) [Field F]
    [LieRing L] [LieAlgebra F L] (a b : L) (i : ℕ) :
    lieJacobsonCoeff p F L a b i =
      (i : F)⁻¹ •
        polyCoeffLinear F L (i - 1)
          (((ad F (F[X] ⊗[F] L) (X ⊗ₜ[F] a + (1 : F[X]) ⊗ₜ[F] b)) ^ (p - 1))
            ((1 : F[X]) ⊗ₜ[F] a)) :=
  rfl

/-- Any Lie algebra homomorphism `φ : L →ₗ⁅F⁆ L'` preserves the Jacobson coefficients
`s_i(a, b)`. -/
theorem map_lieJacobsonCoeff {p : ℕ} {F : Type u} {L L' : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] [LieRing L'] [LieAlgebra F L']
    (φ : L →ₗ⁅F⁆ L') (a b : L) (i : ℕ) :
    φ (lieJacobsonCoeff p F L a b i) = lieJacobsonCoeff p F L' (φ a) (φ b) i := by
  let ψ : F[X] ⊗[F] L →ₗ⁅F⁆ F[X] ⊗[F] L' :=
    { TensorProduct.map LinearMap.id φ.toLinearMap with
      map_lie' := by
        intro x y
        induction x using TensorProduct.inductionOn with
        | tmul r u =>
          induction y using TensorProduct.inductionOn with
          | tmul s v => simp
          | add y₁ y₂ hy₁ hy₂ =>
            simp only [LinearMap.toFun_eq_coe] at hy₁ hy₂ ⊢
            rw [lie_add, map_add, hy₁, hy₂, map_add, lie_add]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [LinearMap.toFun_eq_coe] at hx₁ hx₂ ⊢
          rw [add_lie, map_add, hx₁, hx₂, map_add, add_lie] }
  have hψ_tmul (q : F[X]) (x : L) : ψ (q ⊗ₜ[F] x) = q ⊗ₜ[F] φ x := rfl
  have had_comm (z : F[X] ⊗[F] L) (n : ℕ) (w : F[X] ⊗[F] L) :
      ψ (((ad F (F[X] ⊗[F] L) z) ^ n) w) = ((ad F (F[X] ⊗[F] L') (ψ z)) ^ n) (ψ w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply, LieHom.map_lie, ih,
        pow_succ', mul_apply_eq_comp, ad_apply]
  have hcoeff_comm (k : ℕ) (w : F[X] ⊗[F] L) :
      φ (polyCoeffLinear F L k w) = polyCoeffLinear F L' k (ψ w) := by
    induction w using TensorProduct.inductionOn with
    | tmul r u => simp [hψ_tmul]
    | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
  rw [lieJacobsonCoeff_def, lieJacobsonCoeff_def, map_smul, hcoeff_comm, had_comm]
  simp [hψ_tmul]

/-- For an associative `F`-algebra `A`, `lieJacobsonCoeff p F A a b i` agrees with
`jacobsonCoeff p a b i` for all `1 ≤ i ≤ p - 1`. -/
theorem lieJacobsonCoeff_ofAssociative_eq {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [CharP F p]
    {A : Type*} [Ring A] [Algebra F A] (a b : A) {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    lieJacobsonCoeff p F A a b i = jacobsonCoeff p a b i := by
  let fC : A →ₐ[F] A[X] :=
    { toRingHom := Polynomial.C
      commutes' := fun _ ↦ rfl }
  have hfC (x : A) : fC x = C x := rfl
  have hcomm : ∀ (q : F[X]) (x : A),
      Commute (Polynomial.mapAlgHom (Algebra.ofId F A) q) (fC x) := by
    intro q x
    ext n
    simp [hfC, Polynomial.coeff_map, Algebra.commutes]
  have hcomm' (q : F[X]) (x : A) :
      Polynomial.mapAlgHom (Algebra.ofId F A) q * C x =
        C x * Polynomial.mapAlgHom (Algebra.ofId F A) q :=
    (hcomm q x).eq
  let Φ : F[X] ⊗[F] A →ₐ[F] A[X] :=
    Algebra.TensorProduct.lift (Polynomial.mapAlgHom (Algebra.ofId F A)) fC hcomm
  have hΦ_tmul (q : F[X]) (x : A) :
      Φ (q ⊗ₜ[F] x) = Polynomial.mapAlgHom (Algebra.ofId F A) q * C x := by
    simp [Φ, hfC]
  have hΦ_X (x : A) : Φ (X ⊗ₜ[F] x) = C x * X := by
    simp [Φ, hfC]
  have hΦ_one (x : A) : Φ ((1 : F[X]) ⊗ₜ[F] x) = C x := by
    simp [Φ, hfC]
  have hΦ_coeff (k : ℕ) (w : F[X] ⊗[F] A) :
      (Φ w).coeff k = polyCoeffLinear F A k w := by
    induction w using TensorProduct.inductionOn with
    | tmul q x =>
      simp [Φ, hfC, Polynomial.coeff_map, Algebra.smul_def]
    | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
  have hΦ_lie (x y : F[X] ⊗[F] A) : Φ ⁅x, y⁆ = ⁅Φ x, Φ y⁆ := by
    induction x using TensorProduct.inductionOn with
    | tmul q u =>
      induction y using TensorProduct.inductionOn with
      | tmul r v =>
        change Φ ((q * r) ⊗ₜ[F] (u * v - v * u)) = Φ (q ⊗ₜ[F] u) * Φ (r ⊗ₜ[F] v) -
          Φ (r ⊗ₜ[F] v) * Φ (q ⊗ₜ[F] u)
        rw [hΦ_tmul, hΦ_tmul, hΦ_tmul, map_mul, map_sub, map_mul C, map_mul C]
        have hqr : Polynomial.mapAlgHom (Algebra.ofId F A) q *
            Polynomial.mapAlgHom (Algebra.ofId F A) r =
            Polynomial.mapAlgHom (Algebra.ofId F A) r *
            Polynomial.mapAlgHom (Algebra.ofId F A) q :=
          (Commute.map (Commute.all q r) _).eq
        calc
          Polynomial.mapAlgHom (Algebra.ofId F A) q *
              Polynomial.mapAlgHom (Algebra.ofId F A) r * (C u * C v - C v * C u)
              = Polynomial.mapAlgHom (Algebra.ofId F A) q *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) r * C u) * C v -
                (Polynomial.mapAlgHom (Algebra.ofId F A) q *
                  Polynomial.mapAlgHom (Algebra.ofId F A) r) * (C v * C u) := by
                noncomm_ring
          _ = Polynomial.mapAlgHom (Algebra.ofId F A) q *
                  (C u * Polynomial.mapAlgHom (Algebra.ofId F A) r) * C v -
                (Polynomial.mapAlgHom (Algebra.ofId F A) r *
                  Polynomial.mapAlgHom (Algebra.ofId F A) q) * (C v * C u) := by
                rw [hcomm' r u, hqr]
          _ = Polynomial.mapAlgHom (Algebra.ofId F A) q * C u *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) r * C v) -
                Polynomial.mapAlgHom (Algebra.ofId F A) r *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) q * C v) * C u := by
                simp only [mul_assoc]
          _ = Polynomial.mapAlgHom (Algebra.ofId F A) q * C u *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) r * C v) -
                Polynomial.mapAlgHom (Algebra.ofId F A) r *
                  (C v * Polynomial.mapAlgHom (Algebra.ofId F A) q) * C u := by
                rw [hcomm' q v]
          _ = Polynomial.mapAlgHom (Algebra.ofId F A) q * C u *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) r * C v) -
                Polynomial.mapAlgHom (Algebra.ofId F A) r * C v *
                  (Polynomial.mapAlgHom (Algebra.ofId F A) q * C u) := by
                simp only [mul_assoc]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [lie_add (q ⊗ₜ[F] u) y₁ y₂, map_add, hy₁, hy₂, map_add, lie_add]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_lie x₁ x₂ y, map_add, hx₁, hx₂, map_add, add_lie]
  have hΦ_ad (z : F[X] ⊗[F] A) (n : ℕ) (w : F[X] ⊗[F] A) :
      Φ (((ad F (F[X] ⊗[F] A) z) ^ n) w) = ((ad F A[X] (Φ z)) ^ n) (Φ w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply, hΦ_lie, ih,
        pow_succ', mul_apply_eq_comp, ad_apply]
  have hcoeff_sum (s : Finset ℕ) (g : ℕ → A[X]) (k : ℕ) :
      (∑ j ∈ s, g j).coeff k = ∑ j ∈ s, (g j).coeff k := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [lieJacobsonCoeff_def, ← hΦ_coeff, hΦ_ad, map_add, hΦ_X, hΦ_one, hΦ_one,
    ad_X_mul_add_pow_pred_eq_sum_jacobsonCoeff p a b, hcoeff_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hi_ne : (i : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [inv_smul_smul₀ hi_ne]
  · intro j hj hji
    rw [Finset.mem_Icc] at hj
    have hne : j - 1 ≠ i - 1 := by omega
    simp [hne]
  · intro hi_not
    exact (hi_not (Finset.mem_Icc.mpr ⟨hi1, hip⟩)).elim

end GeneralLie

section RestrictedDefs

universe u v

variable (p : ℕ) (F : Type u) (L : Type v) [Field F] [LieRing L] [LieAlgebra F L]

/-- A map `f : L → L` on a Lie algebra `L` over a field `F` of prime characteristic `p` is a
**`p`-mapping** (restricted structure) if:
1. `ad F L (f a) = (ad F L a) ^ p` for all `a ∈ L`;
2. `f (α • a) = α ^ p • f a` for all `α ∈ F` and `a ∈ L`;
3. `f (a + b) = f a + f b + ∑ i ∈ Finset.Icc 1 (p - 1), lieJacobsonCoeff p F L a b i` for all
   `a, b ∈ L`. -/
@[expose] def IsPMap (f : L → L) : Prop :=
  (∀ a : L, ad F L (f a) = (ad F L a) ^ p) ∧
  (∀ (α : F) (a : L), f (α • a) = α ^ p • f a) ∧
  (∀ a b : L, f (a + b) = f a + f b + ∑ i ∈ Finset.Icc 1 (p - 1), lieJacobsonCoeff p F L a b i)

lemma isPMap_iff (f : L → L) :
    IsPMap p F L f ↔
      (∀ a : L, ad F L (f a) = (ad F L a) ^ p) ∧
      (∀ (α : F) (a : L), f (α • a) = α ^ p • f a) ∧
      (∀ a b : L,
        f (a + b) = f a + f b + ∑ i ∈ Finset.Icc 1 (p - 1), lieJacobsonCoeff p F L a b i) :=
  Iff.rfl

/-- A **`p`-semilinear mapping** on a Lie algebra `L` over a field `F` of prime characteristic `p`
is an additive map satisfying `f (α • a) = α ^ p • f a`. -/
@[expose] def IsPSemilinear (f : L → L) : Prop :=
  (∀ a b : L, f (a + b) = f a + f b) ∧ (∀ (α : F) (a : L), f (α • a) = α ^ p • f a)

lemma isPSemilinear_iff (f : L → L) :
    IsPSemilinear p F L f ↔
      (∀ a b : L, f (a + b) = f a + f b) ∧ (∀ (α : F) (a : L), f (α • a) = α ^ p • f a) :=
  Iff.rfl

/-- A **restricted Lie algebra** over a field `F` of prime characteristic `p` is a Lie algebra `L`
equipped with a `p`-mapping `pmap : L → L`. -/
class RestrictedLieAlgebra : Type v where
  /-- The `p`-mapping `x ↦ x^[p]`. -/
  pmap : L → L
  /-- The `p`-mapping axioms. -/
  isPMap_pmap : IsPMap p F L pmap

end RestrictedDefs

section RestrictedTheorems

universe u v

variable {p : ℕ} [Fact p.Prime]
variable {F : Type u} [Field F] [CharP F p]

/-- On any associative `F`-algebra `A` (`CharP F p`), the `p`-th power map `x ↦ x ^ p` is a
`p`-mapping. -/
theorem isPMap_pow_of_associative (A : Type v) [Ring A] [Algebra F A] :
    IsPMap p F A (fun x : A ↦ x ^ p) := by
  refine ⟨fun x ↦ (ad_pow_prime_eq p x).symm, fun α x ↦ smul_pow α x p, fun a b ↦ ?_⟩
  dsimp only
  rw [add_pow_prime_eq_add_sum_jacobsonCoeff p a b]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact (lieJacobsonCoeff_ofAssociative_eq a b hi.1 hi.2).symm

omit [Fact p.Prime] [CharP F p] in
/-- Any Lie algebra `L` with trivial center (`center F L = ⊥`) admits at most one `p`-mapping. -/
theorem isPMap_subsingleton_of_center_eq_bot {L : Type v} [LieRing L] [LieAlgebra F L]
    (hZ : center F L = ⊥) {f g : L → L} (hf : IsPMap p F L f) (hg : IsPMap p F L g) :
    f = g := by
  funext a
  have had : ad F L (f a - g a) = 0 := by
    rw [map_sub, hf.1 a, hg.1 a, sub_self]
  have hmem : f a - g a ∈ center F L := by
    intro y
    have h0 := LinearMap.congr_fun had y
    rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, ad_apply, ad_apply,
      ← lie_skew (f a) y, ← lie_skew (g a) y, sub_neg_eq_add, neg_add_eq_sub,
      sub_eq_zero] at h0
    rw [lie_sub, h0, sub_self]
  rw [hZ, LieSubmodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Over a field `F` of prime characteristic `p`, the `p`-th iterate of any Lie derivation
`D : LieDerivation F L L` is again a Lie derivation of `L`. -/
theorem derivation_pow_prime_isDerivation {L : Type v} [LieRing L] [LieAlgebra F L]
    (D : LieDerivation F L L) (x y : L) :
    ((D : L →ₗ[F] L) ^ p) ⁅x, y⁆ =
      ⁅((D : L →ₗ[F] L) ^ p) x, y⁆ + ⁅x, ((D : L →ₗ[F] L) ^ p) y⁆ := by
  have hp : p.Prime := Fact.out
  have hleib (n : ℕ) :
      ((D : L →ₗ[F] L) ^ n) ⁅x, y⁆ =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : F) • ⁅((D : L →ₗ[F] L) ^ i) x, ((D : L →ₗ[F] L) ^ (n - i)) y⁆ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
      have hterm :
          (∑ i ∈ Finset.range (n + 1),
            (D : L →ₗ[F] L) ((n.choose i : F) •
              ⁅((D : L →ₗ[F] L) ^ i) x, ((D : L →ₗ[F] L) ^ (n - i)) y⁆)) =
          (∑ i ∈ Finset.range (n + 1),
            (n.choose i : F) • ⁅((D : L →ₗ[F] L) ^ (i + 1)) x, ((D : L →ₗ[F] L) ^ (n - i)) y⁆) +
          (∑ i ∈ Finset.range (n + 1),
            (n.choose i : F) • ⁅((D : L →ₗ[F] L) ^ i) x, ((D : L →ₗ[F] L) ^ (n + 1 - i)) y⁆) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [map_smul, LieDerivation.coeFn_coe, LieDerivation.apply_lie_eq_add, smul_add,
          hsub, pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, add_comm]
        rfl
      rw [hterm, Finset.sum_range_succ,
        Finset.sum_range_succ'
          (fun i ↦ (n.choose i : F) •
            ⁅((D : L →ₗ[F] L) ^ i) x, ((D : L →ₗ[F] L) ^ (n + 1 - i)) y⁆),
        Finset.sum_range_succ (n := n + 1),
        Finset.sum_range_succ'
          (fun i ↦ ((n + 1).choose i : F) •
            ⁅((D : L →ₗ[F] L) ^ i) x, ((D : L →ₗ[F] L) ^ (n + 1 - i)) y⁆)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero,
        Nat.choose_self, Nat.sub_self]
      have hgroup (a b c d : L) : (a + b) + (c + d) = (a + c) + d + b := by abel
      rw [hgroup]
      congr 2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
  rw [hleib p, Finset.sum_range_succ]
  have hp_succ : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  conv_lhs =>
    arg 1
    rw [hp_succ]
  rw [Finset.sum_range_succ']
  have hmid :
      (∑ i ∈ Finset.range (p - 1),
        ((p - 1 + 1).choose (i + 1) : F) •
          ⁅((D : L →ₗ[F] L) ^ (i + 1)) x, ((D : L →ₗ[F] L) ^ ((p - 1 + 1) - (i + 1))) y⁆) = 0 := by
    rw [← hp_succ]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [prime_choose_succ_cast_eq_zero hp F (Finset.mem_range.mp hi), zero_smul]
  rw [hmid, ← hp_succ]
  simp [add_comm]

private def innerDeriv (F : Type u) {L : Type v} [Field F] [LieRing L] [LieAlgebra F L]
    (x : L) : LieDerivation F L L where
  toLinearMap := ad F L x
  leibniz' a b := by
    simp only [ad_apply, leibniz_lie x a b]
    rw [← lie_skew ⁅x, a⁆ b]
    abel

private lemma ad_injective_of_center_eq_bot {F : Type u} {L : Type v} [Field F]
    [LieRing L] [LieAlgebra F L] (hZ : center F L = ⊥) :
    Function.Injective (ad F L) := by
  rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
  intro x hx
  rw [LieHom.mem_ker] at hx
  have hmem : x ∈ center F L := by
    intro y
    have h0 := LinearMap.congr_fun hx y
    rw [LinearMap.zero_apply, ad_apply] at h0
    rw [← lie_skew y x, h0, neg_zero]
  rw [hZ, LieSubmodule.mem_bot] at hmem
  exact hmem

private lemma exists_inner_of_isKilling {F : Type u} {L : Type v} [Field F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [IsKilling F L]
    (had_inj : Function.Injective (ad F L)) (D : LieDerivation F L L) :
    ∃ x : L, ad F L x = (D : L →ₗ[F] L) := by
  -- Step 1: Define the symmetric trace pairing on `LieDerivation F L L` and the inner subspace.
  let B : LinearMap.BilinForm F (LieDerivation F L L) :=
    LinearMap.mk₂ F
      (fun D₁ D₂ ↦ LinearMap.trace F L ((D₁ : L →ₗ[F] L) ∘ₗ (D₂ : L →ₗ[F] L)))
      (fun D₁ D₂ D₃ ↦ by simp [LinearMap.add_comp, map_add])
      (fun c D₁ D₂ ↦ by simp [LinearMap.smul_comp, map_smul])
      (fun D₁ D₂ D₃ ↦ by simp [LinearMap.comp_add, map_add])
      (fun c D₁ D₂ ↦ by simp [LinearMap.comp_smul, map_smul])
  have hB_comm : ∀ D₁ D₂, B D₁ D₂ = B D₂ D₁ := fun D₁ D₂ ↦
    LinearMap.trace_mul_comm F (D₁ : L →ₗ[F] L) (D₂ : L →ₗ[F] L)
  have hB_symm : B.IsSymm := ⟨fun D₁ D₂ ↦ hB_comm D₁ D₂⟩
  let adHom : L →ₗ[F] LieDerivation F L L :=
    { toFun := innerDeriv F
      map_add' := fun x y ↦ by
        ext z
        simp [innerDeriv, map_add]
      map_smul' := fun c x ↦ by
        ext z
        simp [innerDeriv, map_smul] }
  let adSub : Submodule F (LieDerivation F L L) := LinearMap.range adHom
  -- Step 2: Non-degeneracy of the Killing form splits `Der(L)` as `adSub ⊕ adSub⊥`.
  have hdisj : Disjoint adSub (B.orthogonal adSub) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ horth
    suffices hx0 : x = 0 by
      ext y
      simp [adHom, innerDeriv, hx0]
    have hkill : ∀ y : L, killingForm F L x y = 0 := fun y ↦ by
      have h0 := (B.mem_orthogonal_iff.mp horth) (adHom y) ⟨y, rfl⟩
      rw [hB_comm] at h0
      simpa [B, adHom, innerDeriv, killingForm_apply_apply] using h0
    have hker : x ∈ LinearMap.ker (killingForm F L) := by
      rw [LinearMap.mem_ker]
      ext y
      exact hkill y
    rw [IsKilling.ker_killingForm_eq_bot] at hker
    exact hker
  have hcompl : IsCompl adSub (B.orthogonal adSub) :=
    (B.isCompl_orthogonal_iff_disjoint hB_symm.isRefl).mpr hdisj
  have hmem : D ∈ adSub ⊔ B.orthogonal adSub := by
    rw [hcompl.sup_eq_top]
    trivial
  rw [Submodule.mem_sup] at hmem
  obtain ⟨u, hu, w, hw, rfl⟩ := hmem
  -- Step 3: Any orthogonal derivation `w` commutes with inner derivations in `adSub ∩ adSub⊥ = ⊥`.
  have hw0 : w = 0 := by
    ext x
    have hcomm : ⁅w, innerDeriv F x⁆ = innerDeriv F (w x) := by
      ext y
      simp only [LieDerivation.lie_apply, innerDeriv, LieDerivation.mk_coe, ad_apply,
        LieDerivation.apply_lie_eq_sub]
      rw [← lie_skew (w x) y]
      abel
    have horth_w : ⁅w, innerDeriv F x⁆ ∈ B.orthogonal adSub := by
      rw [B.mem_orthogonal_iff]
      rintro _ ⟨y, rfl⟩
      have htrace : B (adHom y) ⁅w, innerDeriv F x⁆ = B (adHom ⁅x, y⁆) w := by
        change LinearMap.trace F L
            (ad F L y ∘ₗ (w.toLinearMap ∘ₗ ad F L x - ad F L x ∘ₗ w.toLinearMap)) =
          LinearMap.trace F L (ad F L ⁅x, y⁆ ∘ₗ w.toLinearMap)
        rw [LinearMap.comp_sub, map_sub, ← LinearMap.comp_assoc,
          ← Module.End.mul_eq_comp (ad F L y ∘ₗ w.toLinearMap) (ad F L x),
          LinearMap.trace_mul_comm F (ad F L y ∘ₗ w.toLinearMap) (ad F L x),
          Module.End.mul_eq_comp]
        have hlin :
            (ad F L x ∘ₗ ad F L y ∘ₗ w.toLinearMap) -
              (ad F L y ∘ₗ ad F L x ∘ₗ w.toLinearMap) =
            ad F L ⁅x, y⁆ ∘ₗ w.toLinearMap := by
          ext z
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, ad_apply]
          rw [leibniz_lie x y ((w : L →ₗ[F] L) z)]
          abel
        rw [← map_sub, hlin]
      rw [htrace]
      exact (B.mem_orthogonal_iff.mp hw) _ ⟨⁅x, y⁆, rfl⟩
    have had_wx : innerDeriv F (w x) ∈ adSub ⊓ B.orthogonal adSub :=
      ⟨⟨w x, rfl⟩, hcomm ▸ horth_w⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at had_wx
    have hwx0 : ad F L (w x) = 0 := by
      ext y
      have h0 := LieDerivation.congr_fun had_wx y
      simpa [innerDeriv] using h0
    exact had_inj (hwx0.trans (map_zero (ad F L)).symm)
  obtain ⟨x, rfl⟩ := hu
  exact ⟨x, by simp [adHom, innerDeriv, hw0]⟩

/-- **Jacobson's theorem on restricted structures for non-degenerate Killing form**:
every finite-dimensional Lie algebra `L` over a field `F` of prime characteristic `p` with a
non-degenerate Killing form (`IsKilling F L`) admits a unique `p`-mapping. -/
theorem existsUnique_isPMap_of_isKilling {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L] :
    ∃! f : L → L, IsPMap p F L f := by
  -- Step 1: Non-degeneracy of the Killing form implies trivial center and injectivity of `ad`.
  have hZ : center F L = ⊥ :=
    HasTrivialRadical.eq_bot_of_isSolvable (center F L)
  have had_inj : Function.Injective (ad F L) :=
    ad_injective_of_center_eq_bot hZ
  -- Step 2: Lift each derivation `(ad F L a) ^ p` to an inner derivation `ad F L b`.
  have hex : ∀ a : L, ∃ b : L, ad F L b = (ad F L a) ^ p := by
    intro a
    let Dp : LieDerivation F L L :=
      { toLinearMap := (ad F L a) ^ p
        leibniz' := fun x y ↦ by
          have h := derivation_pow_prime_isDerivation (innerDeriv F a) x y
          dsimp only [innerDeriv] at h
          rw [h, ← lie_skew y ((ad F L a ^ p) x), sub_neg_eq_add, add_comm] }
    exact exists_inner_of_isKilling had_inj Dp
  -- Step 3: Verify the `IsPMap` axioms via injectivity of `ad` and uniqueness from `center = ⊥`.
  classical
  let f : L → L := fun a ↦ (hex a).choose
  have hf_ad : ∀ a : L, ad F L (f a) = (ad F L a) ^ p := fun a ↦ (hex a).choose_spec
  have hf_pmap : IsPMap p F L f := by
    refine ⟨hf_ad, fun α a ↦ had_inj ?_, fun a b ↦ had_inj ?_⟩
    · rw [map_smul, hf_ad, hf_ad, map_smul, smul_pow]
    · rw [map_add, map_add, map_sum, hf_ad, hf_ad, hf_ad, map_add]
      have hassoc := (isPMap_pow_of_associative (Module.End F L) (F := F) (p := p)).2.2
        (ad F L a) (ad F L b)
      dsimp only at hassoc
      rw [hassoc]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact (map_lieJacobsonCoeff (ad F L) a b i).symm
  exact ⟨f, hf_pmap, fun g hg ↦ isPMap_subsingleton_of_center_eq_bot hZ hg hf_pmap⟩

end RestrictedTheorems

end LieAlgebra
