/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import PaperLib.RingTheory.MvPolynomial.DifferenceGraph

import PaperLib.Algebra.Polynomial.DerivativeSplits
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.RingTheory.Polynomial.Resultant.Normalization

/-!
# Multivariate Iterated Derivative Discriminants and Square-Graph Conjectures

This module defines the universal multivariate iterated derivative discriminant
`MvPolynomial.discIterateDeriv n k R`, establishes its fundamental structural properties
(specialization, base change, symmetry, translation invariance, homogeneity, membership in `PST`,
and characteristic-zero nonvanishing and total degree), records the open Alexandersson–Shapiro
square-graph cone conjecture, and provides concrete positive and characteristic-sharpness
witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MvPolynomial.discIterateDeriv`: discriminant `D_k^(n)` of the `k`-th formal derivative of
  `∏ i : Fin n, (X - C (X i))` in `MvPolynomial (Fin n) R`.
* `MvPolynomial.SquareGraphConeConjecture`: the Alexandersson–Shapiro conjecture asserting that
  `discIterateDeriv n k ℝ ∈ squareGraphCone (Fin n) ℝ` for all `n ≥ 2` and `0 ≤ k ≤ n - 2`.

## Main results

* `MvPolynomial.discIterateDeriv_eq_one_of_lt`: `discIterateDeriv n k R = 1` when `n < k`.
* `MvPolynomial.aeval_discIterateDeriv`, `MvPolynomial.map_discIterateDeriv`: specialization and
  base change in characteristic zero.
* `MvPolynomial.isSymmetric_discIterateDeriv`,
  `MvPolynomial.isTranslationInvariant_discIterateDeriv`: symmetry and translation invariance over
  every commutative ring `R`.
* `MvPolynomial.isHomogeneous_discIterateDeriv`, `MvPolynomial.discIterateDeriv_mem_pstSubmodule`:
  homogeneity of degree `(n - k) * (n - k - 1)` and membership in `pstSubmodule` whenever
  `k ≤ n` and `(n.descFactorial k : R) ≠ 0`.
* `MvPolynomial.discIterateDeriv_ne_zero`, `MvPolynomial.totalDegree_discIterateDeriv`:
  nonvanishing and exact total degree `(n - k) * (n - k - 1)` in characteristic zero.
* `MvPolynomial.discIterateDeriv_two_zero_mem_squareGraphCone`,
  `MvPolynomial.discIterateDeriv_two_zero_mem_pstSubmodule`,
  `MvPolynomial.discIterateDeriv_three_one_zmod_three_eq_one`: positive `n = 2, k = 0` witnesses
  and a characteristic-`3` sharpness witness showing `(n.descFactorial k : R) ≠ 0` cannot be
  omitted.

## References

* P. Alexandersson and B. Shapiro, *Discriminants, Symmetrized Graph Monomials, and Sums of
  Squares*, Experimental Mathematics 21 (2012), no. 4, 353–361,
  `doi:10.1080/10586458.2012.669608`, `arXiv:1104.0589`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, Boston, 1994,
  `doi:10.1007/978-0-8176-4771-1`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, `doi:10.1093/oso/9780198534891.001.0001`.

## Tags

multivariate polynomial, discriminant, iterated derivative, symmetric polynomial,
translation invariance, square-graph cone
-/

public section

namespace MvPolynomial

open Finset

/-! ### 1. Multivariate iterated derivative discriminants -/

section DiscriminantIteratedDeriv

/-- The discriminant `D_k^(n)` of the `k`-th formal derivative of `∏ i : Fin n, (X - C (X i))`
in `MvPolynomial (Fin n) R`. -/
@[expose]
noncomputable def discIterateDeriv (n k : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  (Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (X i)))).discr

/-- Definitional unfolding of `MvPolynomial.discIterateDeriv`. -/
theorem discIterateDeriv_def (n k : ℕ) (R : Type*) [CommRing R] :
    discIterateDeriv n k R =
      (Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (X i)))).discr :=
  rfl

private lemma prod_X_sub_C_natDegree_eq {n : ℕ} {A : Type*} [CommRing A] [Nontrivial A]
    (r : Fin n → A) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))).natDegree = n := by
  simp

private lemma discr_zero_eq_one {A : Type*} [CommRing A] : (0 : Polynomial A).discr = 1 := by
  rw [← Polynomial.C_0, Polynomial.discr_C]

/-- When `n < k`, the `k`-th derivative of the degree-`n` root polynomial vanishes, so
`discIterateDeriv n k R = 1`. -/
@[simp]
theorem discIterateDeriv_eq_one_of_lt {n k : ℕ} {R : Type*} [CommRing R] (hnk : n < k) :
    discIterateDeriv n k R = 1 := by
  by_cases hnt : Nontrivial R
  · have hdeg :
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) R))).natDegree < k
        :=
      (prod_X_sub_C_natDegree_eq X).le.trans_lt hnk
    rw [discIterateDeriv_def, Polynomial.iterate_derivative_eq_zero hdeg, discr_zero_eq_one]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

private lemma iterate_derivative_prod_X_sub_C_natDegree {n : ℕ} {A : Type*} [CommRing A]
    (r : Fin n → A) {k : ℕ} (hk : k ≤ n) (hfac : (n.descFactorial k : A) ≠ 0) :
    (Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)))).natDegree =
      n - k := by
  have : Nontrivial A := ⟨⟨_, 0, hfac⟩⟩
  let P : Polynomial A := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hmon : P.Monic := Polynomial.monic_prod_X_sub_C r univ
  have hdeg : P.natDegree = n := prod_X_sub_C_natDegree_eq r
  have hcoeff_top : (Polynomial.derivative^[k] P).coeff (n - k) ≠ 0 := by
    rw [Polynomial.coeff_iterate_derivative_eq, Nat.sub_add_cancel hk, ← hdeg,
      ← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]
    rwa [hdeg]
  have hle : (Polynomial.derivative^[k] P).natDegree ≤ n - k := by
    simpa [hdeg] using Polynomial.natDegree_iterate_derivative P k
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_top)

private lemma map_discIterateDeriv_of_descFactorial_ne_zero {n k : ℕ} {R A : Type*}
    [CommRing R] [CommRing A] (φ : MvPolynomial (Fin n) R →+* A) (r : Fin n → A)
    (hX : ∀ i, φ (X i) = r i) (hk : k ≤ n) (hfac : (n.descFactorial k : A) ≠ 0) :
    φ (discIterateDeriv n k R) =
      (Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)))).discr := by
  let P : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i))
  have hfacR : (n.descFactorial k : MvPolynomial (Fin n) R) ≠ 0 := fun h0 ↦
    hfac (by simpa using congrArg φ h0)
  have hdeg1 : (Polynomial.derivative^[k] P).natDegree = n - k :=
    iterate_derivative_prod_X_sub_C_natDegree X hk hfacR
  have hdeg2 : (Polynomial.derivative^[k]
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)))).natDegree = n - k :=
    iterate_derivative_prod_X_sub_C_natDegree r hk hfac
  have hmap : (Polynomial.derivative^[k] P).map φ =
      Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) := by
    rw [← Polynomial.iterate_derivative_map]
    congr 1
    simp [P, Polynomial.map_prod, hX]
  rw [discIterateDeriv_def,
    ← Polynomial.discr_map_of_natDegree_eq φ (by rw [hmap, hdeg2, hdeg1]), hmap]

/-- Specializing `discIterateDeriv n k R` at `x : Fin n → S` in a characteristic-zero `R`-algebra
`S` computes the discriminant of `derivative^[k] (∏ i, (X - C (x i)))`. -/
theorem aeval_discIterateDeriv {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CharZero S] (x : Fin n → S) :
    aeval x (discIterateDeriv n k R) =
      (Polynomial.derivative^[k] (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))).discr := by
  by_cases hkn : k ≤ n
  · exact map_discIterateDeriv_of_descFactorial_ne_zero (aeval (R := R) x).toRingHom x
      (fun i ↦ aeval_X x i) hkn (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne')
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hdeg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))).natDegree < k :=
      (prod_X_sub_C_natDegree_eq x).le.trans_lt hlt
    rw [discIterateDeriv_eq_one_of_lt hlt, map_one,
      Polynomial.iterate_derivative_eq_zero hdeg, discr_zero_eq_one]

/-- Base change along `φ : R →+* S` preserves `discIterateDeriv n k` in characteristic zero. -/
theorem map_discIterateDeriv {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S] [CharZero S]
    (φ : R →+* S) :
    map φ (discIterateDeriv n k R) = discIterateDeriv n k S := by
  by_cases hkn : k ≤ n
  · have hfacS : (n.descFactorial k : MvPolynomial (Fin n) S) ≠ 0 := fun h0 ↦
      Nat.not_lt.mpr hkn (by simpa using congrArg constantCoeff h0)
    exact map_discIterateDeriv_of_descFactorial_ne_zero (map φ) X (map_X φ) hkn hfacS
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [discIterateDeriv_eq_one_of_lt hlt, discIterateDeriv_eq_one_of_lt hlt, map_one]

/-- The iterated derivative discriminant `discIterateDeriv n k R` is symmetric in
`X 0, ..., X (n-1)` over any commutative ring `R`. -/
theorem isSymmetric_discIterateDeriv (n k : ℕ) (R : Type*) [CommRing R] :
    (discIterateDeriv n k R).IsSymmetric := by
  intro σ
  let P : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i))
  let φ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
    (rename (σ : Fin n → Fin n)).toRingHom
  have hP : P.map φ = P := by
    simp only [P, φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hmap : (Polynomial.derivative^[k] P).map φ = Polynomial.derivative^[k] P := by
    rw [← Polynomial.iterate_derivative_map, hP]
  have hdeg : ((Polynomial.derivative^[k] P).map φ).natDegree =
      (Polynomial.derivative^[k] P).natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (rename_injective (σ : Fin n → Fin n) σ.injective) _
  change φ (Polynomial.derivative^[k] P).discr = (Polynomial.derivative^[k] P).discr
  rw [← Polynomial.discr_map_of_natDegree_eq φ hdeg, hmap]

private lemma iterate_derivative_comp_X_sub_C {A : Type*} [CommRing A] (k : ℕ) (f : Polynomial A)
    (t : A) :
    Polynomial.derivative^[k] (f.comp (Polynomial.X - Polynomial.C t)) =
      (Polynomial.derivative^[k] f).comp (Polynomial.X - Polynomial.C t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]

/-- The iterated derivative discriminant `discIterateDeriv n k R` is translation-invariant over any
commutative ring `R`. -/
theorem isTranslationInvariant_discIterateDeriv (n k : ℕ) (R : Type*) [CommRing R] :
    IsTranslationInvariant (discIterateDeriv n k R) := by
  rw [isTranslationInvariant_def]
  let ψ : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    aeval (fun i : Fin n ↦ Polynomial.C (X i : MvPolynomial (Fin n) R) + Polynomial.X)
  let φ : MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R) := ψ.toRingHom
  have hφ_inj : Function.Injective φ := by
    have hleft : (Polynomial.evalRingHom (0 : MvPolynomial (Fin n) R)).comp φ = RingHom.id _ := by
      apply ringHom_ext <;> intro <;> simp [φ, ψ]
    exact Function.HasLeftInverse.injective ⟨Polynomial.evalRingHom 0, RingHom.congr_fun hleft⟩
  let P : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i))
  have hPmap : P.map φ =
      (P.map Polynomial.C).comp (Polynomial.X - Polynomial.C Polynomial.X) := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [φ, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Polynomial.C_add]
    ring
  have hmap : (Polynomial.derivative^[k] P).map φ =
      ((Polynomial.derivative^[k] P).map Polynomial.C).comp
        (Polynomial.X - Polynomial.C Polynomial.X) := by
    rw [← Polynomial.iterate_derivative_map, hPmap, iterate_derivative_comp_X_sub_C,
      ← Polynomial.iterate_derivative_map]
  have hdeg1 : ((Polynomial.derivative^[k] P).map φ).natDegree =
      (Polynomial.derivative^[k] P).natDegree :=
    Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hdeg2 : ((Polynomial.derivative^[k] P).map Polynomial.C).natDegree =
      (Polynomial.derivative^[k] P).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  change φ (Polynomial.derivative^[k] P).discr = Polynomial.C (Polynomial.derivative^[k] P).discr
  rw [← Polynomial.discr_map_of_natDegree_eq φ hdeg1, hmap,
    Polynomial.discr_comp_X_sub_C, Polynomial.discr_map_of_natDegree_eq Polynomial.C hdeg2]

private lemma isHomogeneous_iff_aeval_X_mul {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) (d : ℕ) :
    p.IsHomogeneous d ↔
      aeval (fun i : Fin n ↦ Polynomial.C (X i : MvPolynomial (Fin n) R) * Polynomial.X) p =
        Polynomial.C p * Polynomial.X ^ d := by
  classical
  let ψ : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    aeval (fun i : Fin n ↦ Polynomial.C (X i : MvPolynomial (Fin n) R) * Polynomial.X)
  have hmon : ∀ (m : Fin n →₀ ℕ) (r : R),
      ψ (monomial m r) = Polynomial.C (monomial m r) * Polynomial.X ^ m.degree := by
    intro m r
    rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
    have hprod : (m.prod fun i e ↦ ψ (X i ^ e)) =
        Polynomial.C (m.prod fun i e ↦ (X i : MvPolynomial (Fin n) R) ^ e) *
          Polynomial.X ^ m.degree := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      simp only [ψ, map_pow, aeval_X, mul_pow]
      simp_rw [← Polynomial.C_pow]
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      congr 2
      simp [Finsupp.sum, smul_eq_mul]
    rw [hprod, ← mul_assoc]
    congr 1
    simp [Polynomial.C_mul, ← algebraMap_eq]
  have hcoeff : ∀ k : ℕ, (ψ p).coeff k = homogeneousComponent k p := by
    intro k
    conv_lhs => rw [p.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [hmon, Polynomial.coeff_C_mul_X_pow]
    rw [homogeneousComponent_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmk : m.degree = k
    · simp [hmk]
    · simp [hmk, Ne.symm hmk]
  constructor
  · intro hp
    conv_lhs => rw [p.as_sum, map_sum]
    conv_rhs => rw [p.as_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hm)
    rw [hmon, hmdeg]
  · intro hψ m hm
    have hc : (ψ p).coeff m.degree = (Polynomial.C p * Polynomial.X ^ d).coeff m.degree := by
      rw [hψ]
    rw [hcoeff, Polynomial.coeff_C_mul_X_pow] at hc
    by_cases hmd : m.degree = d
    · rwa [Finsupp.degree_eq_weight_one] at hmd
    · exfalso
      have hm_coeff : (homogeneousComponent m.degree p).coeff m = p.coeff m := by
        simp [coeff_homogeneousComponent]
      simp only [hmd, ↓reduceIte] at hc
      rw [hc] at hm_coeff
      exact hm (by simpa using hm_coeff.symm)

private lemma coeff_prod_X_sub_C_isHomogeneous {n : ℕ} {R : Type*} [CommRing R] {m : ℕ}
    (hm : m ≤ n) :
    ((∏ i : Fin n,
      (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) R))).coeff m).IsHomogeneous
      (n - m) := by
  let s : Multiset (MvPolynomial (Fin n) R) := Finset.univ.val.map X
  have hscard : s.card = n := by simp [s]
  have hPs : (∏ i : Fin n, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) R))) =
      (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hPs, Multiset.prod_X_sub_C_coeff s (hscard.symm ▸ hm), hscard]
  have hes : s.esymm (n - m) = esymm (Fin n) R (n - m) :=
    (congrFun (esymm_eq_multiset_esymm (Fin n) R) (n - m)).symm
  rw [hes]
  have hsign : ((-1 : MvPolynomial (Fin n) R) ^ (n - m)).IsHomogeneous 0 := by
    rw [show (-1 : MvPolynomial (Fin n) R) ^ (n - m) = C ((-1 : R) ^ (n - m)) by simp]
    exact isHomogeneous_C (Fin n) _
  simpa using hsign.mul (isHomogeneous_esymm (n - m))

/-- For `k ≤ n` with `(n.descFactorial k : R) ≠ 0`, `discIterateDeriv n k R` is homogeneous of
degree `(n - k) * (n - k - 1)`. -/
theorem isHomogeneous_discIterateDeriv {n k : ℕ} (R : Type*) [CommRing R] (hk : k ≤ n)
    (hfac : (n.descFactorial k : R) ≠ 0) :
    (discIterateDeriv n k R).IsHomogeneous ((n - k) * (n - k - 1)) := by
  have hfacMV : (n.descFactorial k : MvPolynomial (Fin n) R) ≠ 0 := fun h0 ↦
    hfac (by simpa using congrArg constantCoeff h0)
  let ψ : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    aeval (fun i : Fin n ↦ Polynomial.C (X i : MvPolynomial (Fin n) R) * Polynomial.X)
  let φ : MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R) := ψ.toRingHom
  have hψ_inj : Function.Injective φ := by
    have hleft : (Polynomial.evalRingHom (1 : MvPolynomial (Fin n) R)).comp φ = RingHom.id _ := by
      apply ringHom_ext <;> intro <;> simp [φ, ψ]
    exact Function.HasLeftInverse.injective ⟨Polynomial.evalRingHom 1, RingHom.congr_fun hleft⟩
  let P : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i))
  have hdeg : (Polynomial.derivative^[k] P).natDegree = n - k :=
    iterate_derivative_prod_X_sub_C_natDegree X hk hfacMV
  have hdegC : ((Polynomial.derivative^[k] P).map Polynomial.C).natDegree = n - k := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hdeg]
  have hmap : (Polynomial.derivative^[k] P).map φ =
      ((Polynomial.derivative^[k] P).map Polynomial.C).scaleRoots Polynomial.X := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
    by_cases hj : j ≤ n - k
    · have hcj : ((Polynomial.derivative^[k] P).coeff j).IsHomogeneous ((n - k) - j) := by
        rw [Polynomial.coeff_iterate_derivative_eq]
        have h1 : (P.coeff (j + k)).IsHomogeneous (n - (j + k)) :=
          coeff_prod_X_sub_C_isHomogeneous (by omega)
        rw [show n - (j + k) = (n - k) - j by omega] at h1
        exact h1.C_mul _
      rw [show φ = ψ.toRingHom from rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        (isHomogeneous_iff_aeval_X_mul _ _).mp hcj, Polynomial.coeff_map, hdegC]
    · have hc0 : (Polynomial.derivative^[k] P).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc0]
  have hdeg1 : ((Polynomial.derivative^[k] P).map φ).natDegree =
      (Polynomial.derivative^[k] P).natDegree :=
    Polynomial.natDegree_map_eq_of_injective hψ_inj _
  rw [isHomogeneous_iff_aeval_X_mul]
  change φ (Polynomial.derivative^[k] P).discr =
    Polynomial.C (Polynomial.derivative^[k] P).discr * Polynomial.X ^ ((n - k) * (n - k - 1))
  rw [← Polynomial.discr_map_of_natDegree_eq φ hdeg1, hmap, Polynomial.discr_scaleRoots, hdegC,
    Polynomial.discr_map_of_natDegree_eq Polynomial.C
      (Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _), mul_comm]

/-- For `k ≤ n` with `(n.descFactorial k : R) ≠ 0`, `discIterateDeriv n k R` lies in
`pstSubmodule (Fin n) R ((n - k) * (n - k - 1))`. -/
theorem discIterateDeriv_mem_pstSubmodule {n k : ℕ} (R : Type*) [CommRing R] (hk : k ≤ n)
    (hfac : (n.descFactorial k : R) ≠ 0) :
    discIterateDeriv n k R ∈ pstSubmodule (Fin n) R ((n - k) * (n - k - 1)) :=
  mem_pstSubmodule_iff.mpr
    ⟨isSymmetric_discIterateDeriv n k R,
      isHomogeneous_discIterateDeriv R hk hfac,
      isTranslationInvariant_discIterateDeriv n k R⟩

private lemma real_discIterateDeriv_ne_zero {n k : ℕ} (hk : k ≤ n) :
    discIterateDeriv n k ℝ ≠ 0 := by
  let x : Fin n → ℝ := fun i ↦ (i : ℝ)
  let Q : Polynomial ℝ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))
  have hQ_splits : Q.Splits := Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (x i)
  have hQ_roots : Q.roots = Finset.univ.val.map x := by
    have hQ : Q = ((Finset.univ.val.map x).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
      dsimp [Q]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [hQ, Polynomial.roots_multiset_prod_X_sub_C]
  have hx_inj : Function.Injective x := fun i j hij ↦ Fin.ext (by
    exact_mod_cast (by simpa [x] using hij : (i : ℝ) = (j : ℝ)))
  have hQ_nodup : Q.roots.Nodup := by
    rw [hQ_roots]
    exact Finset.univ.nodup.map hx_inj
  have hQ_finset_card : Q.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hQ_nodup, hQ_roots, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin]
  have hrolle : TauCeti.PolynomialRolle ℝ := TauCeti.RealClosure.polynomialRolle_of_isRealClosed
  have hcard_ge : ∀ j : ℕ, j ≤ n → n - j ≤ (Polynomial.derivative^[j] Q).roots.toFinset.card := by
    intro j hj
    induction j with
    | zero => simpa using hQ_finset_card.ge
    | succ j ih =>
      have h1 := hrolle.card_roots_toFinset_le_derivative (Polynomial.derivative^[j] Q)
      rw [Function.iterate_succ_apply']
      have h2 := ih (Nat.le_of_succ_le hj)
      omega
  have hfacR : (n.descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  have hdeg : (Polynomial.derivative^[k] Q).natDegree = n - k :=
    iterate_derivative_prod_X_sub_C_natDegree x hk hfacR
  have hcard_le : (Polynomial.derivative^[k] Q).roots.toFinset.card ≤ n - k :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)
  have hcard_eq : (Polynomial.derivative^[k] Q).roots.toFinset.card = n - k :=
    le_antisymm hcard_le (hcard_ge k hk)
  have hsplit_k : (Polynomial.derivative^[k] Q).Splits :=
    Polynomial.Splits.iterate_derivative hQ_splits k
  have hnodup_k : (Polynomial.derivative^[k] Q).roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, hcard_eq, ← hdeg,
      hsplit_k.natDegree_eq_card_roots]
  have hne0 : Polynomial.derivative^[k] Q ≠ 0 := by
    intro h0
    have hc : (Polynomial.derivative^[k] Q).coeff (n - k) = (n.descFactorial k : ℝ) := by
      have hmon : Q.Monic := Polynomial.monic_prod_X_sub_C x univ
      have hQdeg : Q.natDegree = n := prod_X_sub_C_natDegree_eq x
      rw [Polynomial.coeff_iterate_derivative_eq, Nat.sub_add_cancel hk, ← hQdeg,
        ← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]
    rw [h0, Polynomial.coeff_zero] at hc
    exact hfacR hc.symm
  have hsep_k : (Polynomial.derivative^[k] Q).Separable :=
    (Polynomial.nodup_roots_iff_of_splits hne0 hsplit_k).mp hnodup_k
  have hdisc_ne0 : (Polynomial.derivative^[k] Q).discr ≠ 0 :=
    (Polynomial.discr_ne_zero_iff hne0).mpr hsep_k
  intro h0
  apply hdisc_ne0
  rw [← aeval_discIterateDeriv (R := ℝ) x, h0, map_zero]

/-- In characteristic zero, `discIterateDeriv n k R ≠ 0` for all `k ≤ n`. -/
theorem discIterateDeriv_ne_zero {n k : ℕ} (R : Type*) [CommRing R] [CharZero R] (hk : k ≤ n) :
    discIterateDeriv n k R ≠ 0 := by
  have hZ : discIterateDeriv n k ℤ ≠ 0 := by
    intro h0
    apply real_discIterateDeriv_ne_zero hk
    rw [← map_discIterateDeriv (Int.castRingHom ℝ), h0, map_zero]
  rw [← map_discIterateDeriv (Int.castRingHom R)]
  intro h0
  rw [← map_zero (map (Int.castRingHom R))] at h0
  exact hZ (MvPolynomial.map_injective _ Int.cast_injective h0)

/-- In characteristic zero, for `k ≤ n`, `discIterateDeriv n k R` has total degree
`(n - k) * (n - k - 1)`. -/
theorem totalDegree_discIterateDeriv {n k : ℕ} (R : Type*) [CommRing R] [CharZero R]
    (hk : k ≤ n) :
    (discIterateDeriv n k R).totalDegree = (n - k) * (n - k - 1) :=
  (isHomogeneous_discIterateDeriv R hk
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne')).totalDegree
    (discIterateDeriv_ne_zero R hk)

end DiscriminantIteratedDeriv

/-! ### 2. Open square-graph cone conjecture -/

section Conjectures

/-- **Square-graph cone conjecture** (Alexandersson–Shapiro, *Experiment. Math.* 21 (2012),
no. 4, 353–361): for every `n ≥ 2` and `0 ≤ k ≤ n - 2`, `discIterateDeriv n k ℝ` lies in
`squareGraphCone (Fin n) ℝ`. -/
@[expose]
def SquareGraphConeConjecture : Prop :=
  ∀ n k : ℕ, 2 ≤ n → k ≤ n - 2 → discIterateDeriv n k ℝ ∈ squareGraphCone (Fin n) ℝ

/-- Definitional unfolding of `MvPolynomial.SquareGraphConeConjecture`. -/
theorem SquareGraphConeConjecture_def :
    SquareGraphConeConjecture ↔
      ∀ n k : ℕ, 2 ≤ n → k ≤ n - 2 → discIterateDeriv n k ℝ ∈ squareGraphCone (Fin n) ℝ :=
  Iff.rfl

end Conjectures

/-! ### 3. Concrete positive and characteristic-sharpness witnesses -/

section Witnesses

/-- Concrete `n = 2, k = 0` positive witness: `discIterateDeriv 2 0 ℝ` equals
`(1 / 2 : ℝ) • symmSquareGraphMonomial (Fin 2) ℝ (Finsupp.single s(0, 1) 1)` and hence belongs to
`squareGraphCone (Fin 2) ℝ`. -/
theorem discIterateDeriv_two_zero_mem_squareGraphCone :
    let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
    discIterateDeriv 2 0 ℝ = (1 / 2 : ℝ) • symmSquareGraphMonomial (Fin 2) ℝ H₀ ∧
      discIterateDeriv 2 0 ℝ ∈ squareGraphCone (Fin 2) ℝ := by
  let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
  have hdisc : discIterateDeriv 2 0 ℝ = (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 := by
    rw [discIterateDeriv_def, Function.iterate_zero_apply, Polynomial.discr_prod_X_sub_C,
      Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  have heq : discIterateDeriv 2 0 ℝ = (1 / 2 : ℝ) • symmSquareGraphMonomial (Fin 2) ℝ H₀ := by
    rw [hdisc, symmSquareGraphMonomial_two_mem_squareGraphCone.1, smul_eq_C_mul]
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    calc
      (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2
          = (C (1 / 2 : ℝ) * 2) * (X 0 - X 1) ^ 2 := by rw [h2, one_mul]
      _ = C (1 / 2 : ℝ) * (2 * (X 0 - X 1) ^ 2) := by ring
  have hloop : IsLoopless H₀ := (isLoopless_single_iff (0 : Fin 2) 1 1).mpr (Or.inr (by decide))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (squareGraphCone (Fin 2) ℝ).smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (symmSquareGraphMonomial_mem_squareGraphCone hloop)

/-- Over `ℚ`, `discIterateDeriv 2 0 ℚ` lies in `pstSubmodule (Fin 2) ℚ 2` and has `totalDegree = 2`.
-/
theorem discIterateDeriv_two_zero_mem_pstSubmodule :
    discIterateDeriv 2 0 ℚ ∈ pstSubmodule (Fin 2) ℚ 2 ∧
      (discIterateDeriv 2 0 ℚ).totalDegree = 2 :=
  ⟨discIterateDeriv_mem_pstSubmodule ℚ (by decide : 0 ≤ 2) (by norm_num),
    totalDegree_discIterateDeriv ℚ (by decide : 0 ≤ 2)⟩

/-- Characteristic-zero sharpness witness: over `ZMod 3`, `3.descFactorial 1 = 0`, so
`discIterateDeriv 3 1 (ZMod 3)` collapses to `1` and has total degree `0 ≠ (3 - 1) * (3 - 1 - 1)`,
showing the nonzero falling-factorial condition `(n.descFactorial k : R) ≠ 0` is sharp. -/
theorem discIterateDeriv_three_one_zmod_three_eq_one :
    discIterateDeriv 3 1 (ZMod 3) = 1 ∧ (discIterateDeriv 3 1 (ZMod 3)).totalDegree = 0 := by
  let s₁ : MvPolynomial (Fin 3) (ZMod 3) := X 0 + X 1 + X 2
  let s₂ : MvPolynomial (Fin 3) (ZMod 3) := X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  have hderiv :
      Polynomial.derivative^[1]
        (∏ i : Fin 3, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin 3) (ZMod 3)))) =
        Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    have hP :
        (∏ i : Fin 3, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin 3) (ZMod 3)))) =
          Polynomial.X ^ 3 - Polynomial.C s₁ * Polynomial.X ^ 2 + Polynomial.C s₂ * Polynomial.X -
            Polynomial.C (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 3)) := by
      rw [Fin.prod_univ_three]
      simp only [s₁, s₂, Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [Function.iterate_one, hP]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
    have hC3 : (3 : MvPolynomial (Fin 3) (ZMod 3)) = 0 := by
      rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
    have hC2 : (2 : MvPolynomial (Fin 3) (ZMod 3)) = -1 := by
      rw [← map_ofNat C 2, show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub, hC3, Polynomial.C_0, zero_mul, zero_sub, hC2,
      map_neg, Polynomial.C_1, pow_one]
    ring
  have hs₁_ne0 : s₁ ≠ 0 := by
    intro h0
    have hev := congrArg (eval (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 3) else 0)) h0
    simp only [s₁, map_add, eval_X, map_zero] at hev
    revert hev
    decide
  have hdeg1 : (Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂).degree = 1 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (Polynomial.degree_C_lt_degree_C_mul_X hs₁_ne0),
      Polynomial.degree_C_mul_X hs₁_ne0]
  have hdisc : discIterateDeriv 3 1 (ZMod 3) = 1 := by
    rw [discIterateDeriv_def, hderiv, Polynomial.discr_of_degree_eq_one hdeg1]
  exact ⟨hdisc, by rw [hdisc, totalDegree_one]⟩

end Witnesses

end MvPolynomial
