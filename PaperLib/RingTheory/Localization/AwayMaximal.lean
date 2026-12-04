/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.Ideal

/-!
# Localization Away from an Element, Maximal Ideals, and Polynomial Factors

This module establishes prime and maximal ideal correspondences under localization away from an
element (`IsLocalization.Away`) over commutative rings with Artinian quotients, together with
monic linear factor membership criteria for `X` in `R[X]` and ideal-power membership criteria,
proved unconditionally under standard Lean axioms:

1. **Artinian-quotient maximality**: Every prime ideal containing an ideal with Artinian quotient
   is maximal (`PaperLib.Ideal.isMaximal_of_isPrime_of_le_of_isArtinianRing_quotient`,
   `PaperLib.Ideal.isMaximal_of_isPrime_of_mem_of_isArtinianRing_quotient`).
2. **Prime and maximal ideal correspondences for $S_0[1/x]$**: Contraction (`Ideal.comap`) and
   extension (`Ideal.map`) induce an order isomorphism
   `PaperLib.IsLocalization.Away.primeIdealOrderIso` between prime ideals of $R_p = S_0[1/x]$
   and prime ideals of $S_0$ avoiding $x$, together with canonical maximal-ideal equivalences
   `PaperLib.IsLocalization.Away.maximalIdealOverElemEquiv`,
   `PaperLib.IsLocalization.Away.maximalIdealEquivOfMemJacobson`, and
   `PaperLib.IsLocalization.Away.maximalIdealEquivOfQuotientArtinian` when $S_0 / (p)$ is Artinian
   (note that when $S_0$ itself is Artinian, `IsLocalization.orderIsoOfMaximal` in Mathlib already
   applies via `[IsArtinianRing S₀]`).
3. **Monic polynomial factors and ideal powers**: Over any commutative ring $R$, a monic
   polynomial $f \in R[X]$ of degree $\ge 1$ generates an ideal containing $X$ if and only if
   $f = X$ (`PaperLib.Polynomial.X_mem_ideal_span_singleton_iff`,
   `PaperLib.Polynomial.X_notMem_ideal_span_singleton_iff`, and
   `PaperLib.Polynomial.X_notMem_span_X_sq_add_one`), together with square-ideal idempotence
   (`PaperLib.Ideal.span_eq_sq_of_subset_sq`) and ideal-power divisibility
   (`PaperLib.Ideal.pow_mem_pow_of_le`).

## Main definitions

* `PaperLib.IsLocalization.Away.primeIdealOrderIso`: order isomorphism between prime ideals of
  $R_p = S_0[1/x]$ and prime ideals of $S_0$ avoiding $x$.
* `PaperLib.IsLocalization.Away.maximalIdealOverElemEquiv`: bijection between maximal ideals of
  $R_p = S_0[1/x]$ containing `algebraMap S₀ Rₚ p` and maximal ideals of $S_0$ containing $p$
  and avoiding $x$, when $S_0 / (p)$ is Artinian.
* `PaperLib.IsLocalization.Away.maximalIdealEquivOfMemJacobson`,
  `PaperLib.IsLocalization.Away.maximalIdealEquivOfQuotientArtinian`: unconditional maximal-ideal
  bijections between $R_p$ and $S_0$ avoiding $x$ when $S_0 / (p)$ is Artinian and
  `algebraMap S₀ Rₚ p` lies in every maximal ideal of $R_p$.

## Main results

* `PaperLib.Ideal.isMaximal_of_isPrime_of_le_of_isArtinianRing_quotient`,
  `PaperLib.Ideal.isMaximal_of_isPrime_of_mem_of_isArtinianRing_quotient`: maximality of prime
  ideals containing an ideal with Artinian quotient.
* `PaperLib.Polynomial.X_mem_ideal_span_singleton_iff`,
  `PaperLib.Polynomial.X_notMem_ideal_span_singleton_iff`,
  `PaperLib.Polynomial.X_notMem_span_X_sq_add_one`: monic ideal-membership criteria for $X$ in
  $R[X]$.
* `PaperLib.Ideal.span_eq_sq_of_subset_sq`, `PaperLib.Ideal.pow_mem_pow_of_le`: square-ideal
  idempotence and power divisibility into ideal powers.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Ch. 1, 3, 8, MR242802.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. II, Section 1; Ch. IV,
  Sections 1--2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

localization, away, prime ideal, maximal ideal, Artinian ring, Jacobson radical, polynomial
-/

public section

namespace PaperLib

section ArtinianQuotient

variable {S₀ : Type*} [CommRing S₀]

/-- In a commutative ring $S_0$, if the quotient ring $S_0 / I$ is Artinian, then every prime ideal
$Q \subseteq S_0$ containing $I$ is maximal. -/
theorem Ideal.isMaximal_of_isPrime_of_le_of_isArtinianRing_quotient {I : Ideal S₀}
    [IsArtinianRing (S₀ ⧸ I)] {Q : Ideal S₀} [Q.IsPrime] (hI : I ≤ Q) : Q.IsMaximal := by
  have : (Q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (Q.map (Ideal.Quotient.mk I)).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have hcomap : Ideal.comap (Ideal.Quotient.mk I) (Q.map (Ideal.Quotient.mk I)) = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hI]
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- In a commutative ring $S_0$, if $S_0 / (p)$ is Artinian, then every prime ideal
$Q \subseteq S_0$ containing $p$ is maximal. -/
theorem Ideal.isMaximal_of_isPrime_of_mem_of_isArtinianRing_quotient {p : S₀}
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))] {Q : Ideal S₀} [Q.IsPrime]
    (hp : p ∈ Q) : Q.IsMaximal :=
  Ideal.isMaximal_of_isPrime_of_le_of_isArtinianRing_quotient
    ((Ideal.span_singleton_le_iff_mem Q).mpr hp)

end ArtinianQuotient

section LocalizationAway

variable {S₀ : Type*} [CommRing S₀]

/-- Contraction via `Ideal.comap` and extension via `Ideal.map` form an order isomorphism between
prime ideals of a localization $R_p = S_0[1/x]$ away from $x \in S_0$ and prime ideals of $S_0$
not containing $x$. -/
def IsLocalization.Away.primeIdealOrderIso (Rₚ : Type*) [CommRing Rₚ] [Algebra S₀ Rₚ] (x : S₀)
    [IsLocalization.Away x Rₚ] :
    {P : Ideal Rₚ // P.IsPrime} ≃o {Q : Ideal S₀ // Q.IsPrime ∧ x ∉ Q} where
  toFun P := ⟨Ideal.comap (algebraMap S₀ Rₚ) P.1, by
    let Q := IsLocalization.orderIsoOfPrime (Submonoid.powers x) Rₚ P
    have : (Ideal.comap (algebraMap S₀ Rₚ) P.1).IsPrime := Q.2.1
    exact ⟨Q.2.1, (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mp Q.2.2⟩⟩
  invFun Q := ⟨Ideal.map (algebraMap S₀ Rₚ) Q.1, by
    have : Q.1.IsPrime := Q.2.1
    let Q' : {Q : Ideal S₀ // Q.IsPrime ∧ Disjoint (Submonoid.powers x : Set S₀) Q} :=
      ⟨Q.1, Q.2.1, (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2⟩
    exact ((IsLocalization.orderIsoOfPrime (Submonoid.powers x) Rₚ).symm Q').2⟩
  left_inv P := Subtype.ext (IsLocalization.map_under (Submonoid.powers x) Rₚ P.1)
  right_inv Q :=
    have : Q.1.IsPrime := Q.2.1
    Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) Rₚ
      Q.2.1 ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2))
  map_rel_iff' := by
    intro P₁ P₂
    exact (IsLocalization.orderIsoOfPrime (Submonoid.powers x) Rₚ).map_rel_iff

/-- Forward application of `PaperLib.IsLocalization.Away.primeIdealOrderIso` is ideal contraction
`Ideal.comap (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.primeIdealOrderIso_apply (Rₚ : Type*) [CommRing Rₚ] [Algebra S₀ Rₚ]
    (x : S₀) [IsLocalization.Away x Rₚ] (P : {P : Ideal Rₚ // P.IsPrime}) :
    (IsLocalization.Away.primeIdealOrderIso Rₚ x P).1 = Ideal.comap (algebraMap S₀ Rₚ) P.1 := by
  rfl

/-- Inverse application of `PaperLib.IsLocalization.Away.primeIdealOrderIso` is ideal extension
`Ideal.map (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.primeIdealOrderIso_symm_apply (Rₚ : Type*) [CommRing Rₚ] [Algebra S₀ Rₚ]
    (x : S₀) [IsLocalization.Away x Rₚ] (Q : {Q : Ideal S₀ // Q.IsPrime ∧ x ∉ Q}) :
    ((IsLocalization.Away.primeIdealOrderIso Rₚ x).symm Q).1 =
      Ideal.map (algebraMap S₀ Rₚ) Q.1 := by
  rfl

/-- When $S_0 / (p)$ is Artinian, contraction and extension define a canonical bijection between
maximal ideals of $R_p = S_0[1/x]$ containing `algebraMap S₀ Rₚ p` and maximal ideals of $S_0$
containing $p$ and avoiding $x$. -/
def IsLocalization.Away.maximalIdealOverElemEquiv (Rₚ : Type*) [CommRing Rₚ] [Algebra S₀ Rₚ]
    (x p : S₀) [IsLocalization.Away x Rₚ] [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))] :
    {P : Ideal Rₚ // P.IsMaximal ∧ algebraMap S₀ Rₚ p ∈ P} ≃
      {Q : Ideal S₀ // Q.IsMaximal ∧ p ∈ Q ∧ x ∉ Q} where
  toFun P :=
    let Q := IsLocalization.Away.primeIdealOrderIso Rₚ x ⟨P.1, P.2.1.isPrime⟩
    have : Q.1.IsPrime := Q.2.1
    ⟨Q.1, Ideal.isMaximal_of_isPrime_of_mem_of_isArtinianRing_quotient P.2.2, P.2.2, Q.2.2⟩
  invFun Q :=
    have : Q.1.IsMaximal := Q.2.1
    ⟨Ideal.map (algebraMap S₀ Rₚ) Q.1,
      IsLocalization.isMaximal_of_isMaximal_disjoint (Submonoid.powers x) Rₚ Q.1
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2.2),
      Ideal.mem_map_of_mem _ Q.2.2.1⟩
  left_inv P := Subtype.ext (IsLocalization.map_under (Submonoid.powers x) Rₚ P.1)
  right_inv Q :=
    have : Q.1.IsMaximal := Q.2.1
    Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) Rₚ
      Q.2.1.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2.2))

/-- Forward application of `PaperLib.IsLocalization.Away.maximalIdealOverElemEquiv` is ideal
contraction `Ideal.comap (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealOverElemEquiv_apply (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (P : {P : Ideal Rₚ // P.IsMaximal ∧ algebraMap S₀ Rₚ p ∈ P}) :
    (IsLocalization.Away.maximalIdealOverElemEquiv Rₚ x p P).1 =
      Ideal.comap (algebraMap S₀ Rₚ) P.1 := by
  rfl

/-- Inverse application of `PaperLib.IsLocalization.Away.maximalIdealOverElemEquiv` is ideal
extension `Ideal.map (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealOverElemEquiv_symm_apply (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (Q : {Q : Ideal S₀ // Q.IsMaximal ∧ p ∈ Q ∧ x ∉ Q}) :
    ((IsLocalization.Away.maximalIdealOverElemEquiv Rₚ x p).symm Q).1 =
      Ideal.map (algebraMap S₀ Rₚ) Q.1 := by
  rfl

/-- When $S_0 / (p)$ is Artinian and `algebraMap S₀ Rₚ p ∈ Ring.jacobson Rₚ`, contraction and
extension define a bijection between maximal ideals of $R_p = S_0[1/x]$ and maximal ideals of $S_0$
avoiding $x$. -/
def IsLocalization.Away.maximalIdealEquivOfMemJacobson (Rₚ : Type*) [CommRing Rₚ] [Algebra S₀ Rₚ]
    (x p : S₀) [IsLocalization.Away x Rₚ] [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_jac : algebraMap S₀ Rₚ p ∈ Ring.jacobson Rₚ) :
    {P : Ideal Rₚ // P.IsMaximal} ≃ {Q : Ideal S₀ // Q.IsMaximal ∧ x ∉ Q} where
  toFun P :=
    have hp_mem : algebraMap S₀ Rₚ p ∈ P.1 :=
      Submodule.mem_sInf.mp (Ring.jacobson_eq_sInf_isMaximal Rₚ ▸ hp_jac) P.1 P.2
    let Q := IsLocalization.Away.maximalIdealOverElemEquiv Rₚ x p ⟨P.1, P.2, hp_mem⟩
    ⟨Q.1, Q.2.1, Q.2.2.2⟩
  invFun Q :=
    have : Q.1.IsMaximal := Q.2.1
    ⟨Ideal.map (algebraMap S₀ Rₚ) Q.1,
      IsLocalization.isMaximal_of_isMaximal_disjoint (Submonoid.powers x) Rₚ Q.1
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2)⟩
  left_inv P := Subtype.ext (IsLocalization.map_under (Submonoid.powers x) Rₚ P.1)
  right_inv Q :=
    have : Q.1.IsMaximal := Q.2.1
    Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) Rₚ
      Q.2.1.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr Q.2.2))

/-- Forward application of `PaperLib.IsLocalization.Away.maximalIdealEquivOfMemJacobson` is ideal
contraction `Ideal.comap (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealEquivOfMemJacobson_apply (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_jac : algebraMap S₀ Rₚ p ∈ Ring.jacobson Rₚ) (P : {P : Ideal Rₚ // P.IsMaximal}) :
    (IsLocalization.Away.maximalIdealEquivOfMemJacobson Rₚ x p hp_jac P).1 =
      Ideal.comap (algebraMap S₀ Rₚ) P.1 := by
  rfl

/-- Inverse application of `PaperLib.IsLocalization.Away.maximalIdealEquivOfMemJacobson` is ideal
extension `Ideal.map (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealEquivOfMemJacobson_symm_apply (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_jac : algebraMap S₀ Rₚ p ∈ Ring.jacobson Rₚ)
    (Q : {Q : Ideal S₀ // Q.IsMaximal ∧ x ∉ Q}) :
    ((IsLocalization.Away.maximalIdealEquivOfMemJacobson Rₚ x p hp_jac).symm Q).1 =
      Ideal.map (algebraMap S₀ Rₚ) Q.1 := by
  rfl

/-- When $S_0 / (p)$ is Artinian and every maximal ideal of $R_p = S_0[1/x]$ contains
`algebraMap S₀ Rₚ p`, contraction and extension define a bijection between maximal ideals of $R_p$
and maximal ideals of $S_0$ avoiding $x$. -/
def IsLocalization.Away.maximalIdealEquivOfQuotientArtinian (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_max : ∀ P : Ideal Rₚ, P.IsMaximal → algebraMap S₀ Rₚ p ∈ P) :
    {P : Ideal Rₚ // P.IsMaximal} ≃ {Q : Ideal S₀ // Q.IsMaximal ∧ x ∉ Q} :=
  IsLocalization.Away.maximalIdealEquivOfMemJacobson Rₚ x p
    (Ring.jacobson_eq_sInf_isMaximal Rₚ ▸ Submodule.mem_sInf.mpr fun _ hP ↦ hp_max _ hP)

/-- Forward application of `PaperLib.IsLocalization.Away.maximalIdealEquivOfQuotientArtinian` is
ideal contraction `Ideal.comap (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealEquivOfQuotientArtinian_apply (Rₚ : Type*) [CommRing Rₚ]
    [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_max : ∀ P : Ideal Rₚ, P.IsMaximal → algebraMap S₀ Rₚ p ∈ P)
    (P : {P : Ideal Rₚ // P.IsMaximal}) :
    (IsLocalization.Away.maximalIdealEquivOfQuotientArtinian Rₚ x p hp_max P).1 =
      Ideal.comap (algebraMap S₀ Rₚ) P.1 := by
  rfl

/-- Inverse application of `PaperLib.IsLocalization.Away.maximalIdealEquivOfQuotientArtinian` is
ideal extension `Ideal.map (algebraMap S₀ Rₚ)`. -/
@[simp, grind =]
theorem IsLocalization.Away.maximalIdealEquivOfQuotientArtinian_symm_apply (Rₚ : Type*)
    [CommRing Rₚ] [Algebra S₀ Rₚ] (x p : S₀) [IsLocalization.Away x Rₚ]
    [IsArtinianRing (S₀ ⧸ Ideal.span ({p} : Set S₀))]
    (hp_max : ∀ P : Ideal Rₚ, P.IsMaximal → algebraMap S₀ Rₚ p ∈ P)
    (Q : {Q : Ideal S₀ // Q.IsMaximal ∧ x ∉ Q}) :
    ((IsLocalization.Away.maximalIdealEquivOfQuotientArtinian Rₚ x p hp_max).symm Q).1 =
      Ideal.map (algebraMap S₀ Rₚ) Q.1 := by
  rfl

end LocalizationAway

section MonicPolynomialSpan

open _root_.Polynomial

section MonicSpan

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, a monic polynomial $f \in R[X]$ of degree $\ge 1$ generates an
ideal containing $X$ if and only if $f = X$. -/
theorem Polynomial.X_mem_ideal_span_singleton_iff {f : R[X]} (hf : f.Monic)
    (hdeg : 1 ≤ f.natDegree) :
    (X : R[X]) ∈ Ideal.span ({f} : Set R[X]) ↔ f = X := by
  have : Nontrivial R :=
    ⟨⟨1, 0, fun h ↦ by
      have h0 : f = 0 := leadingCoeff_eq_zero.mp (hf.leadingCoeff.trans h)
      rw [h0, natDegree_zero] at hdeg
      omega⟩⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hg
      exact X_ne_zero hg
    have hdeg_eq : 1 = f.natDegree + g.natDegree := by
      calc 1 = (X : R[X]).natDegree := natDegree_X.symm
        _ = (f * g).natDegree := by rw [hg]
        _ = f.natDegree + g.natDegree := hf.natDegree_mul' hg0
    rw [eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)] at hg
    have hf1 : f.natDegree = 1 := by omega
    have hc := congrArg (fun p : R[X] ↦ p.coeff 1) hg
    rw [coeff_X_one, coeff_mul_C, ← hf1, hf.coeff_natDegree, one_mul] at hc
    rw [← hc, C_1, mul_one] at hg
    exact hg.symm
  · rintro rfl
    exact dvd_refl X

/-- Over any commutative ring $R$, a monic polynomial $f \in R[X]$ of degree $\ge 1$ satisfies
$X \notin (f)$ if and only if $f \ne X$. -/
theorem Polynomial.X_notMem_ideal_span_singleton_iff {f : R[X]} (hf : f.Monic)
    (hdeg : 1 ≤ f.natDegree) :
    (X : R[X]) ∉ Ideal.span ({f} : Set R[X]) ↔ f ≠ X :=
  (Polynomial.X_mem_ideal_span_singleton_iff hf hdeg).not

/-- Over any nontrivial commutative ring $R$, $X \notin (X^2 + 1)$ in $R[X]$. -/
theorem Polynomial.X_notMem_span_X_sq_add_one [Nontrivial R] :
    (X : R[X]) ∉ Ideal.span ({(X ^ 2 + 1 : R[X])} : Set R[X]) := by
  have h1 : (X ^ 2 + 1 : R[X]) = X ^ 2 + C 1 := by rw [C_1]
  have hf : (X ^ 2 + 1 : R[X]).Monic := h1 ▸ monic_X_pow_add_C (1 : R) two_ne_zero
  have hdeg : (X ^ 2 + 1 : R[X]).natDegree = 2 := by rw [h1, natDegree_X_pow_add_C]
  rw [Polynomial.X_notMem_ideal_span_singleton_iff hf (by omega)]
  intro heq
  have hne := congrArg natDegree heq
  rw [hdeg, natDegree_X] at hne
  omega

end MonicSpan

section Examples

-- Concrete sanity checks in `ℚ[X]`: `X ∈ (X)`, `X ∉ (X + 1)`, `(X ^ 2) = (X) ^ 2`,
-- `X ∉ (X) ^ 2`, `X ^ 3 ∈ (X) ^ 2`, and `X ∉ (X ^ 2 + 1)`.
example : (X : ℚ[X]) ∈ Ideal.span ({(X : ℚ[X])} : Set ℚ[X]) :=
  (Polynomial.X_mem_ideal_span_singleton_iff monic_X (by rw [natDegree_X])).mpr rfl

example : (X : ℚ[X]) ∉ Ideal.span ({(X + 1 : ℚ[X])} : Set ℚ[X]) := by
  have h1 : (X + 1 : ℚ[X]) = X + C 1 := by rw [C_1]
  have hf : (X + 1 : ℚ[X]).Monic := h1 ▸ monic_X_add_C (1 : ℚ)
  have hdeg : (X + 1 : ℚ[X]).natDegree = 1 := h1 ▸ natDegree_X_add_C (1 : ℚ)
  rw [Polynomial.X_notMem_ideal_span_singleton_iff hf (by omega)]
  intro heq
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) heq
  simp only [coeff_add, coeff_X_zero, coeff_one, ↓reduceIte, zero_add] at hc
  exact one_ne_zero hc

example :
    Ideal.span ({(X ^ 2 : ℚ[X])} : Set ℚ[X]) = (Ideal.span ({(X : ℚ[X])} : Set ℚ[X])) ^ 2 := by
  rw [Ideal.span_singleton_pow]

example : (X : ℚ[X]) ∉ (Ideal.span ({(X : ℚ[X])} : Set ℚ[X])) ^ 2 := by
  rw [Ideal.span_singleton_pow,
    Polynomial.X_notMem_ideal_span_singleton_iff (monic_X_pow 2)
      (by rw [natDegree_X_pow]; exact one_le_two)]
  intro heq
  have hd := congrArg natDegree heq
  rw [natDegree_X, natDegree_X_pow] at hd
  omega

example : (X ^ 3 : ℚ[X]) ∈ (Ideal.span ({(X : ℚ[X])} : Set ℚ[X])) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨X, pow_succ X 2⟩

example : (X : ℚ[X]) ∉ Ideal.span ({(X ^ 2 + 1 : ℚ[X])} : Set ℚ[X]) :=
  Polynomial.X_notMem_span_X_sq_add_one

end Examples

end MonicPolynomialSpan

section SquareAndPow

variable {R : Type*} [CommSemiring R]

/-- If $s \subseteq (\mathrm{span}(s))^2$ in a commutative semiring $R$, then
$\mathrm{span}(s) = (\mathrm{span}(s))^2$. -/
theorem Ideal.span_eq_sq_of_subset_sq {s : Set R} (hs : s ⊆ ((Ideal.span s) ^ 2 : Ideal R)) :
    Ideal.span s = (Ideal.span s) ^ 2 :=
  le_antisymm (Ideal.span_le.mpr hs) (Ideal.pow_le_self two_ne_zero)

/-- In a commutative semiring $R$, if $t \in I$, $m \le n$, and $t^n \mid x$, then $x \in I^m$. -/
theorem Ideal.pow_mem_pow_of_le {I : Ideal R} {t : R} (ht : t ∈ I) {m n : ℕ} (hmn : m ≤ n) {x : R}
    (hdiv : t ^ n ∣ x) : x ∈ I ^ m := by
  rcases hdiv with ⟨c, rfl⟩
  rw [← Nat.add_sub_of_le hmn, pow_add, mul_assoc]
  exact Ideal.mul_mem_right _ (I ^ m) (Ideal.pow_mem_pow ht m)

end SquareAndPow

end PaperLib
