/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.ClassGroup.Basic
public import TauCeti.RingTheory.ClassGroup.ExtendedRelNorm

import Mathlib.Algebra.QuadraticAlgebra.Defs
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Relative Norm Functoriality, Capitulation Torsion, and Coprime-Degree Splitting

This module develops functoriality, capitulation-kernel torsion bounds, coprime-order injectivity,
and coprime-degree direct-product splittings for the relative norm and extended relative norm on
ideal class groups of Dedekind domains, proved unconditionally under standard Lean axioms:

1. **Identity, Tower Transitivity, and Prime Inertia Evaluation**:
   Over any Dedekind domain $R$, both the nonzero-ideal relative norm $N_{R/R}^0$ and the
   class-group relative norm $N_{R/R}$ equal the identity homomorphism
   (`PaperLib.Ideal.relNorm_self`, `PaperLib.Ideal.relNorm0_self`,
   `PaperLib.ClassGroup.relNorm_self`). Along any scalar tower
   $R \to S \to T$ of module-finite torsion-free extensions of Dedekind domains, both $N_{S/R}^0$
   and $N_{S/R}$ compose transitively (`PaperLib.Ideal.relNorm0_relNorm0`,
   `PaperLib.Ideal.relNorm0_comp`, `PaperLib.ClassGroup.relNorm_relNorm`,
   `PaperLib.ClassGroup.relNorm_comp`). When $\mathrm{Frac}(S) / \mathrm{Frac}(R)$ is separable,
   every height-one prime $\mathfrak{P} \in \mathrm{Spec}^1(S)$ lying over
   $\mathfrak{p} = \mathfrak{P} \cap R$ satisfies
   $N_{S/R}([\mathfrak{P}]) = [\mathfrak{p}]^{f(\mathfrak{P} \mid \mathfrak{p})}$
   (`PaperLib.ClassGroup.relNorm_classGroupMk`,
   `PaperLib.ClassGroup.relNorm_classGroupMk_of_inertiaDeg_eq_one`).
2. **Functoriality of the Extended Relative Norm Composite**:
   Along identity and outer-ring specializations, `ClassGroup.extendedRelNormHom` recovers
   `ClassGroup.relNorm` and the degree power endomorphism (`PaperLib.ClassGroup.extendedHom_self`,
   `PaperLib.ClassGroup.extendedHom_extendedHom`, `PaperLib.ClassGroup.extendedHom_comp`,
   `PaperLib.ClassGroup.extendedRelNormHom_self_left`,
   `PaperLib.ClassGroup.extendedRelNormHom_self_outer`). It composes on the right with
   `ClassGroup.extendedHom` along arbitrary torsion-free towers of integral domains $A \to B \to M$
   without requiring $A$ or $B$ to be Dedekind
   (`PaperLib.ClassGroup.extendedRelNormHom_extendedHom`,
   `PaperLib.ClassGroup.extendedRelNormHom_comp_extendedHom`), and on the left with
   `ClassGroup.relNorm` along towers of Dedekind domains $R \to S \to M$
   (`PaperLib.ClassGroup.relNorm_extendedRelNormHom`,
   `PaperLib.ClassGroup.relNorm_comp_extendedRelNormHom`).
3. **Capitulation Torsion and Coprime-Order Injectivity**:
   For any module-finite torsion-free extension $S / R$ of Dedekind domains of positive degree
   $d = \mathrm{rk}_R(S) = [\mathrm{Frac}(S) : \mathrm{Frac}(R)]$, every capitulating class
   $c \in \ker(\mathrm{ext}_{R, S})$ satisfies $c^d = 1$ and has finite order dividing $d$
   (`PaperLib.ClassGroup.pow_finrank_eq_one_of_mem_ker_extendedHom`,
   `PaperLib.ClassGroup.isOfFinOrder_of_mem_ker_extendedHom`,
   `PaperLib.ClassGroup.orderOf_dvd_finrank_of_mem_ker_extendedHom`); elements of order coprime to
   $d$ cannot capitulate nontrivially
   (`PaperLib.ClassGroup.eq_one_of_coprime_orderOf_of_mem_ker_extendedHom`,
   `PaperLib.ClassGroup.eq_of_extendedHom_eq_of_coprime_orderOf_div`), descending ideal principality
   from $S$ to $R$ (`PaperLib.Ideal.isPrincipal_pow_finrank_of_map_isPrincipal`,
   `PaperLib.Ideal.isPrincipal_of_map_isPrincipal_of_coprime_orderOf`,
   `PaperLib.Ideal.isPrincipal_of_ne_bot_of_map_isPrincipal_of_coprime_orderOf`,
   `PaperLib.Ideal.isPrincipal_of_map_isPrincipal_of_coprime_natCard`,
   `PaperLib.Ideal.isPrincipal_map_iff_of_coprime_natCard`).
4. **Coprime-Degree Direct-Product Splitting**:
   Whenever $\lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}}$ is coprime to $d = \mathrm{rk}_R(S)$
   (in particular when $\mathrm{Cl}(R)$ is finite with
   $\gcd(\lvert \mathrm{Cl}(R) \rvert_{\mathrm{nat}}, d) = 1$), raising to the $d$-th power is an
   explicit group automorphism of $\mathrm{Cl}(R)$ (`PaperLib.ClassGroup.coprimePowMulEquiv`),
   $\mathrm{ext}_{R, S}$ is injective (`PaperLib.ClassGroup.extendedHom_injective_of_coprime`),
   $N_{S/R}$ is surjective (`PaperLib.ClassGroup.relNorm_surjective_of_coprime`), the normalized
   retraction $\rho_{S/R} = \varphi_d^{-1} \circ N_{S/R}$
   (`PaperLib.ClassGroup.coprimeRelNormRetract`) splits $\mathrm{ext}_{R, S}$ with kernel
   $\ker(N_{S/R})$, and $\mathrm{Cl}(S)$ decomposes canonically as
   $\mathrm{Cl}(R) \times \ker(N_{S/R})$ (`PaperLib.ClassGroup.coprimeDegreeSplittingEquiv`),
   factoring $\lvert \mathrm{Cl}(S) \rvert_{\mathrm{nat}}$
   (`PaperLib.ClassGroup.natCard_eq_mul_natCard_ker_relNorm`,
   `PaperLib.ClassGroup.natCard_dvd_of_coprime`, and
   `PaperLib.ClassGroup.natCard_le_of_coprime` when $\mathrm{Cl}(S)$ is finite).

## Main definitions

* `PaperLib.ClassGroup.coprimePowMulEquiv`: $d$-th power group automorphism of `ClassGroup R`
  when `Nat.card (ClassGroup R)` is coprime to `d`, with Bézout inverse.
* `PaperLib.ClassGroup.coprimeRelNormRetract`: normalized relative-norm retraction
  $\rho_{S/R} = \varphi_d^{-1} \circ N_{S/R} : \mathrm{Cl}(S) \to^* \mathrm{Cl}(R)$.
* `PaperLib.ClassGroup.coprimeDegreeSplittingEquiv`: canonical multiplicative group isomorphism
  $\mathrm{Cl}(S) \simeq^* \mathrm{Cl}(R) \times \ker(N_{S/R})$.

## Main results

* `PaperLib.Ideal.relNorm_self`, `PaperLib.Ideal.relNorm0_self`,
  `PaperLib.Ideal.relNorm0_self_apply`, `PaperLib.Ideal.relNorm0_relNorm0`,
  `PaperLib.Ideal.relNorm0_comp`, `PaperLib.ClassGroup.relNorm_self`,
  `PaperLib.ClassGroup.relNorm_self_apply`, `PaperLib.ClassGroup.relNorm_relNorm`,
  `PaperLib.ClassGroup.relNorm_comp`, `PaperLib.ClassGroup.relNorm_classGroupMk`: identity,
  tower transitivity, and separable height-one prime evaluation of the relative norm.
* `PaperLib.ClassGroup.extendedHom_self`, `PaperLib.ClassGroup.extendedHom_self_apply`,
  `PaperLib.ClassGroup.extendedHom_extendedHom`, `PaperLib.ClassGroup.extendedHom_comp`,
  `PaperLib.ClassGroup.extendedRelNormHom_self_left`,
  `PaperLib.ClassGroup.extendedRelNormHom_self_left_apply`,
  `PaperLib.ClassGroup.extendedRelNormHom_self_outer`,
  `PaperLib.ClassGroup.extendedRelNormHom_self_outer_apply`,
  `PaperLib.ClassGroup.extendedRelNormHom_extendedHom`,
  `PaperLib.ClassGroup.extendedRelNormHom_comp_extendedHom`,
  `PaperLib.ClassGroup.relNorm_extendedRelNormHom`,
  `PaperLib.ClassGroup.relNorm_comp_extendedRelNormHom`: functoriality of
  `ClassGroup.extendedHom` on domains and `ClassGroup.extendedRelNormHom`.
* `PaperLib.ClassGroup.pow_finrank_eq_one_of_mem_ker_extendedHom`,
  `PaperLib.ClassGroup.orderOf_dvd_finrank_of_mem_ker_extendedHom`,
  `PaperLib.ClassGroup.eq_one_of_coprime_orderOf_of_mem_ker_extendedHom`,
  `PaperLib.ClassGroup.eq_of_extendedHom_eq_of_coprime_orderOf_div`,
  `PaperLib.Ideal.isPrincipal_pow_finrank_of_map_isPrincipal`,
  `PaperLib.Ideal.isPrincipal_of_map_isPrincipal_of_coprime_orderOf`,
  `PaperLib.Ideal.isPrincipal_of_ne_bot_of_map_isPrincipal_of_coprime_orderOf`,
  `PaperLib.Ideal.isPrincipal_of_map_isPrincipal_of_coprime_natCard`,
  `PaperLib.Ideal.isPrincipal_map_iff_of_coprime_natCard`: capitulation-kernel torsion and
  principality descent.
* `PaperLib.ClassGroup.extendedHom_injective_of_coprime`,
  `PaperLib.ClassGroup.relNorm_surjective_of_coprime`,
  `PaperLib.ClassGroup.coprimeRelNormRetract_extendedHom`,
  `PaperLib.ClassGroup.ker_coprimeRelNormRetract`,
  `PaperLib.ClassGroup.natCard_eq_mul_natCard_ker_relNorm`,
  `PaperLib.ClassGroup.natCard_dvd_of_coprime`,
  `PaperLib.ClassGroup.natCard_le_of_coprime`: coprime-degree injectivity, norm surjectivity,
  retraction splitting, and class-number factorization.

## References

* [G. J. Janusz, *Algebraic Number Fields*][janusz1996] (1996), Graduate Studies in Mathematics 7,
  Ch. I, Sections 4--10, ISBN 0-8218-0429-4, Zbl 0854.11001.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, Sections 6, 8, and 12, doi:10.1007/978-3-662-03983-0, ISBN
  3-540-65399-6.

## Tags

ideal class group, relative norm, capitulation, Dedekind domain
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra

namespace PaperLib

/-! ### Identity, tower transitivity, and prime inertia evaluation of the relative norm -/

namespace Ideal

section Self

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- Over a Dedekind domain `R`, the relative ideal norm `Ideal.relNorm R` of `R` over itself acts
as the identity on ideals. -/
@[simp]
theorem relNorm_self (I : Ideal R) : Ideal.relNorm R I = I := by
  simpa using Ideal.relNorm_algebraMap R I

/-- Over a Dedekind domain `R`, the nonzero-ideal relative norm `Ideal.relNorm0 R` equals the
identity monoid homomorphism on `(Ideal R)⁰`. -/
@[simp]
theorem relNorm0_self : Ideal.relNorm0 R = MonoidHom.id (Ideal R)⁰ := by
  ext I : 2
  rw [Ideal.coe_relNorm0, MonoidHom.id_apply, Ideal.relNorm_self]

variable {R} in
/-- Pointwise evaluation of `PaperLib.Ideal.relNorm0_self` on a nonzero ideal `I : (Ideal R)⁰`. -/
theorem relNorm0_self_apply (I : (Ideal R)⁰) : Ideal.relNorm0 R I = I := by
  rw [relNorm0_self, MonoidHom.id_apply]

end Self

section Tower

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsDedekindDomain R] [IsDedekindDomain S] [IsDedekindDomain T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Finite R S] [Module.IsTorsionFree R S]
  [Module.Finite S T] [Module.IsTorsionFree S T]
  [Module.Finite R T] [Module.IsTorsionFree R T]

/-- Along a scalar tower `R → S → T` of module-finite torsion-free extensions of Dedekind domains,
applying `Ideal.relNorm0 S` followed by `Ideal.relNorm0 R` agrees with `Ideal.relNorm0 R`. -/
@[simp]
theorem relNorm0_relNorm0 (J : (Ideal T)⁰) :
    Ideal.relNorm0 R (Ideal.relNorm0 S J) = Ideal.relNorm0 R J :=
  Subtype.ext <| by
    rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, Ideal.coe_relNorm0,
      Ideal.relNorm_relNorm R S (J : Ideal T)]

variable (R S T) in
/-- Tower transitivity of `Ideal.relNorm0` as an equality of monoid homomorphisms
`(Ideal T)⁰ →* (Ideal R)⁰`. -/
theorem relNorm0_comp :
    (Ideal.relNorm0 (S := S) R).comp (Ideal.relNorm0 (S := T) S) =
      Ideal.relNorm0 (S := T) R := by
  ext J : 1
  exact relNorm0_relNorm0 (S := S) J

end Tower

end Ideal

namespace ClassGroup

section RelNormTower

section Self

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- Over a Dedekind domain `R`, the class-group relative norm `ClassGroup.relNorm R` equals the
identity monoid homomorphism on `ClassGroup R`. -/
@[simp]
theorem relNorm_self : ClassGroup.relNorm R = MonoidHom.id (ClassGroup R) := by
  ext c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.relNorm_mk0, PaperLib.Ideal.relNorm0_self_apply, MonoidHom.id_apply]

variable {R} in
/-- Pointwise evaluation of `PaperLib.ClassGroup.relNorm_self` on an ideal class
`c : ClassGroup R`. -/
theorem relNorm_self_apply (c : ClassGroup R) : ClassGroup.relNorm R c = c := by
  rw [relNorm_self, MonoidHom.id_apply]

end Self

section Tower

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsDedekindDomain R] [IsDedekindDomain S] [IsDedekindDomain T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  [Module.Finite R S] [Module.IsTorsionFree R S]
  [Module.Finite S T] [Module.IsTorsionFree S T]
  [Module.Finite R T] [Module.IsTorsionFree R T]

/-- Along a scalar tower `R → S → T` of module-finite torsion-free extensions of Dedekind domains,
taking the class-group relative norm from `T` to `S` and then from `S` to `R` agrees with the
relative norm from `T` to `R`. -/
@[simp]
theorem relNorm_relNorm (c : ClassGroup T) :
    ClassGroup.relNorm R (ClassGroup.relNorm S c) = ClassGroup.relNorm R c := by
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0, ClassGroup.relNorm_mk0,
    Ideal.relNorm0_relNorm0]

variable (R S T) in
/-- Tower transitivity of `ClassGroup.relNorm` as an equality of monoid homomorphisms
`ClassGroup T →* ClassGroup R`. -/
theorem relNorm_comp :
    (ClassGroup.relNorm (S := S) R).comp (ClassGroup.relNorm (S := T) S) =
      ClassGroup.relNorm (S := T) R := by
  ext c
  exact ClassGroup.relNorm_relNorm c

end Tower

section PrimeInertia

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

/-- For a module-finite torsion-free extension `S / R` of Dedekind domains with separable fraction
field extension, the relative norm of the class of a height-one prime `w` of `S` equals the class
of its contraction `w.under R` raised to the residue inertia degree `w.asIdeal.inertiaDeg R`. -/
@[simp]
theorem relNorm_classGroupMk (w : HeightOneSpectrum S) :
    ClassGroup.relNorm R w.classGroupMk =
      (w.under R).classGroupMk ^ w.asIdeal.inertiaDeg R := by
  have hw := w.isMaximal
  have hu := (w.under R).isMaximal
  have hnorm : Ideal.relNorm0 R ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ =
      ⟨(w.under R).asIdeal, mem_nonZeroDivisors_of_ne_zero (w.under R).ne_bot⟩ ^
        w.asIdeal.inertiaDeg R := by
    ext1
    simp only [Ideal.coe_relNorm0, SubmonoidClass.coe_pow]
    exact Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under R).asIdeal
  rw [w.classGroupMk_eq_mk0, ClassGroup.relNorm_mk0, hnorm, map_pow,
    (w.under R).classGroupMk_eq_mk0]

/-- When a height-one prime `w` of `S` has residue inertia degree `1` over `R` in a separable
extension of Dedekind domains, `ClassGroup.relNorm R` sends `w.classGroupMk` directly to
`(w.under R).classGroupMk`. -/
theorem relNorm_classGroupMk_of_inertiaDeg_eq_one {w : HeightOneSpectrum S}
    (hw : w.asIdeal.inertiaDeg R = 1) :
    ClassGroup.relNorm R w.classGroupMk = (w.under R).classGroupMk := by
  rw [relNorm_classGroupMk, hw, pow_one]

end PrimeInertia

end RelNormTower

/-! ### Functoriality of `ClassGroup.extendedHom` on domains and `ClassGroup.extendedRelNormHom` -/

section ExtendedRelNormFunctoriality

section ExtendedHomDomain

private theorem extendedHom_eq_map_apply {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] (c : ClassGroup A) :
    ClassGroup.extendedHom A B c =
      ClassGroup.map (algebraMap A B) (FaithfulSMul.algebraMap_injective A B) c := by
  induction c using QuotientGroup.induction_on with
  | H α => rw [ClassGroup.extendedHom_quotientMk, ClassGroup.map_quotientMk]

/-- Over any integral domain `A`, `ClassGroup.extendedHom A A` is the identity monoid homomorphism
on `ClassGroup A`. -/
@[simp]
theorem extendedHom_self (A : Type*) [CommRing A] [IsDomain A] :
    ClassGroup.extendedHom A A = MonoidHom.id (ClassGroup A) := by
  ext c
  rw [extendedHom_eq_map_apply, MonoidHom.id_apply]
  convert ClassGroup.map_id c

/-- Pointwise evaluation of `PaperLib.ClassGroup.extendedHom_self` on an ideal class
`c : ClassGroup A`. -/
theorem extendedHom_self_apply {A : Type*} [CommRing A] [IsDomain A] (c : ClassGroup A) :
    ClassGroup.extendedHom A A c = c := by
  rw [extendedHom_self, MonoidHom.id_apply]

/-- Along any scalar tower `A → B → C` of torsion-free extensions of integral domains (without any
Dedekind assumption), extending an ideal class from `A` to `B` and then from `B` to `C` agrees
with extending directly from `A` to `C`. -/
theorem extendedHom_extendedHom {A B C : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    [Algebra A B] [Module.IsTorsionFree A B]
    [Algebra B C] [Module.IsTorsionFree B C]
    [Algebra A C] [IsScalarTower A B C] [Module.IsTorsionFree A C]
    (c : ClassGroup A) :
    ClassGroup.extendedHom B C (ClassGroup.extendedHom A B c) =
      ClassGroup.extendedHom A C c := by
  rw [extendedHom_eq_map_apply, extendedHom_eq_map_apply, extendedHom_eq_map_apply,
    ClassGroup.map_map]
  have halg : (algebraMap B C).comp (algebraMap A B) = algebraMap A C :=
    (IsScalarTower.algebraMap_eq A B C).symm
  congr!

/-- Composition functoriality of `ClassGroup.extendedHom` along any scalar tower `A → B → C` of
torsion-free extensions of integral domains, without any Dedekind assumption. -/
theorem extendedHom_comp (A B C : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    [Algebra A B] [Module.IsTorsionFree A B]
    [Algebra B C] [Module.IsTorsionFree B C]
    [Algebra A C] [IsScalarTower A B C] [Module.IsTorsionFree A C] :
    (ClassGroup.extendedHom B C).comp (ClassGroup.extendedHom A B) =
      ClassGroup.extendedHom A C := by
  ext c
  exact extendedHom_extendedHom c

end ExtendedHomDomain

section SelfSpecializations

variable (M R : Type*) [CommRing M] [CommRing R] [IsDedekindDomain M] [IsDedekindDomain R]
  [Algebra R M] [Module.Finite R M] [Module.IsTorsionFree R M]

/-- When the source ring coincides with the intermediate Dedekind domain `M`,
`ClassGroup.extendedRelNormHom M M R` reduces to `ClassGroup.relNorm R`. -/
@[simp]
theorem extendedRelNormHom_self_left :
    ClassGroup.extendedRelNormHom M M R = ClassGroup.relNorm R := by
  ext c
  rw [ClassGroup.extendedRelNormHom_apply, extendedHom_self_apply]

/-- Pointwise evaluation of `PaperLib.ClassGroup.extendedRelNormHom_self_left`. -/
theorem extendedRelNormHom_self_left_apply (c : ClassGroup M) :
    ClassGroup.extendedRelNormHom M M R c = ClassGroup.relNorm R c := by
  rw [extendedRelNormHom_self_left]

/-- When the source and target rings both equal the base Dedekind domain `R` of a module-finite
torsion-free extension `M / R`, `ClassGroup.extendedRelNormHom R M R` equals the
`Module.finrank R M`-th power endomorphism on `ClassGroup R`. -/
@[simp]
theorem extendedRelNormHom_self_outer :
    ClassGroup.extendedRelNormHom R M R = powMonoidHom (Module.finrank R M) := by
  ext c
  rw [ClassGroup.extendedRelNormHom_apply, ClassGroup.relNorm_extendedHom, powMonoidHom_apply]

/-- Pointwise evaluation of `PaperLib.ClassGroup.extendedRelNormHom_self_outer`. -/
theorem extendedRelNormHom_self_outer_apply (c : ClassGroup R) :
    ClassGroup.extendedRelNormHom R M R c = c ^ Module.finrank R M := by
  rw [extendedRelNormHom_self_outer, powMonoidHom_apply]

end SelfSpecializations

section PrecomposeExtendedHom

variable {A B M R : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [CommRing M] [IsDedekindDomain M] [CommRing R] [IsDedekindDomain R]
  [Algebra A B] [Module.IsTorsionFree A B]
  [Algebra B M] [Module.IsTorsionFree B M]
  [Algebra A M] [IsScalarTower A B M] [Module.IsTorsionFree A M]
  [Algebra R M] [Module.Finite R M] [Module.IsTorsionFree R M]

/-- Pre-composing `ClassGroup.extendedRelNormHom B M R` with `ClassGroup.extendedHom A B` along a
scalar tower `A → B → M` of torsion-free extensions of integral domains yields
`ClassGroup.extendedRelNormHom A M R`. -/
@[simp]
theorem extendedRelNormHom_extendedHom (c : ClassGroup A) :
    ClassGroup.extendedRelNormHom B M R (ClassGroup.extendedHom A B c) =
      ClassGroup.extendedRelNormHom A M R c := by
  rw [ClassGroup.extendedRelNormHom_apply, ClassGroup.extendedRelNormHom_apply,
    extendedHom_extendedHom]

variable (A B M R) in
/-- Pre-composition functoriality of `ClassGroup.extendedRelNormHom` with `ClassGroup.extendedHom`
as an equality of monoid homomorphisms `ClassGroup A →* ClassGroup R`. -/
theorem extendedRelNormHom_comp_extendedHom :
    (ClassGroup.extendedRelNormHom B M R).comp (ClassGroup.extendedHom A B) =
      ClassGroup.extendedRelNormHom A M R := by
  ext c
  exact extendedRelNormHom_extendedHom c

end PrecomposeExtendedHom

section PostcomposeRelNorm

variable {A R S M : Type*} [CommRing A] [IsDomain A]
  [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [CommRing M] [IsDedekindDomain M]
  [Algebra A M] [Module.IsTorsionFree A M]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  [Algebra S M] [Module.Finite S M] [Module.IsTorsionFree S M]
  [Algebra R M] [IsScalarTower R S M] [Module.Finite R M] [Module.IsTorsionFree R M]

/-- Post-composing `ClassGroup.extendedRelNormHom A M S` with `ClassGroup.relNorm R` along a
scalar tower `R → S → M` of module-finite torsion-free extensions of Dedekind domains yields
`ClassGroup.extendedRelNormHom A M R`. -/
@[simp]
theorem relNorm_extendedRelNormHom (c : ClassGroup A) :
    ClassGroup.relNorm R (ClassGroup.extendedRelNormHom A M S c) =
      ClassGroup.extendedRelNormHom A M R c := by
  rw [ClassGroup.extendedRelNormHom_apply, ClassGroup.extendedRelNormHom_apply,
    ClassGroup.relNorm_relNorm]

variable (A R S M) in
/-- Post-composition functoriality of `ClassGroup.extendedRelNormHom` with `ClassGroup.relNorm`
as an equality of monoid homomorphisms `ClassGroup A →* ClassGroup R`. -/
theorem relNorm_comp_extendedRelNormHom :
    (ClassGroup.relNorm R).comp (ClassGroup.extendedRelNormHom A M S) =
      ClassGroup.extendedRelNormHom A M R := by
  ext c
  exact relNorm_extendedRelNormHom c

end PostcomposeRelNorm

end ExtendedRelNormFunctoriality

/-! ### Capitulation-kernel torsion and coprime-order injectivity -/

section CapitulationTorsion

section DedekindCapitulation

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- Every ideal class `c ∈ ker(ClassGroup.extendedHom R S)` is annihilated by raising to the
extension degree `Module.finrank R S`. -/
theorem pow_finrank_eq_one_of_mem_ker_extendedHom {c : ClassGroup R}
    (hc : c ∈ (ClassGroup.extendedHom R S).ker) :
    c ^ Module.finrank R S = 1 := by
  rw [← ClassGroup.relNorm_extendedHom (S := S) c, MonoidHom.mem_ker.mp hc, map_one]

/-- Every ideal class in `ker(ClassGroup.extendedHom R S)` has finite multiplicative order in
`ClassGroup R`. -/
theorem isOfFinOrder_of_mem_ker_extendedHom {c : ClassGroup R}
    (hc : c ∈ (ClassGroup.extendedHom R S).ker) :
    IsOfFinOrder c :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Module.finrank R S, Module.finrank_pos, pow_finrank_eq_one_of_mem_ker_extendedHom hc⟩

/-- The multiplicative order of every ideal class in `ker(ClassGroup.extendedHom R S)` divides
`Module.finrank R S`. -/
theorem orderOf_dvd_finrank_of_mem_ker_extendedHom {c : ClassGroup R}
    (hc : c ∈ (ClassGroup.extendedHom R S).ker) :
    orderOf c ∣ Module.finrank R S :=
  orderOf_dvd_of_pow_eq_one (pow_finrank_eq_one_of_mem_ker_extendedHom hc)

/-- An ideal class `c ∈ ker(ClassGroup.extendedHom R S)` whose order is coprime to
`Module.finrank R S` is trivial. -/
theorem eq_one_of_coprime_orderOf_of_mem_ker_extendedHom {c : ClassGroup R}
    (hcop : (orderOf c).Coprime (Module.finrank R S))
    (hc : c ∈ (ClassGroup.extendedHom R S).ker) :
    c = 1 := by
  have hdvd : orderOf c ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl (orderOf_dvd_finrank_of_mem_ker_extendedHom hc)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

/-- If two classes `c₁, c₂ : ClassGroup R` have equal extensions in `ClassGroup S` and `c₁ / c₂`
has order coprime to `Module.finrank R S`, then `c₁ = c₂`. -/
theorem eq_of_extendedHom_eq_of_coprime_orderOf_div {c₁ c₂ : ClassGroup R}
    (heq : ClassGroup.extendedHom R S c₁ = ClassGroup.extendedHom R S c₂)
    (hcop : (orderOf (c₁ / c₂)).Coprime (Module.finrank R S)) :
    c₁ = c₂ := by
  have hker : c₁ / c₂ ∈ (ClassGroup.extendedHom R S).ker := by
    rw [MonoidHom.mem_ker, map_div, heq, div_self']
  exact div_eq_one.mp (eq_one_of_coprime_orderOf_of_mem_ker_extendedHom hcop hker)

end DedekindCapitulation

end CapitulationTorsion

end ClassGroup

namespace Ideal

section DedekindCapitulation

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- If an ideal `I : Ideal R` becomes principal upon extension to `S`, then `I ^ finrank R S` is
principal in `R`. -/
theorem isPrincipal_pow_finrank_of_map_isPrincipal {I : Ideal R}
    (hI : (I.map (algebraMap R S)).IsPrincipal) :
    (I ^ Module.finrank R S).IsPrincipal := by
  rcases eq_or_ne I ⊥ with rfl | hI0
  · rw [← Ideal.zero_eq_bot, zero_pow (Module.finrank_pos (R := R) (M := S)).ne']
    exact bot_isPrincipal
  have hmem : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  have hker : ClassGroup.mk0 ⟨I, hmem⟩ ∈ (ClassGroup.extendedHom R S).ker := by
    rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk0]
    exact (ClassGroup.mk0_eq_one_iff _).mpr hI
  have hpow := ClassGroup.pow_finrank_eq_one_of_mem_ker_extendedHom hker
  rw [← map_pow, SubmonoidClass.mk_pow] at hpow
  exact (ClassGroup.mk0_eq_one_iff (pow_mem hmem _)).mp hpow

/-- If a nonzero ideal `I : (Ideal R)⁰` becomes principal in `S` and its class in `ClassGroup R`
has order coprime to `Module.finrank R S`, then `I` is principal in `R`. -/
theorem isPrincipal_of_map_isPrincipal_of_coprime_orderOf {I : (Ideal R)⁰}
    (hI : ((I : Ideal R).map (algebraMap R S)).IsPrincipal)
    (hcop : (orderOf (ClassGroup.mk0 I)).Coprime (Module.finrank R S)) :
    (I : Ideal R).IsPrincipal := by
  have hker : ClassGroup.mk0 I ∈ (ClassGroup.extendedHom R S).ker := by
    rw [MonoidHom.mem_ker, ClassGroup.extendedHom_mk0]
    exact (ClassGroup.mk0_eq_one_iff _).mpr hI
  exact (ClassGroup.mk0_eq_one_iff I.2).mp
    (ClassGroup.eq_one_of_coprime_orderOf_of_mem_ker_extendedHom hcop hker)

/-- Variant of `PaperLib.Ideal.isPrincipal_of_map_isPrincipal_of_coprime_orderOf` stated directly
on a nonzero ideal `I : Ideal R` (`I ≠ ⊥`). -/
theorem isPrincipal_of_ne_bot_of_map_isPrincipal_of_coprime_orderOf {I : Ideal R}
    (hI0 : I ≠ ⊥) (hI : (I.map (algebraMap R S)).IsPrincipal)
    (hcop :
      (orderOf (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩)).Coprime
        (Module.finrank R S)) :
    I.IsPrincipal :=
  isPrincipal_of_map_isPrincipal_of_coprime_orderOf
    (I := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩) hI hcop

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S` (in particular when
`ClassGroup R` is finite of cardinality coprime to `Module.finrank R S`), any ideal of `R` whose
extension to `S` is principal is already principal in `R`. -/
theorem isPrincipal_of_map_isPrincipal_of_coprime_natCard
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) {I : Ideal R}
    (hI : (I.map (algebraMap R S)).IsPrincipal) :
    I.IsPrincipal := by
  rcases eq_or_ne I ⊥ with rfl | hI0
  · exact bot_isPrincipal
  let I₀ : (Ideal R)⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  have hord : orderOf (ClassGroup.mk0 I₀) ∣ Nat.card (ClassGroup R) :=
    orderOf_dvd_natCard (ClassGroup.mk0 I₀)
  exact isPrincipal_of_map_isPrincipal_of_coprime_orderOf (I := I₀) hI
    (hcop.coprime_dvd_left hord)

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`, an ideal of `R` becomes
principal in `S` if and only if it is principal in `R`. -/
theorem isPrincipal_map_iff_of_coprime_natCard
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) {I : Ideal R} :
    (I.map (algebraMap R S)).IsPrincipal ↔ I.IsPrincipal :=
  ⟨isPrincipal_of_map_isPrincipal_of_coprime_natCard hcop,
    fun hI ↦ hI.map_ringHom (algebraMap R S)⟩

end DedekindCapitulation

end Ideal

namespace ClassGroup

/-! ### Coprime-degree direct-product splitting of ideal class groups -/

section CoprimeDegreeSplitting

section CoprimePow

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem zpow_bezout_eq_self {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) (c : ClassGroup R) :
    c ^ ((d : ℤ) * Int.gcdB (Nat.card (ClassGroup R) : ℤ) (d : ℤ)) = c := by
  set h : ℕ := Nat.card (ClassGroup R)
  have hgcd : ((Int.gcd (h : ℤ) (d : ℤ) : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one]
  have hbez : (h : ℤ) * Int.gcdA (h : ℤ) (d : ℤ) + (d : ℤ) * Int.gcdB (h : ℤ) (d : ℤ) = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hgcd]
  have hch : c ^ (h : ℤ) = 1 := by
    rw [zpow_natCast]
    exact pow_card_eq_one'
  calc
    c ^ ((d : ℤ) * Int.gcdB (h : ℤ) (d : ℤ))
        = (c ^ (h : ℤ)) ^ Int.gcdA (h : ℤ) (d : ℤ) *
            c ^ ((d : ℤ) * Int.gcdB (h : ℤ) (d : ℤ)) := by
          rw [hch, one_zpow, one_mul]
    _ = c ^ ((h : ℤ) * Int.gcdA (h : ℤ) (d : ℤ) + (d : ℤ) * Int.gcdB (h : ℤ) (d : ℤ)) := by
          rw [← zpow_mul, zpow_add]
    _ = c := by rw [hbez, zpow_one]

/-- When `Nat.card (ClassGroup R)` is coprime to `d` (in particular when `ClassGroup R` is finite
of cardinality coprime to `d = Module.finrank R S`; note that if `ClassGroup R` is infinite then
`Nat.card (ClassGroup R) = 0`, so coprimality forces `d = 1`), raising to the `d`-th power defines
an explicit multiplicative automorphism of `ClassGroup R` whose inverse is given by raising to the
Bézout exponent `Int.gcdB (Nat.card (ClassGroup R)) d`. -/
noncomputable def coprimePowMulEquiv {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) :
    ClassGroup R ≃* ClassGroup R where
  toFun c := c ^ d
  invFun c := c ^ Int.gcdB (Nat.card (ClassGroup R) : ℤ) (d : ℤ)
  left_inv c := by
    dsimp only
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_bezout_eq_self hcop c
  right_inv c := by
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
    exact zpow_bezout_eq_self hcop c
  map_mul' a b := mul_pow a b d

/-- As a monoid homomorphism, `PaperLib.ClassGroup.coprimePowMulEquiv hcop` equals
`powMonoidHom d`. -/
theorem coprimePowMulEquiv_toMonoidHom {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) :
    (coprimePowMulEquiv hcop).toMonoidHom = powMonoidHom d := by
  ext c
  simp [coprimePowMulEquiv]

/-- `PaperLib.ClassGroup.coprimePowMulEquiv hcop` maps `c` to `c ^ d`. -/
@[simp, grind =]
theorem coprimePowMulEquiv_apply {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) (c : ClassGroup R) :
    coprimePowMulEquiv hcop c = c ^ d := by
  simp [coprimePowMulEquiv]

/-- Explicit Bézout-exponent formula for `(coprimePowMulEquiv hcop).symm`. -/
theorem coprimePowMulEquiv_symm_apply {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) (c : ClassGroup R) :
    (coprimePowMulEquiv hcop).symm c =
      c ^ Int.gcdB (Nat.card (ClassGroup R) : ℤ) (d : ℤ) := by
  simp [coprimePowMulEquiv]

/-- `(PaperLib.ClassGroup.coprimePowMulEquiv hcop).symm` cancels the `d`-th power on
`ClassGroup R`. -/
@[simp]
theorem coprimePowMulEquiv_symm_pow {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) (c : ClassGroup R) :
    (coprimePowMulEquiv hcop).symm (c ^ d) = c := by
  rw [← coprimePowMulEquiv_apply hcop c]
  exact (coprimePowMulEquiv hcop).symm_apply_apply c

/-- Raising `(PaperLib.ClassGroup.coprimePowMulEquiv hcop).symm c` to the `d`-th power recovers
`c`. -/
@[simp]
theorem coprimePowMulEquiv_pow_symm {d : ℕ}
    (hcop : (Nat.card (ClassGroup R)).Coprime d) (c : ClassGroup R) :
    ((coprimePowMulEquiv hcop).symm c) ^ d = c := by
  rw [← coprimePowMulEquiv_apply hcop]
  exact (coprimePowMulEquiv hcop).apply_symm_apply c

end CoprimePow

section Splitting

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

private lemma relNorm_comp_extendedHom_eq_coprimePowMulEquiv
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    ClassGroup.relNorm R ∘ ClassGroup.extendedHom R S = coprimePowMulEquiv hcop := by
  funext c
  rw [Function.comp_apply, ClassGroup.relNorm_extendedHom, coprimePowMulEquiv_apply]

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`, the extension homomorphism
`ClassGroup.extendedHom R S` is injective. -/
theorem extendedHom_injective_of_coprime
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    Function.Injective (ClassGroup.extendedHom R S) := by
  refine Function.Injective.of_comp (f := ClassGroup.relNorm R) ?_
  rw [relNorm_comp_extendedHom_eq_coprimePowMulEquiv hcop]
  exact (coprimePowMulEquiv hcop).injective

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`, the relative norm
homomorphism `ClassGroup.relNorm R : ClassGroup S →* ClassGroup R` is surjective. -/
theorem relNorm_surjective_of_coprime
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    Function.Surjective (ClassGroup.relNorm (S := S) R) := by
  refine Function.Surjective.of_comp (g := ClassGroup.extendedHom R S) ?_
  rw [relNorm_comp_extendedHom_eq_coprimePowMulEquiv hcop]
  exact (coprimePowMulEquiv hcop).surjective

/-- The normalized relative-norm retraction `ρ_{S/R} := φ_d⁻¹ ∘ N_{S/R} : ClassGroup S →*
ClassGroup R` splitting `ClassGroup.extendedHom R S` when `Nat.card (ClassGroup R)` is coprime to
`Module.finrank R S`. -/
noncomputable def coprimeRelNormRetract
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    ClassGroup S →* ClassGroup R :=
  (coprimePowMulEquiv hcop).symm.toMonoidHom.comp (ClassGroup.relNorm R)

/-- Pointwise evaluation of `PaperLib.ClassGroup.coprimeRelNormRetract` via
`(coprimePowMulEquiv hcop).symm` and `ClassGroup.relNorm R`. -/
@[grind =]
theorem coprimeRelNormRetract_apply
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (y : ClassGroup S) :
    coprimeRelNormRetract hcop y = (coprimePowMulEquiv hcop).symm (ClassGroup.relNorm R y) := by
  rw [coprimeRelNormRetract, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- `PaperLib.ClassGroup.coprimeRelNormRetract hcop` retracts `ClassGroup.extendedHom R S`
pointwise. -/
@[simp, grind =]
theorem coprimeRelNormRetract_extendedHom
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (c : ClassGroup R) :
    coprimeRelNormRetract hcop (ClassGroup.extendedHom R S c) = c := by
  rw [coprimeRelNormRetract_apply, ClassGroup.relNorm_extendedHom, coprimePowMulEquiv_symm_pow]

/-- `PaperLib.ClassGroup.coprimeRelNormRetract hcop` is a left inverse to
`ClassGroup.extendedHom R S` as a monoid homomorphism. -/
theorem coprimeRelNormRetract_comp_extendedHom
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    (coprimeRelNormRetract hcop).comp (ClassGroup.extendedHom R S) =
      MonoidHom.id (ClassGroup R) := by
  ext c
  exact coprimeRelNormRetract_extendedHom hcop c

/-- The kernel of the normalized retraction `PaperLib.ClassGroup.coprimeRelNormRetract hcop`
coincides with `ker(ClassGroup.relNorm R)`. -/
@[simp]
theorem ker_coprimeRelNormRetract
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    (coprimeRelNormRetract hcop).ker = (ClassGroup.relNorm (S := S) R).ker := by
  ext y
  simp only [MonoidHom.mem_ker, coprimeRelNormRetract_apply, MulEquiv.map_eq_one_iff]

/-- Pointwise kernel characterization of `PaperLib.ClassGroup.coprimeRelNormRetract hcop`:
`coprimeRelNormRetract hcop y = 1 ↔ ClassGroup.relNorm R y = 1`. -/
theorem coprimeRelNormRetract_eq_one_iff
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (y : ClassGroup S) :
    coprimeRelNormRetract hcop y = 1 ↔ ClassGroup.relNorm R y = 1 := by
  rw [← MonoidHom.mem_ker, ker_coprimeRelNormRetract, MonoidHom.mem_ker]

/-- For every `y : ClassGroup S`, twisting `y` by the inverse of its retracted extension produces
an element of `ker(ClassGroup.relNorm R)`. -/
theorem mul_inv_extendedHom_coprimeRelNormRetract_mem_ker
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (y : ClassGroup S) :
    y * (ClassGroup.extendedHom R S (coprimeRelNormRetract hcop y))⁻¹ ∈
      (ClassGroup.relNorm (S := S) R).ker := by
  rw [← ker_coprimeRelNormRetract hcop, MonoidHom.mem_ker, map_mul, map_inv,
    coprimeRelNormRetract_extendedHom, mul_inv_cancel]

/-- Canonical direct-product isomorphism `ClassGroup S ≃* ClassGroup R × (ClassGroup.relNorm R).ker`
for a module-finite torsion-free extension `S / R` of Dedekind domains when
`Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`. -/
noncomputable def coprimeDegreeSplittingEquiv
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    ClassGroup S ≃* ClassGroup R × (ClassGroup.relNorm (S := S) R).ker where
  toFun y :=
    (coprimeRelNormRetract hcop y,
      ⟨y * (ClassGroup.extendedHom R S (coprimeRelNormRetract hcop y))⁻¹,
        mul_inv_extendedHom_coprimeRelNormRetract_mem_ker hcop y⟩)
  invFun p := ClassGroup.extendedHom R S p.1 * (p.2 : ClassGroup S)
  left_inv y := by
    dsimp only
    rw [mul_comm (ClassGroup.extendedHom R S _), inv_mul_cancel_right]
  right_inv := by
    rintro ⟨c, z, hz⟩
    have hz' : coprimeRelNormRetract hcop z = 1 :=
      (coprimeRelNormRetract_eq_one_iff hcop z).mpr (MonoidHom.mem_ker.mp hz)
    have hfst : coprimeRelNormRetract hcop (ClassGroup.extendedHom R S c * z) = c := by
      rw [map_mul, coprimeRelNormRetract_extendedHom, hz', mul_one]
    ext
    · exact hfst
    · dsimp only
      rw [hfst, mul_comm (ClassGroup.extendedHom R S c) z, mul_inv_cancel_right]
  map_mul' x y := by
    ext
    · exact map_mul (coprimeRelNormRetract hcop) x y
    · simp only [Prod.snd_mul, Subgroup.coe_mul]
      rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

/-- The first component of `PaperLib.ClassGroup.coprimeDegreeSplittingEquiv hcop y` is
`coprimeRelNormRetract hcop y`. -/
@[simp, grind =]
theorem coprimeDegreeSplittingEquiv_apply_fst
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (y : ClassGroup S) :
    (coprimeDegreeSplittingEquiv hcop y).1 = coprimeRelNormRetract hcop y := by
  simp [coprimeDegreeSplittingEquiv]

/-- The underlying `ClassGroup S` value of the second component of
`PaperLib.ClassGroup.coprimeDegreeSplittingEquiv hcop y` is
`y * (ClassGroup.extendedHom R S (coprimeRelNormRetract hcop y))⁻¹`. -/
@[simp, grind =]
theorem coprimeDegreeSplittingEquiv_apply_snd_coe
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (y : ClassGroup S) :
    ((coprimeDegreeSplittingEquiv hcop y).2 : ClassGroup S) =
      y * (ClassGroup.extendedHom R S (coprimeRelNormRetract hcop y))⁻¹ := by
  simp [coprimeDegreeSplittingEquiv]

/-- The inverse of `PaperLib.ClassGroup.coprimeDegreeSplittingEquiv hcop` sends `(c, z)` to
`ClassGroup.extendedHom R S c * z`. -/
@[simp, grind =]
theorem coprimeDegreeSplittingEquiv_symm_apply
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S))
    (p : ClassGroup R × (ClassGroup.relNorm (S := S) R).ker) :
    (coprimeDegreeSplittingEquiv hcop).symm p =
      ClassGroup.extendedHom R S p.1 * (p.2 : ClassGroup S) := by
  simp [coprimeDegreeSplittingEquiv]

/-- `PaperLib.ClassGroup.coprimeDegreeSplittingEquiv hcop` maps `ClassGroup.extendedHom R S c` to
`(c, 1)`. -/
@[simp]
theorem coprimeDegreeSplittingEquiv_extendedHom
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) (c : ClassGroup R) :
    coprimeDegreeSplittingEquiv hcop (ClassGroup.extendedHom R S c) = (c, 1) := by
  ext
  · simp
  · simp

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`, the natural cardinality of
`ClassGroup S` factors as `Nat.card (ClassGroup R) * Nat.card (ker (relNorm R))`. -/
theorem natCard_eq_mul_natCard_ker_relNorm
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    Nat.card (ClassGroup S) =
      Nat.card (ClassGroup R) * Nat.card (ClassGroup.relNorm (S := S) R).ker := by
  rw [Nat.card_congr (coprimeDegreeSplittingEquiv hcop).toEquiv, Nat.card_prod]

/-- When `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`, `Nat.card (ClassGroup R)`
divides `Nat.card (ClassGroup S)`. -/
theorem natCard_dvd_of_coprime
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    Nat.card (ClassGroup R) ∣ Nat.card (ClassGroup S) := by
  rw [natCard_eq_mul_natCard_ker_relNorm hcop]
  exact dvd_mul_right _ _

/-- When `ClassGroup S` is finite and `Nat.card (ClassGroup R)` is coprime to `Module.finrank R S`,
we have `Nat.card (ClassGroup R) ≤ Nat.card (ClassGroup S)`. -/
theorem natCard_le_of_coprime [Finite (ClassGroup S)]
    (hcop : (Nat.card (ClassGroup R)).Coprime (Module.finrank R S)) :
    Nat.card (ClassGroup R) ≤ Nat.card (ClassGroup S) :=
  Nat.le_of_dvd Nat.card_pos (natCard_dvd_of_coprime hcop)

end Splitting

end CoprimeDegreeSplitting

end ClassGroup

end PaperLib

end

/-! ### Concrete `[Nontrivial]` quadratic sanity witnesses over `ℤ[√-5] / ℤ` -/

section SqrtNegFiveWitness

open PaperLib.ClassGroup

local instance instIsDedekindDomainSqrtNegFiveRelNorm :
    IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0) := by
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  let e := (QuadraticAlgebra.ringOfIntegersEquiv hsf (by decide)).toRingEquiv
  have : IsNoetherianRing (QuadraticAlgebra ℤ (-5) 0) :=
    isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  have : Ring.DimensionLEOne (QuadraticAlgebra ℤ (-5) 0) :=
    Ring.DimensionLEOne.of_ringEquiv e.symm
  have : IsIntegrallyClosed (QuadraticAlgebra ℤ (-5) 0) :=
    IsIntegrallyClosed.of_equiv e
  exact {}

local instance instSubsingletonClassGroupIntRelNorm : Subsingleton (ClassGroup ℤ) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance

local instance instFiniteClassGroupSqrtNegFiveRelNorm :
    Finite (ClassGroup (QuadraticAlgebra ℤ (-5) 0)) :=
  Nat.finite_of_card_ne_zero (by
    rw [TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two]
    decide)

private lemma natCard_classGroup_int : Nat.card (ClassGroup ℤ) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

private theorem coprime_natCard_classGroup_int_sqrtNegFive :
    (Nat.card (ClassGroup ℤ)).Coprime (Module.finrank ℤ (QuadraticAlgebra ℤ (-5) 0)) := by
  rw [natCard_classGroup_int, QuadraticAlgebra.finrank_eq_two]
  decide

private theorem natCard_ker_relNorm_sqrtNegFive :
    Nat.card (ClassGroup.relNorm (S := QuadraticAlgebra ℤ (-5) 0) ℤ).ker = 2 := by
  have hcard :=
    natCard_eq_mul_natCard_ker_relNorm coprime_natCard_classGroup_int_sqrtNegFive
  rw [TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two, natCard_classGroup_int,
    one_mul] at hcard
  exact hcard.symm

-- Concrete sanity checks for coprime-degree splitting on `ℤ[√-5] / ℤ`:
-- `gcd(1, 2) = 1`, `|ker(N_{ℤ[√-5]/ℤ})| = 2`, and `ker(N_{ℤ[√-5]/ℤ})` is nontrivial.
example :
    (Nat.card (ClassGroup ℤ)).Coprime (Module.finrank ℤ (QuadraticAlgebra ℤ (-5) 0)) :=
  coprime_natCard_classGroup_int_sqrtNegFive

example :
    Nat.card (ClassGroup.relNorm (S := QuadraticAlgebra ℤ (-5) 0) ℤ).ker = 2 :=
  natCard_ker_relNorm_sqrtNegFive

example :
    Nontrivial (ClassGroup.relNorm (S := QuadraticAlgebra ℤ (-5) 0) ℤ).ker := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_ker_relNorm_sqrtNegFive]
  omega

end SqrtNegFiveWitness
