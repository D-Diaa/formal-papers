/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Derivation.Quotient

import TauCeti.RingTheory.Derivation.Localization

/-!
# Quotient, Localization, and Cohomology of Commutative Derivations

This module develops untwisted commutative-ring differential algebra (`Derivation R A A` with
`d ∘ d = 0`) across quotients, localizations, and cohomology rings under standard Lean axioms,
complementing the Koszul-signed graded framework (`TauCeti.IsDGAlgebra`) for characteristic-2
and even-degree spectral sequence pages and their localizations.

## Main definitions

* `PaperLib.Ideal.Quotient.derivation`: descends an `I`-preserving `R`-derivation
  `D : Derivation R A A` to an `R`-derivation on the quotient ring `A ⧸ I`.
* `PaperLib.IsLocalization.derivationOfMapZero`: constructs the unique `R`-derivation on a
  localization `A'` of `A` at a `D`-constant submonoid `M` via `a / s ↦ (D a) / s`.
* `PaperLib.IsLocalization.Away.derivationOfMapZero`: specialization of
  `PaperLib.IsLocalization.derivationOfMapZero` to localizations away from `f : A` with
  `D f = 0`.
* `PaperLib.Derivation.cyclesSubalgebra`, `PaperLib.Derivation.boundariesIdeal`,
  `PaperLib.Derivation.Cohomology`: the cycle `R`-subalgebra, boundary ideal, and cohomology
  commutative `R`-algebra of a square-zero commutative derivation.
* `PaperLib.Derivation.Cohomology.mk`, `PaperLib.Derivation.Cohomology.map`: canonical quotient
  homomorphism and functoriality on derivation-intertwining `R`-algebra homomorphisms.

## Main results

* `PaperLib.Ideal.map_mem_span_of_forall_mem`: generator-level invariance implies ideal
  preservation.
* `PaperLib.Derivation.iterate_two_mul`,
  `PaperLib.Ideal.Quotient.derivation_comp_derivation_eq_zero_iff`: second-iterate Leibniz rule and
  square-zero characterization on quotients.
* `PaperLib.Derivation.iterate_two_mem_ideal_of_adjoin_eq_top`,
  `PaperLib.MvPolynomial.iterate_two_mem_ideal_of_generators`,
  `PaperLib.MvPolynomial.quotient_derivation_sq_zero_of_generators`: generator-level square-zero
  criterion for algebra and polynomial quotients (including rings where `2 ≠ 0` globally yet
  `2 * D (X i) ∈ I`).
* `PaperLib.IsLocalization.eq_derivationOfMapZero`,
  `PaperLib.IsLocalization.derivationOfMapZero_comp_eq_zero_iff`,
  `PaperLib.IsLocalization.derivationOfMapZero_comp_eq_zero`: uniqueness and square-zero inheritance
  for localized derivations.
* `PaperLib.Derivation.Cohomology.mk_eq_zero_iff`,
  `PaperLib.Derivation.Cohomology.inductionOn`, `PaperLib.Derivation.Cohomology.map_id`,
  `PaperLib.Derivation.Cohomology.map_comp`: cohomology ring API and functoriality.
* `PaperLib.MvPolynomial.exists_nontrivial_quotient_derivation_sq_zero`,
  `PaperLib.MvPolynomial.exists_quotient_derivation_sq_ne_zero_of_not_two_mul`: nontriviality and
  sharpness witnesses for the `2 * D (X i) ∈ I` criterion.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
* Yves Félix, Stephen Halperin, and Jean-Claude Thomas, *Rational Homotopy Theory*, Graduate Texts
  in Mathematics, Springer, 2001, doi:10.1007/978-1-4613-0105-9.
-/

public section

namespace PaperLib

universe uR uA uB uA' uσ

/-! ### 1. Ideal preservation and quotient derivations -/

section IdealPreservation

variable {R : Type uR} {A : Type uA} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- If an `R`-derivation `D : Derivation R A A` maps every generator `g ∈ S` into `Ideal.span S`,
then `D` preserves the entire ideal `Ideal.span S`. -/
theorem Ideal.map_mem_span_of_forall_mem (D : _root_.Derivation R A A) {S : Set A}
    (hS : ∀ g ∈ S, D g ∈ _root_.Ideal.span S) {x : A} (hx : x ∈ _root_.Ideal.span S) :
    D x ∈ _root_.Ideal.span S := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => simp
  | add y z _ _ hy hz =>
    rw [D.map_add]
    exact _root_.Ideal.add_mem _ hy hz
  | smul r y hy ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact _root_.Ideal.add_mem _ (_root_.Ideal.mul_mem_left _ r ih)
      (_root_.Ideal.mul_mem_right (D r) _ hy)

/-- Second iterate of a derivation on a product:
`D (D (a * b)) = a * D (D b) + b * D (D a) + 2 * (D a * D b)`. -/
theorem Derivation.iterate_two_mul (D : _root_.Derivation R A A) (a b : A) :
    D (D (a * b)) = a * D (D b) + b * D (D a) + 2 * (D a * D b) := by
  simp only [D.leibniz, D.map_add, smul_eq_mul]
  ring

/-- If an `R`-derivation `D` on `A` satisfies `2 * D t ∈ I` and `D (D t) ∈ I` on an `R`-algebra
generating set `s` of `A`, then `D (D a) ∈ I` and `2 * D a ∈ I` for every `a : A`. -/
theorem Derivation.iterate_two_mem_ideal_of_adjoin_eq_top (D : _root_.Derivation R A A)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) (I : _root_.Ideal A)
    (h2 : ∀ t ∈ s, (2 : A) * D t ∈ I) (hD2 : ∀ t ∈ s, D (D t) ∈ I) (a : A) :
    D (D a) ∈ I ∧ (2 : A) * D a ∈ I := by
  have ha : a ∈ Algebra.adjoin R s := hs.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem t ht => exact ⟨hD2 t ht, h2 t ht⟩
  | algebraMap r => simp
  | add x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [D.map_add, D.map_add]
      exact _root_.Ideal.add_mem I hx.1 hy.1
    · rw [D.map_add, mul_add]
      exact _root_.Ideal.add_mem I hx.2 hy.2
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_⟩
    · rw [Derivation.iterate_two_mul D, ← mul_assoc]
      exact _root_.Ideal.add_mem I (_root_.Ideal.add_mem I (_root_.Ideal.mul_mem_left I x hy.1)
        (_root_.Ideal.mul_mem_left I y hx.1)) (_root_.Ideal.mul_mem_right (D y) I hx.2)
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        show (2 : A) * (x * D y) = x * (2 * D y) by ring,
        show (2 : A) * (y * D x) = y * (2 * D x) by ring]
      exact _root_.Ideal.add_mem I (_root_.Ideal.mul_mem_left I x hy.2)
        (_root_.Ideal.mul_mem_left I y hx.2)

end IdealPreservation

namespace Ideal.Quotient

section QuotientDerivation

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A]
  {I : _root_.Ideal A}

/-- Descend an `I`-preserving `R`-derivation `D : Derivation R A A` to an `R`-derivation on the
quotient ring `A ⧸ I`. -/
@[expose]
def derivation (D : _root_.Derivation R A A) (hI : ∀ x ∈ I, D x ∈ I) :
    _root_.Derivation R (A ⧸ I) (A ⧸ I) :=
  ((Algebra.linearMap A (A ⧸ I)).compDer D).liftQuotient I fun a ha ↦ by
    simpa [Algebra.linearMap_apply] using _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (hI a ha)

/-- Evaluation of the descended derivation on a quotient class `Ideal.Quotient.mk I a`. -/
@[simp, grind =]
theorem derivation_mk (D : _root_.Derivation R A A) (hI : ∀ x ∈ I, D x ∈ I) (a : A) :
    derivation D hI (_root_.Ideal.Quotient.mk I a) = _root_.Ideal.Quotient.mk I (D a) := by
  simp [derivation, Algebra.linearMap_apply]

/-- Uniqueness of the quotient derivation: any `R`-derivation on `A ⧸ I` agreeing with
`Ideal.Quotient.mk I ∘ D` on representatives equals `PaperLib.Ideal.Quotient.derivation D hI`. -/
theorem eq_derivation (D : _root_.Derivation R A A) (hI : ∀ x ∈ I, D x ∈ I)
    (E : _root_.Derivation R (A ⧸ I) (A ⧸ I))
    (hE : ∀ a : A, E (_root_.Ideal.Quotient.mk I a) = _root_.Ideal.Quotient.mk I (D a)) :
    E = derivation D hI := by
  ext x
  obtain ⟨a, rfl⟩ := _root_.Ideal.Quotient.mk_surjective x
  rw [hE, derivation_mk]

/-- Characterization of equality with the descended quotient derivation. -/
theorem eq_derivation_iff (D : _root_.Derivation R A A) (hI : ∀ x ∈ I, D x ∈ I)
    (E : _root_.Derivation R (A ⧸ I) (A ⧸ I)) :
    E = derivation D hI ↔
      ∀ a : A, E (_root_.Ideal.Quotient.mk I a) = _root_.Ideal.Quotient.mk I (D a) :=
  ⟨fun h a ↦ by rw [h, derivation_mk], eq_derivation D hI E⟩

/-- The quotient derivation `PaperLib.Ideal.Quotient.derivation D hI` squares to zero if and only
if `D (D a) ∈ I` for every `a : A`. -/
theorem derivation_comp_derivation_eq_zero_iff (D : _root_.Derivation R A A)
    (hI : ∀ x ∈ I, D x ∈ I) :
    (∀ x : A ⧸ I, derivation D hI (derivation D hI x) = 0) ↔ ∀ a : A, D (D a) ∈ I := by
  constructor
  · intro h a
    rw [← _root_.Ideal.Quotient.eq_zero_iff_mem, ← derivation_mk D hI, ← derivation_mk D hI]
    exact h (_root_.Ideal.Quotient.mk I a)
  · intro h x
    obtain ⟨a, rfl⟩ := _root_.Ideal.Quotient.mk_surjective x
    rw [derivation_mk, derivation_mk, _root_.Ideal.Quotient.eq_zero_iff_mem]
    exact h a

/-- If `D (D a) ∈ I` for every `a : A`, then `PaperLib.Ideal.Quotient.derivation D hI` squares to
zero. -/
theorem derivation_comp_derivation_eq_zero (D : _root_.Derivation R A A) (hI : ∀ x ∈ I, D x ∈ I)
    (hD2 : ∀ a : A, D (D a) ∈ I) (x : A ⧸ I) :
    derivation D hI (derivation D hI x) = 0 :=
  (derivation_comp_derivation_eq_zero_iff D hI).mpr hD2 x

end QuotientDerivation

end Ideal.Quotient

namespace MvPolynomial

section PolynomialQuotient

variable {R : Type uR} {σ : Type uσ}

/-- On a multivariate polynomial ring `MvPolynomial σ R`, if `2 * D (X i) ∈ I` and
`D (D (X i)) ∈ I` for every variable `i : σ`, then `D (D f) ∈ I` for every polynomial `f`. -/
theorem iterate_two_mem_ideal_of_generators [CommSemiring R]
    (D : _root_.Derivation R (_root_.MvPolynomial σ R) (_root_.MvPolynomial σ R))
    (I : _root_.Ideal (_root_.MvPolynomial σ R))
    (h2 : ∀ i : σ, (2 : _root_.MvPolynomial σ R) * D (_root_.MvPolynomial.X i) ∈ I)
    (hD2 : ∀ i : σ, D (D (_root_.MvPolynomial.X i)) ∈ I) (f : _root_.MvPolynomial σ R) :
    D (D f) ∈ I :=
  (PaperLib.Derivation.iterate_two_mem_ideal_of_adjoin_eq_top D
    (_root_.MvPolynomial.adjoin_range_X (R := R) (σ := σ)) I
    (by rintro _ ⟨i, rfl⟩; exact h2 i) (by rintro _ ⟨i, rfl⟩; exact hD2 i) f).1

/-- For a quotient `MvPolynomial σ R ⧸ Ideal.span S`, if an `R`-derivation `D` satisfies
`D g ∈ Ideal.span S` for every generator `g ∈ S`, `(2 : MvPolynomial σ R) * D (X i) ∈ Ideal.span S`,
and `D (D (X i)) ∈ Ideal.span S` for every `i : σ`, then the descended derivation squares to
zero on `MvPolynomial σ R ⧸ Ideal.span S`. -/
theorem quotient_derivation_sq_zero_of_generators [CommRing R]
    (D : _root_.Derivation R (_root_.MvPolynomial σ R) (_root_.MvPolynomial σ R))
    (S : Set (_root_.MvPolynomial σ R))
    (hS : ∀ g ∈ S, D g ∈ _root_.Ideal.span S)
    (h2 : ∀ i : σ, (2 : _root_.MvPolynomial σ R) * D (_root_.MvPolynomial.X i) ∈
      _root_.Ideal.span S)
    (hD2 : ∀ i : σ, D (D (_root_.MvPolynomial.X i)) ∈ _root_.Ideal.span S)
    (x : _root_.MvPolynomial σ R ⧸ _root_.Ideal.span S) :
    PaperLib.Ideal.Quotient.derivation D
      (fun _ hx ↦ PaperLib.Ideal.map_mem_span_of_forall_mem D hS hx)
      (PaperLib.Ideal.Quotient.derivation D
        (fun _ hx ↦ PaperLib.Ideal.map_mem_span_of_forall_mem D hS hx) x) = 0 :=
  PaperLib.Ideal.Quotient.derivation_comp_derivation_eq_zero D
    (fun _ hx ↦ PaperLib.Ideal.map_mem_span_of_forall_mem D hS hx)
    (iterate_two_mem_ideal_of_generators D (_root_.Ideal.span S) h2 hD2) x

end PolynomialQuotient

end MvPolynomial

/-! ### 2. Localization of derivations killing the multiplicative set -/

namespace IsLocalization

section DerivationOfMapZero

variable {R : Type uR} {A : Type uA} {A' : Type uA'}
  [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

/-- Given a localization `A'` of `A` at a submonoid `M` and an `R`-derivation `D : Derivation R A A`
vanishing on `M` (`∀ s ∈ M, D s = 0`), construct the unique `R`-derivation on `A'` extending `D`
via `a / s ↦ (D a) / s`. -/
noncomputable def derivationOfMapZero (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (_hM : ∀ s ∈ M, D s = 0) : _root_.Derivation R A' A' :=
  _root_.Derivation.extendOfIsLocalization M ((Algebra.linearMap A A').compDer D)

/-- Evaluation of `PaperLib.IsLocalization.derivationOfMapZero` on elements coming from `A`. -/
@[simp, grind =]
theorem derivationOfMapZero_algebraMap (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) (a : A) :
    derivationOfMapZero M D hM (algebraMap A A' a) = algebraMap A A' (D a) := by
  change _root_.Derivation.extendOfIsLocalization M ((Algebra.linearMap A A').compDer D)
    (algebraMap A A' a) = algebraMap A A' (D a)
  rw [_root_.Derivation.extendOfIsLocalization_algebraMap]
  rfl

/-- Fraction characterization of `PaperLib.IsLocalization.derivationOfMapZero`. -/
theorem derivationOfMapZero_def (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) {x : A'} {a : A} {s : M}
    (hx : x * algebraMap A A' s = algebraMap A A' a) :
    derivationOfMapZero M D hM x = _root_.IsLocalization.mk' A' (D a) s := by
  have hmul := congrArg (derivationOfMapZero M D hM) hx
  rw [(derivationOfMapZero M D hM).leibniz, smul_eq_mul, smul_eq_mul,
    derivationOfMapZero_algebraMap M D hM s.1, hM s.1 s.2, map_zero, mul_zero, zero_add,
    derivationOfMapZero_algebraMap M D hM a] at hmul
  exact (_root_.IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [mul_comm, ← hmul])).symm

/-- Evaluation of `PaperLib.IsLocalization.derivationOfMapZero` on a fraction
`IsLocalization.mk' A' a s`. -/
@[simp]
theorem derivationOfMapZero_mk' (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) (a : A) (s : M) :
    derivationOfMapZero M D hM (_root_.IsLocalization.mk' A' a s) =
      _root_.IsLocalization.mk' A' (D a) s :=
  derivationOfMapZero_def M D hM (_root_.IsLocalization.mk'_spec A' a s)

/-- Uniqueness of the localized derivation: any `R`-derivation on `A'` agreeing with
`algebraMap A A' ∘ D` on `algebraMap A A' a` equals
`PaperLib.IsLocalization.derivationOfMapZero`. -/
theorem eq_derivationOfMapZero (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) (E : _root_.Derivation R A' A')
    (hE : ∀ a : A, E (algebraMap A A' a) = algebraMap A A' (D a)) :
    E = derivationOfMapZero M D hM := by
  ext x
  exact congrFun (_root_.IsLocalization.eq_of_leibniz M E.leibniz
    (derivationOfMapZero M D hM).leibniz fun a ↦ by rw [hE, derivationOfMapZero_algebraMap]) x

/-- Characterization of equality with `PaperLib.IsLocalization.derivationOfMapZero`. -/
theorem eq_derivationOfMapZero_iff (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) (E : _root_.Derivation R A' A') :
    E = derivationOfMapZero M D hM ↔
      ∀ a : A, E (algebraMap A A' a) = algebraMap A A' (D a) :=
  ⟨fun h a ↦ by rw [h, derivationOfMapZero_algebraMap], eq_derivationOfMapZero M D hM E⟩

/-- Square-zero characterization for `PaperLib.IsLocalization.derivationOfMapZero`: the localized
derivation squares to zero if and only if `algebraMap A A' (D (D a)) = 0` for all `a : A`. -/
theorem derivationOfMapZero_comp_eq_zero_iff (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) :
    (∀ x : A', derivationOfMapZero M D hM (derivationOfMapZero M D hM x) = 0) ↔
      ∀ a : A, algebraMap A A' (D (D a)) = 0 := by
  constructor
  · intro h a
    rw [← derivationOfMapZero_algebraMap M D hM, ← derivationOfMapZero_algebraMap M D hM]
    exact h (algebraMap A A' a)
  · intro h x
    obtain ⟨a, s, rfl⟩ := _root_.IsLocalization.exists_mk'_eq M x
    rw [derivationOfMapZero_mk', derivationOfMapZero_mk',
      _root_.IsLocalization.mk'_eq_zero_iff]
    obtain ⟨t, ht⟩ := (_root_.IsLocalization.mk'_eq_zero_iff (M := M) (S := A') (D (D a)) 1).mp
      (by simpa [_root_.IsLocalization.mk'_one] using h a)
    exact ⟨t, by simpa using ht⟩

/-- Square-zero inheritance under localization at a `D`-constant submonoid: if `D (D a) = 0` for
all `a : A`, then `PaperLib.IsLocalization.derivationOfMapZero M D hM` squares to zero on `A'`. -/
theorem derivationOfMapZero_comp_eq_zero (M : Submonoid A) [_root_.IsLocalization M A']
    (D : _root_.Derivation R A A) (hM : ∀ s ∈ M, D s = 0) (hD2 : ∀ a : A, D (D a) = 0)
    (x : A') :
    derivationOfMapZero M D hM (derivationOfMapZero M D hM x) = 0 :=
  (derivationOfMapZero_comp_eq_zero_iff M D hM).mpr (fun a ↦ by simp [hD2 a]) x

end DerivationOfMapZero

end IsLocalization

/-- If an `R`-derivation `D : Derivation R A A` kills `f : A`, then `D` kills every power of `f`
in `Submonoid.powers f`. -/
theorem Derivation.forall_mem_powers_eq_zero {R : Type uR} {A : Type uA}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : _root_.Derivation R A A) {f : A} (hf : D f = 0) :
    ∀ s ∈ Submonoid.powers f, D s = 0 := by
  rintro s ⟨n, rfl⟩
  rw [D.leibniz_pow, hf, smul_zero, smul_zero]

namespace IsLocalization.Away

section AwayDerivation

variable {R : Type uR} {A : Type uA} {A' : Type uA'}
  [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

/-- Specialize `PaperLib.IsLocalization.derivationOfMapZero` to any localization `A'` away from
`f : A` (in particular `Localization.Away f`) when `D f = 0`. -/
@[expose]
noncomputable def derivationOfMapZero (f : A) [_root_.IsLocalization.Away f A']
    (D : _root_.Derivation R A A) (hf : D f = 0) : _root_.Derivation R A' A' :=
  PaperLib.IsLocalization.derivationOfMapZero (Submonoid.powers f) D
    (PaperLib.Derivation.forall_mem_powers_eq_zero D hf)

/-- Evaluation of `PaperLib.IsLocalization.Away.derivationOfMapZero` on `algebraMap A A' a`. -/
@[simp, grind =]
theorem derivationOfMapZero_algebraMap (f : A) [_root_.IsLocalization.Away f A']
    (D : _root_.Derivation R A A) (hf : D f = 0) (a : A) :
    derivationOfMapZero f D hf (algebraMap A A' a) = algebraMap A A' (D a) :=
  PaperLib.IsLocalization.derivationOfMapZero_algebraMap (Submonoid.powers f) D
    (PaperLib.Derivation.forall_mem_powers_eq_zero D hf) a

/-- Evaluation of `PaperLib.IsLocalization.Away.derivationOfMapZero` on a fraction `a / fⁿ`. -/
@[simp]
theorem derivationOfMapZero_mk' (f : A) [_root_.IsLocalization.Away f A']
    (D : _root_.Derivation R A A) (hf : D f = 0) (a : A) (s : Submonoid.powers f) :
    derivationOfMapZero f D hf (_root_.IsLocalization.mk' A' a s) =
      _root_.IsLocalization.mk' A' (D a) s :=
  PaperLib.IsLocalization.derivationOfMapZero_mk' (Submonoid.powers f) D
    (PaperLib.Derivation.forall_mem_powers_eq_zero D hf) a s

/-- Uniqueness of the away-localized derivation
`PaperLib.IsLocalization.Away.derivationOfMapZero`. -/
theorem eq_derivationOfMapZero (f : A) [_root_.IsLocalization.Away f A']
    (D : _root_.Derivation R A A) (hf : D f = 0) (E : _root_.Derivation R A' A')
    (hE : ∀ a : A, E (algebraMap A A' a) = algebraMap A A' (D a)) :
    E = derivationOfMapZero f D hf :=
  PaperLib.IsLocalization.eq_derivationOfMapZero (Submonoid.powers f) D
    (PaperLib.Derivation.forall_mem_powers_eq_zero D hf) E hE

/-- Square-zero inheritance for `PaperLib.IsLocalization.Away.derivationOfMapZero`. -/
theorem derivationOfMapZero_comp_eq_zero (f : A) [_root_.IsLocalization.Away f A']
    (D : _root_.Derivation R A A) (hf : D f = 0) (hD2 : ∀ a : A, D (D a) = 0) (x : A') :
    derivationOfMapZero f D hf (derivationOfMapZero f D hf x) = 0 :=
  PaperLib.IsLocalization.derivationOfMapZero_comp_eq_zero (Submonoid.powers f) D
    (PaperLib.Derivation.forall_mem_powers_eq_zero D hf) hD2 x

end AwayDerivation

end IsLocalization.Away

/-! ### 3. Cohomology ring of a square-zero commutative derivation -/

namespace Derivation

section CyclesSubalgebra

variable {R : Type uR} {A : Type uA} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The `R`-subalgebra of **cycles** of an `R`-derivation `D : Derivation R A A`, defined as
`LinearMap.ker D.toLinearMap`. -/
@[expose]
def cyclesSubalgebra (D : _root_.Derivation R A A) : Subalgebra R A :=
  (LinearMap.ker D.toLinearMap).toSubalgebra D.map_one_eq_zero fun {x y} hx hy ↦ by
    have hx' : D x = 0 := hx
    have hy' : D y = 0 := hy
    change D (x * y) = 0
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hx', hy', mul_zero, mul_zero, add_zero]

/-- Underlying `R`-submodule of `PaperLib.Derivation.cyclesSubalgebra D`. -/
theorem cyclesSubalgebra_def (D : _root_.Derivation R A A) :
    (cyclesSubalgebra D).toSubmodule = LinearMap.ker D.toLinearMap :=
  rfl

/-- An element belongs to `PaperLib.Derivation.cyclesSubalgebra D` if and only if `D a = 0`. -/
@[simp, grind =]
theorem mem_cyclesSubalgebra_iff (D : _root_.Derivation R A A) {a : A} :
    a ∈ cyclesSubalgebra D ↔ D a = 0 :=
  Iff.rfl

end CyclesSubalgebra

section CohomologyRing

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A]

/-- Every value `D a` of a square-zero derivation lies in
`PaperLib.Derivation.cyclesSubalgebra D`. -/
theorem map_mem_cyclesSubalgebra (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (a : A) :
    D a ∈ cyclesSubalgebra D :=
  hD a

/-- The ideal of **boundaries** inside `PaperLib.Derivation.cyclesSubalgebra D` for a square-zero
`R`-derivation `D : Derivation R A A`. -/
@[expose]
def boundariesIdeal (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0) :
    _root_.Ideal (cyclesSubalgebra D) where
  carrier := { z : cyclesSubalgebra D | ∃ a : A, (⟨D a, hD a⟩ : cyclesSubalgebra D) = z }
  zero_mem' := ⟨0, Subtype.ext D.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Subtype.ext (D.map_add a b)⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨(c : A) * a, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, D.leibniz, smul_eq_mul,
      (mem_cyclesSubalgebra_iff D).mp c.2, mul_zero, add_zero]

/-- A cycle `z : PaperLib.Derivation.cyclesSubalgebra D` lies in
`PaperLib.Derivation.boundariesIdeal D hD` if and only if `D a = z` for some `a : A`. -/
theorem mem_boundariesIdeal_iff (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    {z : cyclesSubalgebra D} :
    z ∈ boundariesIdeal D hD ↔ ∃ a : A, D a = z := by
  change (∃ a : A, (⟨D a, hD a⟩ : cyclesSubalgebra D) = z) ↔ ∃ a : A, D a = z
  simp [Subtype.ext_iff]

/-- Every element `⟨D a, hD a⟩` of `PaperLib.Derivation.cyclesSubalgebra D` belongs to
`PaperLib.Derivation.boundariesIdeal D hD`. -/
theorem map_mem_boundariesIdeal (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (a : A) :
    (⟨D a, hD a⟩ : cyclesSubalgebra D) ∈ boundariesIdeal D hD :=
  ⟨a, rfl⟩

/-- The **cohomology ring**
`PaperLib.Derivation.cyclesSubalgebra D ⧸ PaperLib.Derivation.boundariesIdeal D hD` of a
square-zero commutative derivation `D : Derivation R A A`, inheriting `CommRing` and
`Algebra R`. -/
abbrev Cohomology (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0) :=
  cyclesSubalgebra D ⧸ boundariesIdeal D hD

namespace Cohomology

/-- The canonical `R`-algebra quotient map
`PaperLib.Derivation.cyclesSubalgebra D →ₐ[R] PaperLib.Derivation.Cohomology D hD`. -/
@[expose]
def mk (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0) :
    cyclesSubalgebra D →ₐ[R] Cohomology D hD :=
  _root_.Ideal.Quotient.mkₐ R (boundariesIdeal D hD)

/-- Definitional formula for `PaperLib.Derivation.Cohomology.mk`. -/
theorem mk_def (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (z : cyclesSubalgebra D) :
    mk D hD z = _root_.Ideal.Quotient.mk (boundariesIdeal D hD) z :=
  rfl

/-- Surjectivity of `PaperLib.Derivation.Cohomology.mk`. -/
theorem mk_surjective (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0) :
    Function.Surjective (mk D hD) :=
  _root_.Ideal.Quotient.mkₐ_surjective R (boundariesIdeal D hD)

/-- Additivity of `PaperLib.Derivation.Cohomology.mk`. -/
theorem mk_add (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (z₁ z₂ : cyclesSubalgebra D) :
    mk D hD (z₁ + z₂) = mk D hD z₁ + mk D hD z₂ :=
  map_add (mk D hD) z₁ z₂

/-- Multiplicativity of `PaperLib.Derivation.Cohomology.mk`. -/
theorem mk_mul (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (z₁ z₂ : cyclesSubalgebra D) :
    mk D hD (z₁ * z₂) = mk D hD z₁ * mk D hD z₂ :=
  map_mul (mk D hD) z₁ z₂

/-- A cycle maps to `0` in `PaperLib.Derivation.Cohomology D hD` if and only if it is a boundary
`D a`. -/
theorem mk_eq_zero_iff (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0)
    (z : cyclesSubalgebra D) :
    mk D hD z = 0 ↔ ∃ a : A, D a = z :=
  _root_.Ideal.Quotient.eq_zero_iff_mem.trans (mem_boundariesIdeal_iff D hD)

/-- Every boundary `⟨D a, hD a⟩` maps to `0` in `PaperLib.Derivation.Cohomology D hD`. -/
@[simp]
theorem mk_deriv_eq_zero (D : _root_.Derivation R A A) (hD : ∀ a : A, D (D a) = 0) (a : A) :
    mk D hD ⟨D a, hD a⟩ = 0 :=
  (mk_eq_zero_iff D hD _).mpr ⟨a, rfl⟩

/-- Induction principle on `PaperLib.Derivation.Cohomology D hD`: to prove `P x` for all
`x : PaperLib.Derivation.Cohomology D hD`, it suffices to prove `P (mk D hD z)` for all cycles
`z : PaperLib.Derivation.cyclesSubalgebra D`. -/
@[elab_as_elim]
theorem inductionOn {D : _root_.Derivation R A A} {hD : ∀ a : A, D (D a) = 0}
    {P : Cohomology D hD → Prop} (x : Cohomology D hD)
    (h : ∀ z : cyclesSubalgebra D, P (mk D hD z)) : P x := by
  obtain ⟨z, rfl⟩ := mk_surjective D hD x
  exact h z

end Cohomology

section Functoriality

variable {B : Type uB} [CommRing B] [Algebra R B]

/-- Functoriality of `PaperLib.Derivation.Cohomology`: an `R`-algebra homomorphism `f : A →ₐ[R] B`
intertwining square-zero derivations `D_A` and `D_B` (`∀ a, D_B (f a) = f (D_A a)`) induces an
`R`-algebra homomorphism
`PaperLib.Derivation.Cohomology D_A hA →ₐ[R] PaperLib.Derivation.Cohomology D_B hB`. -/
@[expose]
def Cohomology.map {D_A : _root_.Derivation R A A} {D_B : _root_.Derivation R B B}
    (hA : ∀ a : A, D_A (D_A a) = 0) (hB : ∀ b : B, D_B (D_B b) = 0)
    (f : A →ₐ[R] B) (hf : ∀ a : A, D_B (f a) = f (D_A a)) :
    Cohomology D_A hA →ₐ[R] Cohomology D_B hB :=
  let toCycles : cyclesSubalgebra D_A →ₐ[R] cyclesSubalgebra D_B :=
    { toFun := fun z ↦
        ⟨f z, by rw [mem_cyclesSubalgebra_iff, hf, (mem_cyclesSubalgebra_iff _).mp z.2,
          map_zero]⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _)
      commutes' := fun r ↦ Subtype.ext (f.commutes r) }
  _root_.Ideal.Quotient.liftₐ (boundariesIdeal D_A hA)
    ((Cohomology.mk D_B hB).comp toCycles)
    (by
      rintro z ⟨a, rfl⟩
      simp only [AlgHom.comp_apply, Cohomology.mk_eq_zero_iff]
      exact ⟨f a, by simp [toCycles, hf]⟩)

/-- Evaluation of `PaperLib.Derivation.Cohomology.map` on a cohomology class
`Cohomology.mk D_A hA z`. -/
@[simp, grind =]
theorem Cohomology.map_mk {D_A : _root_.Derivation R A A} {D_B : _root_.Derivation R B B}
    (hA : ∀ a : A, D_A (D_A a) = 0) (hB : ∀ b : B, D_B (D_B b) = 0)
    (f : A →ₐ[R] B) (hf : ∀ a : A, D_B (f a) = f (D_A a)) (z : cyclesSubalgebra D_A) :
    Cohomology.map hA hB f hf (Cohomology.mk D_A hA z) =
      Cohomology.mk D_B hB
        ⟨f z, by rw [mem_cyclesSubalgebra_iff, hf, (mem_cyclesSubalgebra_iff _).mp z.2,
          map_zero]⟩ :=
  rfl

/-- `PaperLib.Derivation.Cohomology.map` sends the identity algebra map to the identity on
cohomology. -/
@[simp]
theorem Cohomology.map_id {D_A : _root_.Derivation R A A} (hA : ∀ a : A, D_A (D_A a) = 0) :
    Cohomology.map hA hA (AlgHom.id R A) (fun _ ↦ rfl) = AlgHom.id R (Cohomology D_A hA) := by
  ext x
  induction x using Cohomology.inductionOn with
  | h z => rfl

/-- `PaperLib.Derivation.Cohomology.map` respects composition of derivation-intertwining algebra
homomorphisms. -/
theorem Cohomology.map_comp {C : Type*} [CommRing C] [Algebra R C]
    {D_A : _root_.Derivation R A A} {D_B : _root_.Derivation R B B}
    {D_C : _root_.Derivation R C C}
    (hA : ∀ a : A, D_A (D_A a) = 0) (hB : ∀ b : B, D_B (D_B b) = 0)
    (hC : ∀ c : C, D_C (D_C c) = 0)
    (f : A →ₐ[R] B) (hf : ∀ a : A, D_B (f a) = f (D_A a))
    (g : B →ₐ[R] C) (hg : ∀ b : B, D_C (g b) = g (D_B b)) :
    Cohomology.map hA hC (g.comp f) (fun a ↦ by simp [hg, hf]) =
      (Cohomology.map hB hC g hg).comp (Cohomology.map hA hB f hf) := by
  ext x
  induction x using Cohomology.inductionOn with
  | h z => rfl

end Functoriality

end CohomologyRing

end Derivation

/-! ### 4. Nontrivial witnesses and sharpness counterexample -/

namespace MvPolynomial

open _root_.MvPolynomial

/-- Positive `[Nontrivial]` witness: on `ℤ[x₀, x₁] / (2 x₀)` (where `2 ≠ 0` globally), the
derivation `D(x₀) = 0`, `D(x₁) = x₀³` descends to a nonzero square-zero derivation `D̄` with
nontrivial quotient ring and nontrivial cohomology ring. -/
theorem exists_nontrivial_quotient_derivation_sq_zero :
    let I : _root_.Ideal (_root_.MvPolynomial (Fin 2) ℤ) := _root_.Ideal.span {2 * X 0}
    ∃ (D : _root_.Derivation ℤ (_root_.MvPolynomial (Fin 2) ℤ) (_root_.MvPolynomial (Fin 2) ℤ))
      (hI : ∀ x ∈ I, D x ∈ I)
      (hsq : ∀ x : _root_.MvPolynomial (Fin 2) ℤ ⧸ I,
        PaperLib.Ideal.Quotient.derivation D hI
          (PaperLib.Ideal.Quotient.derivation D hI x) = 0),
      Nontrivial (_root_.MvPolynomial (Fin 2) ℤ ⧸ I) ∧
      PaperLib.Ideal.Quotient.derivation D hI ≠ 0 ∧
      Nontrivial (PaperLib.Derivation.Cohomology (PaperLib.Ideal.Quotient.derivation D hI) hsq) :=
  by
  let S : Set (_root_.MvPolynomial (Fin 2) ℤ) := {2 * X 0}
  let I : _root_.Ideal (_root_.MvPolynomial (Fin 2) ℤ) := _root_.Ideal.span S
  let D : _root_.Derivation ℤ (_root_.MvPolynomial (Fin 2) ℤ) (_root_.MvPolynomial (Fin 2) ℤ) :=
    _root_.MvPolynomial.mkDerivation ℤ ![0, X 0 ^ 3]
  have hS : ∀ g ∈ S, D g ∈ I := by
    rintro g rfl
    have hD0 : D (X 0) = 0 := by simp [D]
    rw [show (2 : _root_.MvPolynomial (Fin 2) ℤ) * X 0 = (2 : ℤ) • X 0 by simp, D.map_smul, hD0,
      smul_zero]
    exact I.zero_mem
  have hI : ∀ x ∈ I, D x ∈ I :=
    fun _ hx ↦ PaperLib.Ideal.map_mem_span_of_forall_mem D hS hx
  have h2 : ∀ i : Fin 2, (2 : _root_.MvPolynomial (Fin 2) ℤ) * D (X i) ∈ I := by
    intro i
    fin_cases i <;> dsimp
    · simp [D, I]
    · have hmem : 2 * X 0 ∈ I := _root_.Ideal.subset_span (Set.mem_singleton _)
      have hmul : (2 * X 0) * X 0 ^ 2 ∈ I := _root_.Ideal.mul_mem_right _ I hmem
      have hX1 : D (X 1) = X 0 ^ 3 := by simp [D]
      rw [hX1]
      convert hmul using 1
      ring
  have hD2 : ∀ i : Fin 2, D (D (X i)) ∈ I := by
    intro i
    fin_cases i <;> dsimp
    · simp [D]
    · have hX0 : D (X 0) = 0 := by simp [D]
      have hX1 : D (X 1) = X 0 ^ 3 := by simp [D]
      rw [hX1, D.leibniz_pow, hX0, smul_zero, smul_zero]
      exact I.zero_mem
  have hsq : ∀ x : _root_.MvPolynomial (Fin 2) ℤ ⧸ I,
      PaperLib.Ideal.Quotient.derivation D hI
        (PaperLib.Ideal.Quotient.derivation D hI x) = 0 :=
    quotient_derivation_sq_zero_of_generators D S hS h2 hD2
  let ev0 : _root_.MvPolynomial (Fin 2) ℤ →+* ℤ := _root_.MvPolynomial.eval 0
  have hev0 : I ≤ RingHom.ker ev0 := _root_.Ideal.span_le.mpr <| by
    rintro g rfl
    simp [ev0]
  refine ⟨D, hI, hsq, ?_, ?_, ?_⟩
  · let q0 : _root_.MvPolynomial (Fin 2) ℤ ⧸ I →+* ℤ := _root_.Ideal.Quotient.lift I ev0 hev0
    exact ⟨⟨1, 0, fun h10 ↦ by
      have := congrArg q0 h10
      simp only [map_one, map_zero, one_ne_zero] at this⟩⟩
  · intro hzero
    have hX1 : PaperLib.Ideal.Quotient.derivation D hI
        (_root_.Ideal.Quotient.mk I (X 1)) = 0 := by
      rw [hzero]
      rfl
    rw [PaperLib.Ideal.Quotient.derivation_mk, _root_.Ideal.Quotient.eq_zero_iff_mem] at hX1
    have hDX1 : D (X 1) = X 0 ^ 3 := by simp [D]
    rw [hDX1] at hX1
    let ev2 : _root_.MvPolynomial (Fin 2) ℤ →+* ZMod 2 :=
      _root_.MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) ![1, 0]
    have hev2 : I ≤ RingHom.ker ev2 := _root_.Ideal.span_le.mpr <| by
      rintro g rfl
      simp [ev2, show (2 : ZMod 2) = 0 from rfl]
    have hz : ev2 (X 0 ^ 3) = 0 := RingHom.mem_ker.mp (hev2 hX1)
    simp [ev2] at hz
  · have hev0_D : ∀ f : _root_.MvPolynomial (Fin 2) ℤ, ev0 (D f) = 0 := by
      intro f
      induction f using _root_.MvPolynomial.induction_on with
      | C r => simp [ev0]
      | add p q hp hq => simp [D.map_add, map_add, hp, hq]
      | mul_X p i _ => fin_cases i <;> simp [ev0, D]
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have h10' : (PaperLib.Derivation.Cohomology.mk
        (PaperLib.Ideal.Quotient.derivation D hI) hsq 1) = 0 := h10
    rw [PaperLib.Derivation.Cohomology.mk_eq_zero_iff] at h10'
    obtain ⟨x, hx⟩ := h10'
    obtain ⟨f, rfl⟩ := _root_.Ideal.Quotient.mk_surjective x
    rw [PaperLib.Ideal.Quotient.derivation_mk] at hx
    have hsub : D f - 1 ∈ I := by
      rw [← _root_.Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      rw [Subalgebra.coe_one, ← map_one (_root_.Ideal.Quotient.mk I)] at hx
      exact sub_eq_zero.mpr hx
    have h0 : ev0 (D f - 1) = 0 := RingHom.mem_ker.mp (hev0 hsub)
    simp [map_sub, hev0_D f] at h0

/-- Sharpness witness: dropping the hypothesis `2 * D (X i) ∈ I` in
`PaperLib.MvPolynomial.quotient_derivation_sq_zero_of_generators` violates `D̄² = 0`. Over
`ℤ[x₀, x₁] / (3 x₀)`, `D(x₀) = 0`, `D(x₁) = x₀` preserves `(3 x₀)` and satisfies
`D(D(X i)) ∈ (3 x₀)`, yet `2 * D(x₁) = 2 x₀ ∉ (3 x₀)` and `D̄²(x₁²) = 2 x₀² ≠ 0`. -/
theorem exists_quotient_derivation_sq_ne_zero_of_not_two_mul :
    let I : _root_.Ideal (_root_.MvPolynomial (Fin 2) ℤ) := _root_.Ideal.span {3 * X 0}
    ∃ (D : _root_.Derivation ℤ (_root_.MvPolynomial (Fin 2) ℤ) (_root_.MvPolynomial (Fin 2) ℤ))
      (hI : ∀ x ∈ I, D x ∈ I),
      (∀ i : Fin 2, D (D (X i)) ∈ I) ∧
      (∃ i : Fin 2, (2 : _root_.MvPolynomial (Fin 2) ℤ) * D (X i) ∉ I) ∧
      ∃ x : _root_.MvPolynomial (Fin 2) ℤ ⧸ I,
        PaperLib.Ideal.Quotient.derivation D hI
          (PaperLib.Ideal.Quotient.derivation D hI x) ≠ 0 := by
  let S : Set (_root_.MvPolynomial (Fin 2) ℤ) := {3 * X 0}
  let I : _root_.Ideal (_root_.MvPolynomial (Fin 2) ℤ) := _root_.Ideal.span S
  let D : _root_.Derivation ℤ (_root_.MvPolynomial (Fin 2) ℤ) (_root_.MvPolynomial (Fin 2) ℤ) :=
    _root_.MvPolynomial.mkDerivation ℤ ![0, X 0]
  have hS : ∀ g ∈ S, D g ∈ I := by
    rintro g rfl
    have hD0 : D (X 0) = 0 := by simp [D]
    rw [show (3 : _root_.MvPolynomial (Fin 2) ℤ) * X 0 = (3 : ℤ) • X 0 by simp, D.map_smul, hD0,
      smul_zero]
    exact I.zero_mem
  have hI : ∀ x ∈ I, D x ∈ I :=
    fun _ hx ↦ PaperLib.Ideal.map_mem_span_of_forall_mem D hS hx
  let ev3 : _root_.MvPolynomial (Fin 2) ℤ →+* ZMod 3 :=
    _root_.MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 3)) ![1, 0]
  have hev3 : I ≤ RingHom.ker ev3 := _root_.Ideal.span_le.mpr <| by
    rintro g rfl
    simp [ev3, show (3 : ZMod 3) = 0 from rfl]
  refine ⟨D, hI, ?_, ⟨1, ?_⟩, _root_.Ideal.Quotient.mk I (X 1 ^ 2), ?_⟩
  · intro i
    fin_cases i <;> simp [D]
  · intro hmem
    have hz : ev3 ((2 : _root_.MvPolynomial (Fin 2) ℤ) * D (X 1)) = 0 :=
      RingHom.mem_ker.mp (hev3 hmem)
    have hDX1 : D (X 1) = X 0 := by simp [D]
    rw [hDX1] at hz
    have hz' : (2 : ZMod 3) = 0 := by simpa [ev3] using hz
    exact absurd hz' (by decide)
  · rw [PaperLib.Ideal.Quotient.derivation_mk, PaperLib.Ideal.Quotient.derivation_mk, ne_eq,
      _root_.Ideal.Quotient.eq_zero_iff_mem]
    intro hmem
    have hDX1 : D (X 1) = X 0 := by simp [D]
    have hD0 : D (X 0) = 0 := by simp [D]
    have hcalc : D (D (X 1 ^ 2)) = 2 * X 0 ^ 2 := by
      rw [sq, PaperLib.Derivation.iterate_two_mul D, hDX1, hD0]
      ring
    rw [hcalc] at hmem
    have hz : ev3 (2 * X 0 ^ 2) = 0 := RingHom.mem_ker.mp (hev3 hmem)
    have hz' : (2 : ZMod 3) = 0 := by simpa [ev3] using hz
    exact absurd hz' (by decide)

end MvPolynomial

end PaperLib
