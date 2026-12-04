/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import Mathlib.Algebra.CharP.Invertible
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Quadratic Extensions of Finite Fields via `AdjoinRoot`

This module constructs explicit quadratic field extensions `K = AdjoinRoot (X ^ 2 - C δ)` over
fields `F` (in particular finite fields of odd characteristic) by adjoining a square root of a
nonsquare `δ : F`, together with their finiteness, dimension, cardinality, characteristic, square
subgroup order, square transfer, two-square representation, coordinate extraction, and Galois
conjugation API, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Irreducibility and field structure (`PaperLib.Polynomial.irreducible_X_sq_sub_C`,
   `PaperLib.Polynomial.fact_irreducible_X_sq_sub_C`, `PaperLib.AdjoinRoot.root_sq_X_sq_sub_C`)**:
   over any field `F`, if `δ : F` is not a square (`¬ IsSquare δ`), then `X ^ 2 - C δ : F[X]` is
   irreducible (`Irreducible (X ^ 2 - C δ)`), registering `Fact (Irreducible (X ^ 2 - C δ))` so
   `AdjoinRoot (X ^ 2 - C δ)` automatically inherits its canonical `Field` instance, with
   `AdjoinRoot.root (X ^ 2 - C δ) ^ 2 = algebraMap F _ δ`.
2. **Finiteness, degree, cardinality, and characteristic (`PaperLib.AdjoinRoot.finite_X_sq_sub_C`,
   `PaperLib.AdjoinRoot.finrank_X_sq_sub_C`, `PaperLib.AdjoinRoot.natCard_X_sq_sub_C`,
   `PaperLib.AdjoinRoot.card_X_sq_sub_C`, `PaperLib.AdjoinRoot.ringChar_X_sq_sub_C`,
   `PaperLib.AdjoinRoot.invertibleTwoXSqSubC`, `PaperLib.FiniteField.exists_nonsquare_unit`)**:
   over a finite field `F`, `AdjoinRoot (X ^ 2 - C δ)` is finite of `F`-dimension `2` and
   cardinality `Nat.card F ^ 2` (and `Fintype.card F ^ 2` when `[Fintype F]`), preserves `ringChar`
   and invertibility of `2`, and over any finite field `F` with `ringChar F ≠ 2` there exists a
   nonzero nonsquare `δ : F` (`δ ≠ 0 ∧ ¬ IsSquare δ`).
3. **Squares and sums of two squares (`PaperLib.FiniteField.natCard_square_units_of_char_ne_two`,
   `PaperLib.FiniteField.natCard_square_units_adjoinRoot`,
   `PaperLib.FiniteField.isSquare_algebraMap_adjoinRoot`,
   `PaperLib.FiniteField.isSquare_algebraMap_adjoinRoot_ne_zero`,
   `PaperLib.FiniteField.exists_nonsquare_adjoinRoot`, `PaperLib.FiniteField.not_isSquare_mul_sq`,
   `PaperLib.FiniteField.exists_sq_add_sq_eq_adjoinRoot`)**:
   over a finite field of characteristic not `2`, the subgroup of squares `(Kˣ)²`
   (`Subgroup.square Kˣ`) has cardinality `(Nat.card K - 1) / 2` (in particular
   `(Nat.card F ^ 2 - 1) / 2` for `K = AdjoinRoot (X ^ 2 - C δ)`), every base
   element `algebraMap F K a` is a square in `K` (and nonzero when `a ≠ 0`), `K` contains a
   nonzero nonsquare `ν`, multiplying a nonsquare `ν` by `r ^ 2` (`r ≠ 0`) preserves
   nonsquareness, and when `Invertible (2 : F)` (including `F = ZMod p` for an odd prime `p`),
   every element of `K` is a sum of two squares in `K`.
4. **Coordinate extraction and Galois conjugation (`PaperLib.FiniteField.adjoinRootIm`,
   `PaperLib.FiniteField.adjoinRootConj`)**:
   using the unique representation `a₀ + a₁ * ω` (`ω = AdjoinRoot.root (X ^ 2 - C δ)`) from
   `AdjoinRoot.existsUnique_linear_rep`, `PaperLib.FiniteField.adjoinRootIm δ : K →ₗ[F] F`
   extracts the `ω`-coefficient `a₁` (`adjoinRootIm_apply_add_mul`, `adjoinRootIm_of`,
   `adjoinRootIm_algebraMap`, `adjoinRootIm_root`, `adjoinRootIm_mul_root`), and for `ε : ℤ`
   with `ε = 1 ∨ ε = -1`, `PaperLib.FiniteField.adjoinRootConj δ ε hε : K ≃ₐ[F] K` sends
   `a₀ + a₁ * ω ↦ a₀ + (ε : F) * a₁ * ω`, fixing `F` pointwise, squaring to the identity
   (`adjoinRootConj_involutive`), and satisfying
   `adjoinRootIm δ (adjoinRootConj δ ε hε z) = (ε : F) * adjoinRootIm δ z`.

## Main definitions

* `PaperLib.AdjoinRoot.invertibleTwoXSqSubC`: invertibility of `2` in `AdjoinRoot (X ^ 2 - C δ)`
  when `2` is invertible in `F`.
* `PaperLib.FiniteField.adjoinRootIm`: `F`-linear extraction of the `AdjoinRoot.root (X ^ 2 - C δ)`
  coefficient.
* `PaperLib.FiniteField.adjoinRootConj`: `F`-algebra conjugation automorphisms
  `a₀ + a₁ * ω ↦ a₀ + (ε : F) * a₁ * ω` for `ε ∈ {1, -1}`.

## Main results

* `PaperLib.Polynomial.irreducible_X_sq_sub_C`, `PaperLib.Polynomial.fact_irreducible_X_sq_sub_C`,
  `PaperLib.AdjoinRoot.root_sq_X_sq_sub_C`: irreducibility of `X ^ 2 - C δ` when `¬ IsSquare δ`,
  `Fact` instance, and defining square relation for `AdjoinRoot.root (X ^ 2 - C δ)`.
* `PaperLib.AdjoinRoot.finite_X_sq_sub_C`, `PaperLib.AdjoinRoot.finrank_X_sq_sub_C`,
  `PaperLib.AdjoinRoot.natCard_X_sq_sub_C`, `PaperLib.AdjoinRoot.card_X_sq_sub_C`,
  `PaperLib.AdjoinRoot.ringChar_X_sq_sub_C`, `PaperLib.FiniteField.exists_nonsquare_unit`:
  finiteness, degree `2`, cardinality `|F|^2`, characteristic preservation, and existence of nonzero
  nonsquares in odd characteristic.
* `PaperLib.FiniteField.natCard_square_units_of_char_ne_two`,
  `PaperLib.FiniteField.natCard_square_units_adjoinRoot`,
  `PaperLib.FiniteField.isSquare_algebraMap_adjoinRoot`,
  `PaperLib.FiniteField.isSquare_algebraMap_adjoinRoot_ne_zero`,
  `PaperLib.FiniteField.exists_nonsquare_adjoinRoot`, `PaperLib.FiniteField.not_isSquare_mul_sq`,
  `PaperLib.FiniteField.exists_sq_add_sq_eq_adjoinRoot`: subgroup of squares order
  `( |K| - 1 ) / 2`, base-field squareness in `AdjoinRoot (X ^ 2 - C δ)`, nonsquare existence and
  unit-square scaling stability, and universal sum-of-two-squares representation in odd
  characteristic.
* `PaperLib.FiniteField.adjoinRootIm_apply_add_mul`,
  `PaperLib.FiniteField.exists_linear_rep_adjoinRootIm`, `PaperLib.FiniteField.adjoinRootIm_of`,
  `PaperLib.FiniteField.adjoinRootIm_algebraMap`, `PaperLib.FiniteField.adjoinRootIm_root`,
  `PaperLib.FiniteField.adjoinRootIm_mul_root`: coordinate projection evaluation lemmas.
* `PaperLib.FiniteField.adjoinRootConj_apply`, `PaperLib.FiniteField.adjoinRootConj_apply_add_mul`,
  `PaperLib.FiniteField.adjoinRootConj_involutive`, `PaperLib.FiniteField.adjoinRootConj_symm`,
  `PaperLib.FiniteField.adjoinRootConj_of`, `PaperLib.FiniteField.adjoinRootConj_algebraMap`,
  `PaperLib.FiniteField.adjoinRootConj_root`, `PaperLib.FiniteField.adjoinRootIm_adjoinRootConj`:
  conjugation action, involutivity, and interaction with coordinate extraction.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.

## Tags

finite field, quadratic extension, AdjoinRoot, nonsquare, sum of two squares, Galois conjugation
-/

public section

open _root_.Polynomial

namespace PaperLib

/-! ### 1. Irreducibility, Field Structure, Degree, and Cardinality -/

section FieldStructure

private lemma monic_X_sq_sub_C {F : Type*} [Ring F] (δ : F) :
    (X ^ 2 - C δ : F[X]).Monic :=
  _root_.Polynomial.monic_X_pow_sub_C δ two_ne_zero

private lemma natDegree_X_sq_sub_C {F : Type*} [Ring F] [Nontrivial F] (δ : F) :
    (X ^ 2 - C δ : F[X]).natDegree = 2 :=
  _root_.Polynomial.natDegree_X_pow_sub_C (n := 2) δ

namespace Polynomial

/-- Over any field `F`, if `δ : F` is not a square in `F`, then `X ^ 2 - C δ` is irreducible in
`F[X]`. -/
theorem irreducible_X_sq_sub_C {F : Type*} [Field F] {δ : F} (hδ : ¬ IsSquare δ) :
    Irreducible (X ^ 2 - C δ : F[X]) := by
  refine _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  exact hδ ⟨b, by rw [← sq]; exact hb.symm⟩

/-- `Fact` instance witnessing irreducibility of `X ^ 2 - C δ` whenever `¬ IsSquare δ`, enabling
automatic synthesis of `Field (AdjoinRoot (X ^ 2 - C δ))`. -/
theorem fact_irreducible_X_sq_sub_C {F : Type*} [Field F] {δ : F}
    (hδ : ¬ IsSquare δ) : Fact (Irreducible (X ^ 2 - C δ : F[X])) :=
  ⟨irreducible_X_sq_sub_C hδ⟩

end Polynomial

namespace AdjoinRoot

/-- The adjoined root `AdjoinRoot.root (X ^ 2 - C δ)` squares to `algebraMap F _ δ`. -/
theorem root_sq_X_sq_sub_C {F : Type*} [CommRing F] (δ : F) :
    _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) ^ 2 =
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) δ := by
  rw [← sub_eq_zero, ← _root_.AdjoinRoot.eval₂_root, eval₂_sub, eval₂_X_pow, eval₂_C,
    _root_.AdjoinRoot.algebraMap_eq]

/-- Over a finite field `F`, the quadratic quotient algebra `AdjoinRoot (X ^ 2 - C δ)` is
finite. -/
theorem finite_X_sq_sub_C {F : Type*} [Field F] [Finite F] (δ : F) :
    Finite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := by
  have hfin : Module.Finite F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :=
    (monic_X_sq_sub_C δ).finite_adjoinRoot
  exact Module.finite_of_finite F

/-- Over any field `F`, the `F`-vector-space dimension of `AdjoinRoot (X ^ 2 - C δ)` is `2`. -/
theorem finrank_X_sq_sub_C {F : Type*} [Field F] (δ : F) :
    Module.finrank F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) = 2 := by
  rw [(_root_.AdjoinRoot.powerBasis' (monic_X_sq_sub_C δ)).finrank,
    _root_.AdjoinRoot.powerBasis'_dim, natDegree_X_sq_sub_C]

/-- Over a finite field `F`, the cardinality `Nat.card (AdjoinRoot (X ^ 2 - C δ))` equals
`Nat.card F ^ 2`. -/
theorem natCard_X_sq_sub_C {F : Type*} [Field F] (δ : F) :
    Nat.card (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) = Nat.card F ^ 2 := by
  by_cases hfinF : Finite F
  · have hfin : Module.Finite F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :=
      (monic_X_sq_sub_C δ).finite_adjoinRoot
    rw [Module.natCard_eq_pow_finrank (K := F) (V := _root_.AdjoinRoot (X ^ 2 - C δ : F[X])),
      finrank_X_sq_sub_C]
  · have hinfF : Infinite F := not_finite_iff_infinite.mp hfinF
    rw [Nat.card_eq_zero_of_infinite (α := F), zero_pow two_ne_zero]
    have hnt : Nontrivial (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := by
      rw [_root_.AdjoinRoot.nontrivial_iff_of_monic (monic_X_sq_sub_C δ),
        _root_.Polynomial.degree_eq_natDegree (monic_X_sq_sub_C δ).ne_zero, natDegree_X_sq_sub_C]
      decide
    have hinfK : Infinite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := by
      rw [← not_finite_iff_infinite]
      intro hfinK
      exact hfinF (Finite.of_injective
        (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))) (RingHom.injective _))
    exact Nat.card_eq_zero_of_infinite

/-- Over a `[Fintype F]` finite field `F`, `Fintype.card (AdjoinRoot (X ^ 2 - C δ))` equals
`Fintype.card F ^ 2`. -/
theorem card_X_sq_sub_C {F : Type*} [Field F] [Fintype F]
    (δ : F) [Fintype (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))] :
    Fintype.card (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) = Fintype.card F ^ 2 := by
  rw [Fintype.card_eq_nat_card, natCard_X_sq_sub_C, Fintype.card_eq_nat_card]

/-- Adjoining a root of `X ^ 2 - C δ` over a field `F` preserves the ring characteristic. -/
theorem ringChar_X_sq_sub_C {F : Type*} [Field F] (δ : F) :
    ringChar (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) = ringChar F := by
  have hnt : Nontrivial (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := by
    rw [_root_.AdjoinRoot.nontrivial_iff_of_monic (monic_X_sq_sub_C δ),
      _root_.Polynomial.degree_eq_natDegree (monic_X_sq_sub_C δ).ne_zero, natDegree_X_sq_sub_C]
    decide
  exact (Algebra.ringChar_eq F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))).symm

/-- If `2` is invertible in a field `F`, then `2` is also invertible in
`AdjoinRoot (X ^ 2 - C δ)`. -/
@[expose, instance_reducible]
noncomputable def invertibleTwoXSqSubC {F : Type*} [Field F]
    [Invertible (2 : F)] (δ : F) :
    Invertible (2 : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) where
  invOf := algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) ⅟2
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))) 2,
      ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))) 2,
      ← map_mul, mul_invOf_self, map_one]

end AdjoinRoot

namespace FiniteField

/-- Every finite field `F` with `ringChar F ≠ 2` contains a nonzero nonsquare `δ : F`. -/
theorem exists_nonsquare_unit {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    ∃ δ : F, δ ≠ 0 ∧ ¬ IsSquare δ := by
  obtain ⟨δ, hδ⟩ := _root_.FiniteField.exists_nonsquare hF
  refine ⟨δ, ?_, hδ⟩
  rintro rfl
  exact hδ IsSquare.zero

end FiniteField

end FieldStructure

/-! ### 2. Squares, Nonsquares, and Sums of Two Squares in `AdjoinRoot (X ^ 2 - C δ)` -/

section SquaresAndSumsOfTwoSquares

namespace FiniteField

/-- In any finite field `K` with `ringChar K ≠ 2`, the subgroup of squares `Subgroup.square Kˣ`
has cardinality `(Nat.card K - 1) / 2`. -/
theorem natCard_square_units_of_char_ne_two {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) :
    Nat.card (Subgroup.square Kˣ) = (Nat.card K - 1) / 2 := by
  let _ := Fintype.ofFinite K
  classical
  have hsq_eq : Subgroup.square Kˣ = (powMonoidHom 2 : Kˣ →* Kˣ).range := by
    ext u
    simp [Subgroup.mem_square, isSquare_iff_exists_sq, eq_comm]
  have hne : (1 : Kˣ) ≠ (-1 : Kˣ) := fun h ↦
    Ring.neg_one_ne_one_of_char_ne_two hK (by simpa using congrArg Units.val h.symm)
  have hker_card : Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).ker = 2 := by
    let e : (powMonoidHom 2 : Kˣ →* Kˣ).ker ≃ Fin 2 :=
      { toFun := fun u ↦ if u.1 = 1 then 0 else 1
        invFun := fun i ↦
          if i = 0 then ⟨1, Subgroup.one_mem _⟩
          else ⟨-1, by simp [MonoidHom.mem_ker, powMonoidHom_apply]⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          have hsq : (u : K) ^ 2 = 1 := by
            have h1 := congrArg Units.val hu
            simpa [MonoidHom.mem_ker, powMonoidHom_apply] using h1
          rcases sq_eq_one_iff.mp hsq with hu1 | hum1
          · have hu_eq : u = 1 := Units.ext hu1
            subst hu_eq
            simp
          · have hu_eq : u = -1 := Units.ext hum1
            subst hu_eq
            simp [hne.symm]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [hne.symm] }
    rw [Nat.card_congr e, Nat.card_fin]
  have hquot :
      Nat.card (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).ker) =
        Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom 2 : Kˣ →* Kˣ)).toEquiv
  have hmul :
      Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).ker *
          Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).range =
        Nat.card Kˣ := by
    rw [← hquot, ← Subgroup.index_eq_card,
      Subgroup.card_mul_index (powMonoidHom 2 : Kˣ →* Kˣ).ker]
  rw [hsq_eq]
  have h2 : 2 * Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).range = Nat.card K - 1 := by
    have hmul' := hmul
    rw [hker_card, Nat.card_units] at hmul'
    exact hmul'
  omega

/-- For a finite field `F` with `ringChar F ≠ 2` and a nonsquare `δ : F`, the subgroup of squares
`Subgroup.square Kˣ` in `K = AdjoinRoot (X ^ 2 - C δ)` has cardinality `(Nat.card F ^ 2 - 1) / 2`.
-/
theorem natCard_square_units_adjoinRoot {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {δ : F} (hδ : ¬ IsSquare δ) :
    Nat.card (Subgroup.square (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))ˣ) =
      (Nat.card F ^ 2 - 1) / 2 := by
  have hirr : Fact (Irreducible (X ^ 2 - C δ : F[X])) := Polynomial.fact_irreducible_X_sq_sub_C hδ
  have hfin : Finite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := AdjoinRoot.finite_X_sq_sub_C δ
  have hchar : ringChar (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) ≠ 2 := by
    rw [AdjoinRoot.ringChar_X_sq_sub_C]
    exact hF
  rw [natCard_square_units_of_char_ne_two hchar, AdjoinRoot.natCard_X_sq_sub_C]

/-- In `K = AdjoinRoot (X ^ 2 - C δ)` over a finite field `F` with `¬ IsSquare δ`, every element
`algebraMap F K a` from the base field `F` is a square in `K`. -/
theorem isSquare_algebraMap_adjoinRoot {F : Type*} [Field F] [Finite F]
    {δ : F} (hδ : ¬ IsSquare δ) (a : F) :
    IsSquare (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a) := by
  have hirr : Fact (Irreducible (X ^ 2 - C δ : F[X])) := Polynomial.fact_irreducible_X_sq_sub_C hδ
  have hfin : Finite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := AdjoinRoot.finite_X_sq_sub_C δ
  exact _root_.FiniteField.isSquare_algebraMap_of_two_dvd_finrank
    (K := F) (E := _root_.AdjoinRoot (X ^ 2 - C δ : F[X]))
    (by rw [AdjoinRoot.finrank_X_sq_sub_C]) a

/-- If `a : F` is nonzero and `¬ IsSquare δ`, then `algebraMap F (AdjoinRoot (X ^ 2 - C δ)) a` is
both nonzero and a square in `AdjoinRoot (X ^ 2 - C δ)`. -/
theorem isSquare_algebraMap_adjoinRoot_ne_zero {F : Type*} [Field F] [Finite F]
    {δ : F} (hδ : ¬ IsSquare δ) {a : F} (ha : a ≠ 0) :
    algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a ≠ 0 ∧
      IsSquare (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a) := by
  refine ⟨?_, isSquare_algebraMap_adjoinRoot hδ a⟩
  intro h0
  exact ha ((_root_.AdjoinRoot.algebraMap_eq_zero_iff (monic_X_sq_sub_C δ)
    (by rw [natDegree_X_sq_sub_C]; decide)).mp h0)

/-- Over a finite field `F` with `ringChar F ≠ 2` and a nonsquare `δ : F`, the quadratic extension
`K = AdjoinRoot (X ^ 2 - C δ)` contains a nonzero nonsquare `ν : K`. -/
theorem exists_nonsquare_adjoinRoot {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {δ : F} (hδ : ¬ IsSquare δ) :
    ∃ ν : _root_.AdjoinRoot (X ^ 2 - C δ : F[X]), ν ≠ 0 ∧ ¬ IsSquare ν := by
  have hirr : Fact (Irreducible (X ^ 2 - C δ : F[X])) := Polynomial.fact_irreducible_X_sq_sub_C hδ
  have hfin : Finite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := AdjoinRoot.finite_X_sq_sub_C δ
  have hchar : ringChar (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) ≠ 2 := by
    rw [AdjoinRoot.ringChar_X_sq_sub_C]
    exact hF
  exact exists_nonsquare_unit hchar

/-- In any field `K`, multiplying a nonsquare `ν : K` by the square `r ^ 2` of a nonzero element
`r ≠ 0` yields a nonsquare `ν * r ^ 2`. -/
theorem not_isSquare_mul_sq {K : Type*} [Field K] {ν r : K}
    (hν : ¬ IsSquare ν) (hr : r ≠ 0) : ¬ IsSquare (ν * r ^ 2) := by
  rintro ⟨z, hz⟩
  apply hν
  refine ⟨z / r, ?_⟩
  have hsq : (z / r) * (z / r) = (z * z) / (r ^ 2) := by ring
  rw [hsq, ← hz, mul_div_cancel_right₀ ν (pow_ne_zero 2 hr)]

/-- In `K = AdjoinRoot (X ^ 2 - C δ)` over a finite field `F` with `Invertible (2 : F)` and
`¬ IsSquare δ`, every element `ν : K` is a sum of two squares in `K`. -/
theorem exists_sq_add_sq_eq_adjoinRoot {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {δ : F} (hδ : ¬ IsSquare δ)
    (ν : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :
    ∃ s t : _root_.AdjoinRoot (X ^ 2 - C δ : F[X]), s ^ 2 + t ^ 2 = ν := by
  have hirr : Fact (Irreducible (X ^ 2 - C δ : F[X])) := Polynomial.fact_irreducible_X_sq_sub_C hδ
  have hfin : Finite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := AdjoinRoot.finite_X_sq_sub_C δ
  have h2 : Invertible (2 : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :=
    AdjoinRoot.invertibleTwoXSqSubC δ
  let _ := Fintype.ofFinite (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))
  have hodd : Fintype.card (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two
      (fun h ↦ not_ringChar_dvd_of_invertible
        (R := _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (t := 2) h.dvd)
  let f : (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))[X] := X ^ 2
  let g : (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))[X] := X ^ 2 - C ν
  have hf : f.degree = 2 := _root_.Polynomial.degree_X_pow 2
  have hg : g.degree = 2 := _root_.Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) ν
  obtain ⟨s, t, hst⟩ := _root_.FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨s, t, ?_⟩
  simp only [f, g, eval_sub, eval_pow, eval_X, eval_C] at hst
  linear_combination hst

end FiniteField

end SquaresAndSumsOfTwoSquares

/-! ### 3. Coordinate Extraction `adjoinRootIm` and Conjugation Automorphisms `adjoinRootConj` -/

section ImAndConj

private noncomputable def adjoinRootCoords {F : Type*} [Field F] (δ : F)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) : F × F :=
  (_root_.AdjoinRoot.existsUnique_linear_rep (monic_X_sq_sub_C δ)
    (natDegree_X_sq_sub_C δ) z).choose

private lemma adjoinRootCoords_spec {F : Type*} [Field F] (δ : F)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :
    z = algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (adjoinRootCoords δ z).1 +
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (adjoinRootCoords δ z).2 *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) :=
  (_root_.AdjoinRoot.existsUnique_linear_rep (monic_X_sq_sub_C δ)
    (natDegree_X_sq_sub_C δ) z).choose_spec.1

private lemma adjoinRootCoords_eq_of_eq {F : Type*} [Field F] (δ : F)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (a₀ a₁ : F)
    (hz : z = algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₁ *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) :
    (adjoinRootCoords δ z).1 = a₀ ∧ (adjoinRootCoords δ z).2 = a₁ := by
  have h := (adjoinRootCoords_spec δ z).symm.trans hz
  exact (_root_.AdjoinRoot.linear_rep_eq_iff (monic_X_sq_sub_C δ)
    (natDegree_X_sq_sub_C δ)).mp h

namespace FiniteField

/-- The `F`-linear coordinate projection `K = AdjoinRoot (X ^ 2 - C δ) →ₗ[F] F` sending
`algebraMap F K a₀ + algebraMap F K a₁ * AdjoinRoot.root (X ^ 2 - C δ)` to `a₁`. -/
noncomputable def adjoinRootIm {F : Type*} [Field F] (δ : F) :
    _root_.AdjoinRoot (X ^ 2 - C δ : F[X]) →ₗ[F] F where
  toFun z := (adjoinRootCoords δ z).2
  map_add' z w := by
    have hz := adjoinRootCoords_spec δ z
    have hw := adjoinRootCoords_spec δ w
    have hzw : z + w =
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))
          ((adjoinRootCoords δ z).1 + (adjoinRootCoords δ w).1) +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))
          ((adjoinRootCoords δ z).2 + (adjoinRootCoords δ w).2) *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
      conv_lhs => rw [hz, hw]
      simp only [map_add]
      ring
    exact (adjoinRootCoords_eq_of_eq δ (z + w) _ _ hzw).2
  map_smul' c z := by
    have hz := adjoinRootCoords_spec δ z
    have hcz : c • z =
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (c * (adjoinRootCoords δ z).1) +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (c * (adjoinRootCoords δ z).2) *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
      conv_lhs => rw [hz]
      rw [Algebra.smul_def]
      simp only [map_mul]
      ring
    exact (adjoinRootCoords_eq_of_eq δ (c • z) _ _ hcz).2

/-- Evaluating `PaperLib.FiniteField.adjoinRootIm` on `a₀ + a₁ * ω` yields `a₁`. -/
@[simp, grind =]
theorem adjoinRootIm_apply_add_mul {F : Type*} [Field F] (δ : F)
    (a₀ a₁ : F) :
    adjoinRootIm δ
      (_root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a₀ +
        _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a₁ *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) = a₁ :=
  (adjoinRootCoords_eq_of_eq δ _ a₀ a₁ rfl).2

/-- Every element `z` of `AdjoinRoot (X ^ 2 - C δ)` admits an explicit `a₀ : F` such that
`z = algebraMap F _ a₀ + algebraMap F _ (adjoinRootIm δ z) * root _`. -/
theorem exists_linear_rep_adjoinRootIm {F : Type*} [Field F] (δ : F)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :
    ∃ a₀ : F,
      z = algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (adjoinRootIm δ z) *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) :=
  ⟨(adjoinRootCoords δ z).1, adjoinRootCoords_spec δ z⟩

/-- `PaperLib.FiniteField.adjoinRootIm` vanishes on the image of `AdjoinRoot.of`. -/
@[simp, grind =]
theorem adjoinRootIm_of {F : Type*} [Field F] (δ : F) (a : F) :
    adjoinRootIm δ
      (_root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a) = 0 := by
  have h :
      _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a =
        _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a +
          _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) 0 *
            _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
    simp
  rw [h, adjoinRootIm_apply_add_mul]

/-- `PaperLib.FiniteField.adjoinRootIm` vanishes on the image of `algebraMap F _`. -/
theorem adjoinRootIm_algebraMap {F : Type*} [Field F] (δ : F) (a : F) :
    adjoinRootIm δ
      (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a) = 0 :=
  adjoinRootIm_of δ a

/-- `PaperLib.FiniteField.adjoinRootIm` evaluates to `1` on `AdjoinRoot.root (X ^ 2 - C δ)`. -/
@[simp, grind =]
theorem adjoinRootIm_root {F : Type*} [Field F] (δ : F) :
    adjoinRootIm δ (_root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) = 1 := by
  have h :
      _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) =
        _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) 0 +
          _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) 1 *
            _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
    simp
  rw [h, adjoinRootIm_apply_add_mul]

/-- `PaperLib.FiniteField.adjoinRootIm` evaluates to `a` on
`AdjoinRoot.of _ a * root (X ^ 2 - C δ)`. -/
@[simp, grind =]
theorem adjoinRootIm_mul_root {F : Type*} [Field F] (δ : F) (a : F) :
    adjoinRootIm δ
      (_root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) = a := by
  have h :
      _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) =
        _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) 0 +
          _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a *
            _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
    simp
  rw [h, adjoinRootIm_apply_add_mul]

end FiniteField

private lemma eval₂_sign_mul_root_X_sq_sub_C {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (X ^ 2 - C δ : F[X]).eval₂
      (Algebra.ofId F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))).toRingHom
      (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (ε : F) *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) = 0 := by
  have hε2 : (ε : F) ^ 2 = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  rw [mul_pow, AdjoinRoot.root_sq_X_sq_sub_C, ← map_pow, hε2, map_one, one_mul]
  change algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) δ -
    algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) δ = 0
  exact sub_self _

private noncomputable def adjoinRootConjHom {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    _root_.AdjoinRoot (X ^ 2 - C δ : F[X]) →ₐ[F] _root_.AdjoinRoot (X ^ 2 - C δ : F[X]) :=
  _root_.AdjoinRoot.liftAlgHom (X ^ 2 - C δ : F[X])
    (Algebra.ofId F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])))
    (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (ε : F) *
      _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]))
    (eval₂_sign_mul_root_X_sq_sub_C δ ε hε)

private lemma adjoinRootConjHom_root {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    adjoinRootConjHom δ ε hε (_root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) =
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (ε : F) *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) :=
  _root_.AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma adjoinRootConjHom_comp_self {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (adjoinRootConjHom δ ε hε).comp (adjoinRootConjHom δ ε hε) =
      AlgHom.id F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) := by
  apply _root_.AdjoinRoot.algHom_ext
  have hε2 : (ε : F) * (ε : F) = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  rw [AlgHom.comp_apply, AlgHom.id_apply, adjoinRootConjHom_root, map_mul,
    (adjoinRootConjHom δ ε hε).commutes, adjoinRootConjHom_root, ← mul_assoc, ← map_mul,
    hε2, map_one, one_mul]

namespace FiniteField

/-- For `ε ∈ {1, -1}`, the `F`-algebra automorphism of `K = AdjoinRoot (X ^ 2 - C δ)` fixing `F`
pointwise and sending `AdjoinRoot.root (X ^ 2 - C δ) ↦ (ε : F) * AdjoinRoot.root (X ^ 2 - C δ)`
(so `a₀ + a₁ * ω ↦ a₀ + (ε : F) * a₁ * ω`). -/
noncomputable def adjoinRootConj {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    _root_.AdjoinRoot (X ^ 2 - C δ : F[X]) ≃ₐ[F] _root_.AdjoinRoot (X ^ 2 - C δ : F[X]) :=
  AlgEquiv.ofAlgHom
    (adjoinRootConjHom δ ε hε)
    (adjoinRootConjHom δ ε hε)
    (adjoinRootConjHom_comp_self δ ε hε)
    (adjoinRootConjHom_comp_self δ ε hε)

/-- `PaperLib.FiniteField.adjoinRootConj` fixes every element in the image of `AdjoinRoot.of`. -/
@[simp, grind =]
theorem adjoinRootConj_of {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a : F) :
    adjoinRootConj δ ε hε
      (_root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a) =
      _root_.AdjoinRoot.of (X ^ 2 - C δ : F[X]) a :=
  (adjoinRootConj δ ε hε).commutes a

/-- `PaperLib.FiniteField.adjoinRootConj` fixes every element in the image of `algebraMap F _`. -/
theorem adjoinRootConj_algebraMap {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a : F) :
    adjoinRootConj δ ε hε
      (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a) =
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a :=
  (adjoinRootConj δ ε hε).commutes a

/-- `PaperLib.FiniteField.adjoinRootConj` sends `AdjoinRoot.root (X ^ 2 - C δ)` to
`(ε : F) * AdjoinRoot.root (X ^ 2 - C δ)`. -/
@[simp, grind =]
theorem adjoinRootConj_root {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    adjoinRootConj δ ε hε (_root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) =
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (ε : F) *
        _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) :=
  adjoinRootConjHom_root δ ε hε

/-- `PaperLib.FiniteField.adjoinRootConj` maps `a₀ + a₁ * ω` to `a₀ + (ε : F) * a₁ * ω`. -/
theorem adjoinRootConj_apply_add_mul {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (a₀ a₁ : F) :
    adjoinRootConj δ ε hε
      (algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₁ *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X])) =
      algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) ((ε : F) * a₁) *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
  simp only [map_add, map_mul, adjoinRootConj_algebraMap, adjoinRootConj_root]
  ring

/-- Explicit formula for `PaperLib.FiniteField.adjoinRootConj` in terms of `adjoinRootIm`. -/
theorem adjoinRootConj_apply {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :
    ∃ a₀ : F,
      z = algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) (adjoinRootIm δ z) *
          _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) ∧
      adjoinRootConj δ ε hε z =
        algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X])) a₀ +
          algebraMap F (_root_.AdjoinRoot (X ^ 2 - C δ : F[X]))
            ((ε : F) * adjoinRootIm δ z) *
            _root_.AdjoinRoot.root (X ^ 2 - C δ : F[X]) := by
  obtain ⟨a₀, ha₀⟩ := exists_linear_rep_adjoinRootIm δ z
  refine ⟨a₀, ha₀, ?_⟩
  conv_lhs => rw [ha₀]
  exact adjoinRootConj_apply_add_mul δ ε hε a₀ (adjoinRootIm δ z)

/-- The inverse of `PaperLib.FiniteField.adjoinRootConj δ ε hε` is itself. -/
@[simp, grind =]
theorem adjoinRootConj_symm {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (adjoinRootConj δ ε hε).symm = adjoinRootConj δ ε hε := by
  ext z
  obtain ⟨a₀, hz, hconj⟩ := adjoinRootConj_apply δ ε hε z
  rw [AlgEquiv.symm_apply_eq]
  rw [hconj, adjoinRootConj_apply_add_mul]
  have hε2 : (ε : F) * ((ε : F) * adjoinRootIm δ z) = adjoinRootIm δ z := by
    rcases hε with rfl | rfl <;> simp
  rw [hε2, ← hz]

/-- `PaperLib.FiniteField.adjoinRootConj δ ε hε` is an involution: applying it twice yields the
identity. -/
@[simp]
theorem adjoinRootConj_involutive {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Function.Involutive (adjoinRootConj δ ε hε) := by
  intro z
  have hsymm : (adjoinRootConj δ ε hε).symm (adjoinRootConj δ ε hε z) = z :=
    (adjoinRootConj δ ε hε).symm_apply_apply z
  simpa only [adjoinRootConj_symm] using hsymm

/-- Conjugation by `adjoinRootConj δ ε hε` scales the `ω`-coordinate `adjoinRootIm δ` by
`(ε : F)`. -/
@[simp, grind =]
theorem adjoinRootIm_adjoinRootConj {F : Type*} [Field F] (δ : F)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (z : _root_.AdjoinRoot (X ^ 2 - C δ : F[X])) :
    adjoinRootIm δ (adjoinRootConj δ ε hε z) = (ε : F) * adjoinRootIm δ z := by
  obtain ⟨a₀, _, hconj⟩ := adjoinRootConj_apply δ ε hε z
  rw [hconj]
  simp only [_root_.AdjoinRoot.algebraMap_eq, adjoinRootIm_apply_add_mul]

end FiniteField

end ImAndConj

/-! ### 4. Concrete `[Nontrivial]` Witnesses over `ZMod 3` -/

section Witnesses

namespace FiniteField

-- Concrete witness over `ZMod 3`: `X ^ 2 - C (2 : ZMod 3)` is irreducible.
private theorem irreducible_X_sq_sub_two_zmod_three :
    Irreducible (X ^ 2 - C (2 : ZMod 3)) :=
  Polynomial.irreducible_X_sq_sub_C _root_.FiniteField.not_isSquare_two_zmod_three

-- Concrete cardinality witness: `AdjoinRoot (X ^ 2 - C (2 : ZMod 3))` has `9` elements.
private theorem natCard_adjoinRoot_X_sq_sub_two_zmod_three :
    Nat.card (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) = 9 := by
  rw [AdjoinRoot.natCard_X_sq_sub_C, Nat.card_zmod]
  norm_num

-- Concrete square-subgroup cardinality witness in `AdjoinRoot (X ^ 2 - C (2 : ZMod 3))`.
private theorem natCard_square_units_adjoinRoot_zmod_three :
    Nat.card (Subgroup.square (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3)))ˣ) = 4 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  rw [natCard_square_units_adjoinRoot hchar _root_.FiniteField.not_isSquare_two_zmod_three,
    Nat.card_zmod]
  norm_num

-- Concrete base-field squareness witness in `AdjoinRoot (X ^ 2 - C (2 : ZMod 3))`.
private theorem isSquare_two_adjoinRoot_zmod_three :
    algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 2 ≠ 0 ∧
      IsSquare (algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 2) :=
  isSquare_algebraMap_adjoinRoot_ne_zero
    _root_.FiniteField.not_isSquare_two_zmod_three (by decide)

-- Concrete nonsquare scaling and sum-of-two-squares witness in
-- `AdjoinRoot (X ^ 2 - C (2 : ZMod 3))`.
private theorem exists_nonsquare_and_sq_add_sq_adjoinRoot_zmod_three :
    ∃ ν s t : _root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3)),
      ν ≠ 0 ∧ ¬ IsSquare ν ∧
        ¬ IsSquare (ν * (1 + _root_.AdjoinRoot.root (X ^ 2 - C (2 : ZMod 3))) ^ 2) ∧
        s ^ 2 + t ^ 2 = ν := by
  have hirr : Fact (Irreducible (X ^ 2 - C (2 : ZMod 3))) :=
    Polynomial.fact_irreducible_X_sq_sub_C _root_.FiniteField.not_isSquare_two_zmod_three
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  obtain ⟨ν, hν0, hν⟩ :=
    exists_nonsquare_adjoinRoot hchar _root_.FiniteField.not_isSquare_two_zmod_three
  have hr : (1 + _root_.AdjoinRoot.root (X ^ 2 - C (2 : ZMod 3))) ≠ 0 := by
    intro h0
    have h1 :
        algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 1 +
          algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 1 *
            _root_.AdjoinRoot.root (X ^ 2 - C (2 : ZMod 3)) = 0 := by
      simpa [map_one] using h0
    have h10 : (1 : ZMod 3) = 0 :=
      ((_root_.AdjoinRoot.linear_rep_eq_zero_iff (monic_X_sq_sub_C (2 : ZMod 3))
        (natDegree_X_sq_sub_C (2 : ZMod 3))).mp h1).1
    exact one_ne_zero h10
  have h2 : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  obtain ⟨s, t, hst⟩ :=
    exists_sq_add_sq_eq_adjoinRoot _root_.FiniteField.not_isSquare_two_zmod_three ν
  exact ⟨ν, s, t, hν0, hν, not_isSquare_mul_sq hν hr, hst⟩

-- Concrete coordinate extraction and conjugation witness in `AdjoinRoot (X ^ 2 - C (2 : ZMod 3))`.
private theorem adjoinRootIm_and_conj_witness_zmod_three :
    adjoinRootIm (2 : ZMod 3)
      (algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 1 +
        algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 2 *
          _root_.AdjoinRoot.root (X ^ 2 - C (2 : ZMod 3))) = 2 ∧
    adjoinRootIm (2 : ZMod 3)
      (adjoinRootConj (2 : ZMod 3) (-1) (Or.inr rfl)
        (algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 1 +
          algebraMap (ZMod 3) (_root_.AdjoinRoot (X ^ 2 - C (2 : ZMod 3))) 2 *
            _root_.AdjoinRoot.root (X ^ 2 - C (2 : ZMod 3)))) = 1 := by
  refine ⟨by simp only [_root_.AdjoinRoot.algebraMap_eq, adjoinRootIm_apply_add_mul], ?_⟩
  rw [adjoinRootIm_adjoinRootConj]
  simp only [_root_.AdjoinRoot.algebraMap_eq, adjoinRootIm_apply_add_mul]
  decide

end FiniteField

end Witnesses

end PaperLib
