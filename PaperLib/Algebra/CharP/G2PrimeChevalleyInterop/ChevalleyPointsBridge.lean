/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.PointsFunctor

import TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice
import TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.Carrier
import TauCeti.Algebra.Lie.Matrix.IntegralCast
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Short-root G2 prime-field points bridge and modular Chevalley reduction

This module bridges the integral seven-dimensional short-root representation of type `G₂`
(`TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice`), the prime-field `𝔽₃` carrier
(`TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.Carrier`), and its functor of points
(`TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.PointsFunctor`).

Every result is proved under standard Lean axioms.

## Main declarations

* `Algebra.G2PrimeChevalleyInterop.raisingMatrixMod`, `loweringMatrixMod`, `cartanMatrixMod`,
  `rootMatrixMod`, and `rootDividedSquareMatrixMod`: integral-to-modular reductions of the
  seven-dimensional Chevalley generators over any commutative ring `R`, together with
  ring-homomorphism functoriality, agreement over `ℚ` with `AdmissibleLattice`, tracelessness,
  divided-power square laws, cube-zero nilpotency, and characteristic-3 simplification.
* `Algebra.G2PrimeChevalleyInterop.admissibleLattice_modP_carrierHom`: the modular reduction Lie
  homomorphism `Matrix.ToLieAlgebra ℤ CartanMatrix.G₂ →ₗ⁅ℤ⁆ Matrix (Fin 7) (Fin 7) R`,
  functorial in `R` and specializing to `ZMod p`, `ZMod 3`, and `ℚ`.
* `Algebra.G2PrimeChevalleyInterop.coe_rootSubgroupPoints_eq_exp`,
  `rootSubgroupPoints_pow_three`, `commute_rootSubgroupPoints_inl_zero_inr_one`,
  `commute_rootSubgroupPoints_inl_one_inr_zero`, `det_rootSubgroupPoints`,
  `trace_rootSubgroupPoints_charThree`, and `pointsMap_rankOneWord`: explicit matrix exponential
  formulas, characteristic-3 order-3 torsion, exact commutation laws between orthogonal root
  subgroups, determinant and trace evaluations, explicit torus-conjugation laws on all four simple
  root subgroups, and rank-one Weyl word functoriality and matrix entries.
* `Algebra.G2PrimeChevalleyInterop.baseChangePointMap` and
  `Algebra.G2PrimeChevalleyInterop.baseChangePointsEquiv_naturality`: naturality of
  `PrimeField.baseChangePointsEquiv` across arbitrary `𝔽₃`-algebra homomorphisms
  `f : k →ₐ[ZMod 3] L`, together with evaluation on `carrierGenericMatrix`, identity and
  composition laws, and injectivity on field extensions.
* `Algebra.G2PrimeChevalleyInterop.groupSchemePointMulEquiv_comp_simp`: simplification of
  `PrimeField.groupSchemePointMulEquiv` composed with coordinate endomorphisms, `carrierι`,
  `rootSubgroup`, and `weightTorus`, plus `definingIdeal` vanishing lemmas.
* Concrete non-vacuity witnesses over `ZMod 3`: an explicit order-3 unipotent element, an explicit
  order-2 weight-torus element, non-commutativity of `points (ZMod 3)`, and non-vanishing of
  `admissibleLattice_modP_carrierHom (ZMod 3)`.
-/

public section

open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.G2ShortRoot

namespace Algebra.G2PrimeChevalleyInterop

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ## Section 1: Integral-to-modular Chevalley matrix reductions -/

/-- The modular raising matrix at simple node `i` obtained by reducing the integral short-root
type-`G₂` raising matrix to any commutative ring `R`. -/
def raisingMatrixMod (R : Type*) [CommRing R] (i : Fin 2) : Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.G2ShortRoot.raisingMatrix i).map (Int.cast : ℤ → R)

/-- The modular lowering matrix at simple node `i` obtained by reducing the integral short-root
type-`G₂` lowering matrix to any commutative ring `R`. -/
def loweringMatrixMod (R : Type*) [CommRing R] (i : Fin 2) : Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.G2ShortRoot.loweringMatrix i).map (Int.cast : ℤ → R)

/-- The modular Cartan matrix at simple node `i` obtained by reducing the integral short-root
type-`G₂` Cartan matrix to any commutative ring `R`. -/
def cartanMatrixMod (R : Type*) [CommRing R] (i : Fin 2) : Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.G2ShortRoot.cartanMatrix i).map (Int.cast : ℤ → R)

/-- The modular matrix of a numbered simple-root generator over any commutative ring `R`. -/
def rootMatrixMod (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) : Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.G2ShortRoot.rootMatrix k).map (Int.cast : ℤ → R)

/-- The modular matrix of the divided square of a numbered simple-root generator over any
commutative ring `R`. -/
def rootDividedSquareMatrixMod (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.G2ShortRoot.rootDividedSquareMatrix k).map (Int.cast : ℤ → R)

/-- Unfolding definition of `raisingMatrixMod`. -/
theorem raisingMatrixMod_def (R : Type*) [CommRing R] (i : Fin 2) :
    raisingMatrixMod R i = (TauCeti.G2ShortRoot.raisingMatrix i).map (Int.cast : ℤ → R) := by
  rw [raisingMatrixMod]

/-- Unfolding definition of `loweringMatrixMod`. -/
theorem loweringMatrixMod_def (R : Type*) [CommRing R] (i : Fin 2) :
    loweringMatrixMod R i = (TauCeti.G2ShortRoot.loweringMatrix i).map (Int.cast : ℤ → R) := by
  rw [loweringMatrixMod]

/-- Unfolding definition of `cartanMatrixMod`. -/
theorem cartanMatrixMod_def (R : Type*) [CommRing R] (i : Fin 2) :
    cartanMatrixMod R i = (TauCeti.G2ShortRoot.cartanMatrix i).map (Int.cast : ℤ → R) := by
  rw [cartanMatrixMod]

/-- Unfolding definition of `rootMatrixMod`. -/
theorem rootMatrixMod_def (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod R k = (TauCeti.G2ShortRoot.rootMatrix k).map (Int.cast : ℤ → R) := by
  rw [rootMatrixMod]

/-- Unfolding definition of `rootDividedSquareMatrixMod`. -/
theorem rootDividedSquareMatrixMod_def (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootDividedSquareMatrixMod R k =
      (TauCeti.G2ShortRoot.rootDividedSquareMatrix k).map (Int.cast : ℤ → R) := by
  rw [rootDividedSquareMatrixMod]

/-- Entrywise formula for `raisingMatrixMod`. -/
@[simp]
theorem raisingMatrixMod_apply (R : Type*) [CommRing R] (i : Fin 2) (a b : Fin 7) :
    raisingMatrixMod R i a b = (TauCeti.G2ShortRoot.raisingMatrix i a b : R) := by
  rw [raisingMatrixMod_def, Matrix.map_apply]

/-- Entrywise formula for `loweringMatrixMod`. -/
@[simp]
theorem loweringMatrixMod_apply (R : Type*) [CommRing R] (i : Fin 2) (a b : Fin 7) :
    loweringMatrixMod R i a b = (TauCeti.G2ShortRoot.loweringMatrix i a b : R) := by
  rw [loweringMatrixMod_def, Matrix.map_apply]

/-- Entrywise formula for `cartanMatrixMod`. -/
@[simp]
theorem cartanMatrixMod_apply (R : Type*) [CommRing R] (i : Fin 2) (a b : Fin 7) :
    cartanMatrixMod R i a b = if a = b then (TauCeti.G2ShortRoot.weight a i : R) else 0 := by
  rw [cartanMatrixMod_def, Matrix.map_apply, TauCeti.G2ShortRoot.cartanMatrix_apply]
  split_ifs <;> simp

/-- Entrywise formula for `rootMatrixMod`. -/
@[simp]
theorem rootMatrixMod_apply (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) (a b : Fin 7) :
    rootMatrixMod R k a b = (TauCeti.G2ShortRoot.rootMatrix k a b : R) := by
  rw [rootMatrixMod_def, Matrix.map_apply]

/-- Entrywise formula for `rootDividedSquareMatrixMod`. -/
@[simp]
theorem rootDividedSquareMatrixMod_apply (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2)
    (a b : Fin 7) :
    rootDividedSquareMatrixMod R k a b =
      (TauCeti.G2ShortRoot.rootDividedSquareMatrix k a b : R) := by
  rw [rootDividedSquareMatrixMod_def, Matrix.map_apply]

/-- A positive modular root matrix is a modular raising matrix. -/
@[simp]
theorem rootMatrixMod_inl (R : Type*) [CommRing R] (i : Fin 2) :
    rootMatrixMod R (.inl i) = raisingMatrixMod R i := by
  rw [rootMatrixMod_def, raisingMatrixMod_def, TauCeti.G2ShortRoot.rootMatrix_inl]

/-- A negative modular root matrix is a modular lowering matrix. -/
@[simp]
theorem rootMatrixMod_inr (R : Type*) [CommRing R] (i : Fin 2) :
    rootMatrixMod R (.inr i) = loweringMatrixMod R i := by
  rw [rootMatrixMod_def, loweringMatrixMod_def, TauCeti.G2ShortRoot.rootMatrix_inr]

/-- The modular divided square of the long positive root generator vanishes. -/
@[simp]
theorem rootDividedSquareMatrixMod_inl_one (R : Type*) [CommRing R] :
    rootDividedSquareMatrixMod R (.inl 1) = 0 := by
  ext a b
  rw [rootDividedSquareMatrixMod_apply, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
  simp

/-- The modular divided square of the long negative root generator vanishes. -/
@[simp]
theorem rootDividedSquareMatrixMod_inr_one (R : Type*) [CommRing R] :
    rootDividedSquareMatrixMod R (.inr 1) = 0 := by
  ext a b
  rw [rootDividedSquareMatrixMod_apply, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
  simp

/-- Mapping `raisingMatrixMod` along a ring homomorphism changes the base ring. -/
@[simp]
theorem map_raisingMatrixMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 2) :
    (raisingMatrixMod R i).map f = raisingMatrixMod S i := by
  ext a b
  rw [Matrix.map_apply, raisingMatrixMod_apply, raisingMatrixMod_apply, map_intCast]

/-- Mapping `loweringMatrixMod` along a ring homomorphism changes the base ring. -/
@[simp]
theorem map_loweringMatrixMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 2) :
    (loweringMatrixMod R i).map f = loweringMatrixMod S i := by
  ext a b
  rw [Matrix.map_apply, loweringMatrixMod_apply, loweringMatrixMod_apply, map_intCast]

/-- Mapping `cartanMatrixMod` along a ring homomorphism changes the base ring. -/
@[simp]
theorem map_cartanMatrixMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 2) :
    (cartanMatrixMod R i).map f = cartanMatrixMod S i := by
  ext a b
  rw [Matrix.map_apply, cartanMatrixMod_def, cartanMatrixMod_def, Matrix.map_apply,
    Matrix.map_apply, map_intCast]

/-- Mapping `rootMatrixMod` along a ring homomorphism changes the base ring. -/
@[simp]
theorem map_rootMatrixMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : Fin 2 ⊕ Fin 2) :
    (rootMatrixMod R k).map f = rootMatrixMod S k := by
  ext a b
  rw [Matrix.map_apply, rootMatrixMod_apply, rootMatrixMod_apply, map_intCast]

/-- Mapping `rootDividedSquareMatrixMod` along a ring homomorphism changes the base ring. -/
@[simp]
theorem map_rootDividedSquareMatrixMod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : Fin 2 ⊕ Fin 2) :
    (rootDividedSquareMatrixMod R k).map f = rootDividedSquareMatrixMod S k := by
  ext a b
  rw [Matrix.map_apply, rootDividedSquareMatrixMod_apply, rootDividedSquareMatrixMod_apply,
    map_intCast]

/-- Over `ℚ`, `raisingMatrixMod` coincides with `TauCeti.G2ShortRoot.raisingMatrixRat`. -/
@[simp]
theorem raisingMatrixMod_rat (i : Fin 2) :
    raisingMatrixMod ℚ i = TauCeti.G2ShortRoot.raisingMatrixRat i := by
  ext a b
  simp

/-- Over `ℚ`, `loweringMatrixMod` coincides with `TauCeti.G2ShortRoot.loweringMatrixRat`. -/
@[simp]
theorem loweringMatrixMod_rat (i : Fin 2) :
    loweringMatrixMod ℚ i = TauCeti.G2ShortRoot.loweringMatrixRat i := by
  ext a b
  simp

/-- Over `ℚ`, `cartanMatrixMod` coincides with `TauCeti.G2ShortRoot.cartanMatrixRat`. -/
@[simp]
theorem cartanMatrixMod_rat (i : Fin 2) :
    cartanMatrixMod ℚ i = TauCeti.G2ShortRoot.cartanMatrixRat i := by
  ext a b
  simp

/-- Every modular raising matrix is traceless. -/
@[simp]
theorem trace_raisingMatrixMod (R : Type*) [CommRing R] (i : Fin 2) :
    (raisingMatrixMod R i).trace = 0 := by
  rw [Matrix.trace]
  fin_cases i <;> simp [TauCeti.G2ShortRoot.raisingMatrix_apply]

/-- Every modular lowering matrix is traceless. -/
@[simp]
theorem trace_loweringMatrixMod (R : Type*) [CommRing R] (i : Fin 2) :
    (loweringMatrixMod R i).trace = 0 := by
  rw [Matrix.trace]
  fin_cases i <;> simp [TauCeti.G2ShortRoot.loweringMatrix_apply]

/-- Every modular Cartan matrix is traceless. -/
@[simp]
theorem trace_cartanMatrixMod (R : Type*) [CommRing R] (i : Fin 2) :
    (cartanMatrixMod R i).trace = 0 := by
  rw [Matrix.trace]
  fin_cases i <;> simp [Fin.sum_univ_succ]

/-- Every modular root-generator matrix is traceless. -/
@[simp]
theorem trace_rootMatrixMod (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    (rootMatrixMod R k).trace = 0 := by
  cases k with
  | inl i =>
      rw [rootMatrixMod_inl]
      exact trace_raisingMatrixMod R i
  | inr i =>
      rw [rootMatrixMod_inr]
      exact trace_loweringMatrixMod R i

/-- Every modular divided-square root matrix is traceless. -/
@[simp]
theorem trace_rootDividedSquareMatrixMod (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    (rootDividedSquareMatrixMod R k).trace = 0 := by
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.diag_apply, rootDividedSquareMatrixMod_apply]
  rcases k with i | i <;> fin_cases i <;> fin_cases a <;>
    simp [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl,
      TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr, Matrix.single]

/-- Every modular root-generator matrix squares to twice its modular divided square. -/
theorem rootMatrixMod_mul_self (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod R k * rootMatrixMod R k = (2 : R) • rootDividedSquareMatrixMod R k := by
  have hcast : rootMatrixMod R k =
      TauCeti.matrixIntCastLieHom R (TauCeti.G2ShortRoot.rootMatrix k) := by
    rw [rootMatrixMod_def, TauCeti.matrixIntCastLieHom_eq_map]
  have hdiv : rootDividedSquareMatrixMod R k =
      TauCeti.matrixIntCastLieHom R (TauCeti.G2ShortRoot.rootDividedSquareMatrix k) := by
    rw [rootDividedSquareMatrixMod_def, TauCeti.matrixIntCastLieHom_eq_map]
  rw [hcast, hdiv, ← TauCeti.matrixIntCastLieHom_mul, TauCeti.G2ShortRoot.rootMatrix_mul_self]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, TauCeti.matrixIntCastLieHom_apply, two_smul,
    Matrix.add_apply, Int.cast_add]
  ring

/-- Power-two form of `rootMatrixMod_mul_self`. -/
theorem rootMatrixMod_sq (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod R k ^ 2 = (2 : R) • rootDividedSquareMatrixMod R k := by
  rw [sq, rootMatrixMod_mul_self]

/-- The long positive modular root matrix squares to zero. -/
theorem rootMatrixMod_inl_one_sq (R : Type*) [CommRing R] :
    rootMatrixMod R (.inl 1) ^ 2 = 0 := by
  rw [rootMatrixMod_sq, rootDividedSquareMatrixMod_inl_one, smul_zero]

/-- The long negative modular root matrix squares to zero. -/
theorem rootMatrixMod_inr_one_sq (R : Type*) [CommRing R] :
    rootMatrixMod R (.inr 1) ^ 2 = 0 := by
  rw [rootMatrixMod_sq, rootDividedSquareMatrixMod_inr_one, smul_zero]

/-- Every modular root-generator matrix cubes to zero. -/
@[simp]
theorem rootMatrixMod_pow_three (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod R k ^ 3 = 0 := by
  have hcast : rootMatrixMod R k =
      TauCeti.matrixIntCastLieHom R (TauCeti.G2ShortRoot.rootMatrix k) := by
    rw [rootMatrixMod_def, TauCeti.matrixIntCastLieHom_eq_map]
  have hpow : TauCeti.G2ShortRoot.rootMatrix k *
      (TauCeti.G2ShortRoot.rootMatrix k * TauCeti.G2ShortRoot.rootMatrix k) = 0 := by
    simpa [pow_succ, mul_assoc] using TauCeti.G2ShortRoot.rootMatrix_pow_three k
  rw [hcast, pow_succ, pow_succ, pow_one, mul_assoc, ← TauCeti.matrixIntCastLieHom_mul,
    ← TauCeti.matrixIntCastLieHom_mul, hpow, map_zero]

private lemma raisingMatrix_zero_eq_table :
    TauCeti.G2ShortRoot.raisingMatrix 0 =
      !![0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 2, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1;
         0, 0, 0, 0, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

private lemma raisingMatrix_one_eq_table :
    TauCeti.G2ShortRoot.raisingMatrix 1 =
      !![0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

private lemma loweringMatrix_zero_eq_table :
    TauCeti.G2ShortRoot.loweringMatrix 0 =
      !![0, 0, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 2, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

private lemma loweringMatrix_one_eq_table :
    TauCeti.G2ShortRoot.loweringMatrix 1 =
      !![0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> decide

private lemma rootMatrix_mul_rootDividedSquareMatrix_int (k : Fin 2 ⊕ Fin 2) :
    TauCeti.G2ShortRoot.rootMatrix k * TauCeti.G2ShortRoot.rootDividedSquareMatrix k = 0 := by
  rcases k with i | i <;> fin_cases i
  · rw [TauCeti.G2ShortRoot.rootMatrix_inl, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    change TauCeti.G2ShortRoot.raisingMatrix 0 * Matrix.single 2 4 1 = 0
    rw [raisingMatrix_zero_eq_table]
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    simp
  · rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    change TauCeti.G2ShortRoot.loweringMatrix 0 * Matrix.single 4 2 1 = 0
    rw [loweringMatrix_zero_eq_table]
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    simp

private lemma rootDividedSquareMatrix_mul_rootMatrix_int (k : Fin 2 ⊕ Fin 2) :
    TauCeti.G2ShortRoot.rootDividedSquareMatrix k * TauCeti.G2ShortRoot.rootMatrix k = 0 := by
  rcases k with i | i <;> fin_cases i
  · rw [TauCeti.G2ShortRoot.rootMatrix_inl, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    change Matrix.single 2 4 1 * TauCeti.G2ShortRoot.raisingMatrix 0 = 0
    rw [raisingMatrix_zero_eq_table]
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    simp
  · rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    change Matrix.single 4 2 1 * TauCeti.G2ShortRoot.loweringMatrix 0 = 0
    rw [loweringMatrix_zero_eq_table]
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    simp

private lemma rootDividedSquareMatrix_mul_self_int (k : Fin 2 ⊕ Fin 2) :
    TauCeti.G2ShortRoot.rootDividedSquareMatrix k *
      TauCeti.G2ShortRoot.rootDividedSquareMatrix k = 0 := by
  rcases k with i | i <;> fin_cases i
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    change Matrix.single (2 : Fin 7) 4 (1 : ℤ) * Matrix.single 2 4 1 = 0
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
    simp
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    change Matrix.single (4 : Fin 7) 2 (1 : ℤ) * Matrix.single 4 2 1 = 0
    decide
  · rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
    simp

private lemma map_int_mul_eq_zero (R : Type*) [CommRing R] {A B : Matrix (Fin 7) (Fin 7) ℤ}
    (h : A * B = 0) : A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) = 0 := by
  rw [← TauCeti.matrixIntCastLieHom_eq_map, ← TauCeti.matrixIntCastLieHom_eq_map,
    ← TauCeti.matrixIntCastLieHom_mul, h, map_zero]

/-- Left multiplication of a modular root matrix with its divided square vanishes. -/
@[simp]
theorem rootMatrixMod_mul_rootDividedSquareMatrixMod (R : Type*) [CommRing R]
    (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod R k * rootDividedSquareMatrixMod R k = 0 := by
  rw [rootMatrixMod_def, rootDividedSquareMatrixMod_def]
  exact map_int_mul_eq_zero R (rootMatrix_mul_rootDividedSquareMatrix_int k)

/-- Right multiplication of a modular divided square with its root matrix vanishes. -/
@[simp]
theorem rootDividedSquareMatrixMod_mul_rootMatrixMod (R : Type*) [CommRing R]
    (k : Fin 2 ⊕ Fin 2) :
    rootDividedSquareMatrixMod R k * rootMatrixMod R k = 0 := by
  rw [rootDividedSquareMatrixMod_def, rootMatrixMod_def]
  exact map_int_mul_eq_zero R (rootDividedSquareMatrix_mul_rootMatrix_int k)

/-- Every modular divided-square root matrix squares to zero. -/
@[simp]
theorem rootDividedSquareMatrixMod_mul_self (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootDividedSquareMatrixMod R k * rootDividedSquareMatrixMod R k = 0 := by
  rw [rootDividedSquareMatrixMod_def]
  exact map_int_mul_eq_zero R (rootDividedSquareMatrix_mul_self_int k)

/-- Power-two form of `rootDividedSquareMatrixMod_mul_self`. -/
@[simp]
theorem rootDividedSquareMatrixMod_sq (R : Type*) [CommRing R] (k : Fin 2 ⊕ Fin 2) :
    rootDividedSquareMatrixMod R k ^ 2 = 0 := by
  rw [sq, rootDividedSquareMatrixMod_mul_self]

/-- In any `𝔽₃`-algebra, `3 = 0`. -/
theorem three_eq_zero_of_algebra_zmod_three (A : Type*) [CommRing A] [Algebra (ZMod 3) A] :
    (3 : A) = 0 := by
  have h : algebraMap (ZMod 3) A (3 : ZMod 3) = algebraMap (ZMod 3) A 0 := by
    congr 1
  simpa only [map_ofNat, map_zero] using h

/-- In any `𝔽₃`-algebra, `2 = -1`. -/
theorem two_eq_neg_one_of_algebra_zmod_three (A : Type*) [CommRing A] [Algebra (ZMod 3) A] :
    (2 : A) = -1 := by
  have h := three_eq_zero_of_algebra_zmod_three A
  have hsum : (2 : A) + 1 = 0 := by
    calc
      (2 : A) + 1 = (3 : A) := by ring
      _ = 0 := h
  exact eq_neg_of_add_eq_zero_left hsum

/-- Over any `𝔽₃`-algebra, each root-generator matrix squares to the negative of its divided
square. -/
theorem rootMatrixMod_mul_self_charThree (A : Type*) [CommRing A] [Algebra (ZMod 3) A]
    (k : Fin 2 ⊕ Fin 2) :
    rootMatrixMod A k * rootMatrixMod A k = -rootDividedSquareMatrixMod A k := by
  rw [rootMatrixMod_mul_self, two_eq_neg_one_of_algebra_zmod_three A, neg_one_smul]

/-- **Modular reduction of the integral seven-dimensional short-root `G₂` Serre representation** to
any commutative ring `R`, specializing uniformly to `ZMod p`, `ZMod 3`, and `ℚ`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleLattice_modP_carrierHom (R : Type*) [CommRing R] :
    Matrix.ToLieAlgebra ℤ CartanMatrix.G₂ →ₗ⁅ℤ⁆ Matrix (Fin 7) (Fin 7) R :=
  (TauCeti.matrixIntCastLieHom R).comp TauCeti.G2ShortRoot.serreRepresentation

/-- Unfolding definition of `admissibleLattice_modP_carrierHom` on underlying functions. -/
theorem admissibleLattice_modP_carrierHom_def (R : Type*) [CommRing R] :
    (admissibleLattice_modP_carrierHom R :
        Matrix.ToLieAlgebra ℤ CartanMatrix.G₂ → Matrix (Fin 7) (Fin 7) R) =
      fun x ↦ (TauCeti.G2ShortRoot.serreRepresentation x).map (Int.cast : ℤ → R) := by
  funext x
  rw [admissibleLattice_modP_carrierHom, LieHom.comp_apply, TauCeti.matrixIntCastLieHom_eq_map]

/-- Entrywise evaluation of `admissibleLattice_modP_carrierHom` as the integer cast of the
integral Serre representation. -/
theorem admissibleLattice_modP_carrierHom_apply (R : Type*) [CommRing R]
    (x : Matrix.ToLieAlgebra ℤ CartanMatrix.G₂) :
    admissibleLattice_modP_carrierHom R x =
      (TauCeti.G2ShortRoot.serreRepresentation x).map (Int.cast : ℤ → R) := by
  exact congrFun (admissibleLattice_modP_carrierHom_def R) x

/-- `admissibleLattice_modP_carrierHom` sends the Cartan generator `H_i` to `cartanMatrixMod`. -/
@[simp]
theorem admissibleLattice_modP_carrierHom_serreH (R : Type*) [CommRing R] (i : Fin 2) :
    admissibleLattice_modP_carrierHom R (TauCeti.serreH ℤ CartanMatrix.G₂ i) =
      cartanMatrixMod R i := by
  rw [admissibleLattice_modP_carrierHom_apply, TauCeti.G2ShortRoot.serreRepresentation_serreH,
    cartanMatrixMod_def]

/-- `admissibleLattice_modP_carrierHom` sends the raising generator `E_i` to `raisingMatrixMod`. -/
@[simp]
theorem admissibleLattice_modP_carrierHom_serreE (R : Type*) [CommRing R] (i : Fin 2) :
    admissibleLattice_modP_carrierHom R (TauCeti.serreE ℤ CartanMatrix.G₂ i) =
      raisingMatrixMod R i := by
  rw [admissibleLattice_modP_carrierHom_apply, TauCeti.G2ShortRoot.serreRepresentation_serreE,
    raisingMatrixMod_def]

/-- `admissibleLattice_modP_carrierHom` sends the lowering generator `F_i` to
`loweringMatrixMod`. -/
@[simp]
theorem admissibleLattice_modP_carrierHom_serreF (R : Type*) [CommRing R] (i : Fin 2) :
    admissibleLattice_modP_carrierHom R (TauCeti.serreF ℤ CartanMatrix.G₂ i) =
      loweringMatrixMod R i := by
  rw [admissibleLattice_modP_carrierHom_apply, TauCeti.G2ShortRoot.serreRepresentation_serreF,
    loweringMatrixMod_def]

/-- Base-change functoriality of `admissibleLattice_modP_carrierHom` along any ring homomorphism
`f : R →+* S`. -/
@[simp]
theorem admissibleLattice_modP_carrierHom_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Matrix.ToLieAlgebra ℤ CartanMatrix.G₂) :
    (admissibleLattice_modP_carrierHom R x).map f = admissibleLattice_modP_carrierHom S x := by
  rw [admissibleLattice_modP_carrierHom_apply, admissibleLattice_modP_carrierHom_apply,
    Matrix.map_map]
  ext a b
  simp

/-- Over `ℚ`, `admissibleLattice_modP_carrierHom` agrees on `H_i` with `cartanMatrixRat`. -/
theorem admissibleLattice_modP_carrierHom_rat_serreH (i : Fin 2) :
    admissibleLattice_modP_carrierHom ℚ (TauCeti.serreH ℤ CartanMatrix.G₂ i) =
      TauCeti.G2ShortRoot.cartanMatrixRat i := by
  rw [admissibleLattice_modP_carrierHom_serreH, cartanMatrixMod_rat]

/-- Over `ℚ`, `admissibleLattice_modP_carrierHom` agrees on `E_i` with `raisingMatrixRat`. -/
theorem admissibleLattice_modP_carrierHom_rat_serreE (i : Fin 2) :
    admissibleLattice_modP_carrierHom ℚ (TauCeti.serreE ℤ CartanMatrix.G₂ i) =
      TauCeti.G2ShortRoot.raisingMatrixRat i := by
  rw [admissibleLattice_modP_carrierHom_serreE, raisingMatrixMod_rat]

/-- Over `ℚ`, `admissibleLattice_modP_carrierHom` agrees on `F_i` with `loweringMatrixRat`. -/
theorem admissibleLattice_modP_carrierHom_rat_serreF (i : Fin 2) :
    admissibleLattice_modP_carrierHom ℚ (TauCeti.serreF ℤ CartanMatrix.G₂ i) =
      TauCeti.G2ShortRoot.loweringMatrixRat i := by
  rw [admissibleLattice_modP_carrierHom_serreF, loweringMatrixMod_rat]

/-- Specialization of `admissibleLattice_modP_carrierHom` to `ZMod p` for any modulus `p : ℕ`. -/
theorem admissibleLattice_modP_carrierHom_zmod_apply (p : ℕ)
    (x : Matrix.ToLieAlgebra ℤ CartanMatrix.G₂) (a b : Fin 7) :
    admissibleLattice_modP_carrierHom (ZMod p) x a b =
      (TauCeti.G2ShortRoot.serreRepresentation x a b : ZMod p) := by
  rw [admissibleLattice_modP_carrierHom_apply, Matrix.map_apply]

/-! ## Section 2: Unipotent root-subgroup exponentials, torsion, commutation, and torus action -/

/-- **Exponential formula for the prime-field root-subgroup points**: every numbered simple-root
point over an `𝔽₃`-algebra `A` equals `1 + t X_k + t² Y_k`. -/
theorem coe_rootSubgroupPoints_eq_exp (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (u : Multiplicative A) :
    ((PrimeField.rootSubgroupPoints k A u : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      1 + Multiplicative.toAdd u • rootMatrixMod A k +
        Multiplicative.toAdd u ^ 2 • rootDividedSquareMatrixMod A k := by
  rw [PrimeField.coe_rootSubgroupPoints, IntegralToralClosure.coe_rootSubgroupPoints,
    rootMatrixMod_def, rootDividedSquareMatrixMod_def]

/-- Parameterized exponential formula at `Multiplicative.ofAdd t`. -/
theorem coe_rootSubgroupPoints_ofAdd_eq_exp (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (t : A) :
    ((PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd t) :
        Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      1 + t • rootMatrixMod A k + t ^ 2 • rootDividedSquareMatrixMod A k := by
  simpa using coe_rootSubgroupPoints_eq_exp k A (Multiplicative.ofAdd t)

/-- The root-subgroup parameter `0` maps to the identity point. -/
theorem rootSubgroupPoints_zero (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] :
    PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd 0) = 1 :=
  map_one (PrimeField.rootSubgroupPoints k A)

/-- Multiplicativity of `rootSubgroupPoints` in its additive parameter. -/
theorem rootSubgroupPoints_mul (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (s t : A) :
    PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd (s + t)) =
      PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd s) *
        PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd t) := by
  rw [ofAdd_add, map_mul]

/-- The inverse of a root-subgroup point negates its additive parameter. -/
theorem rootSubgroupPoints_inv (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (t : A) :
    (PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd t))⁻¹ =
      PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd (-t)) := by
  rw [← map_inv, ofAdd_neg]

/-- Natural-number powers of a root-subgroup point rescale its parameter. -/
theorem rootSubgroupPoints_pow (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (n : ℕ) (t : A) :
    PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd t) ^ n =
      PrimeField.rootSubgroupPoints k A (Multiplicative.ofAdd ((n : A) * t)) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

/-- **Characteristic-3 order-3 torsion**: every numbered simple-root point over any `𝔽₃`-algebra
satisfies `x_k(u)^3 = 1`. -/
@[scoped simp]
theorem rootSubgroupPoints_pow_three (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (u : Multiplicative A) :
    PrimeField.rootSubgroupPoints k A u ^ 3 = 1 := by
  have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
  rw [hu, rootSubgroupPoints_pow, Nat.cast_ofNat, three_eq_zero_of_algebra_zmod_three A, zero_mul,
    rootSubgroupPoints_zero]

private lemma rootMatrix_inl_zero_mul_inr_one_int :
    TauCeti.G2ShortRoot.rootMatrix (.inl 0) * TauCeti.G2ShortRoot.rootMatrix (.inr 1) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inl, TauCeti.G2ShortRoot.rootMatrix_inr,
    raisingMatrix_zero_eq_table, loweringMatrix_one_eq_table]
  decide

private lemma rootMatrix_inr_one_mul_inl_zero_int :
    TauCeti.G2ShortRoot.rootMatrix (.inr 1) * TauCeti.G2ShortRoot.rootMatrix (.inl 0) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootMatrix_inl,
    loweringMatrix_one_eq_table, raisingMatrix_zero_eq_table]
  decide

private lemma rootDividedSquareMatrix_inl_zero_mul_inr_one_int :
    TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inl 0) *
      TauCeti.G2ShortRoot.rootMatrix (.inr 1) = 0 := by
  rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl, TauCeti.G2ShortRoot.rootMatrix_inr]
  change Matrix.single 2 4 1 * TauCeti.G2ShortRoot.loweringMatrix 1 = 0
  rw [loweringMatrix_one_eq_table]
  decide

private lemma rootMatrix_inr_one_mul_dividedSquare_inl_zero_int :
    TauCeti.G2ShortRoot.rootMatrix (.inr 1) *
      TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inl 0) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
  change TauCeti.G2ShortRoot.loweringMatrix 1 * Matrix.single 2 4 1 = 0
  rw [loweringMatrix_one_eq_table]
  decide

private lemma rootMatrix_inl_one_mul_inr_zero_int :
    TauCeti.G2ShortRoot.rootMatrix (.inl 1) * TauCeti.G2ShortRoot.rootMatrix (.inr 0) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inl, TauCeti.G2ShortRoot.rootMatrix_inr,
    raisingMatrix_one_eq_table, loweringMatrix_zero_eq_table]
  decide

private lemma rootMatrix_inr_zero_mul_inl_one_int :
    TauCeti.G2ShortRoot.rootMatrix (.inr 0) * TauCeti.G2ShortRoot.rootMatrix (.inl 1) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootMatrix_inl,
    loweringMatrix_zero_eq_table, raisingMatrix_one_eq_table]
  decide

private lemma rootMatrix_inl_one_mul_dividedSquare_inr_zero_int :
    TauCeti.G2ShortRoot.rootMatrix (.inl 1) *
      TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inr 0) = 0 := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inl, TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr]
  change TauCeti.G2ShortRoot.raisingMatrix 1 * Matrix.single 4 2 1 = 0
  rw [raisingMatrix_one_eq_table]
  decide

private lemma rootDividedSquareMatrix_inr_zero_mul_inl_one_int :
    TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inr 0) *
      TauCeti.G2ShortRoot.rootMatrix (.inl 1) = 0 := by
  rw [TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr, TauCeti.G2ShortRoot.rootMatrix_inl]
  change Matrix.single 4 2 1 * TauCeti.G2ShortRoot.raisingMatrix 1 = 0
  rw [raisingMatrix_one_eq_table]
  decide

/-- Matrix orthogonality between the short positive and long negative root generators. -/
@[simp]
theorem raisingMatrixMod_zero_mul_loweringMatrixMod_one (R : Type*) [CommRing R] :
    raisingMatrixMod R 0 * loweringMatrixMod R 1 = 0 := by
  rw [← rootMatrixMod_inl, ← rootMatrixMod_inr, rootMatrixMod_def, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inl_zero_mul_inr_one_int

/-- Matrix orthogonality between the long negative and short positive root generators. -/
@[simp]
theorem loweringMatrixMod_one_mul_raisingMatrixMod_zero (R : Type*) [CommRing R] :
    loweringMatrixMod R 1 * raisingMatrixMod R 0 = 0 := by
  rw [← rootMatrixMod_inr, ← rootMatrixMod_inl, rootMatrixMod_def, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inr_one_mul_inl_zero_int

/-- Matrix orthogonality between the short positive divided square and the long negative root
generator. -/
@[simp]
theorem rootDividedSquareMatrixMod_inl_zero_mul_loweringMatrixMod_one (R : Type*) [CommRing R] :
    rootDividedSquareMatrixMod R (.inl 0) * loweringMatrixMod R 1 = 0 := by
  rw [rootDividedSquareMatrixMod_def, ← rootMatrixMod_inr, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootDividedSquareMatrix_inl_zero_mul_inr_one_int

/-- Matrix orthogonality between the long negative root generator and the short positive divided
square. -/
@[simp]
theorem loweringMatrixMod_one_mul_rootDividedSquareMatrixMod_inl_zero (R : Type*) [CommRing R] :
    loweringMatrixMod R 1 * rootDividedSquareMatrixMod R (.inl 0) = 0 := by
  rw [← rootMatrixMod_inr, rootMatrixMod_def, rootDividedSquareMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inr_one_mul_dividedSquare_inl_zero_int

/-- Matrix orthogonality between the long positive and short negative root generators. -/
@[simp]
theorem raisingMatrixMod_one_mul_loweringMatrixMod_zero (R : Type*) [CommRing R] :
    raisingMatrixMod R 1 * loweringMatrixMod R 0 = 0 := by
  rw [← rootMatrixMod_inl, ← rootMatrixMod_inr, rootMatrixMod_def, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inl_one_mul_inr_zero_int

/-- Matrix orthogonality between the short negative and long positive root generators. -/
@[simp]
theorem loweringMatrixMod_zero_mul_raisingMatrixMod_one (R : Type*) [CommRing R] :
    loweringMatrixMod R 0 * raisingMatrixMod R 1 = 0 := by
  rw [← rootMatrixMod_inr, ← rootMatrixMod_inl, rootMatrixMod_def, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inr_zero_mul_inl_one_int

/-- Matrix orthogonality between the long positive root generator and the short negative divided
square. -/
@[simp]
theorem raisingMatrixMod_one_mul_rootDividedSquareMatrixMod_inr_zero (R : Type*) [CommRing R] :
    raisingMatrixMod R 1 * rootDividedSquareMatrixMod R (.inr 0) = 0 := by
  rw [← rootMatrixMod_inl, rootMatrixMod_def, rootDividedSquareMatrixMod_def]
  exact map_int_mul_eq_zero R rootMatrix_inl_one_mul_dividedSquare_inr_zero_int

/-- Matrix orthogonality between the short negative divided square and the long positive root
generator. -/
@[simp]
theorem rootDividedSquareMatrixMod_inr_zero_mul_raisingMatrixMod_one (R : Type*) [CommRing R] :
    rootDividedSquareMatrixMod R (.inr 0) * raisingMatrixMod R 1 = 0 := by
  rw [rootDividedSquareMatrixMod_def, ← rootMatrixMod_inl, rootMatrixMod_def]
  exact map_int_mul_eq_zero R rootDividedSquareMatrix_inr_zero_mul_inl_one_int

/-- **Exact commutation law**: the short positive root subgroup `U_{α₁}` commutes elementwise with
the long negative root subgroup `U_{-α₂}` over every `𝔽₃`-algebra `A`. -/
theorem commute_rootSubgroupPoints_inl_zero_inr_one (A : Type v) [CommRing A] [Algebra (ZMod 3) A]
    (u v : Multiplicative A) :
    Commute (PrimeField.rootSubgroupPoints (.inl 0) A u)
      (PrimeField.rootSubgroupPoints (.inr 1) A v) := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_rootSubgroupPoints_eq_exp,
    rootDividedSquareMatrixMod_inr_one, smul_zero, add_zero, rootMatrixMod_inl, rootMatrixMod_inr]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    raisingMatrixMod_zero_mul_loweringMatrixMod_one,
    loweringMatrixMod_one_mul_raisingMatrixMod_zero,
    rootDividedSquareMatrixMod_inl_zero_mul_loweringMatrixMod_one,
    loweringMatrixMod_one_mul_rootDividedSquareMatrixMod_inl_zero, smul_zero, add_zero]
  abel

/-- **Exact commutation law**: the long positive root subgroup `U_{α₂}` commutes elementwise with
the short negative root subgroup `U_{-α₁}` over every `𝔽₃`-algebra `A`. -/
theorem commute_rootSubgroupPoints_inl_one_inr_zero (A : Type v) [CommRing A] [Algebra (ZMod 3) A]
    (u v : Multiplicative A) :
    Commute (PrimeField.rootSubgroupPoints (.inl 1) A u)
      (PrimeField.rootSubgroupPoints (.inr 0) A v) := by
  rw [Commute, SemiconjBy]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_rootSubgroupPoints_eq_exp,
    rootDividedSquareMatrixMod_inl_one, smul_zero, add_zero, rootMatrixMod_inl, rootMatrixMod_inr]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    raisingMatrixMod_one_mul_loweringMatrixMod_zero,
    loweringMatrixMod_zero_mul_raisingMatrixMod_one,
    raisingMatrixMod_one_mul_rootDividedSquareMatrixMod_inr_zero,
    rootDividedSquareMatrixMod_inr_zero_mul_raisingMatrixMod_one, smul_zero, add_zero]
  abel

/-- Every numbered simple-root point over any `𝔽₃`-algebra has determinant `1`. -/
theorem det_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A] [Algebra (ZMod 3) A]
    (u : Multiplicative A) :
    (((PrimeField.rootSubgroupPoints k A u : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A)).det = 1 := by
  rcases k with i | i
  · have htri : (((PrimeField.rootSubgroupPoints (.inl i) A u :
        Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A)).BlockTriangular
        _root_.id := by
      intro a b hab
      rw [coe_rootSubgroupPoints_eq_exp]
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp_all [TauCeti.G2ShortRoot.raisingMatrix_apply, Matrix.single]
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro a _
    rw [coe_rootSubgroupPoints_eq_exp]
    fin_cases i <;> fin_cases a <;>
      simp [TauCeti.G2ShortRoot.raisingMatrix_apply, Matrix.single]
  · rw [← Matrix.det_transpose]
    have htri : ((((PrimeField.rootSubgroupPoints (.inr i) A u :
        Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A))ᵀ).BlockTriangular
        _root_.id := by
      intro a b hab
      rw [Matrix.transpose_apply, coe_rootSubgroupPoints_eq_exp]
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp_all [TauCeti.G2ShortRoot.loweringMatrix_apply, Matrix.single]
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro a _
    rw [Matrix.transpose_apply, coe_rootSubgroupPoints_eq_exp]
    fin_cases i <;> fin_cases a <;>
      simp [TauCeti.G2ShortRoot.loweringMatrix_apply, Matrix.single]

/-- The matrix trace of every numbered simple-root point is `(7 : A)`. -/
theorem trace_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (u : Multiplicative A) :
    (((PrimeField.rootSubgroupPoints k A u : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A)).trace = (7 : A) := by
  rw [coe_rootSubgroupPoints_eq_exp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_smul, trace_rootMatrixMod, trace_rootDividedSquareMatrixMod,
    smul_zero, smul_zero, add_zero, add_zero, Fintype.card_fin, Nat.cast_ofNat]

/-- In characteristic 3, the matrix trace of every numbered simple-root point equals `1`. -/
theorem trace_rootSubgroupPoints_charThree (k : Fin 2 ⊕ Fin 2) (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (u : Multiplicative A) :
    (((PrimeField.rootSubgroupPoints k A u : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A)).trace = 1 := by
  rw [trace_rootSubgroupPoints]
  have h : (7 : A) = 2 * (3 : A) + 1 := by ring
  rw [h, three_eq_zero_of_algebra_zmod_three A, mul_zero, zero_add]

/-- A weight-torus point of the prime-field carrier is the diagonal matrix of weight characters. -/
theorem coe_weightTorusPoints_eq_diagonal (A : Type v) [CommRing A] [Algebra (ZMod 3) A]
    (s : Fin 2 → Aˣ) :
    ((PrimeField.weightTorusPoints A s : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      Matrix.diagonal fun a ↦ (TauCeti.torusCharacter s (TauCeti.G2ShortRoot.weight a) : A) := by
  rw [PrimeField.coe_weightTorusPoints, IntegralToralClosure.coe_weightTorusPoints_eq_diagonal]

/-- The weight torus is abelian: any two weight-torus points commute. -/
theorem weightTorusPoints_comm (A : Type v) [CommRing A] [Algebra (ZMod 3) A]
    (s t : Fin 2 → Aˣ) :
    Commute (PrimeField.weightTorusPoints A s) (PrimeField.weightTorusPoints A t) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

private lemma g2_rootGeneratorWeight_inr_eq (i j : Fin 2) :
    DynkinType.G2.rootGeneratorWeight DynkinType.valid_G2 (.inr i) j =
      -(!![2, -1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  have h := TauCeti.DynkinType.rootGeneratorWeight_inr DynkinType.G2 DynkinType.valid_G2 i j
  rw [TauCeti.DynkinType.cartanMatrix_G2] at h
  refine h.trans ?_
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit torus conjugation on the short positive simple root subgroup `U_{α₁}`. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inl_zero (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (s : Fin 2 → Aˣ) (t : A) :
    PrimeField.weightTorusPoints A s *
        PrimeField.rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t) *
        (PrimeField.weightTorusPoints A s)⁻¹ =
      PrimeField.rootSubgroupPoints (.inl 0) A
        (Multiplicative.ofAdd (((s 0 ^ (2 : ℤ) * (s 1) ^ (-1 : ℤ) : Aˣ) : A) * t)) := by
  rw [PrimeField.weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd]
  congr 4
  refine (TauCeti.torusCharacter_def s _).trans ((Fin.prod_univ_two _).trans ?_)
  exact congrArg₂ (· * ·)
    (congrArg (s 0 ^ ·)
      ((congrFun (TauCeti.DynkinType.G2.rootGeneratorWeight_inl_eq 0) (0 : Fin 2)).trans
        (by decide)))
    (congrArg (s 1 ^ ·)
      ((congrFun (TauCeti.DynkinType.G2.rootGeneratorWeight_inl_eq 0) (1 : Fin 2)).trans
        (by decide)))

/-- Explicit torus conjugation on the long positive simple root subgroup `U_{α₂}`. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inl_one (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (s : Fin 2 → Aˣ) (t : A) :
    PrimeField.weightTorusPoints A s *
        PrimeField.rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd t) *
        (PrimeField.weightTorusPoints A s)⁻¹ =
      PrimeField.rootSubgroupPoints (.inl 1) A
        (Multiplicative.ofAdd (((s 0 ^ (-3 : ℤ) * (s 1) ^ (2 : ℤ) : Aˣ) : A) * t)) := by
  rw [PrimeField.weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd]
  congr 4
  refine (TauCeti.torusCharacter_def s _).trans ((Fin.prod_univ_two _).trans ?_)
  exact congrArg₂ (· * ·)
    (congrArg (s 0 ^ ·)
      ((congrFun (TauCeti.DynkinType.G2.rootGeneratorWeight_inl_eq 1) (0 : Fin 2)).trans
        (by decide)))
    (congrArg (s 1 ^ ·)
      ((congrFun (TauCeti.DynkinType.G2.rootGeneratorWeight_inl_eq 1) (1 : Fin 2)).trans
        (by decide)))

/-- Explicit torus conjugation on the short negative simple root subgroup `U_{-α₁}`. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inr_zero (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (s : Fin 2 → Aˣ) (t : A) :
    PrimeField.weightTorusPoints A s *
        PrimeField.rootSubgroupPoints (.inr 0) A (Multiplicative.ofAdd t) *
        (PrimeField.weightTorusPoints A s)⁻¹ =
      PrimeField.rootSubgroupPoints (.inr 0) A
        (Multiplicative.ofAdd (((s 0 ^ (-2 : ℤ) * (s 1) ^ (1 : ℤ) : Aˣ) : A) * t)) := by
  rw [PrimeField.weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd]
  congr 4
  refine (TauCeti.torusCharacter_def s _).trans ((Fin.prod_univ_two _).trans ?_)
  exact congrArg₂ (· * ·)
    (congrArg (s 0 ^ ·) ((g2_rootGeneratorWeight_inr_eq 0 0).trans (by decide)))
    (congrArg (s 1 ^ ·) ((g2_rootGeneratorWeight_inr_eq 0 1).trans (by decide)))

/-- Explicit torus conjugation on the long negative simple root subgroup `U_{-α₂}`. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inr_one (A : Type v) [CommRing A]
    [Algebra (ZMod 3) A] (s : Fin 2 → Aˣ) (t : A) :
    PrimeField.weightTorusPoints A s *
        PrimeField.rootSubgroupPoints (.inr 1) A (Multiplicative.ofAdd t) *
        (PrimeField.weightTorusPoints A s)⁻¹ =
      PrimeField.rootSubgroupPoints (.inr 1) A
        (Multiplicative.ofAdd (((s 0 ^ (3 : ℤ) * (s 1) ^ (-2 : ℤ) : Aˣ) : A) * t)) := by
  rw [PrimeField.weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd]
  congr 4
  refine (TauCeti.torusCharacter_def s _).trans ((Fin.prod_univ_two _).trans ?_)
  exact congrArg₂ (· * ·)
    (congrArg (s 0 ^ ·) ((g2_rootGeneratorWeight_inr_eq 1 0).trans (by decide)))
    (congrArg (s 1 ^ ·) ((g2_rootGeneratorWeight_inr_eq 1 1).trans (by decide)))

/-- `pointsMap` preserves each rank-one Weyl word `rankOneWord i`. -/
@[scoped simp]
theorem pointsMap_rankOneWord {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [Algebra (ZMod 3) A] [Algebra (ZMod 3) B] (f : A →ₐ[ZMod 3] B) (i : Fin 2) :
    PrimeField.pointsMap f (PrimeField.rankOneWord i A) = PrimeField.rankOneWord i B := by
  simp only [PrimeField.rankOneWord_def, map_mul, PrimeField.pointsMap_rootSubgroupPoints,
    toAdd_ofAdd, map_one, map_neg]

private lemma rankOneWord_zero_int :
    (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 0) +
        TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inr 0)) *
      (1 - TauCeti.G2ShortRoot.rootMatrix (.inl 0) +
        TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inl 0)) *
      (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 0) +
        TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inr 0)) =
      !![0, -1, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, -1, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, -1;
         0, 0, 0, 0, 0, 1, 0] := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootMatrix_inl,
    TauCeti.G2ShortRoot.rootDividedSquareMatrix_inr,
    TauCeti.G2ShortRoot.rootDividedSquareMatrix_inl]
  change (1 + TauCeti.G2ShortRoot.loweringMatrix 0 + Matrix.single 4 2 1) *
      (1 - TauCeti.G2ShortRoot.raisingMatrix 0 + Matrix.single 2 4 1) *
      (1 + TauCeti.G2ShortRoot.loweringMatrix 0 + Matrix.single 4 2 1) = _
  rw [loweringMatrix_zero_eq_table, raisingMatrix_zero_eq_table]
  decide

private lemma rankOneWord_one_int :
    (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 1)) *
      (1 - TauCeti.G2ShortRoot.rootMatrix (.inl 1)) *
      (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 1)) =
      !![1, 0, 0, 0, 0, 0, 0;
         0, 0, -1, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 0, -1, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 1] := by
  rw [TauCeti.G2ShortRoot.rootMatrix_inr, TauCeti.G2ShortRoot.rootMatrix_inl,
    loweringMatrix_one_eq_table, raisingMatrix_one_eq_table]
  decide

/-- Explicit `7 × 7` matrix of the short-root rank-one Weyl word `rankOneWord 0 A` over any
`𝔽₃`-algebra `A`. -/
theorem coe_rankOneWord_zero (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    ((PrimeField.rankOneWord 0 A : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      !![0, -1, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, -1, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, -1;
         0, 0, 0, 0, 0, 1, 0] := by
  have h1 : ((PrimeField.rootSubgroupPoints (.inr 0) A (Multiplicative.ofAdd 1) :
      Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
        TauCeti.matrixIntCastLieHom A
          (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 0) +
            TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inr 0)) := by
    rw [coe_rootSubgroupPoints_ofAdd_eq_exp, TauCeti.matrixIntCastLieHom_eq_map]
    ext a b
    simp [Matrix.one_apply]
  have h2 : ((PrimeField.rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd (-1)) :
      Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
        TauCeti.matrixIntCastLieHom A
          (1 - TauCeti.G2ShortRoot.rootMatrix (.inl 0) +
            TauCeti.G2ShortRoot.rootDividedSquareMatrix (.inl 0)) := by
    rw [coe_rootSubgroupPoints_ofAdd_eq_exp, TauCeti.matrixIntCastLieHom_eq_map]
    ext a b
    simp [sub_eq_add_neg, Matrix.one_apply]
  rw [PrimeField.rankOneWord_def, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
    Units.val_mul, h1, h2, ← TauCeti.matrixIntCastLieHom_mul, ← TauCeti.matrixIntCastLieHom_mul,
    rankOneWord_zero_int, TauCeti.matrixIntCastLieHom_eq_map]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Explicit `7 × 7` matrix of the long-root rank-one Weyl word `rankOneWord 1 A` over any
`𝔽₃`-algebra `A`. -/
theorem coe_rankOneWord_one (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    ((PrimeField.rankOneWord 1 A : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A) =
      !![1, 0, 0, 0, 0, 0, 0;
         0, 0, -1, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 0, -1, 0;
         0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 1] := by
  have h1 : ((PrimeField.rootSubgroupPoints (.inr 1) A (Multiplicative.ofAdd 1) :
      Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
        TauCeti.matrixIntCastLieHom A (1 + TauCeti.G2ShortRoot.rootMatrix (.inr 1)) := by
    rw [coe_rootSubgroupPoints_ofAdd_eq_exp, rootDividedSquareMatrixMod_inr_one, smul_zero,
      add_zero, TauCeti.matrixIntCastLieHom_eq_map]
    ext a b
    simp [Matrix.one_apply]
  have h2 : ((PrimeField.rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd (-1)) :
      Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
        TauCeti.matrixIntCastLieHom A (1 - TauCeti.G2ShortRoot.rootMatrix (.inl 1)) := by
    rw [coe_rootSubgroupPoints_ofAdd_eq_exp, rootDividedSquareMatrixMod_inl_one, smul_zero,
      add_zero, TauCeti.matrixIntCastLieHom_eq_map]
    ext a b
    simp [sub_eq_add_neg, Matrix.one_apply]
  rw [PrimeField.rankOneWord_def, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
    Units.val_mul, h1, h2, ← TauCeti.matrixIntCastLieHom_mul, ← TauCeti.matrixIntCastLieHom_mul,
    rankOneWord_one_int, TauCeti.matrixIntCastLieHom_eq_map]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Every rank-one Weyl word has determinant `1`. -/
@[scoped simp]
theorem det_rankOneWord (i : Fin 2) (A : Type v) [CommRing A] [Algebra (ZMod 3) A] :
    (((PrimeField.rankOneWord i A : Matrix.GeneralLinearGroup (Fin 7) A) :
        Matrix (Fin 7) (Fin 7) A)).det = 1 := by
  rw [PrimeField.rankOneWord_def]
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.det_mul, det_rootSubgroupPoints, mul_one]

/-! ## Section 3: Base-change naturality, scheme-point simplifications, and defining-ideal API -/

/-- Pushforward on base-changed Hopf-algebra points of `PrimeField.carrierAlgebra` induced by an
`𝔽₃`-algebra homomorphism `f : k →ₐ[ZMod 3] L`. -/
noncomputable def baseChangePointMap {k : Type u} {L : Type v} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L) :
    HopfAlgebra.points (R := k)
        (H := CommHopfAlgCat.baseChange (K := k) PrimeField.carrierAlgebra)
        (CommAlgCat.of k k) →*
      HopfAlgebra.points (R := L)
        (H := CommHopfAlgCat.baseChange (K := L) PrimeField.carrierAlgebra)
        (CommAlgCat.of L L) :=
  (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := L) (A := PrimeField.carrierAlgebra)
      (R := L)).toMonoidHom.comp
    ((AlgHom.mapValue f).comp
      (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k) (A := PrimeField.carrierAlgebra)
        (R := k)).symm.toMonoidHom)

/-- Unfolding definition of `baseChangePointMap`. -/
theorem baseChangePointMap_def {k : Type u} {L : Type v} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L) :
    baseChangePointMap f =
      (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := L) (A := PrimeField.carrierAlgebra)
          (R := L)).toMonoidHom.comp
        ((AlgHom.mapValue f).comp
          (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k) (A := PrimeField.carrierAlgebra)
            (R := k)).symm.toMonoidHom) := by
  rw [baseChangePointMap]

/-- Pointwise evaluation of `baseChangePointMap` on pure tensors `s ⊗ₜ a`. -/
@[simp]
theorem baseChangePointMap_apply_tmul {k : Type u} {L : Type v} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L)
    (q : HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.baseChange (K := k) PrimeField.carrierAlgebra)
      (CommAlgCat.of k k))
    (s : L) (a : PrimeField.carrierAlgebra) :
    (baseChangePointMap f q).ofConv (s ⊗ₜ[ZMod 3] a) = s * f (q.ofConv (1 ⊗ₜ[ZMod 3] a)) := by
  rw [baseChangePointMap_def]
  change (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := L)
      (A := PrimeField.carrierAlgebra) (R := L)
      (AlgHom.mapValue f
        ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
          (A := PrimeField.carrierAlgebra) (R := k)).symm q))) (s ⊗ₜ[ZMod 3] a) = _
  rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
    _root_.AlgHom.comp_apply, AlgHom.baseChangePointsMulEquiv_symm_apply, smul_eq_mul]

/-- **Naturality of `PrimeField.baseChangePointsEquiv`** across any `𝔽₃`-algebra homomorphism
`f : k →ₐ[ZMod 3] L`: the matrix-point identification intertwines `baseChangePointMap f` with
`PrimeField.pointsMap f`. -/
theorem baseChangePointsEquiv_naturality {k L : Type} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L)
    (q : HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.baseChange (K := k) PrimeField.carrierAlgebra)
      (CommAlgCat.of k k)) :
    PrimeField.baseChangePointsEquiv L (baseChangePointMap f q) =
      PrimeField.pointsMap f (PrimeField.baseChangePointsEquiv k q) := by
  have hL :
      PrimeField.baseChangePointsEquiv L (baseChangePointMap f q) =
        PrimeField.pointsMulEquiv (CommAlgCat.of (ZMod 3) L)
          (AlgHom.mapValue f
            ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
              (A := PrimeField.carrierAlgebra) (R := k)).symm q)) := by
    rw [baseChangePointMap_def]
    change PrimeField.pointsMulEquiv (CommAlgCat.of (ZMod 3) L)
        ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := L)
            (A := PrimeField.carrierAlgebra) (R := L)).symm
          (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := L)
            (A := PrimeField.carrierAlgebra) (R := L)
            (AlgHom.mapValue f
              ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
                (A := PrimeField.carrierAlgebra) (R := k)).symm q)))) = _
    rw [MulEquiv.symm_apply_apply]
  exact hL.trans (PrimeField.pointsMulEquiv_mapValue f _)

/-- The identity `𝔽₃`-algebra homomorphism induces the identity on base-changed points. -/
@[simp]
theorem baseChangePointMap_id (k : Type u) [CommRing k] [Algebra (ZMod 3) k] :
    baseChangePointMap (AlgHom.id (ZMod 3) k) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro q
  apply (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
    (A := PrimeField.carrierAlgebra) (R := k)).symm.injective
  ext a
  change ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
      (A := PrimeField.carrierAlgebra) (R := k)).symm
    (baseChangePointMap (AlgHom.id (ZMod 3) k) q)).ofConv a =
    ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
      (A := PrimeField.carrierAlgebra) (R := k)).symm q).ofConv a
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
    baseChangePointMap_apply_tmul, one_mul, AlgHom.id_apply]

/-- `baseChangePointMap` respects composition of `𝔽₃`-algebra homomorphisms. -/
@[simp]
theorem baseChangePointMap_comp {k : Type u} {L : Type v} {M : Type w} [CommRing k] [CommRing L]
    [CommRing M] [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] [Algebra (ZMod 3) M]
    (f : k →ₐ[ZMod 3] L) (g : L →ₐ[ZMod 3] M) :
    baseChangePointMap (g.comp f) = (baseChangePointMap g).comp (baseChangePointMap f) := by
  apply MonoidHom.ext
  intro q
  apply (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := M)
    (A := PrimeField.carrierAlgebra) (R := M)).symm.injective
  ext a
  change ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := M)
      (A := PrimeField.carrierAlgebra) (R := M)).symm
    (baseChangePointMap (g.comp f) q)).ofConv a =
    ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := M)
      (A := PrimeField.carrierAlgebra) (R := M)).symm
      (baseChangePointMap g (baseChangePointMap f q))).ofConv a
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
    baseChangePointMap_apply_tmul, baseChangePointMap_apply_tmul, baseChangePointMap_apply_tmul,
    one_mul, one_mul, one_mul, AlgHom.comp_apply]

/-- Inverse naturality square relating `(PrimeField.baseChangePointsEquiv _).symm`,
`PrimeField.pointsMap f`, and `baseChangePointMap f`. -/
theorem baseChangePointsEquiv_symm_pointsMap {k L : Type} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L) (g : PrimeField.points k) :
    (PrimeField.baseChangePointsEquiv L).symm (PrimeField.pointsMap f g) =
      baseChangePointMap f ((PrimeField.baseChangePointsEquiv k).symm g) := by
  apply (PrimeField.baseChangePointsEquiv L).injective
  rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply]

/-- Evaluating a base-changed point via `PrimeField.baseChangePointsEquiv` applies its restriction
along `a ↦ 1 ⊗ₜ a` entrywise to `PrimeField.carrierGenericMatrix`. -/
theorem coe_baseChangePointsEquiv_eq_map_carrierGenericMatrix {k : Type} [CommRing k]
    [Algebra (ZMod 3) k]
    (q : HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.baseChange (K := k) PrimeField.carrierAlgebra)
      (CommAlgCat.of k k)) :
    ((PrimeField.baseChangePointsEquiv k q : Matrix.GeneralLinearGroup (Fin 7) k) :
        Matrix (Fin 7) (Fin 7) k) =
      PrimeField.carrierGenericMatrix.map fun a ↦ q.ofConv (1 ⊗ₜ[ZMod 3] a) := by
  have h1 :
      ((PrimeField.baseChangePointsEquiv k q : Matrix.GeneralLinearGroup (Fin 7) k) :
          Matrix (Fin 7) (Fin 7) k) =
        PrimeField.carrierGenericMatrix.map fun a ↦
          ((AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
            (A := PrimeField.carrierAlgebra) (R := k)).symm q).ofConv a :=
    PrimeField.coe_pointsMulEquiv_eq_map_carrierGenericMatrix _
  refine h1.trans ?_
  ext a b
  rw [Matrix.map_apply, Matrix.map_apply, AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- An injective `𝔽₃`-algebra homomorphism induces an injective pushforward on base-changed
points. -/
theorem baseChangePointMap_injective {k : Type u} {L : Type v} [CommRing k] [CommRing L]
    [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] {f : k →ₐ[ZMod 3] L}
    (hf : Function.Injective f) : Function.Injective (baseChangePointMap f) := by
  intro q₁ q₂ hq
  apply (AlgHom.baseChangePointsMulEquiv (k := ZMod 3) (K := k)
    (A := PrimeField.carrierAlgebra) (R := k)).symm.injective
  ext a
  have h1 := congrArg (fun p ↦ p.ofConv ((1 : L) ⊗ₜ[ZMod 3] a)) hq
  dsimp at h1
  rw [baseChangePointMap_apply_tmul, baseChangePointMap_apply_tmul, one_mul, one_mul] at h1
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, AlgHom.baseChangePointsMulEquiv_symm_apply]
  exact hf h1

/-- Any `𝔽₃`-algebra homomorphism from a field `k` to a nontrivial `𝔽₃`-algebra `L` induces an
injective map on carrier points. -/
theorem pointsMap_injective_of_field {k : Type v} {L : Type w} [Field k] [CommRing L]
    [Nontrivial L] [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L) :
    Function.Injective (PrimeField.pointsMap f) :=
  PrimeField.pointsMap_injective f.toRingHom.injective

/-- Any `𝔽₃`-algebra homomorphism from a field `k` to a nontrivial `𝔽₃`-algebra `L` induces an
injective pushforward on base-changed points. -/
theorem baseChangePointMap_injective_of_field {k : Type u} {L : Type v} [Field k] [CommRing L]
    [Nontrivial L] [Algebra (ZMod 3) k] [Algebra (ZMod 3) L] (f : k →ₐ[ZMod 3] L) :
    Function.Injective (baseChangePointMap f) :=
  baseChangePointMap_injective f.toRingHom.injective

/-- **Scheme-point composition simplification**: evaluating `PrimeField.schemePointsMulEquiv` on
`PrimeField.groupSchemePointMulEquiv` composed with the scheme endomorphism induced by a coordinate
endomorphism `phi : carrierAlgebra ⟶ carrierAlgebra` pulls the coordinate point back along `phi`. -/
theorem groupSchemePointMulEquiv_comp_simp {B : Type} [CommRing B] [Algebra (ZMod 3) B]
    (phi : PrimeField.carrierAlgebra ⟶ PrimeField.carrierAlgebra)
    (q : HopfAlgebra.points (R := ZMod 3) (H := PrimeField.carrierAlgebra)
      (CommAlgCat.of (ZMod 3) B)) :
    PrimeField.schemePointsMulEquiv B
        (PrimeField.groupSchemePointMulEquiv B q ≫
          (eqToHom PrimeField.groupScheme_eq_commonKernelSpec ≫
            (AlgebraicGeometry.hopfSpec (CommRingCat.of (ZMod 3))).map phi.op ≫
              eqToHom PrimeField.groupScheme_eq_commonKernelSpec.symm).hom.hom) =
      PrimeField.pointsMulEquiv (CommAlgCat.of (ZMod 3) B)
        (_root_.BialgHom.mapDomain phi.hom q) := by
  rw [PrimeField.groupSchemePointMulEquiv_comp_coordinateMap,
    PrimeField.schemePointsMulEquiv_groupSchemePointMulEquiv]

/-- Composing `PrimeField.groupSchemePointMulEquiv` with the closed immersion `PrimeField.carrierι`
recovers the ambient `GL₇` scheme point of the lifted quotient coordinate point. -/
theorem groupSchemePointMulEquiv_comp_carrierι_eq (A : Type) [CommRing A] [Algebra (ZMod 3) A]
    (q : HopfAlgebra.points (R := ZMod 3) (H := PrimeField.carrierAlgebra)
      (CommAlgCat.of (ZMod 3) A)) :
    PrimeField.groupSchemePointMulEquiv A q ≫ PrimeField.carrierι.hom.hom =
      TauCeti.GeneralLinear.groupSchemePointMulEquiv 7 A
        (CommHopfAlgCat.quotientPointsHom
          (TauCeti.GeneralLinear.coordinateHopfAlgebra (ZMod 3) 7)
          (CommHopfAlgCat.commonKernelHopfIdeal PrimeField.generator)
          (CommAlgCat.of (ZMod 3) A) q) := by
  apply (TauCeti.GeneralLinear.schemePointsMulEquiv 7 A).injective
  rw [PrimeField.schemePointsMulEquiv_comp_carrierι,
    PrimeField.schemePointsMulEquiv_groupSchemePointMulEquiv,
    TauCeti.GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv,
    PrimeField.coe_pointsMulEquiv_apply]

/-- Composing an additive-group scheme point with `PrimeField.rootSubgroup k` corresponds under
`PrimeField.groupSchemePointMulEquiv` to the lifted root-generator coordinate map. -/
theorem groupSchemePointMulEquiv_comp_rootSubgroup_eq (k : Fin 2 ⊕ Fin 2) (A : Type) [CommRing A]
    [Algebra (ZMod 3) A]
    (q : HopfAlgebra.points (R := ZMod 3)
      (H := AdditiveGroup.coordinateHopfAlgebra (ZMod 3)) (CommAlgCat.of (ZMod 3) A)) :
    AdditiveGroup.groupSchemePointMulEquiv A q ≫ (PrimeField.rootSubgroup k).hom.hom =
      PrimeField.groupSchemePointMulEquiv A
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (CommHopfAlgCat.commonKernelLift PrimeField.generator (.inl k))).app
            (CommAlgCat.of (ZMod 3) A) q) := by
  apply (PrimeField.schemePointsMulEquiv A).injective
  rw [PrimeField.schemePointsMulEquiv_comp_rootSubgroup,
    AdditiveGroup.schemePointsMulEquiv_groupSchemePointMulEquiv]
  exact ((PrimeField.schemePointsMulEquiv_groupSchemePointMulEquiv A _).trans
    (PrimeField.pointsMulEquiv_commonKernelLift_root k A q)).symm

/-- Composing a split-torus scheme point with `PrimeField.weightTorus` corresponds under
`PrimeField.groupSchemePointMulEquiv` to the lifted weight-torus coordinate map. -/
theorem groupSchemePointMulEquiv_comp_weightTorus_eq (A : Type) [CommRing A] [Algebra (ZMod 3) A]
    (q : HopfAlgebra.points (R := ZMod 3)
      (H := (DiagonalizableGroup.coordinateRing (ZMod 3)
        (SplitTorus.characterGroup (Fin 2))).obj) (CommAlgCat.of (ZMod 3) A)) :
    (DiagonalizableGroup.groupSchemePointsMulEquiv
        (R := ZMod 3) (A := A) (SplitTorus.characterGroup (Fin 2))).symm q ≫
        PrimeField.weightTorus.hom.hom =
      PrimeField.groupSchemePointMulEquiv A
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (CommHopfAlgCat.commonKernelLift PrimeField.generator (.inr ()))).app
            (CommAlgCat.of (ZMod 3) A) q) := by
  apply (PrimeField.schemePointsMulEquiv A).injective
  rw [PrimeField.schemePointsMulEquiv_comp_weightTorus]
  refine Eq.trans ?_ (PrimeField.schemePointsMulEquiv_groupSchemePointMulEquiv A _).symm
  refine Eq.trans ?_ (PrimeField.pointsMulEquiv_commonKernelLift_weightTorus A q).symm
  congr 1
  rw [SplitTorus.schemePointsMulEquiv_eq_freeAbelianCharEquiv,
    DiagonalizableGroup.schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv,
    MulEquiv.apply_symm_apply, SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv]

/-- Every carrier point annihilates the defining Hopf ideal `PrimeField.definingIdeal`. -/
theorem definingIdeal_vanishes_on_points {A : Type v} [CommRing A] [Algebra (ZMod 3) A]
    (g : PrimeField.points A) {x : TauCeti.GeneralLinear.coordinateHopfAlgebra (ZMod 3) 7}
    (hx : x ∈ PrimeField.definingIdeal) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ZMod 3) 7).symm
      (g : Matrix.GeneralLinearGroup (Fin 7) A)).ofConv x = 0 :=
  (PrimeField.mem_points_iff A (g : Matrix.GeneralLinearGroup (Fin 7) A)).mp g.2 x hx

/-- Every carrier point lies in the subgroup cut out by the base-change presentation ideal of the
integral short-root toral closure. -/
theorem mem_baseChangePresentationPoints_of_mem_points {A : Type v} [CommRing A]
    [Algebra (ZMod 3) A] (g : PrimeField.points A) :
    (g : Matrix.GeneralLinearGroup (Fin 7) A) ∈
      TauCeti.GeneralLinear.hopfIdealPointsSubgroup 7
        (TauCeti.UniversalEnvelopingAlgebra.kostantToralBaseChangePresentationIdeal
          (TauCeti.serreRootGenerator CartanMatrix.G₂) (TauCeti.serreH ℚ CartanMatrix.G₂)
          TauCeti.G2ShortRoot.rep TauCeti.G2ShortRoot.lattice.toAddSubgroup
          TauCeti.G2ShortRoot.rep_kostantForm_mem_lattice
          TauCeti.G2ShortRoot.isNilpotent_rep_serreRootGenerator
          TauCeti.G2ShortRoot.latticeBasis TauCeti.G2ShortRoot.weight (ZMod 3)) A :=
  PrimeField.points_le_baseChangePresentationPoints A g.2

/-- Every carrier point annihilates every element of the base-change presentation ideal. -/
theorem baseChangePresentationIdeal_vanishes_on_points {A : Type v} [CommRing A]
    [Algebra (ZMod 3) A] (g : PrimeField.points A)
    {x : TauCeti.GeneralLinear.coordinateHopfAlgebra (ZMod 3) 7}
    (hx : x ∈ TauCeti.UniversalEnvelopingAlgebra.kostantToralBaseChangePresentationIdeal
      (TauCeti.serreRootGenerator CartanMatrix.G₂) (TauCeti.serreH ℚ CartanMatrix.G₂)
      TauCeti.G2ShortRoot.rep TauCeti.G2ShortRoot.lattice.toAddSubgroup
      TauCeti.G2ShortRoot.rep_kostantForm_mem_lattice
      TauCeti.G2ShortRoot.isNilpotent_rep_serreRootGenerator
      TauCeti.G2ShortRoot.latticeBasis TauCeti.G2ShortRoot.weight (ZMod 3)) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ZMod 3) 7).symm
      (g : Matrix.GeneralLinearGroup (Fin 7) A)).ofConv x = 0 :=
  definingIdeal_vanishes_on_points g (PrimeField.baseChangePresentationIdeal_le_definingIdeal hx)

/-- Pushing a carrier point forward along `f : A →ₐ[ZMod 3] B` preserves vanishing of
`PrimeField.definingIdeal`. -/
theorem definingIdeal_vanishes_on_pointsMap {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [Algebra (ZMod 3) A] [Algebra (ZMod 3) B] (f : A →ₐ[ZMod 3] B) (g : PrimeField.points A)
    {x : TauCeti.GeneralLinear.coordinateHopfAlgebra (ZMod 3) 7}
    (hx : x ∈ PrimeField.definingIdeal) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ZMod 3) 7).symm
      (PrimeField.pointsMap f g : Matrix.GeneralLinearGroup (Fin 7) B)).ofConv x = 0 :=
  definingIdeal_vanishes_on_points (PrimeField.pointsMap f g) hx

/-! ## Section 4: Concrete non-vacuity witnesses over `ZMod 3` -/

/-- The short positive root-subgroup point `x_{α₁}(1)` over `ZMod 3` is nontrivial. -/
theorem rootSubgroupPoints_inl_zero_one_ne_one_zmodThree :
    PrimeField.rootSubgroupPoints (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have hmat := congrArg
    (fun g : PrimeField.points (ZMod 3) ↦
      ((g : Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) : Matrix (Fin 7) (Fin 7) (ZMod 3)) 0 1) h
  rw [PrimeField.coe_rootSubgroupPoints, IntegralToralClosure.coe_rootSubgroupPoints_inl_zero]
    at hmat
  simp at hmat

/-- The short positive root-subgroup point `x_{α₁}(1)` over `ZMod 3` has exact order `3`. -/
theorem orderOf_rootSubgroupPoints_inl_zero_one_zmodThree :
    orderOf (PrimeField.rootSubgroupPoints (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1)) = 3 :=
  orderOf_eq_prime
    (rootSubgroupPoints_pow_three (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1))
    rootSubgroupPoints_inl_zero_one_ne_one_zmodThree

/-- Concrete non-vacuity witness: `PrimeField.points (ZMod 3)` contains a nontrivial unipotent
element of exact order `3`. -/
theorem exists_orderThree_unipotent_zmodThree :
    ∃ g : PrimeField.points (ZMod 3), g ≠ 1 ∧ g ^ 3 = 1 ∧ orderOf g = 3 :=
  ⟨PrimeField.rootSubgroupPoints (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1),
    rootSubgroupPoints_inl_zero_one_ne_one_zmodThree,
    rootSubgroupPoints_pow_three (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1),
    orderOf_rootSubgroupPoints_inl_zero_one_zmodThree⟩

/-- The weight-torus point `h(-1, 1)` over `ZMod 3` is nontrivial. -/
theorem weightTorusPoints_neg_one_one_ne_one_zmodThree :
    PrimeField.weightTorusPoints (ZMod 3) ![(-1 : (ZMod 3)ˣ), 1] ≠ 1 := by
  intro h
  have h00 := congrArg
    (fun g : PrimeField.points (ZMod 3) ↦
      ((g : Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) :
        Matrix (Fin 7) (Fin 7) (ZMod 3)) 0 0) h
  rw [coe_weightTorusPoints_eq_diagonal] at h00
  have hval : (-1 : ZMod 3) = 1 := by
    simpa [TauCeti.torusCharacter_def, Fin.prod_univ_two, TauCeti.G2ShortRoot.weight_apply]
      using h00
  exact (by decide : (-1 : ZMod 3) ≠ 1) hval

/-- The weight-torus point `h(-1, 1)` over `ZMod 3` has exact order `2`. -/
theorem orderOf_weightTorusPoints_neg_one_one_zmodThree :
    orderOf (PrimeField.weightTorusPoints (ZMod 3) ![(-1 : (ZMod 3)ˣ), 1]) = 2 := by
  have hs_sq : PrimeField.weightTorusPoints (ZMod 3) ![(-1 : (ZMod 3)ˣ), 1] ^ 2 = 1 := by
    rw [← map_pow]
    have hpow : (![(-1 : (ZMod 3)ˣ), 1] : Fin 2 → (ZMod 3)ˣ) ^ 2 = 1 := by
      ext i
      fin_cases i <;> simp
    rw [hpow, map_one]
  exact orderOf_eq_prime hs_sq weightTorusPoints_neg_one_one_ne_one_zmodThree

/-- Concrete non-vacuity witness: `PrimeField.points (ZMod 3)` contains a nontrivial weight-torus
element of exact order `2`. -/
theorem exists_orderTwo_weightTorus_zmodThree :
    ∃ s : Fin 2 → (ZMod 3)ˣ,
      let t := PrimeField.weightTorusPoints (ZMod 3) s
      t ≠ 1 ∧ t ^ 2 = 1 ∧ orderOf t = 2 := by
  let s : Fin 2 → (ZMod 3)ˣ := ![(-1 : (ZMod 3)ˣ), 1]
  have hs_sq : PrimeField.weightTorusPoints (ZMod 3) s ^ 2 = 1 := by
    rw [← map_pow]
    have hpow : s ^ 2 = 1 := by
      ext i
      fin_cases i <;> simp [s]
    rw [hpow, map_one]
  exact ⟨s, weightTorusPoints_neg_one_one_ne_one_zmodThree, hs_sq,
    orderOf_weightTorusPoints_neg_one_one_zmodThree⟩

/-- The short and long positive simple root subgroups do not commute over `ZMod 3`. -/
theorem not_commute_rootSubgroupPoints_inl_zero_inl_one_zmodThree :
    ¬ Commute
      (PrimeField.rootSubgroupPoints (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1))
      (PrimeField.rootSubgroupPoints (.inl 1) (ZMod 3) (Multiplicative.ofAdd 1)) := by
  intro hcomm
  have h02 := congrArg
    (fun g : PrimeField.points (ZMod 3) ↦
      ((g : Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) :
        Matrix (Fin 7) (Fin 7) (ZMod 3)) 0 2) hcomm.eq
  simp only [Subgroup.coe_mul, Units.val_mul, PrimeField.coe_rootSubgroupPoints,
    IntegralToralClosure.coe_rootSubgroupPoints_inl_zero,
    IntegralToralClosure.coe_rootSubgroupPoints_inl_one,
    Matrix.mul_apply, Fin.sum_univ_succ] at h02
  simp at h02

/-- Concrete non-vacuity witness: `PrimeField.points (ZMod 3)` is non-abelian. -/
theorem points_zmodThree_nonabelian :
    ∃ g h : PrimeField.points (ZMod 3), g * h ≠ h * g :=
  ⟨PrimeField.rootSubgroupPoints (.inl 0) (ZMod 3) (Multiplicative.ofAdd 1),
    PrimeField.rootSubgroupPoints (.inl 1) (ZMod 3) (Multiplicative.ofAdd 1),
    not_commute_rootSubgroupPoints_inl_zero_inl_one_zmodThree⟩

/-- Concrete non-vacuity witness: the characteristic-3 modular Chevalley representation
`admissibleLattice_modP_carrierHom (ZMod 3)` is nonzero. -/
theorem admissibleLattice_modP_carrierHom_zmodThree_ne_zero :
    admissibleLattice_modP_carrierHom (ZMod 3) ≠ 0 := by
  intro h
  have hE := congrArg (fun φ ↦ φ (TauCeti.serreE ℤ CartanMatrix.G₂ 0) 0 1) h
  rw [admissibleLattice_modP_carrierHom_serreE, raisingMatrixMod_apply,
    TauCeti.G2ShortRoot.raisingMatrix_apply] at hE
  simp [TauCeti.G2ShortRoot.raisingCoefficient_apply] at hE

end Algebra.G2PrimeChevalleyInterop
