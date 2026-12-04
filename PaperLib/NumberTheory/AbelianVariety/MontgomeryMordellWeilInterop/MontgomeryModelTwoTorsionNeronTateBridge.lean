/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Coordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Double
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Montgomery Model Two-Torsion and Néron–Tate Bridge

This module bridges the monic Montgomery Weierstrass model `TauCeti.Montgomery.model A B`
(`y² = x³ + A B x² + B² x`) with Tau Ceti's Mordell–Weil quotient `PointModTorsion`, canonical
Néron–Tate height `Point.canonicalHeight`, Néron–Tate bilinear pairing `neronTatePairing`, and
isogeny morphisms `TauCeti.Isogeny.Hom`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

In `namespace PaperLib.NumberTheory.MordellWeilMontgomeryInterop`:

### Weierstrass invariants and normal-form specialization
* `montgomeryModel_weierstrassInvariants_simp`: bundled Weierstrass invariants `a₁` through `Δ`.
* `montgomeryModel_eval_twoTorsionPolynomial`, `montgomeryModel_twoTorsionPolynomial_discr`,
  `montgomeryModel_j_eq`, `montgomeryModel_j_eq_negParam`, `montgomeryModel_isCharNeTwoNF`:
  two-torsion polynomial, `j`-invariant, and characteristic-not-two normal form of `model A B`.
* `montgomeryModel_equation_iff`, `montgomeryModel_nonsingular_iff`, `montgomeryModel_negY`,
  `montgomeryModel_twoTorsion_neg_eq_self_iff`, `montgomeryModel_twoTorsion_neg_eq_self_iff_cubic`,
  `montgomeryModel_twoTorsion_add_self_eq_zero_iff`, `montgomeryModel_twoTorsion_point_dichotomy`,
  `montgomeryModel_scaled_twoTorsion_neg_eq_self_iff`: affine coordinates and `2`-torsion
  characterizations.

### Canonical 2-torsion kernel vanishing
* `twoTorsionPoint_isOfFinAddOrder`, `twoTorsionPoint_nsmul_eq_zero_iff`,
  `montgomeryModel_double_ne_twoTorsionPoint_of_xCoord_sq_ne`, `twoTorsionPoint_mem_torsion`,
  `twoTorsionPoint_mem_ker_neronTatePairing`, `quotient_mk_twoTorsionPoint_eq_zero`:
  `(0, 0)` on `model A B` (`B ≠ 0`) order, doubling obstruction, and torsion-kernel vanishing.
* `canonicalHeight_twoTorsionPoint`, `canonicalHeight_add_twoTorsionPoint`,
  `canonicalHeight_sub_twoTorsionPoint`, `montgomeryModel_torsionPairing_vanish_left`,
  `montgomeryModel_torsionPairing_vanish_right`: canonical height vanishing, translation
  invariance, and `neronTatePairingModTorsion` vanishing.
* `halfTwoTorsionPoint_four_nsmul_eq_zero`, `halfTwoTorsionPoint_addOrderOf_eq_four`,
  `halfTwoTorsionPoint_canonicalHeight_eq_zero`, `halfTwoTorsionPoint_quotient_mk_eq_zero`:
  points `.some x y h` with `x ^ 2 = B ^ 2` have exact order `4`, height `0`, and zero class in
  `PointModTorsion`.

### Isogeny, parameter-symmetry, and characteristic-2 non-ellipticity
* `isogeny_pointMap_twoTorsionPoint_isOfFinAddOrder`,
  `isogeny_pointModTorsionMap_twoTorsionPoint_eq_zero`,
  `isogeny_neronTatePairingModTorsion_montgomery`, `isogeny_canonicalHeight_add_twoTorsionPoint`,
  `isogeny_to_montgomery_twoTorsionPoint_height_zero`,
  `isogeny_to_montgomery_halfTwoTorsionPoint_height_zero`.
* `montgomeryModel_negParam_eq`, `montgomeryModel_negParam_twoTorsionPoint_eq`,
  `montgomeryModel_baseChange_exists_twoTorsion`, `montgomeryModel_not_isElliptic_of_char_two`,
  `exists_montgomeryModel_degenerate_charTwo_not_elliptic`,
  `exists_montgomeryModel_degenerate_B_zero_not_elliptic`,
  `exists_montgomeryModel_degenerate_A_two_not_elliptic`.

## References

* P. L. Montgomery, *Speeding the Pollard and elliptic curve methods of factorization*,
  Mathematics of Computation 48(177) (1987), 243–264, doi:10.1090/S0025-5718-1987-0866113-7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, doi:10.1007/978-0-387-09494-6.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, doi:10.1007/978-1-4612-0851-8.

## Tags

elliptic curve, Montgomery curve, two-torsion, four-torsion, Mordell-Weil, Neron-Tate height
-/

public section

namespace PaperLib.NumberTheory.MordellWeilMontgomeryInterop

open Height TauCeti.Isogeny TauCeti.Montgomery WeierstrassCurve

private theorem point_cast_some {R : Type*} [CommRing R] {V V' : WeierstrassCurve R}
    (h : V = V') {x y : R} (hx : V.toAffine.Nonsingular x y)
    (hx' : V'.toAffine.Nonsingular x y) :
    cast (congrArg (fun W : WeierstrassCurve R ↦ W.toAffine.Point) h) (.some x y hx) =
      .some x y hx' := by
  cases h
  rfl

section Invariants

/-- Bundled Weierstrass invariants of the monic Montgomery model `TauCeti.Montgomery.model A B`
over any commutative ring `R`. -/
theorem montgomeryModel_weierstrassInvariants_simp {R : Type*} [CommRing R] (A B : R) :
    (model A B).a₁ = 0 ∧ (model A B).a₂ = A * B ∧ (model A B).a₃ = 0 ∧
      (model A B).a₄ = B ^ 2 ∧ (model A B).a₆ = 0 ∧
      (model A B).b₂ = 4 * (A * B) ∧ (model A B).b₄ = 2 * B ^ 2 ∧
      (model A B).b₆ = 0 ∧ (model A B).b₈ = -B ^ 4 ∧
      (model A B).c₄ = 16 * B ^ 2 * (A ^ 2 - 3) ∧
      (model A B).c₆ = -32 * A * B ^ 3 * (2 * A ^ 2 - 9) ∧
      (model A B).Δ = 16 * B ^ 6 * (A ^ 2 - 4) :=
  ⟨model_a₁ A B, model_a₂ A B, model_a₃ A B, model_a₄ A B, model_a₆ A B,
    model_b₂ A B, model_b₄ A B, model_b₆ A B, model_b₈ A B,
    model_c₄ A B, model_c₆ A B, model_Δ A B⟩

/-- Evaluation of the two-torsion polynomial of `model A B`. -/
theorem montgomeryModel_eval_twoTorsionPolynomial {R : Type*} [CommRing R] (A B x : R) :
    (model A B).twoTorsionPolynomial.toPoly.eval x = 4 * x * (x ^ 2 + A * B * x + B ^ 2) := by
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, model_b₂, model_b₄, model_b₆]
  ring

/-- Discriminant of the two-torsion polynomial of `model A B`. -/
theorem montgomeryModel_twoTorsionPolynomial_discr {R : Type*} [CommRing R] (A B : R) :
    (model A B).twoTorsionPolynomial.discr = 256 * B ^ 6 * (A ^ 2 - 4) := by
  rw [WeierstrassCurve.twoTorsionPolynomial_discr, model_Δ]
  ring

/-- The `j`-invariant of an elliptic monic Montgomery model depends only on `A²`, equalling
`256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4)`. -/
@[scoped simp]
theorem montgomeryModel_j_eq {K : Type*} [Field K] (A B : K) [(model A B).IsElliptic] :
    (model A B).j = 256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) := by
  have hEll : (model A B).IsElliptic := inferInstance
  obtain ⟨h2, hB, hA⟩ := isElliptic_model_iff_ne_zero.mp hEll
  have h16 : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num]
    exact pow_ne_zero 4 h2
  have hA' : A ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hA
  have hB6 : B ^ 6 ≠ 0 := pow_ne_zero 6 hB
  rw [WeierstrassCurve.j_eq, model_Δ, model_c₄, inv_mul_eq_div]
  field_simp [h16, hB6, hA']
  ring

/-- The `j`-invariant of an elliptic monic Montgomery model is invariant under changing `B`
and negating `A`. -/
theorem montgomeryModel_j_eq_negParam {K : Type*} [Field K] (A B B' : K)
    [(model A B).IsElliptic] [(model (-A) B').IsElliptic] :
    (model (-A) B').j = (model A B).j := by
  simp only [montgomeryModel_j_eq, neg_sq]

/-- Every monic Montgomery model satisfies `WeierstrassCurve.IsCharNeTwoNF` (`a₁ = a₃ = 0`). -/
theorem montgomeryModel_isCharNeTwoNF {R : Type*} [CommRing R] (A B : R) :
    (model A B).IsCharNeTwoNF :=
  ⟨model_a₁ A B, model_a₃ A B⟩

/-- Characterization of the affine Weierstrass equation of `model A B`. -/
theorem montgomeryModel_equation_iff {R : Type*} [CommRing R] (A B x y : R) :
    (model A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * B * x ^ 2 + B ^ 2 * x := by
  rw [Affine.equation_iff]
  simp only [model_a₁, model_a₂, model_a₃, model_a₄, model_a₆, zero_mul, add_zero]

/-- Characterization of affine nonsingularity on `model A B`. -/
theorem montgomeryModel_nonsingular_iff {R : Type*} [CommRing R] (A B x y : R) :
    (model A B).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + A * B * x ^ 2 + B ^ 2 * x ∧
        (3 * x ^ 2 + 2 * A * B * x + B ^ 2 ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [Affine.nonsingular_iff', montgomeryModel_equation_iff]
  simp only [model_a₁, model_a₂, model_a₃, model_a₄, zero_mul, zero_sub, add_zero, ne_eq,
    neg_eq_zero, mul_assoc]

/-- On `model A B`, `negY x y = -y`. -/
theorem montgomeryModel_negY {R : Type*} [CommRing R] (A B x y : R) :
    (model A B).toAffine.negY x y = -y := by
  simp [Affine.negY]

/-- An affine point `(x, y)` on `model A B` away from characteristic `2` is fixed by negation
if and only if `y = 0`. -/
theorem montgomeryModel_twoTorsion_neg_eq_self_iff {R : Type*} [CommRing R] [NoZeroDivisors R]
    {A B : R} (h2 : (2 : R) ≠ 0) {x y : R} (h : (model A B).toAffine.Nonsingular x y) :
    -(Affine.Point.some x y h : (model A B).toAffine.Point) = .some x y h ↔ y = 0 := by
  rw [Affine.Point.neg_some]
  constructor
  · intro hneg
    have hy : (model A B).toAffine.negY x y = y := (Affine.Point.some.inj hneg).2
    rw [montgomeryModel_negY] at hy
    have h2y : 2 * y = 0 := by linear_combination -hy
    exact (mul_eq_zero.mp h2y).resolve_left h2
  · intro hy
    subst hy
    congr 1
    rw [montgomeryModel_negY, neg_zero]

/-- An affine point `(x, y)` on `model A B` away from characteristic `2` is fixed by negation
if and only if `x ^ 3 + A * B * x ^ 2 + B ^ 2 * x = 0`. -/
theorem montgomeryModel_twoTorsion_neg_eq_self_iff_cubic {R : Type*} [CommRing R]
    [NoZeroDivisors R] {A B : R} (h2 : (2 : R) ≠ 0) {x y : R}
    (h : (model A B).toAffine.Nonsingular x y) :
    -(Affine.Point.some x y h : (model A B).toAffine.Point) = .some x y h ↔
      x ^ 3 + A * B * x ^ 2 + B ^ 2 * x = 0 := by
  rw [montgomeryModel_twoTorsion_neg_eq_self_iff h2 h]
  have heq : y ^ 2 = x ^ 3 + A * B * x ^ 2 + B ^ 2 * x :=
    (montgomeryModel_equation_iff A B x y).mp h.1
  constructor
  · intro hy
    rw [hy, sq, zero_mul] at heq
    exact heq.symm
  · intro hx
    rw [hx] at heq
    exact pow_eq_zero_iff two_ne_zero |>.mp heq

/-- Over a field of characteristic not `2`, an affine point `(x, y)` on `model A B` has order
dividing `2` if and only if `y = 0`. -/
theorem montgomeryModel_twoTorsion_add_self_eq_zero_iff {K : Type*} [Field K] [DecidableEq K]
    {A B : K} (h2 : (2 : K) ≠ 0) {x y : K} (h : (model A B).toAffine.Nonsingular x y) :
    (Affine.Point.some x y h : (model A B).toAffine.Point) + .some x y h = 0 ↔ y = 0 := by
  rw [← eq_neg_iff_add_eq_zero, eq_comm, montgomeryModel_twoTorsion_neg_eq_self_iff h2 h]

/-- Over a field of characteristic not `2` with `B ≠ 0`, a nonzero point of order dividing `2` on
`model A B` is either `twoTorsionPoint A hB` or satisfies `x² + A B x + B² = 0`. -/
theorem montgomeryModel_twoTorsion_point_dichotomy {K : Type*} [Field K] [DecidableEq K]
    {A B : K} (h2 : (2 : K) ≠ 0) (hB : B ≠ 0) {P : (model A B).toAffine.Point}
    (hP0 : P ≠ 0) (h2P : 2 • P = 0) :
    P = twoTorsionPoint A hB ∨ P.xCoord ^ 2 + A * B * P.xCoord + B ^ 2 = 0 := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some]
  rw [two_nsmul, montgomeryModel_twoTorsion_add_self_eq_zero_iff h2 hns] at h2P
  have heq : y ^ 2 = x ^ 3 + A * B * x ^ 2 + B ^ 2 * x :=
    (montgomeryModel_equation_iff A B x y).mp hns.1
  rw [h2P, sq, zero_mul] at heq
  have hfac : x * (x ^ 2 + A * B * x + B ^ 2) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hfac with hx | hx
  · exact Or.inl ((some_eq_twoTorsionPoint_iff hB hns).mpr hx)
  · exact Or.inr hx

/-- Under the Montgomery coordinate scaling `(x', y') = (B x, B² y)` away from characteristic `2`
with `B ≠ 0`, a nonsingular point `(B x, B² y)` on `model A B` is fixed by negation if and only
if `y = 0` (equivalently `x³ + A x² + x = 0`). -/
theorem montgomeryModel_scaled_twoTorsion_neg_eq_self_iff {R : Type*} [CommRing R] [IsDomain R]
    {A B : R} (h2 : (2 : R) ≠ 0) (hB : B ≠ 0) {x y : R}
    (h : (model A B).toAffine.Nonsingular (B * x) (B ^ 2 * y)) :
    -(Affine.Point.some (B * x) (B ^ 2 * y) h : (model A B).toAffine.Point) =
        .some (B * x) (B ^ 2 * y) h ↔
      y = 0 ∧ x ^ 3 + A * x ^ 2 + x = 0 := by
  rw [montgomeryModel_twoTorsion_neg_eq_self_iff h2 h]
  have hmc : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := (equation_model_iff hB x y).mp h.1
  constructor
  · intro hB2y
    have hy : y = 0 := (mul_eq_zero.mp hB2y).resolve_left (pow_ne_zero 2 hB)
    refine ⟨hy, ?_⟩
    rw [hy, sq, zero_mul, mul_zero] at hmc
    exact hmc.symm
  · rintro ⟨hy, -⟩
    rw [hy, mul_zero]

end Invariants

section TwoTorsionKernel

variable {K : Type*} [Field K] [DecidableEq K] {A B : K}

/-- The distinguished point `(0, 0)` on `model A B` has finite additive order. -/
theorem twoTorsionPoint_isOfFinAddOrder (A : K) (hB : B ≠ 0) :
    IsOfFinAddOrder (twoTorsionPoint A hB) :=
  addOrderOf_pos_iff.mp (by rw [addOrderOf_twoTorsionPoint]; norm_num)

/-- Multiples `k • twoTorsionPoint A hB` vanish precisely when `k` is even, verified via
Montgomery projective coordinates. -/
theorem twoTorsionPoint_nsmul_eq_zero_iff (A : K) (hB : B ≠ 0) (k : ℕ) :
    k • twoTorsionPoint A hB = 0 ↔ k % 2 = 0 := by
  rw [← coordinates_z_eq_zero_iff hB, coordinates_nsmul_twoTorsionPoint]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · simp [hk, hB]

/-- Away from characteristic `2`, if `P ≠ 0` satisfies `P.xCoord ^ 2 ≠ B ^ 2`, then
`P + P ≠ twoTorsionPoint A hB`, proved via Montgomery `x`-only doubling. -/
theorem montgomeryModel_double_ne_twoTorsionPoint_of_xCoord_sq_ne
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0) {P : (model A B).toAffine.Point} (hP : P ≠ 0)
    (hx : P.xCoord ^ 2 ≠ B ^ 2) :
    P + P ≠ twoTorsionPoint A hB := by
  intro hsum
  have hD : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hrel : 4 * (A + 2) = (A + 2) * (4 : K) := by ring
  have hcross := (double_coordinates (A := A) (B := B) hD hrel P).2
  rw [hsum, coordinates_twoTorsionPoint] at hcross
  have hcoords : coordinates A B P = ⟨P.xCoord, B⟩ := by
    conv_lhs => rw [← Affine.Point.some_coords hP]
    exact coordinates_some A B (Affine.Point.nonsingular_coords hP)
  rw [hcoords, Pair.cross_def, double_x] at hcross
  simp only [zero_mul, sub_zero] at hcross
  have hsq0 : P.xCoord ^ 2 - B ^ 2 = 0 := by
    have h4B : 4 * B ≠ 0 := mul_ne_zero hD hB
    have hmul : (4 * B) * ((P.xCoord ^ 2 - B ^ 2) ^ 2) = 0 := by linear_combination hcross
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hmul).resolve_left h4B)
  exact hx (sub_eq_zero.mp hsq0)

/-- The distinguished point `(0, 0)` lies in the `ℤ`-torsion submodule of
`(model A B).toAffine.Point`. -/
theorem twoTorsionPoint_mem_torsion (A : K) (hB : B ≠ 0) :
    twoTorsionPoint A hB ∈ Submodule.torsion ℤ (model A B).toAffine.Point := by
  change twoTorsionPoint A hB ∈ (Submodule.torsion ℤ (model A B).toAffine.Point).toAddSubgroup
  rw [Submodule.torsion_int, AddCommGroup.mem_torsion]
  exact twoTorsionPoint_isOfFinAddOrder A hB

/-- The image of `twoTorsionPoint` in `PointModTorsion` is `0`. -/
theorem quotient_mk_twoTorsionPoint_eq_zero (A : K) (hB : B ≠ 0) :
    (Submodule.Quotient.mk (twoTorsionPoint A hB) :
      Affine.PointModTorsion (model A B).toAffine) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (twoTorsionPoint_mem_torsion A hB)

variable [AdmissibleAbsValues K]

/-- The distinguished point `(0, 0)` lies in the left kernel of the Néron–Tate pairing. -/
theorem twoTorsionPoint_mem_ker_neronTatePairing (A : K) (hB : B ≠ 0) [(model A B).IsElliptic] :
    twoTorsionPoint A hB ∈ (Affine.neronTatePairing (model A B).toAffine).ker :=
  Affine.torsion_le_ker_neronTatePairing (twoTorsionPoint_mem_torsion A hB)

/-- The canonical height of `twoTorsionPoint` is `0`. -/
theorem canonicalHeight_twoTorsionPoint (A : K) (hB : B ≠ 0) :
    (twoTorsionPoint A hB).canonicalHeight = 0 :=
  Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder (twoTorsionPoint_isOfFinAddOrder A hB)

/-- Translating a point by `twoTorsionPoint` preserves its canonical height. -/
theorem canonicalHeight_add_twoTorsionPoint (hB : B ≠ 0) (P : (model A B).toAffine.Point)
    [(model A B).IsElliptic] :
    (P + twoTorsionPoint A hB).canonicalHeight = P.canonicalHeight := by
  have hpair : Affine.neronTatePairing (model A B).toAffine P (twoTorsionPoint A hB) = 0 :=
    Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_right P
      (twoTorsionPoint_isOfFinAddOrder A hB)
  rw [Affine.neronTatePairing_apply, canonicalHeight_twoTorsionPoint] at hpair
  linarith

/-- Subtracting `twoTorsionPoint` preserves canonical height. -/
theorem canonicalHeight_sub_twoTorsionPoint (hB : B ≠ 0) (P : (model A B).toAffine.Point)
    [(model A B).IsElliptic] :
    (P - twoTorsionPoint A hB).canonicalHeight = P.canonicalHeight := by
  rw [sub_eq_add_neg, neg_twoTorsionPoint]
  exact canonicalHeight_add_twoTorsionPoint hB P

/-- The Néron–Tate pairing with `twoTorsionPoint` on the left vanishes. -/
theorem neronTatePairing_twoTorsionPoint_left (hB : B ≠ 0) (Q : (model A B).toAffine.Point)
    [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine (twoTorsionPoint A hB) Q = 0 :=
  Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_left
    (twoTorsionPoint_isOfFinAddOrder A hB) Q

/-- The Néron–Tate pairing with `twoTorsionPoint` on the right vanishes. -/
theorem neronTatePairing_twoTorsionPoint_right (hB : B ≠ 0) (P : (model A B).toAffine.Point)
    [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine P (twoTorsionPoint A hB) = 0 :=
  Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_right P
    (twoTorsionPoint_isOfFinAddOrder A hB)

/-- Translating the left argument of the Néron–Tate pairing by `twoTorsionPoint` leaves it
unchanged. -/
theorem neronTatePairing_add_twoTorsionPoint_left (hB : B ≠ 0)
    (P Q : (model A B).toAffine.Point) [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine (P + twoTorsionPoint A hB) Q =
      Affine.neronTatePairing (model A B).toAffine P Q := by
  rw [map_add, LinearMap.add_apply, neronTatePairing_twoTorsionPoint_left hB Q, add_zero]

/-- Translating the right argument of the Néron–Tate pairing by `twoTorsionPoint` leaves it
unchanged. -/
theorem neronTatePairing_add_twoTorsionPoint_right (hB : B ≠ 0)
    (P Q : (model A B).toAffine.Point) [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine P (Q + twoTorsionPoint A hB) =
      Affine.neronTatePairing (model A B).toAffine P Q := by
  rw [map_add, neronTatePairing_twoTorsionPoint_right hB P, add_zero]

/-- The descended Néron–Tate pairing on `PointModTorsion` vanishes on the class of
`twoTorsionPoint` on the left. -/
theorem montgomeryModel_torsionPairing_vanish_left (hB : B ≠ 0)
    (x : Affine.PointModTorsion (model A B).toAffine) [(model A B).IsElliptic] :
    Affine.neronTatePairingModTorsion (model A B).toAffine
      (Submodule.Quotient.mk (twoTorsionPoint A hB)) x = 0 := by
  rw [quotient_mk_twoTorsionPoint_eq_zero, map_zero, LinearMap.zero_apply]

/-- The descended Néron–Tate pairing on `PointModTorsion` vanishes on the class of
`twoTorsionPoint` on the right. -/
theorem montgomeryModel_torsionPairing_vanish_right (hB : B ≠ 0)
    (x : Affine.PointModTorsion (model A B).toAffine) [(model A B).IsElliptic] :
    Affine.neronTatePairingModTorsion (model A B).toAffine x
      (Submodule.Quotient.mk (twoTorsionPoint A hB)) = 0 := by
  rw [Affine.neronTatePairingModTorsion_comm, montgomeryModel_torsionPairing_vanish_left]

section HalfTwoTorsion

omit [AdmissibleAbsValues K] in
/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` satisfies `4 • P = 0`. -/
theorem halfTwoTorsionPoint_four_nsmul_eq_zero (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    4 • (Affine.Point.some x y h : (model A B).toAffine.Point) = 0 := by
  have h2 : (Affine.Point.some x y h : (model A B).toAffine.Point) + .some x y h =
      twoTorsionPoint A hB :=
    (add_self_eq_twoTorsionPoint_iff hB h).mpr hx
  rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul (Affine.Point.some x y h), h2,
    two_nsmul, twoTorsionPoint_add_self]

omit [AdmissibleAbsValues K] in
/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` has finite additive order. -/
theorem halfTwoTorsionPoint_isOfFinAddOrder (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    IsOfFinAddOrder (Affine.Point.some x y h : (model A B).toAffine.Point) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num,
    halfTwoTorsionPoint_four_nsmul_eq_zero hB h hx⟩

omit [AdmissibleAbsValues K] in
/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` has exact additive order `4`. -/
theorem halfTwoTorsionPoint_addOrderOf_eq_four (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    addOrderOf (Affine.Point.some x y h : (model A B).toAffine.Point) = 4 := by
  set P : (model A B).toAffine.Point := .some x y h
  have h2P : P + P = twoTorsionPoint A hB := (add_self_eq_twoTorsionPoint_iff hB h).mpr hx
  have h4 : 4 • P = 0 := halfTwoTorsionPoint_four_nsmul_eq_zero hB h hx
  have hfin : IsOfFinAddOrder P := halfTwoTorsionPoint_isOfFinAddOrder hB h hx
  have hdvd : addOrderOf P ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have hle : addOrderOf P ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < addOrderOf P := hfin.addOrderOf_pos
  have hne1 : addOrderOf P ≠ 1 := by
    intro h1
    have hz : 1 • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
    rw [one_nsmul] at hz
    exact Affine.Point.some_ne_zero h hz
  have hne2 : addOrderOf P ≠ 2 := by
    intro h2
    have hz : 2 • P = 0 := h2 ▸ addOrderOf_nsmul_eq_zero P
    rw [two_nsmul, h2P] at hz
    exact twoTorsionPoint_ne_zero A hB hz
  interval_cases hn : addOrderOf P <;> simp_all

omit [AdmissibleAbsValues K] in
/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` lies in `Submodule.torsion`. -/
theorem halfTwoTorsionPoint_mem_torsion (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    (Affine.Point.some x y h : (model A B).toAffine.Point) ∈
      Submodule.torsion ℤ (model A B).toAffine.Point := by
  change (Affine.Point.some x y h : (model A B).toAffine.Point) ∈
    (Submodule.torsion ℤ (model A B).toAffine.Point).toAddSubgroup
  rw [Submodule.torsion_int, AddCommGroup.mem_torsion]
  exact halfTwoTorsionPoint_isOfFinAddOrder hB h hx

/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` has canonical height `0`. -/
theorem halfTwoTorsionPoint_canonicalHeight_eq_zero (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    (Affine.Point.some x y h : (model A B).toAffine.Point).canonicalHeight = 0 :=
  Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder
    (halfTwoTorsionPoint_isOfFinAddOrder hB h hx)

omit [AdmissibleAbsValues K] in
/-- Any affine point `(x, y)` on `model A B` with `x ^ 2 = B ^ 2` maps to `0` in
`PointModTorsion`. -/
theorem halfTwoTorsionPoint_quotient_mk_eq_zero (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2) :
    (Submodule.Quotient.mk (Affine.Point.some x y h : (model A B).toAffine.Point) :
      Affine.PointModTorsion (model A B).toAffine) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (halfTwoTorsionPoint_mem_torsion hB h hx)

/-- The Néron–Tate pairing vanishes against any half-two-torsion point on the left. -/
theorem halfTwoTorsionPoint_neronTatePairing_left (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2)
    (Q : (model A B).toAffine.Point) [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine (.some x y h) Q = 0 :=
  Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_left
    (halfTwoTorsionPoint_isOfFinAddOrder hB h hx) Q

/-- The Néron–Tate pairing vanishes against any half-two-torsion point on the right. -/
theorem halfTwoTorsionPoint_neronTatePairing_right (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2)
    (P : (model A B).toAffine.Point) [(model A B).IsElliptic] :
    Affine.neronTatePairing (model A B).toAffine P (.some x y h) = 0 :=
  Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_right P
    (halfTwoTorsionPoint_isOfFinAddOrder hB h hx)

/-- Every half-two-torsion point lies in the kernel of the Néron–Tate pairing. -/
theorem halfTwoTorsionPoint_mem_ker_neronTatePairing (hB : B ≠ 0) {x y : K}
    (h : (model A B).toAffine.Nonsingular x y) (hx : x ^ 2 = B ^ 2)
    [(model A B).IsElliptic] :
    (Affine.Point.some x y h : (model A B).toAffine.Point) ∈
      (Affine.neronTatePairing (model A B).toAffine).ker :=
  Affine.torsion_le_ker_neronTatePairing (halfTwoTorsionPoint_mem_torsion hB h hx)

end HalfTwoTorsion

end TwoTorsionKernel

section IsogenyCompatibility

variable {K : Type*} [Field K] [DecidableEq K] {A B : K}

/-- Any morphism from an elliptic Montgomery model preserves finite order of `twoTorsionPoint`. -/
theorem isogeny_pointMap_twoTorsionPoint_isOfFinAddOrder (hB : B ≠ 0)
    {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] :
    IsOfFinAddOrder (f.pointMap (twoTorsionPoint A hB)) := by
  rw [← f.pointMapHom_apply]
  exact f.pointMapHom.isOfFinAddOrder (twoTorsionPoint_isOfFinAddOrder A hB)

/-- Any morphism from an elliptic Montgomery model maps `twoTorsionPoint` into the torsion
submodule of `W₂.Point`. -/
theorem isogeny_pointMap_twoTorsionPoint_mem_torsion (hB : B ≠ 0)
    {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] :
    f.pointMap (twoTorsionPoint A hB) ∈ Submodule.torsion ℤ W₂.Point := by
  change f.pointMap (twoTorsionPoint A hB) ∈ (Submodule.torsion ℤ W₂.Point).toAddSubgroup
  rw [Submodule.torsion_int, AddCommGroup.mem_torsion]
  exact isogeny_pointMap_twoTorsionPoint_isOfFinAddOrder hB f

/-- Any morphism from an elliptic Montgomery model sends the `PointModTorsion` class of
`twoTorsionPoint` to `0`. -/
theorem isogeny_pointModTorsionMap_twoTorsionPoint_eq_zero (hB : B ≠ 0)
    {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] :
    f.pointModTorsionMap (Submodule.Quotient.mk (twoTorsionPoint A hB)) = 0 := by
  rw [quotient_mk_twoTorsionPoint_eq_zero, map_zero]

/-- The image of `twoTorsionPoint` under any morphism out of an elliptic Montgomery model has
canonical height `0`. -/
theorem isogeny_pointMap_twoTorsionPoint_canonicalHeight [AdmissibleAbsValues K]
    (hB : B ≠ 0) {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] :
    (f.pointMap (twoTorsionPoint A hB)).canonicalHeight = 0 := by
  rw [f.canonicalHeight_pointMap, canonicalHeight_twoTorsionPoint, mul_zero]

/-- The descended Néron–Tate pairing on `PointModTorsion` scales by `f.degree` along any
morphism `f` out of an elliptic Montgomery model. -/
theorem isogeny_neronTatePairingModTorsion_montgomery [AdmissibleAbsValues K]
    {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic]
    (x y : Affine.PointModTorsion (model A B).toAffine) :
    Affine.neronTatePairingModTorsion W₂ (f.pointModTorsionMap x) (f.pointModTorsionMap y) =
      f.degree * Affine.neronTatePairingModTorsion (model A B).toAffine x y :=
  f.neronTatePairingModTorsion_pointModTorsionMap x y

/-- The descended Néron–Tate pairing on `W₂` vanishes on the image of `twoTorsionPoint` under
any morphism `f` out of an elliptic Montgomery model. -/
theorem isogeny_neronTatePairingModTorsion_twoTorsionPoint [AdmissibleAbsValues K]
    (hB : B ≠ 0) {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] (y : Affine.PointModTorsion W₂) :
    Affine.neronTatePairingModTorsion W₂
      (f.pointModTorsionMap (Submodule.Quotient.mk (twoTorsionPoint A hB))) y = 0 := by
  rw [isogeny_pointModTorsionMap_twoTorsionPoint_eq_zero, map_zero, LinearMap.zero_apply]

/-- Canonical height of `f (P + twoTorsionPoint A hB)` equals `f.degree * P.canonicalHeight`. -/
theorem isogeny_canonicalHeight_add_twoTorsionPoint [AdmissibleAbsValues K]
    (hB : B ≠ 0) {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] (P : (model A B).toAffine.Point) :
    (f.pointMap (P + twoTorsionPoint A hB)).canonicalHeight =
      f.degree * P.canonicalHeight := by
  rw [f.canonicalHeight_pointMap, canonicalHeight_add_twoTorsionPoint]

/-- Along a morphism `f` out of an elliptic Montgomery model, translating the left argument by
`twoTorsionPoint` scales the Néron–Tate pairing by `f.degree`. -/
theorem isogeny_neronTatePairing_add_twoTorsionPoint_left [AdmissibleAbsValues K]
    (hB : B ≠ 0) {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] (P Q : (model A B).toAffine.Point) :
    Affine.neronTatePairing W₂ (f.pointMap (P + twoTorsionPoint A hB)) (f.pointMap Q) =
      f.degree * Affine.neronTatePairing (model A B).toAffine P Q := by
  rw [f.neronTatePairing_pointMap, neronTatePairing_add_twoTorsionPoint_left]

/-- Along a morphism `f` out of an elliptic Montgomery model, translating the right argument by
`twoTorsionPoint` scales the Néron–Tate pairing by `f.degree`. -/
theorem isogeny_neronTatePairing_add_twoTorsionPoint_right [AdmissibleAbsValues K]
    (hB : B ≠ 0) {W₂ : WeierstrassCurve.Affine K} (f : Hom (model A B).toAffine W₂)
    [(model A B).IsElliptic] [W₂.IsElliptic] (P Q : (model A B).toAffine.Point) :
    Affine.neronTatePairing W₂ (f.pointMap P) (f.pointMap (Q + twoTorsionPoint A hB)) =
      f.degree * Affine.neronTatePairing (model A B).toAffine P Q := by
  rw [f.neronTatePairing_pointMap, neronTatePairing_add_twoTorsionPoint_right]

/-- If a nonzero morphism `g : W₁ → model A B` maps `P` to `twoTorsionPoint A hB`, then `P`
necessarily has finite additive order, without requiring a Northcott assumption. -/
theorem isogeny_to_montgomery_twoTorsionPoint_isOfFinAddOrder
    {W₁ : WeierstrassCurve.Affine K} (hB : B ≠ 0) {g : Hom W₁ (model A B).toAffine}
    (hg : g ≠ 0) [W₁.IsElliptic] [(model A B).IsElliptic] {P : W₁.Point}
    (hP : g.pointMap P = twoTorsionPoint A hB) :
    IsOfFinAddOrder P := by
  have hd : g.degree ≠ 0 := (Hom.degree_eq_zero_iff g).not.mpr hg
  have hmul : (2 * g.degree) • P = 0 := by
    rw [mul_comm, mul_nsmul, ← g.dual_pointMap_pointMap P, hP, two_nsmul,
      ← g.dual.pointMap_add, twoTorsionPoint_add_self, g.dual.pointMap_zero]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 * g.degree,
    mul_pos two_pos (Nat.pos_of_ne_zero hd), hmul⟩

/-- If a nonzero morphism `g : W₁ → model A B` maps `P` to `twoTorsionPoint A hB`, then `P` is
torsion and has canonical height `0`. -/
theorem isogeny_to_montgomery_twoTorsionPoint_height_zero [AdmissibleAbsValues K]
    {W₁ : WeierstrassCurve.Affine K} (hB : B ≠ 0) {g : Hom W₁ (model A B).toAffine}
    (hg : g ≠ 0) [W₁.IsElliptic] [(model A B).IsElliptic] {P : W₁.Point}
    (hP : g.pointMap P = twoTorsionPoint A hB) :
    IsOfFinAddOrder P ∧ P.canonicalHeight = 0 := by
  have htor := isogeny_to_montgomery_twoTorsionPoint_isOfFinAddOrder hB hg hP
  exact ⟨htor, Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htor⟩

/-- If a nonzero morphism `g : W₁ → model A B` maps `P` to a half-two-torsion point
`.some x y h` with `x ^ 2 = B ^ 2`, then `P` is torsion and has canonical height `0`. -/
theorem isogeny_to_montgomery_halfTwoTorsionPoint_height_zero [AdmissibleAbsValues K]
    {W₁ : WeierstrassCurve.Affine K} (hB : B ≠ 0) {g : Hom W₁ (model A B).toAffine}
    (hg : g ≠ 0) [W₁.IsElliptic] [(model A B).IsElliptic] {P : W₁.Point} {x y : K}
    {h : (model A B).toAffine.Nonsingular x y} (hx : x ^ 2 = B ^ 2)
    (hP : g.pointMap P = .some x y h) :
    IsOfFinAddOrder P ∧ P.canonicalHeight = 0 := by
  have hd : g.degree ≠ 0 := (Hom.degree_eq_zero_iff g).not.mpr hg
  have h4 : 4 • (Affine.Point.some x y h : (model A B).toAffine.Point) = 0 :=
    halfTwoTorsionPoint_four_nsmul_eq_zero hB h hx
  have hmul : (4 * g.degree) • P = 0 := by
    rw [mul_comm, mul_nsmul, ← g.dual_pointMap_pointMap P, hP, ← g.dual.pointMap_nsmul, h4,
      g.dual.pointMap_zero]
  have htor : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4 * g.degree, mul_pos (by norm_num)
      (Nat.pos_of_ne_zero hd), hmul⟩
  exact ⟨htor, Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htor⟩

/-- Parameter symmetry `(A, B) ↦ (-A, -B)` leaves the monic Montgomery model unchanged. -/
theorem montgomeryModel_negParam_eq {R : Type*} [CommRing R] (A B : R) :
    model (-A) (-B) = model A B :=
  (model_eq_model_iff (A := -A) (B := -B)).mpr ⟨by ring, by ring⟩

/-- Compatibility of `twoTorsionPoint` under the parameter symmetry `(A, B) ↦ (-A, -B)` via
`TauCeti.Montgomery.model_eq_model_iff_of_ne_zero`. -/
theorem montgomeryModel_negParam_twoTorsionPoint_eq {R : Type*} [CommRing R] [NoZeroDivisors R]
    {A B : R} (hB : B ≠ 0) :
    cast (congrArg (fun W : WeierstrassCurve R ↦ W.toAffine.Point)
      ((model_eq_model_iff_of_ne_zero (neg_ne_zero.mpr hB) (A := -A) (B := -B)).mpr
        (.inr ⟨(neg_neg A).symm, (neg_neg B).symm⟩)))
      (twoTorsionPoint (-A) (neg_ne_zero.mpr hB)) = twoTorsionPoint A hB := by
  let hEq : model (-A) (-B) = model A B :=
    (model_eq_model_iff_of_ne_zero (neg_ne_zero.mpr hB) (A := -A) (B := -B)).mpr
      (.inr ⟨(neg_neg A).symm, (neg_neg B).symm⟩)
  rw [twoTorsionPoint_def, twoTorsionPoint_def]
  exact point_cast_some hEq _ _

/-- Canonical height of `twoTorsionPoint` is preserved under `(A, B) ↦ (-A, -B)`. -/
theorem montgomeryModel_negParam_twoTorsionPoint_canonicalHeight_eq [AdmissibleAbsValues K]
    (A : K) (hB : B ≠ 0) :
    (twoTorsionPoint (-A) (neg_ne_zero.mpr hB)).canonicalHeight =
      (twoTorsionPoint A hB).canonicalHeight := by
  rw [canonicalHeight_twoTorsionPoint, canonicalHeight_twoTorsionPoint]

omit [DecidableEq K] in
/-- Along any field homomorphism `f : K →+* L`, the image model `model (f A) (f B)` with `B ≠ 0`
admits a nonzero point of exact additive order `2`, obtained via `TauCeti.Montgomery.mapPoint`. -/
theorem montgomeryModel_baseChange_exists_twoTorsion {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (A : K) (hB : B ≠ 0) :
    ∃ Q : (model (f A) (f B)).toAffine.Point, Q ≠ 0 ∧ 2 • Q = 0 ∧ addOrderOf Q = 2 := by
  classical
  refine ⟨mapPoint f f.injective (twoTorsionPoint A hB), ?_, ?_, ?_⟩
  · intro hQ
    rw [← mapPoint_zero (A := A) (B := B) f f.injective] at hQ
    exact twoTorsionPoint_ne_zero A hB (mapPoint_injective f f.injective hQ)
  · rw [two_nsmul, ← mapPoint_add, twoTorsionPoint_add_self, mapPoint_zero]
  · refine addOrderOf_eq_prime ?_ ?_
    · rw [two_nsmul, ← mapPoint_add, twoTorsionPoint_add_self, mapPoint_zero]
    · intro hQ
      rw [← mapPoint_zero (A := A) (B := B) f f.injective] at hQ
      exact twoTorsionPoint_ne_zero A hB (mapPoint_injective f f.injective hQ)

end IsogenyCompatibility

section Witnesses

/-- Internal non-vacuity check over `ℚ`: `model (1 : ℚ) 1` is elliptic, its `twoTorsionPoint` is
nonzero of order `2`, and its pairing and modulo-torsion pairing vanish everywhere. -/
private theorem exists_montgomeryModel_twoTorsion_elliptic_witness :
    ∃ (hE : (model (1 : ℚ) 1).IsElliptic),
      twoTorsionPoint (1 : ℚ) one_ne_zero ≠ 0 ∧
      addOrderOf (twoTorsionPoint (1 : ℚ) one_ne_zero) = 2 ∧
      (∀ Q : (model (1 : ℚ) 1).toAffine.Point,
        @Affine.neronTatePairing ℚ _ (model (1 : ℚ) 1).toAffine _ _ hE
          (twoTorsionPoint (1 : ℚ) one_ne_zero) Q = 0) ∧
      (∀ x : Affine.PointModTorsion (model (1 : ℚ) 1).toAffine,
        @Affine.neronTatePairingModTorsion ℚ _ (model (1 : ℚ) 1).toAffine _ _ hE
          (Submodule.Quotient.mk (twoTorsionPoint (1 : ℚ) one_ne_zero)) x = 0) := by
  have hEll : (model (1 : ℚ) 1).IsElliptic :=
    isElliptic_model_iff_ne_zero.mpr ⟨by norm_num, one_ne_zero, by norm_num⟩
  refine ⟨hEll, twoTorsionPoint_ne_zero 1 one_ne_zero,
    addOrderOf_twoTorsionPoint 1 one_ne_zero, ?_, ?_⟩
  · intro Q
    exact @neronTatePairing_twoTorsionPoint_left ℚ _ _ 1 1 _ one_ne_zero Q hEll
  · intro x
    exact @montgomeryModel_torsionPairing_vanish_left ℚ _ _ 1 1 _ one_ne_zero x hEll

/-- Internal non-vacuity check for a half-two-torsion point over `ℚ`: on `model 7 1`, the point
`(1, 3)` satisfies `x ^ 2 = B ^ 2`, has additive order `4`, canonical height `0`, zero image
in `PointModTorsion`, and vanishes in `neronTatePairingModTorsion`. -/
private theorem exists_montgomeryModel_halfTwoTorsion_witness :
    ∃ (hE : (model (7 : ℚ) 1).IsElliptic)
      (hns : (model (7 : ℚ) 1).toAffine.Nonsingular 1 3),
      addOrderOf (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point) = 4 ∧
      (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point).canonicalHeight = 0 ∧
      (Submodule.Quotient.mk
        (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point) :
          Affine.PointModTorsion (model (7 : ℚ) 1).toAffine) = 0 ∧
      (∀ x : Affine.PointModTorsion (model (7 : ℚ) 1).toAffine,
        @Affine.neronTatePairingModTorsion ℚ _ (model (7 : ℚ) 1).toAffine _ _ hE
          (Submodule.Quotient.mk (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point))
          x = 0) := by
  have hEll : (model (7 : ℚ) 1).IsElliptic :=
    isElliptic_model_iff_ne_zero.mpr ⟨by norm_num, one_ne_zero, by norm_num⟩
  have hns : (model (7 : ℚ) 1).toAffine.Nonsingular 1 3 := by
    rw [montgomeryModel_nonsingular_iff]
    exact ⟨by norm_num, Or.inr (by norm_num)⟩
  have hq : (Submodule.Quotient.mk
      (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point) :
        Affine.PointModTorsion (model (7 : ℚ) 1).toAffine) = 0 :=
    halfTwoTorsionPoint_quotient_mk_eq_zero one_ne_zero hns (by norm_num)
  refine ⟨hEll, hns, halfTwoTorsionPoint_addOrderOf_eq_four one_ne_zero hns (by norm_num),
    halfTwoTorsionPoint_canonicalHeight_eq_zero one_ne_zero hns (by norm_num), hq, fun x ↦ ?_⟩
  rw [hq, map_zero, LinearMap.zero_apply]

/-- Internal helper exercising the doubling endomorphism `Hom.id _ + Hom.id _` on a
Montgomery model at a half-two-torsion point `(x, y)` with `x ^ 2 = B ^ 2`. -/
private theorem exists_montgomeryModel_isogeny_witness_of {A B : ℚ} (hB : B ≠ 0)
    [(model A B).IsElliptic] {x y : ℚ} (hns : (model A B).toAffine.Nonsingular x y)
    (hx : x ^ 2 = B ^ 2) :
    ∃ (g : Hom (model A B).toAffine (model A B).toAffine),
      g ≠ 0 ∧ g.pointMap (.some x y hns) = twoTorsionPoint A hB ∧
      IsOfFinAddOrder (Affine.Point.some x y hns : (model A B).toAffine.Point) ∧
      (Affine.Point.some x y hns : (model A B).toAffine.Point).canonicalHeight = 0 := by
  let g : Hom (model A B).toAffine (model A B).toAffine := Hom.id _ + Hom.id _
  have hmap : g.pointMap (.some x y hns) = twoTorsionPoint A hB := by
    rw [Hom.add_pointMap, Hom.id_pointMap]
    exact (add_self_eq_twoTorsionPoint_iff hB hns).mpr hx
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, Hom.zero_pointMap] at hmap
    exact twoTorsionPoint_ne_zero A hB hmap.symm
  exact ⟨g, hg, hmap,
    isogeny_to_montgomery_twoTorsionPoint_height_zero hB hg hmap⟩

/-- Internal non-vacuity check for a non-trivial isogeny onto a Montgomery model over `ℚ`:
multiplication by `2` on `model 7 1` maps `(1, 3)` to `twoTorsionPoint`. -/
private theorem exists_montgomeryModel_isogeny_witness :
    ∃ (hE : (model (7 : ℚ) 1).IsElliptic)
      (g : Hom (model (7 : ℚ) 1).toAffine (model (7 : ℚ) 1).toAffine)
      (hns : (model (7 : ℚ) 1).toAffine.Nonsingular 1 3),
      @Hom.pointMap ℚ _ _ (model (7 : ℚ) 1).toAffine (model (7 : ℚ) 1).toAffine hE hE
        g (.some 1 3 hns) = twoTorsionPoint (7 : ℚ) one_ne_zero ∧
      (Affine.Point.some 1 3 hns : (model (7 : ℚ) 1).toAffine.Point).canonicalHeight = 0 := by
  have hEll : (model (7 : ℚ) 1).IsElliptic :=
    isElliptic_model_iff_ne_zero.mpr ⟨by norm_num, one_ne_zero, by norm_num⟩
  have hns : (model (7 : ℚ) 1).toAffine.Nonsingular 1 3 := by
    rw [montgomeryModel_nonsingular_iff]
    exact ⟨by norm_num, Or.inr (by norm_num)⟩
  obtain ⟨g, -, hmap, -, hht⟩ :=
    @exists_montgomeryModel_isogeny_witness_of 7 1 one_ne_zero hEll 1 3 hns (by norm_num)
  exact ⟨hEll, g, hns, hmap, hht⟩

/-- Over any nontrivial ring of characteristic `2`, no monic Montgomery model is elliptic. -/
theorem montgomeryModel_not_isElliptic_of_char_two {R : Type*} [CommRing R] [Nontrivial R]
    [CharP R 2] (A B : R) :
    ¬ (model A B).IsElliptic := by
  intro hEll
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hΔ : (model A B).Δ = 0 := by
    rw [model_Δ, show (16 : R) = 2 ^ 4 by norm_num, h2]
    ring
  exact hEll.isUnit.ne_zero hΔ

/-- Degenerate negative witness in characteristic `2`: over `ZMod 2`, no monic Montgomery model
is elliptic because `Δ = 16 B⁶ (A² - 4) = 0`. -/
theorem exists_montgomeryModel_degenerate_charTwo_not_elliptic :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2), ∀ A B : K, ¬ (model A B).IsElliptic :=
  ⟨ZMod 2, inferInstance, inferInstance, fun A B ↦ montgomeryModel_not_isElliptic_of_char_two A B⟩

/-- Degenerate negative witness over `ℚ`: when `B = 0`, `model (1 : ℚ) 0` is not elliptic. -/
theorem exists_montgomeryModel_degenerate_B_zero_not_elliptic :
    ¬ (model (1 : ℚ) 0).IsElliptic := by
  intro hEll
  obtain ⟨-, hB, -⟩ := isElliptic_model_iff_ne_zero.mp hEll
  exact hB rfl

/-- Degenerate negative witness over `ℚ`: when `A² = 4`, `model (2 : ℚ) 1` is singular and not
elliptic. -/
theorem exists_montgomeryModel_degenerate_A_two_not_elliptic :
    ¬ (model (2 : ℚ) 1).IsElliptic := by
  intro hEll
  obtain ⟨-, -, hA⟩ := isElliptic_model_iff_ne_zero.mp hEll
  exact hA (by norm_num)

end Witnesses

end PaperLib.NumberTheory.MordellWeilMontgomeryInterop
