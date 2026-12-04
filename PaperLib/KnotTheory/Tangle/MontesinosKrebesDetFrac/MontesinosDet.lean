/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.OddPretzel
public import PaperLib.KnotTheory.Tangle.RationalTangle.CrossingMove
public import PaperLib.KnotTheory.Tangle.MontesinosKrebesDetFrac.TangleBracket
public import TauCeti.RingTheory.Cyclotomic.Basic

import TauCeti.RingTheory.Cyclotomic.Conjugation

/-!
# Cyclotomic Determinant Fractions, Krebes's Theorem, and Montesinos Link Determinants

This module specializes the diagrammatic 2-tangle calculus of
`PaperLib.KnotTheory.Tangle.MontesinosKrebesDetFrac.TangleBracket` to the primitive eighth root
of unity `ζ₈ = exp(iπ/4)` (where the Kauffman loop value `δ = 0` vanishes) and develops Krebes's
determinant-fraction divisibility obstruction together with the closed-form determinant formula for
Montesinos and pretzel links. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Tangle.zeta8Unit`, `PaperLib.KnotTheory.Tangle.cyc8Conj`,
  `PaperLib.KnotTheory.Tangle.cyc8NormSq`, `PaperLib.KnotTheory.Tangle.zeta8Complex`: the unit
  `ζ₈ ∈ (TauCeti.Cyclotomic 8)ˣ`, conjugation automorphism reusing `StarRing (TauCeti.Cyclotomic 8)`
  via `starRingAut`, coordinate squared norm on `ℤ[ζ₈]`, and complex unit `exp(iπ/4) ∈ ℂˣ`.
* `PaperLib.KnotTheory.Tangle.tangleDetStateVector`,
  `PaperLib.KnotTheory.Tangle.HasDetFraction`: the `ζ₈`-specialized Kauffman state vector and the
  determinant-fraction predicate `(u, v) = ζ₈^m • (q, ζ₈² p)`.
* `PaperLib.KnotTheory.Tangle.horizontalTwist`, `PaperLib.KnotTheory.Tangle.rationalTangle`,
  `PaperLib.KnotTheory.Tangle.ratToCF`, `PaperLib.KnotTheory.Tangle.algebraicTangleTreeToPD`:
  diagrammatic twist tangles, continued-fraction rational tangles, Euclidean expansion, and
  diagrammatic realization of `PaperLib.KnotTheory.AlgebraicTangleTree`.
* `PaperLib.KnotTheory.Tangle.linkDeterminant`,
  `PaperLib.KnotTheory.Tangle.montesinosTangle`, `PaperLib.KnotTheory.Tangle.montesinosLink`,
  `PaperLib.KnotTheory.Tangle.pretzelLink`: exact link determinant, Montesinos tangles/links, and
  pretzel links.

## Main results

* `PaperLib.KnotTheory.Tangle.jonesDelta_zeta8Unit`,
  `PaperLib.KnotTheory.Tangle.cyc8NormSq_zeta8Unit_zpow_mul`,
  `PaperLib.KnotTheory.Tangle.norm_complexEmbedding_zeta8_zpow_mul_intCast`: vanishing loop value at
  `ζ₈`, invariance of `cyc8NormSq` under `ζ₈^m`, and exact complex modulus evaluation.
* `PaperLib.KnotTheory.Tangle.HasDetFraction.hsum`,
  `PaperLib.KnotTheory.Tangle.HasDetFraction.vsum`,
  `PaperLib.KnotTheory.Tangle.HasDetFraction.rot90`,
  `PaperLib.KnotTheory.Tangle.HasDetFraction.mirror`: closure of determinant fractions under tangle
  operations.
* `PaperLib.KnotTheory.Tangle.rtlContinuedFraction_ratToCF`,
  `PaperLib.KnotTheory.Tangle.rationalTangle_sl2zAction_continuedFrac_simp`: compatibility of
  diagrammatic rational tangles with `PaperLib.KnotTheory.rtlContinuedFraction` and the
  `GL_2(ℤ)` action.
* `PaperLib.KnotTheory.Tangle.krebesTheorem_embeddedTangle_gcdDividesDet`,
  `PaperLib.KnotTheory.Tangle.krebesTheorem_hasDetFraction_gcdDividesDet`,
  `PaperLib.KnotTheory.Tangle.krebes_oneThirdSum`: Krebes's gcd-divisibility theorem for embedded
  2-tangles and the `T(1/3) +_h T(1/3)` obstruction example with `gcd = 3`.
* `PaperLib.KnotTheory.Tangle.montesinosLink_numeratorClosure_detFormula`,
  `PaperLib.KnotTheory.Tangle.pretzelLink_detFormula`,
  `PaperLib.KnotTheory.Tangle.oddPretzel_det_pos`,
  `PaperLib.KnotTheory.Tangle.pretzelNeg237_det_eq_one`,
  `PaperLib.KnotTheory.Tangle.pretzel357_oddPretzel_det`: closed-form Montesinos and pretzel
  determinant formulas, positivity for odd pretzel knots, and evaluations for `(-2, 3, 7)` and
  `(3, 5, 7)`.

## References

* D. A. Krebes, *An obstruction to embedding 4-tangles in links*, J. Knot Theory Ramifications
  **8** (1999), no. 3, 321--352.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Chapters 3 and 9, ISBN 0-387-98254-X.
* L. H. Kauffman, *State models and the Jones polynomial*, Topology **26** (1987), no. 3, 395--407.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics **5**,
  Walter de Gruyter, Berlin, 2003, Chapter 12, ISBN 3-11-017005-1.

## Tags

knot theory, 2-tangle, Kauffman bracket, Krebes's theorem, link determinant, Montesinos link,
pretzel knot, cyclotomic integers
-/

public section

open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb
open PaperLib.KnotTheory KnotTheory.BMWTangleJonesRoots

namespace PaperLib.KnotTheory.Tangle

/-! ### Section 1: `TauCeti.Cyclotomic 8` (`ℤ[ζ₈]`) Helpers and Determinant-Fraction States -/

private lemma zeta8_pow_four :
    (TauCeti.Cyclotomic.zeta 8 : TauCeti.Cyclotomic 8) ^ 4 = -1 := by
  decide

/-- Primitive 8th root of unity `ζ₈ = TauCeti.Cyclotomic.zeta 8` as a unit of
`TauCeti.Cyclotomic 8`. -/
def zeta8Unit : (TauCeti.Cyclotomic 8)ˣ :=
  ⟨TauCeti.Cyclotomic.zeta 8, -(TauCeti.Cyclotomic.zeta 8 ^ 3),
    by rw [mul_neg, ← pow_succ', zeta8_pow_four, neg_neg],
    by rw [neg_mul, ← pow_succ, zeta8_pow_four, neg_neg]⟩

/-- Coercion of `zeta8Unit` to `TauCeti.Cyclotomic 8` is `TauCeti.Cyclotomic.zeta 8`. -/
theorem zeta8Unit_val : (zeta8Unit : TauCeti.Cyclotomic 8) = TauCeti.Cyclotomic.zeta 8 := by
  rfl

/-- Coercion of `zeta8Unit⁻¹` to `TauCeti.Cyclotomic 8` is `-(ζ₈^3)`. -/
theorem zeta8Unit_inv_val :
    ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) =
      -(TauCeti.Cyclotomic.zeta 8 ^ 3) := by
  rfl

/-- The primitive 8th root `zeta8Unit` satisfies `ζ₈^4 = -1`. -/
theorem zeta8Unit_pow_four : (zeta8Unit : TauCeti.Cyclotomic 8) ^ 4 = -1 := by
  rw [zeta8Unit_val, zeta8_pow_four]

/-- The Kauffman loop value vanishes at `zeta8Unit`: `δ(ζ₈) = -ζ₈^2 - ζ₈^{-2} = 0`. -/
theorem jonesDelta_zeta8Unit : jonesDelta zeta8Unit = 0 := by
  rw [jonesDelta_def]
  have hinv2 : ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) ^ 2 =
      -((zeta8Unit : TauCeti.Cyclotomic 8) ^ 2) := by
    calc ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) ^ 2
        = ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) ^ 2 *
            (-((zeta8Unit : TauCeti.Cyclotomic 8) ^ 4)) := by
          rw [zeta8Unit_pow_four, neg_neg, mul_one]
      _ = -((((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
            (zeta8Unit : TauCeti.Cyclotomic 8)) ^ 2 *
            (zeta8Unit : TauCeti.Cyclotomic 8) ^ 2) := by ring
      _ = -((zeta8Unit : TauCeti.Cyclotomic 8) ^ 2) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_mul]
  rw [hinv2]
  ring

private lemma zeta8_pow_seven_eq_inv :
    TauCeti.Cyclotomic.zeta 8 ^ (8 - 1) =
      ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) := by
  rw [zeta8Unit_inv_val, show (8 - 1 : ℕ) = 4 + 3 from rfl, pow_add, zeta8_pow_four]
  ring

/-- Complex conjugation automorphism `ζ₈ ↦ ζ₈⁻¹ = -ζ₈^3` on `TauCeti.Cyclotomic 8`,
reusing `TauCeti.Cyclotomic.instStarRing` via Mathlib's `starRingAut`. -/
def cyc8Conj : TauCeti.Cyclotomic 8 ≃+* TauCeti.Cyclotomic 8 :=
  starRingAut

private lemma cyc8Conj_eq_star (x : TauCeti.Cyclotomic 8) : cyc8Conj x = star x := by
  rfl

/-- Characterization of `cyc8Conj` via Horner evaluation at `zeta8Unit⁻¹`. -/
theorem cyc8Conj_evalCoeffs (x : TauCeti.Cyclotomic 8) :
    cyc8Conj x = TauCeti.Cyclotomic.evalCoeffs (Int.castRingHom (TauCeti.Cyclotomic 8))
      ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) x := by
  rw [cyc8Conj_eq_star, TauCeti.Cyclotomic.star_def, zeta8_pow_seven_eq_inv]

/-- Complex conjugation `cyc8Conj` is an involution on `TauCeti.Cyclotomic 8`. -/
@[simp]
theorem cyc8Conj_invol (x : TauCeti.Cyclotomic 8) : cyc8Conj (cyc8Conj x) = x :=
  star_star x

/-- Complex conjugation sends `zeta8Unit` to `zeta8Unit⁻¹`. -/
@[simp]
theorem cyc8Conj_zeta8Unit :
    cyc8Conj (zeta8Unit : TauCeti.Cyclotomic 8) =
      ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) := by
  rw [cyc8Conj_eq_star, zeta8Unit_val, TauCeti.Cyclotomic.star_zeta, zeta8_pow_seven_eq_inv]

/-- Complex conjugation sends `zeta8Unit^m` to `zeta8Unit^{-m}` for every `m : ℤ`. -/
theorem cyc8Conj_zeta8Unit_zpow (m : ℤ) :
    cyc8Conj (((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8)) =
      (((zeta8Unit ^ (-m) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8)) := by
  have hmap : Units.map cyc8Conj.toRingHom.toMonoidHom zeta8Unit = zeta8Unit⁻¹ :=
    Units.ext cyc8Conj_zeta8Unit
  change ((Units.map cyc8Conj.toRingHom.toMonoidHom (zeta8Unit ^ m) :
    (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) = _
  rw [map_zpow, hmap, inv_zpow, ← zpow_neg]

/-- Integral coordinate squared norm `∑ j : Fin 4, (x.coeff j)^2` on `TauCeti.Cyclotomic 8`. -/
def cyc8NormSq (x : TauCeti.Cyclotomic 8) : ℤ :=
  ∑ j : Fin 4, (x.coeff j) ^ 2

/-- Definitional unfolding of `cyc8NormSq`. -/
lemma cyc8NormSq_def (x : TauCeti.Cyclotomic 8) :
    cyc8NormSq x = ∑ j : Fin 4, (x.coeff j) ^ 2 := by
  rfl

/-- `cyc8NormSq` vanishes at `0`. -/
@[simp]
theorem cyc8NormSq_zero : cyc8NormSq 0 = 0 := by
  simp [cyc8NormSq_def, TauCeti.Cyclotomic.coeff_zero]

/-- `cyc8NormSq` is invariant under negation. -/
@[simp]
theorem cyc8NormSq_neg (x : TauCeti.Cyclotomic 8) : cyc8NormSq (-x) = cyc8NormSq x := by
  simp [cyc8NormSq_def, TauCeti.Cyclotomic.coeff_neg]

/-- `cyc8NormSq` is always nonnegative. -/
theorem cyc8NormSq_nonneg (x : TauCeti.Cyclotomic 8) : 0 ≤ cyc8NormSq x := by
  rw [cyc8NormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `cyc8NormSq` on an integer cast equals its square. -/
theorem cyc8NormSq_intCast (k : ℤ) : cyc8NormSq (k : TauCeti.Cyclotomic 8) = k ^ 2 := by
  simp [cyc8NormSq_def, TauCeti.Cyclotomic.coeff_intCast]

/-- `cyc8NormSq` scales quadratically under integer multiplication. -/
theorem cyc8NormSq_mul_intCast (d : ℤ) (x : TauCeti.Cyclotomic 8) :
    cyc8NormSq ((d : TauCeti.Cyclotomic 8) * x) = d ^ 2 * cyc8NormSq x := by
  simp only [cyc8NormSq_def, TauCeti.Cyclotomic.coeff_intCast_mul, mul_pow, ← Finset.mul_sum]

private lemma coeff_zeta8_one {j : ℕ} (hj : j < 4) :
    (TauCeti.Cyclotomic.zeta 8).coeff j = if j = 1 then 1 else 0 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private lemma coeff_zeta8_two {j : ℕ} (hj : j < 4) :
    (TauCeti.Cyclotomic.zeta 8 ^ 2).coeff j = if j = 2 then 1 else 0 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private lemma coeff_zeta8_three {j : ℕ} (hj : j < 4) :
    (TauCeti.Cyclotomic.zeta 8 ^ 3).coeff j = if j = 3 then 1 else 0 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private lemma cyc8_eq_basis_sum (x : TauCeti.Cyclotomic 8) :
    x = (x.coeff 0 : TauCeti.Cyclotomic 8) +
      (x.coeff 1 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 +
      (x.coeff 2 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 2 +
      (x.coeff 3 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 3 := by
  apply TauCeti.Cyclotomic.ext
  intro j
  simp only [TauCeti.Cyclotomic.coeff_add, TauCeti.Cyclotomic.coeff_intCast,
    TauCeti.Cyclotomic.coeff_intCast_mul, coeff_zeta8_one j.isLt,
    coeff_zeta8_two j.isLt, coeff_zeta8_three j.isLt]
  fin_cases j <;> simp

private lemma zeta8_mul_eq_basis_sum (x : TauCeti.Cyclotomic 8) :
    TauCeti.Cyclotomic.zeta 8 * x =
      -(x.coeff 3 : TauCeti.Cyclotomic 8) +
      (x.coeff 0 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 +
      (x.coeff 1 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 2 +
      (x.coeff 2 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 3 := by
  conv_lhs => rw [cyc8_eq_basis_sum x]
  calc TauCeti.Cyclotomic.zeta 8 *
          ((x.coeff 0 : TauCeti.Cyclotomic 8) +
           (x.coeff 1 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 +
           (x.coeff 2 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 2 +
           (x.coeff 3 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 3)
      = (x.coeff 3 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 4 +
          (x.coeff 0 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 +
          (x.coeff 1 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 2 +
          (x.coeff 2 : TauCeti.Cyclotomic 8) * TauCeti.Cyclotomic.zeta 8 ^ 3 := by ring
    _ = _ := by rw [zeta8_pow_four]; ring

/-- Multiplication by `zeta8Unit` preserves `cyc8NormSq`. -/
theorem cyc8NormSq_zeta8Unit_mul (x : TauCeti.Cyclotomic 8) :
    cyc8NormSq ((zeta8Unit : TauCeti.Cyclotomic 8) * x) = cyc8NormSq x := by
  rw [cyc8NormSq_def, cyc8NormSq_def, zeta8Unit_val, zeta8_mul_eq_basis_sum x,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [TauCeti.Cyclotomic.coeff_add, TauCeti.Cyclotomic.coeff_neg,
    TauCeti.Cyclotomic.coeff_intCast, TauCeti.Cyclotomic.coeff_intCast_mul,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  simp (disch := decide) only [coeff_zeta8_one, coeff_zeta8_two, coeff_zeta8_three]
  norm_num
  ring

/-- Multiplication by `zeta8Unit⁻¹` preserves `cyc8NormSq`. -/
theorem cyc8NormSq_zeta8Unit_inv_mul (x : TauCeti.Cyclotomic 8) :
    cyc8NormSq (((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) * x) =
      cyc8NormSq x := by
  have h := cyc8NormSq_zeta8Unit_mul
    (((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) * x)
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h
  exact h.symm

/-- Multiplication by any integer power `zeta8Unit^m` preserves `cyc8NormSq`. -/
theorem cyc8NormSq_zeta8Unit_zpow_mul (m : ℤ) (x : TauCeti.Cyclotomic 8) :
    cyc8NormSq (((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) * x) =
      cyc8NormSq x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add, Units.val_mul, mul_assoc, ih, zpow_one, cyc8NormSq_zeta8Unit_mul]
  | pred n ih =>
    rw [zpow_sub, Units.val_mul, mul_assoc, ih, zpow_one, cyc8NormSq_zeta8Unit_inv_mul]

/-- The primitive 8th root of unity `exp(iπ/4)` as a unit of `ℂ`, built from
`TauCeti.Cyclotomic.complexRoot 8`. -/
noncomputable def zeta8Complex : ℂˣ :=
  Units.mk0 (TauCeti.Cyclotomic.complexRoot 8)
    (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot.ne_zero (by decide))

/-- Coercion of `zeta8Complex` to `ℂ` equals `TauCeti.Cyclotomic.complexRoot 8`. -/
theorem zeta8Complex_val : (zeta8Complex : ℂ) = TauCeti.Cyclotomic.complexRoot 8 := by
  rfl

/-- `TauCeti.Cyclotomic.complexEmbedding` maps `zeta8Unit` to `zeta8Complex`. -/
theorem complexEmbedding_zeta8Unit :
    TauCeti.Cyclotomic.complexEmbedding (zeta8Unit : TauCeti.Cyclotomic 8) =
      (zeta8Complex : ℂ) := by
  rw [zeta8Unit_val, zeta8Complex_val, TauCeti.Cyclotomic.complexEmbedding_zeta]

/-- Complex modulus of `TauCeti.Cyclotomic.complexEmbedding (ζ₈^m * k)` equals `|k|`. -/
theorem norm_complexEmbedding_zeta8_zpow_mul_intCast (m k : ℤ) :
    ‖TauCeti.Cyclotomic.complexEmbedding
        (((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
          (k : TauCeti.Cyclotomic 8))‖ = (k.natAbs : ℝ) := by
  have hnorm1 : ‖(zeta8Complex : ℂ)‖ = 1 :=
    TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot.norm'_eq_one (by decide)
  have hmap : Units.map (TauCeti.Cyclotomic.complexEmbedding (e := 8)).toMonoidHom zeta8Unit =
      zeta8Complex := Units.ext complexEmbedding_zeta8Unit
  have hz : TauCeti.Cyclotomic.complexEmbedding
      (((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8)) =
      ((zeta8Complex ^ m : ℂˣ) : ℂ) := by
    change ((Units.map (TauCeti.Cyclotomic.complexEmbedding (e := 8)).toMonoidHom
      (zeta8Unit ^ m) : ℂˣ) : ℂ) = _
    rw [map_zpow, hmap]
  rw [map_mul, hz, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast, Units.val_zpow_eq_zpow_val, norm_zpow, hnorm1,
    one_zpow, one_mul]

/-- The specialized Kauffman state vector of a 2-tangle at `ζ₈` (where `δ = 0`). -/
def tangleDetStateVector {n : ℕ} (T : TanglePD n) :
    TauCeti.Cyclotomic 8 × TauCeti.Cyclotomic 8 :=
  tangleStateVector T zeta8Unit

/-- Definitional unfolding of `tangleDetStateVector`. -/
lemma tangleDetStateVector_def {n : ℕ} (T : TanglePD n) :
    tangleDetStateVector T = tangleStateVector T zeta8Unit := by
  rfl

/-- Horizontal tangle sum rule for `tangleDetStateVector` at `ζ₈` (`δ = 0`). -/
theorem tangleDetStateVector_hsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) :
    tangleDetStateVector (T₁.hsum T₂) =
      ((tangleDetStateVector T₁).1 * (tangleDetStateVector T₂).1,
       (tangleDetStateVector T₁).1 * (tangleDetStateVector T₂).2 +
         (tangleDetStateVector T₁).2 * (tangleDetStateVector T₂).1) := by
  rw [tangleDetStateVector, tangleStateVector_hsum h₁ h₂, jonesDelta_zeta8Unit]
  simp [tangleDetStateVector]

/-- Vertical tangle sum rule for `tangleDetStateVector` at `ζ₈` (`δ = 0`). -/
theorem tangleDetStateVector_vsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) :
    tangleDetStateVector (T₁.vsum T₂) =
      ((tangleDetStateVector T₁).1 * (tangleDetStateVector T₂).2 +
         (tangleDetStateVector T₁).2 * (tangleDetStateVector T₂).1,
       (tangleDetStateVector T₁).2 * (tangleDetStateVector T₂).2) := by
  rw [tangleDetStateVector, tangleStateVector_vsum h₁ h₂, jonesDelta_zeta8Unit]
  simp [tangleDetStateVector]

/-- 90-degree rotation swaps the two components of `tangleDetStateVector`. -/
theorem tangleDetStateVector_rot90 {n : ℕ} (T : TanglePD n) :
    tangleDetStateVector T.rot90 = ((tangleDetStateVector T).2, (tangleDetStateVector T).1) :=
  tangleStateVector_rot90 T zeta8Unit

/-- Mirroring conjugates both components of `tangleDetStateVector`. -/
theorem tangleDetStateVector_mirror {n : ℕ} (T : TanglePD n) :
    tangleDetStateVector T.mirror =
      (cyc8Conj (tangleDetStateVector T).1, cyc8Conj (tangleDetStateVector T).2) := by
  have hmap : Units.map cyc8Conj.toRingHom.toMonoidHom zeta8Unit = zeta8Unit⁻¹ :=
    Units.ext cyc8Conj_zeta8Unit
  rw [tangleDetStateVector, tangleStateVector_mirror, ← hmap]
  exact (map_tangleStateVector cyc8Conj.toRingHom T zeta8Unit).symm

/-- Predicate asserting that `T` is planar and its `ζ₈`-state vector has normalized integer
fraction coordinates `(q, p)`: `(u, v) = ζ₈^m • (q, ζ₈² p)` (representing slope `p / q`). -/
def HasDetFraction {n : ℕ} (T : TanglePD n) (q p : ℤ) : Prop :=
  T.IsPlanar ∧ ∃ m : ℤ,
    (tangleDetStateVector T).1 =
      ((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
        (q : TauCeti.Cyclotomic 8) ∧
    (tangleDetStateVector T).2 =
      ((zeta8Unit ^ (m + 2) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
        (p : TauCeti.Cyclotomic 8)

/-- Unfolding characterization of `HasDetFraction`. -/
lemma hasDetFraction_iff {n : ℕ} (T : TanglePD n) (q p : ℤ) :
    HasDetFraction T q p ↔
      T.IsPlanar ∧ ∃ m : ℤ,
        (tangleDetStateVector T).1 =
          ((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
            (q : TauCeti.Cyclotomic 8) ∧
        (tangleDetStateVector T).2 =
          ((zeta8Unit ^ (m + 2) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
            (p : TauCeti.Cyclotomic 8) :=
  Iff.rfl

/-- The `0`-tangle represents fraction `0 / 1`. -/
theorem hasDetFraction_zeroTangle : HasDetFraction zeroTangle 1 0 :=
  ⟨isPlanar_zeroTangle, 0, by simp [tangleDetStateVector]⟩

/-- The `∞`-tangle represents fraction `1 / 0`. -/
theorem hasDetFraction_inftyTangle : HasDetFraction inftyTangle 0 1 :=
  ⟨isPlanar_inftyTangle, -2, by simp [tangleDetStateVector]⟩

/-- The positive single-crossing twist tangle represents fraction `1 / 1`. -/
theorem hasDetFraction_posTwistTangle : HasDetFraction posTwistTangle 1 1 :=
  ⟨isPlanar_posTwistTangle, -1, by
    simp [tangleDetStateVector, show (-1 : ℤ) + 2 = 1 by omega]⟩

/-- The negative single-crossing twist tangle represents fraction `-1 / 1`. -/
theorem hasDetFraction_negTwistTangle : HasDetFraction negTwistTangle 1 (-1) :=
  ⟨isPlanar_negTwistTangle, 1, ⟨by simp [tangleDetStateVector], by
    have h3 :
        ((zeta8Unit ^ (1 + 2 : ℤ) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
          (-1 : TauCeti.Cyclotomic 8) =
          ((zeta8Unit⁻¹ : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) := by
      rw [show (1 + 2 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
        zeta8Unit_val, zeta8Unit_inv_val]
      ring
    simpa [tangleDetStateVector] using h3.symm⟩⟩

private lemma zeta8Unit_zpow_add_four (k : ℤ) :
    ((zeta8Unit ^ (k + 4) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) =
      -((zeta8Unit ^ k : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) := by
  rw [zpow_add, Units.val_mul, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast,
    Units.val_pow_eq_pow_val, zeta8Unit_pow_four]
  ring

/-- Simultaneously negating `(q, p)` preserves `HasDetFraction`. -/
theorem HasDetFraction.neg {n : ℕ} {T : TanglePD n} {q p : ℤ} (h : HasDetFraction T q p) :
    HasDetFraction T (-q) (-p) := by
  rcases h with ⟨hp, m, hu, hv⟩
  refine ⟨hp, m + 4, ?_, ?_⟩
  · rw [hu, zeta8Unit_zpow_add_four m, Int.cast_neg]
    ring
  · rw [hv, show m + 4 + 2 = (m + 2) + 4 by omega, zeta8Unit_zpow_add_four (m + 2),
      Int.cast_neg]
    ring

/-- Horizontal tangle sum adds determinant fractions: `p₁/q₁ + p₂/q₂`. -/
theorem HasDetFraction.hsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂} {q₁ p₁ q₂ p₂ : ℤ}
    (h₁ : HasDetFraction T₁ q₁ p₁) (h₂ : HasDetFraction T₂ q₂ p₂) :
    HasDetFraction (T₁.hsum T₂) (q₁ * q₂) (p₁ * q₂ + q₁ * p₂) := by
  rcases h₁ with ⟨hp₁, m₁, hu₁, hv₁⟩
  rcases h₂ with ⟨hp₂, m₂, hu₂, hv₂⟩
  refine ⟨hp₁.hsum hp₂, m₁ + m₂, ?_, ?_⟩
  · rw [tangleDetStateVector_hsum hp₁ hp₂, hu₁, hu₂, zpow_add, Units.val_mul, Int.cast_mul]
    ring
  · rw [tangleDetStateVector_hsum hp₁ hp₂, hu₁, hv₁, hu₂, hv₂, zpow_add, zpow_add, zpow_add,
      zpow_add, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
    push_cast
    ring

/-- 90-degree rotation maps determinant fraction `p/q` to `-q/p`. -/
theorem HasDetFraction.rot90 {n : ℕ} {T : TanglePD n} {q p : ℤ} (h : HasDetFraction T q p) :
    HasDetFraction T.rot90 p (-q) := by
  rcases h with ⟨hp, m, hu, hv⟩
  refine ⟨hp.rot90, m + 2, by rw [tangleDetStateVector_rot90, hv], ?_⟩
  rw [tangleDetStateVector_rot90, hu, show m + 2 + 2 = m + 4 by omega,
    zeta8Unit_zpow_add_four m, Int.cast_neg]
  ring

/-- Mirroring negates determinant fraction `p/q` to `-p/q`. -/
theorem HasDetFraction.mirror {n : ℕ} {T : TanglePD n} {q p : ℤ} (h : HasDetFraction T q p) :
    HasDetFraction T.mirror q (-p) := by
  rcases h with ⟨hp, m, hu, hv⟩
  refine ⟨hp.mirror, -m, by
      rw [tangleDetStateVector_mirror, hu, map_mul, cyc8Conj_zeta8Unit_zpow, map_intCast], ?_⟩
  rw [tangleDetStateVector_mirror, hv, map_mul, cyc8Conj_zeta8Unit_zpow, map_intCast,
    show -m + 2 = -(m + 2) + 4 by omega, zeta8Unit_zpow_add_four (-(m + 2)), Int.cast_neg]
  ring

/-- Vertical tangle sum combines determinant fractions harmonically: `(p₁ p₂) / (q₁ p₂ + p₁ q₂)`. -/
theorem HasDetFraction.vsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂} {q₁ p₁ q₂ p₂ : ℤ}
    (h₁ : HasDetFraction T₁ q₁ p₁) (h₂ : HasDetFraction T₂ q₂ p₂) :
    HasDetFraction (T₁.vsum T₂) (q₁ * p₂ + p₁ * q₂) (p₁ * p₂) := by
  simpa [TanglePD.vsum_def, add_comm, mul_comm] using ((h₁.rot90.hsum h₂.rot90).rot90).neg

/-! ### Section 2: Rational Tangles and `SL_2(ℤ)` / `GL_2(ℤ)` Continued-Fraction Action -/

private def posTwists : ℕ → Σ n, TanglePD n
  | 0 => ⟨0, zeroTangle⟩
  | k + 1 => ⟨_, (posTwists k).2.hsum posTwistTangle⟩

private def negTwists : ℕ → Σ n, TanglePD n
  | 0 => ⟨0, zeroTangle⟩
  | k + 1 => ⟨_, (negTwists k).2.hsum negTwistTangle⟩

/-- Horizontal twist tangle `[a]` with `|a|` crossings and slope `a / 1`. -/
def horizontalTwist (a : ℤ) : Σ n, TanglePD n :=
  match a with
  | .ofNat n => posTwists n
  | .negSucc k => negTwists (k + 1)

/-- The zero horizontal twist tangle is `zeroTangle`. -/
@[simp]
theorem horizontalTwist_zero : horizontalTwist 0 = ⟨0, zeroTangle⟩ := by
  rfl

/-- The horizontal twist tangle `[a]` has determinant fraction `a / 1`. -/
theorem hasDetFraction_horizontalTwist (a : ℤ) : HasDetFraction (horizontalTwist a).2 1 a := by
  have hpos : ∀ n : ℕ, HasDetFraction (posTwists n).2 1 (n : ℤ) := fun n ↦ by
    induction n with
    | zero => exact hasDetFraction_zeroTangle
    | succ k ih => simpa [posTwists, Nat.cast_add] using ih.hsum hasDetFraction_posTwistTangle
  have hneg : ∀ n : ℕ, HasDetFraction (negTwists n).2 1 (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact hasDetFraction_zeroTangle
    | succ k ih =>
      have h := ih.hsum hasDetFraction_negTwistTangle
      rw [show (1 : ℤ) * 1 = 1 from rfl,
        show -(k : ℤ) * 1 + 1 * (-1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      exact h
  cases a with
  | ofNat n => exact hpos n
  | negSucc k =>
    change HasDetFraction (negTwists (k + 1)).2 1 (Int.negSucc k)
    rw [Int.negSucc_eq]
    exact hneg (k + 1)

/-- Diagrammatic rational tangle associated to a continued-fraction list `L : List ℤ`, matching
`PaperLib.KnotTheory.rtlContinuedFraction L`. -/
def rationalTangle (L : List ℤ) : Σ n, TanglePD n :=
  L.foldl (fun acc a ↦ ⟨_, (horizontalTwist a).2.hsum acc.2.rot90.mirror⟩) ⟨0, inftyTangle⟩

/-- Empty continued-fraction list gives the `∞`-tangle. -/
@[simp]
theorem rationalTangle_nil : rationalTangle [] = ⟨0, inftyTangle⟩ := by
  rfl

/-- Appending a single twist term `a` to a rational tangle continued-fraction list. -/
theorem rationalTangle_append_singleton (L : List ℤ) (a : ℤ) :
    rationalTangle (L ++ [a]) =
      ⟨_, (horizontalTwist a).2.hsum (rationalTangle L).2.rot90.mirror⟩ := by
  simp [rationalTangle, List.foldl_append]

/-- Euclidean continued-fraction expansion `ratToCF p q` satisfying
`rtlContinuedFraction (ratToCF p q) = homogeneousSlope p q`. -/
def ratToCF (p q : ℤ) : List ℤ :=
  if _hq : q = 0 then []
  else ratToCF q (p % q) ++ [p / q]
termination_by q.natAbs
decreasing_by
  have hlt := Int.emod_lt p _hq
  have hnn := Int.emod_nonneg p _hq
  omega

/-- The Euclidean continued-fraction expansion of `(p, 0)` is empty. -/
@[simp]
theorem ratToCF_zero_right (p : ℤ) : ratToCF p 0 = [] := by
  rw [ratToCF]
  simp

/-- Recursive Euclidean continued-fraction step for `q ≠ 0`. -/
theorem ratToCF_of_ne_zero {p q : ℤ} (hq : q ≠ 0) :
    ratToCF p q = ratToCF q (p % q) ++ [p / q] := by
  rw [ratToCF]
  simp [hq]

/-- Correctness of the Euclidean continued-fraction expansion `ratToCF`. -/
theorem rtlContinuedFraction_ratToCF (p q : ℤ) :
    rtlContinuedFraction (ratToCF p q) = homogeneousSlope p q := by
  unfold ratToCF
  split_ifs with hq
  · subst hq
    simp [rtlContinuedFraction_nil, homogeneousSlope_zero_right]
  · rw [rtlContinuedFraction_append_singleton, rtlContinuedFraction_ratToCF q (p % q), cfStep_def]
    by_cases hr : p % q = 0
    · -- Step 1: Exact division terminates the continued fraction cleanly.
      rw [hr, homogeneousSlope_zero_right, slopeInv_top, add_zero, homogeneousSlope_of_ne_zero hq]
      have hdiv : (p / q) * q = p := by
        have := Int.mul_ediv_add_emod p q
        linarith
      congr 1
      have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
      field_simp [hq0]
      exact_mod_cast hdiv
    · -- Step 2: Combine `p / q + (q / (p % q))⁻¹` using Euclidean division.
      rw [homogeneousSlope_of_ne_zero hr,
        slopeInv_coe_of_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr hq) (Int.cast_ne_zero.mpr hr)),
        homogeneousSlope_of_ne_zero hq, ← WithTop.coe_add]
      congr 1
      have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have heq : (p / q : ℤ) * q + p % q = p := by
        have := Int.mul_ediv_add_emod p q
        linarith
      rw [inv_div, ← mul_div_cancel_right₀ ((p / q : ℤ) : ℚ) hq0, ← add_div]
      congr 1
      exact_mod_cast heq
termination_by q.natAbs
decreasing_by
  have hlt := Int.emod_lt p hq
  have hnn := Int.emod_nonneg p hq
  omega

/-- Diagrammatic realization of any `PaperLib.KnotTheory.AlgebraicTangleTree` as a planar
`TanglePD`. -/
def algebraicTangleTreeToPD : AlgebraicTangleTree → Σ n, TanglePD n
  | .rational α => rationalTangle (ratToCF (slopeNum α) (slopeDen α))
  | .hsum T₁ T₂ => ⟨_, (algebraicTangleTreeToPD T₁).2.hsum (algebraicTangleTreeToPD T₂).2⟩
  | .vsum T₁ T₂ => ⟨_, (algebraicTangleTreeToPD T₁).2.vsum (algebraicTangleTreeToPD T₂).2⟩
  | .mirror T => ⟨_, (algebraicTangleTreeToPD T).2.mirror⟩
  | .diagRefl T => ⟨_, (algebraicTangleTreeToPD T).2.rot90.mirror⟩
  | .flipH T => algebraicTangleTreeToPD T
  | .flipV T => algebraicTangleTreeToPD T

/-- Evaluation of `algebraicTangleTreeToPD` on a rational tangle leaf. -/
@[simp]
theorem algebraicTangleTreeToPD_rational (α : WithTop ℚ) :
    algebraicTangleTreeToPD (.rational α) =
      rationalTangle (ratToCF (slopeNum α) (slopeDen α)) := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a horizontal tangle sum. -/
@[simp]
theorem algebraicTangleTreeToPD_hsum (T₁ T₂ : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.hsum T₁ T₂) =
      ⟨_, (algebraicTangleTreeToPD T₁).2.hsum (algebraicTangleTreeToPD T₂).2⟩ := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a vertical tangle sum. -/
@[simp]
theorem algebraicTangleTreeToPD_vsum (T₁ T₂ : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.vsum T₁ T₂) =
      ⟨_, (algebraicTangleTreeToPD T₁).2.vsum (algebraicTangleTreeToPD T₂).2⟩ := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a mirrored tangle. -/
@[simp]
theorem algebraicTangleTreeToPD_mirror (T : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.mirror T) = ⟨_, (algebraicTangleTreeToPD T).2.mirror⟩ := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a diagonal reflection. -/
@[simp]
theorem algebraicTangleTreeToPD_diagRefl (T : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.diagRefl T) = ⟨_, (algebraicTangleTreeToPD T).2.rot90.mirror⟩ := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a horizontal flip. -/
@[simp]
theorem algebraicTangleTreeToPD_flipH (T : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.flipH T) = algebraicTangleTreeToPD T := by
  rfl

/-- Evaluation of `algebraicTangleTreeToPD` on a vertical flip. -/
@[simp]
theorem algebraicTangleTreeToPD_flipV (T : AlgebraicTangleTree) :
    algebraicTangleTreeToPD (.flipV T) = algebraicTangleTreeToPD T := by
  rfl

/-- Coprime pairs with the same projective slope represent the same `HasDetFraction`. -/
theorem hasDetFraction_of_homogeneousSlope_eq {n : ℕ} {T : TanglePD n} {q p q' p' : ℤ}
    (h : HasDetFraction T q p) (h1 : Int.gcd p q = 1) (h2 : Int.gcd p' q' = 1)
    (heq : homogeneousSlope p q = homogeneousSlope p' q') :
    HasDetFraction T q' p' := by
  rcases (homogeneousSlope_eq_iff h1 h2).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · simpa using h.neg

/-- Every rational tangle `rationalTangle L` has determinant fraction given by the reduced
denominator and numerator of `rtlContinuedFraction L`. -/
theorem hasDetFraction_rationalTangle (L : List ℤ) :
    HasDetFraction (rationalTangle L).2
      (slopeDen (rtlContinuedFraction L) : ℤ) (slopeNum (rtlContinuedFraction L)) := by
  induction L using List.reverseRecOn with
  | nil =>
    change HasDetFraction inftyTangle _ _
    simpa [rtlContinuedFraction_nil, slopeDen_top, slopeNum_top] using hasDetFraction_inftyTangle
  | append_singleton L a ih =>
    rw [rationalTangle_append_singleton, rtlContinuedFraction_append_singleton]
    have hsim : HasDetFraction ((horizontalTwist a).2.hsum (rationalTangle L).2.rot90.mirror)
        (slopeNum (rtlContinuedFraction L))
        (a * slopeNum (rtlContinuedFraction L) + (slopeDen (rtlContinuedFraction L) : ℤ)) := by
      simpa [one_mul, mul_one,
        neg_neg] using (hasDetFraction_horizontalTwist a).hsum ih.rot90.mirror
    have hgcd1 : Int.gcd
        (a * slopeNum (rtlContinuedFraction L) + (slopeDen (rtlContinuedFraction L) : ℤ))
        (slopeNum (rtlContinuedFraction L)) = 1 := by
      rw [Int.gcd_comm, mul_comm a, Int.gcd_mul_left_add_right]
      exact gcd_slopeNum_slopeDen (rtlContinuedFraction L)
    have hslope : homogeneousSlope
        (a * slopeNum (rtlContinuedFraction L) + (slopeDen (rtlContinuedFraction L) : ℤ))
        (slopeNum (rtlContinuedFraction L)) = cfStep a (rtlContinuedFraction L) := by
      rw [← cfElemMatrix_smul, gl2_smul_def]
      simp [cfElemMatrix_val]
    exact hasDetFraction_of_homogeneousSlope_eq hsim hgcd1 (gcd_slopeNum_slopeDen _)
      (hslope.trans (homogeneousSlope_slopeNum_slopeDen _).symm)

/-- Every algebraic tangle tree realizes as a planar-state `TanglePD`. -/
theorem isPlanar_algebraicTangleTreeToPD (T : AlgebraicTangleTree) :
    (algebraicTangleTreeToPD T).2.IsPlanar := by
  induction T with
  | rational _ => exact (hasDetFraction_rationalTangle _).1
  | hsum _ _ ih₁ ih₂ => exact ih₁.hsum ih₂
  | vsum _ _ ih₁ ih₂ => exact ih₁.vsum ih₂
  | mirror _ ih => exact ih.mirror
  | diagRefl _ ih => exact ih.rot90.mirror
  | flipH _ ih => exact ih
  | flipV _ ih => exact ih

/-- Master compatibility theorem relating diagrammatic rational tangles, their
`TauCeti.Cyclotomic 8` determinant state vectors, `PaperLib.KnotTheory.rtlContinuedFraction`,
`PaperLib.KnotTheory.cfElemMatrix`, `PaperLib.KnotTheory.cfConvergentMatrix`,
`PaperLib.KnotTheory.gl2SlopeAction`, horizontal sum (`p₁/q₁ + p₂/q₂`), mirror (`-p/q`), and
90-degree rotation (`-q/p`). -/
theorem rationalTangle_sl2zAction_continuedFrac_simp (L L₁ L₂ : List ℤ) (a : ℤ) :
    HasDetFraction (rationalTangle L).2
        (slopeDen (rtlContinuedFraction L) : ℤ) (slopeNum (rtlContinuedFraction L)) ∧
      homogeneousSlope (slopeNum (rtlContinuedFraction L)) (slopeDen (rtlContinuedFraction L)) =
        gl2SlopeAction (cfConvergentMatrix L) ⊤ ∧
      HasDetFraction (rationalTangle (L ++ [a])).2
        (slopeDen (cfElemMatrix a • rtlContinuedFraction L) : ℤ)
        (slopeNum (cfElemMatrix a • rtlContinuedFraction L)) ∧
      HasDetFraction ((rationalTangle L₁).2.hsum (rationalTangle L₂).2)
        ((slopeDen (rtlContinuedFraction L₁) : ℤ) * (slopeDen (rtlContinuedFraction L₂) : ℤ))
        (slopeNum (rtlContinuedFraction L₁) * (slopeDen (rtlContinuedFraction L₂) : ℤ) +
          (slopeDen (rtlContinuedFraction L₁) : ℤ) * slopeNum (rtlContinuedFraction L₂)) ∧
      HasDetFraction (rationalTangle L).2.mirror
        (slopeDen (rtlContinuedFraction L) : ℤ) (-slopeNum (rtlContinuedFraction L)) ∧
      HasDetFraction (rationalTangle L).2.rot90
        (slopeNum (rtlContinuedFraction L)) (-(slopeDen (rtlContinuedFraction L) : ℤ)) := by
  refine ⟨hasDetFraction_rationalTangle L, ?_, ?_, ?_, ?_, ?_⟩
  · rw [homogeneousSlope_slopeNum_slopeDen, gl2SlopeAction_apply, rtlContinuedFraction_eq_smul_top]
  · rw [cfElemMatrix_smul, ← rtlContinuedFraction_append_singleton]
    exact hasDetFraction_rationalTangle (L ++ [a])
  · exact (hasDetFraction_rationalTangle L₁).hsum (hasDetFraction_rationalTangle L₂)
  · exact (hasDetFraction_rationalTangle L).mirror
  · exact (hasDetFraction_rationalTangle L).rot90

/-! ### Section 3: Link Determinant and Krebes's Divisibility Theorem -/

/-- The link determinant `det(D)` of a planar diagram `D : PDCode n`, computed from the
cyclotomic squared norm of its Kauffman bracket at `ζ₈ = exp(iπ/4)`. -/
noncomputable def linkDeterminant {n : ℕ} (D : PDCode n) : ℕ :=
  Nat.sqrt (cyc8NormSq (D.kauffmanBracket zeta8Unit)).toNat

/-- Definitional unfolding of `linkDeterminant`. -/
lemma linkDeterminant_def {n : ℕ} (D : PDCode n) :
    linkDeterminant D = Nat.sqrt (cyc8NormSq (D.kauffmanBracket zeta8Unit)).toNat := by
  rfl

private lemma map_kauffmanBracket {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (D : PDCode n) (a : Rˣ) :
    f (D.kauffmanBracket a) = D.kauffmanBracket (Units.map f.toMonoidHom a) := by
  have hwt : ∀ s : Fin n → Bool,
      f (stateWeight s a : R) = ((stateWeight s (Units.map f.toMonoidHom a) : Sˣ) : S) :=
    fun s ↦ by
      change ((Units.map f.toMonoidHom (stateWeight s a) : Sˣ) : S) = _
      congr 1
      simp only [stateWeight_def, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by cases s i <;> simp
  simp only [PDCode.kauffmanBracket_def, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hwt, jonesDelta_def, jonesDelta_def, map_neg, map_add, map_pow, map_pow]
  rfl

/-- When `⟨D⟩(ζ₈) = ζ₈^m · k`, `det(D) = |k|`, `det(D)² = cyc8NormSq(⟨D⟩(ζ₈))`, and
`‖⟨D⟩(exp(iπ/4))‖ = det(D)`. -/
theorem linkDeterminant_of_zeta8_zpow_mul {n : ℕ} {D : PDCode n} {m k : ℤ}
    (h : D.kauffmanBracket zeta8Unit =
      ((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
        (k : TauCeti.Cyclotomic 8)) :
    linkDeterminant D = k.natAbs ∧
      (linkDeterminant D : ℤ) ^ 2 = cyc8NormSq (D.kauffmanBracket zeta8Unit) ∧
      ‖D.kauffmanBracket zeta8Complex‖ = (linkDeterminant D : ℝ) := by
  -- Step 1: Compute `cyc8NormSq` and extract `linkDeterminant D = |k|`.
  have hns : cyc8NormSq (D.kauffmanBracket zeta8Unit) = k ^ 2 := by
    rw [h, cyc8NormSq_zeta8Unit_zpow_mul, cyc8NormSq_intCast]
  have hdet : linkDeterminant D = k.natAbs := by
    rw [linkDeterminant, hns, show (k ^ 2).toNat = k.natAbs * k.natAbs by
      rw [← sq, ← Int.natAbs_sq, ← Nat.cast_pow, Int.toNat_natCast], Nat.sqrt_eq]
  have hsq : (linkDeterminant D : ℤ) ^ 2 = cyc8NormSq (D.kauffmanBracket zeta8Unit) := by
    rw [hdet, hns, Int.natAbs_sq]
  -- Step 2: Transport the evaluation to `ℂ` via `TauCeti.Cyclotomic.complexEmbedding`.
  have hmap : Units.map (TauCeti.Cyclotomic.complexEmbedding (e := 8)).toMonoidHom zeta8Unit =
      zeta8Complex := Units.ext complexEmbedding_zeta8Unit
  have hnorm : ‖D.kauffmanBracket zeta8Complex‖ = (linkDeterminant D : ℝ) := by
    rw [← hmap, ← map_kauffmanBracket, h, norm_complexEmbedding_zeta8_zpow_mul_intCast, hdet]
  exact ⟨hdet, hsq, hnorm⟩

/-- Integer divisibility of `⟨D⟩(ζ₈)` in `TauCeti.Cyclotomic 8` descends to divisibility of
`linkDeterminant D`. -/
theorem dvd_linkDeterminant_of_dvd_kauffmanBracket {n : ℕ} {D : PDCode n} {d : ℤ}
    (hdvd : (d : TauCeti.Cyclotomic 8) ∣ D.kauffmanBracket zeta8Unit)
    (hsq : (linkDeterminant D : ℤ) ^ 2 = cyc8NormSq (D.kauffmanBracket zeta8Unit)) :
    d ∣ (linkDeterminant D : ℤ) := by
  rcases hdvd with ⟨z, hz⟩
  have hns : (linkDeterminant D : ℤ) ^ 2 = d ^ 2 * cyc8NormSq z := by
    rw [hsq, hz, cyc8NormSq_mul_intCast]
  have hdvd2 : (d.natAbs : ℕ) ^ 2 ∣ linkDeterminant D ^ 2 := by
    refine ⟨(cyc8NormSq z).toNat, ?_⟩
    zify [Int.toNat_of_nonneg (cyc8NormSq_nonneg z)]
    rw [sq_abs]
    exact hns
  exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd2))

private lemma dvd_zeta8Unit_zpow_mul_intCast {d m q : ℤ} (hd : d ∣ q) {z : TauCeti.Cyclotomic 8}
    (hz : z =
      ((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
        (q : TauCeti.Cyclotomic 8)) :
    (d : TauCeti.Cyclotomic 8) ∣ z := by
  rcases hd with ⟨k, rfl⟩
  refine ⟨((zeta8Unit ^ m : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
    (k : TauCeti.Cyclotomic 8), ?_⟩
  rw [hz, Int.cast_mul]
  ring

/-- **Krebes's theorem**: for any planar tangle `T` with `ζ₈`-state vector `(u_T, v_T)` and any
complementary tangle `S`, every integer `d` dividing both `u_T` and `v_T` in `TauCeti.Cyclotomic 8`
divides `⟨N(T +_h S)⟩(ζ₈)` in `TauCeti.Cyclotomic 8`, its square divides
`cyc8NormSq(⟨N(T +_h S)⟩(ζ₈))`, and whenever
`det(N(T +_h S))² = cyc8NormSq(⟨N(T +_h S)⟩(ζ₈))` (in particular for every `S` satisfying
`HasDetFraction`), `d ∣ det(N(T +_h S))`. -/
theorem krebesTheorem_embeddedTangle_gcdDividesDet {n₁ n₂ : ℕ} {T : TanglePD n₁}
    (hT : T.IsPlanar) (S : TanglePD n₂) {d : ℤ}
    (hu : (d : TauCeti.Cyclotomic 8) ∣ (tangleDetStateVector T).1)
    (hv : (d : TauCeti.Cyclotomic 8) ∣ (tangleDetStateVector T).2) :
    (d : TauCeti.Cyclotomic 8) ∣ (glueClosure T S).kauffmanBracket zeta8Unit ∧
      d ^ 2 ∣ cyc8NormSq ((glueClosure T S).kauffmanBracket zeta8Unit) ∧
      (((linkDeterminant (glueClosure T S) : ℤ) ^ 2 =
          cyc8NormSq ((glueClosure T S).kauffmanBracket zeta8Unit)) →
        d ∣ (linkDeterminant (glueClosure T S) : ℤ)) := by
  have hbr : (d : TauCeti.Cyclotomic 8) ∣ (glueClosure T S).kauffmanBracket zeta8Unit := by
    rw [kauffmanBracket_glueClosure hT S zeta8Unit]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
  have hns : d ^ 2 ∣ cyc8NormSq ((glueClosure T S).kauffmanBracket zeta8Unit) := by
    rcases hbr with ⟨z, hz⟩
    exact ⟨cyc8NormSq z, by rw [hz, cyc8NormSq_mul_intCast]⟩
  exact ⟨hbr, hns, fun hsq ↦ dvd_linkDeterminant_of_dvd_kauffmanBracket hbr hsq⟩

/-- Determinant of the numerator closure of a tangle with `HasDetFraction T q p` equals `|p|`. -/
theorem kauffmanBracket_numeratorClosure_hasDetFraction {n : ℕ} {T : TanglePD n} {q p : ℤ}
    (hT : HasDetFraction T q p) :
    linkDeterminant (numeratorClosure T) = p.natAbs ∧
      (linkDeterminant (numeratorClosure T) : ℤ) ^ 2 =
        cyc8NormSq ((numeratorClosure T).kauffmanBracket zeta8Unit) := by
  rcases hT with ⟨hp, m, _, hv⟩
  have hbr : (numeratorClosure T).kauffmanBracket zeta8Unit =
      ((zeta8Unit ^ (m + 2) : (TauCeti.Cyclotomic 8)ˣ) : TauCeti.Cyclotomic 8) *
        (p : TauCeti.Cyclotomic 8) := by
    rw [kauffmanBracket_numeratorClosure hp, jonesDelta_zeta8Unit, zero_mul, zero_add]
    exact hv
  exact ⟨(linkDeterminant_of_zeta8_zpow_mul hbr).1, (linkDeterminant_of_zeta8_zpow_mul hbr).2.1⟩

/-- Krebes's gcd-divisibility theorem for tangles with determinant fractions. -/
theorem krebesTheorem_hasDetFraction_gcdDividesDet {n₁ n₂ : ℕ} {T : TanglePD n₁} {S : TanglePD n₂}
    {q₁ p₁ q₂ p₂ : ℤ} (hT : HasDetFraction T q₁ p₁) (hS : HasDetFraction S q₂ p₂) :
    ((Int.gcd p₁ q₁ : ℤ) : TauCeti.Cyclotomic 8) ∣ (glueClosure T S).kauffmanBracket zeta8Unit ∧
      (Int.gcd p₁ q₁ : ℤ) ∣ (linkDeterminant (glueClosure T S) : ℤ) := by
  rcases hT with ⟨hpT, m, huT, hvT⟩
  have hg1 : ((Int.gcd p₁ q₁ : ℤ) : TauCeti.Cyclotomic 8) ∣ (tangleDetStateVector T).1 :=
    dvd_zeta8Unit_zpow_mul_intCast (Int.gcd_dvd_right p₁ q₁) huT
  have hg2 : ((Int.gcd p₁ q₁ : ℤ) : TauCeti.Cyclotomic 8) ∣ (tangleDetStateVector T).2 :=
    dvd_zeta8Unit_zpow_mul_intCast (Int.gcd_dvd_left p₁ q₁) hvT
  have hkr := krebesTheorem_embeddedTangle_gcdDividesDet hpT S hg1 hg2
  have hTS : HasDetFraction (T.hsum S) (q₁ * q₂) (p₁ * q₂ + q₁ * p₂) :=
    HasDetFraction.hsum ⟨hpT, m, huT, hvT⟩ hS
  have hsq : (linkDeterminant (glueClosure T S) : ℤ) ^ 2 =
      cyc8NormSq ((glueClosure T S).kauffmanBracket zeta8Unit) := by
    rw [glueClosure_def]
    exact (kauffmanBracket_numeratorClosure_hasDetFraction hTS).2
  exact ⟨hkr.1, hkr.2.2 hsq⟩

/-- Krebes's `T(1/3) +_h T(1/3)` obstruction example: the horizontal sum has fraction vector
`(9, 6)` with `gcd = 3`, numerator determinant `6`, and `3 ∣ det(N(T +_h S))` for every
complementary tangle `S`. -/
theorem krebes_oneThirdSum :
    let T := (rationalTangle [3, 0]).2.hsum (rationalTangle [3, 0]).2
    HasDetFraction T 9 6 ∧
      Int.gcd 6 9 = 3 ∧
      linkDeterminant (numeratorClosure T) = 6 ∧
      (∀ {m : ℕ} (S : TanglePD m),
        (3 : TauCeti.Cyclotomic 8) ∣ (glueClosure T S).kauffmanBracket zeta8Unit) ∧
      (∀ {m : ℕ} (S : TanglePD m) (q' p' : ℤ), HasDetFraction S q' p' →
        (3 : ℤ) ∣ (linkDeterminant (glueClosure T S) : ℤ)) := by
  -- Step 1: Identify `rationalTangle [3, 0]` as `1 / 3` and double horizontally to `6 / 9`.
  have h13 : rtlContinuedFraction [3, 0] = ((1 / 3 : ℚ) : WithTop ℚ) := by
    rw [rtlContinuedFraction_def]
    simp only [List.foldl_cons, List.foldl_nil, cfStep_def, slopeInv_top, add_zero]
    change (0 : WithTop ℚ) + slopeInv ((3 : ℚ) : WithTop ℚ) = ((1 / 3 : ℚ) : WithTop ℚ)
    rw [slopeInv_coe_of_ne_zero (by norm_num)]
    norm_num
  have hT1 : HasDetFraction (rationalTangle [3, 0]).2 3 1 := by
    have h := hasDetFraction_rationalTangle [3, 0]
    rw [h13] at h
    have hden : (slopeDen ((1 / 3 : ℚ) : WithTop ℚ) : ℤ) = 3 := by
      rw [slopeDen_coe]
      norm_num
    have hnum : slopeNum ((1 / 3 : ℚ) : WithTop ℚ) = 1 := by
      rw [slopeNum_coe]
      norm_num
    rwa [hden, hnum] at h
  have hT : HasDetFraction ((rationalTangle [3, 0]).2.hsum (rationalTangle [3, 0]).2) 9 6 := by
    simpa using hT1.hsum hT1
  -- Step 2: Apply Krebes's divisibility theorems at `gcd(6, 9) = 3`.
  refine ⟨hT, by decide, (kauffmanBracket_numeratorClosure_hasDetFraction hT).1, ?_, ?_⟩
  · intro m S
    rcases hT with ⟨hp, k, hu, hv⟩
    exact (krebesTheorem_embeddedTangle_gcdDividesDet hp S (d := 3)
      (dvd_zeta8Unit_zpow_mul_intCast (by decide : (3 : ℤ) ∣ 9) hu)
      (dvd_zeta8Unit_zpow_mul_intCast (by decide : (3 : ℤ) ∣ 6) hv)).1
  · intro m S q' p' hS
    have hg : (Int.gcd 6 9 : ℤ) = 3 := by decide
    simpa only [hg] using (krebesTheorem_hasDetFraction_gcdDividesDet hT hS).2

/-! ### Section 4: Montesinos Link Determinant Formula and Pretzel Evaluations -/

/-- Montesinos tangle `M(e; (p₁, q₁), …, (p_r, q_r))` built as the horizontal sum of `e` horizontal
twists and rational tangles of slopes `-q_i / p_i`. -/
def montesinosTangle (e : ℤ) (branches : List (ℤ × ℤ)) : Σ n, TanglePD n :=
  branches.foldl
    (fun acc b ↦ ⟨_, acc.2.hsum (rationalTangle (ratToCF (-b.2) b.1)).2⟩)
    (horizontalTwist e)

/-- Montesinos tangle with no branches reduces to the horizontal twist `[e]`. -/
@[simp]
theorem montesinosTangle_nil (e : ℤ) : montesinosTangle e [] = horizontalTwist e := by
  rfl

/-- Appending a branch `(p, q)` to a Montesinos tangle takes a horizontal sum with the rational
tangle of slope `-q / p`. -/
theorem montesinosTangle_append_singleton (e : ℤ) (bs : List (ℤ × ℤ)) (b : ℤ × ℤ) :
    montesinosTangle e (bs ++ [b]) =
      ⟨_, (montesinosTangle e bs).2.hsum (rationalTangle (ratToCF (-b.2) b.1)).2⟩ := by
  simp [montesinosTangle, List.foldl_append]

/-- Montesinos link `N(M(e; branches))` obtained as the numerator closure of `montesinosTangle`. -/
def montesinosLink (e : ℤ) (branches : List (ℤ × ℤ)) : Σ n, PDCode n :=
  ⟨_, numeratorClosure (montesinosTangle e branches).2⟩

/-- Unfolding identity identifying `montesinosLink e branches` as the numerator closure of
`montesinosTangle e branches`. -/
theorem montesinosLink_eq (e : ℤ) (branches : List (ℤ × ℤ)) :
    montesinosLink e branches = ⟨_, numeratorClosure (montesinosTangle e branches).2⟩ := by
  rfl

/-- Pretzel link `P(a₁, …, a_r) = M(0; (a₁, 1), …, (a_r, 1))`. -/
def pretzelLink (a : List ℤ) : Σ n, PDCode n :=
  montesinosLink 0 (a.map fun x ↦ (x, 1))

/-- Unfolding identity identifying `pretzelLink a` with
`montesinosLink 0 (a.map fun x ↦ (x, 1))`. -/
theorem pretzelLink_eq (a : List ℤ) :
    pretzelLink a = montesinosLink 0 (a.map fun x ↦ (x, 1)) := by
  rfl

/-- Determinant fraction of `montesinosTangle e branches` when every branch `(p_i, q_i)` has
`p_i ≠ 0` and `gcd(p_i, q_i) = 1`. -/
theorem hasDetFraction_montesinosTangle (e : ℤ) (branches : List (ℤ × ℤ))
    (hbr : ∀ b ∈ branches, b.1 ≠ 0 ∧ Int.gcd b.1 b.2 = 1) :
    ∃ Q P : ℤ, HasDetFraction (montesinosTangle e branches).2 Q P ∧
      (Q : ℚ) = (branches.map fun b ↦ (b.1 : ℚ)).prod ∧
      (P : ℚ) = (branches.map fun b ↦ (b.1 : ℚ)).prod *
        ((e : ℚ) - (branches.map fun b ↦ (b.2 : ℚ) / (b.1 : ℚ)).sum) := by
  induction branches using List.reverseRecOn with
  | nil => exact ⟨1, e, hasDetFraction_horizontalTwist e, by simp, by simp⟩
  | append_singleton bs b ih =>
    rcases ih (fun x hx ↦ hbr x (List.mem_append_left _ hx)) with ⟨Q, P, hfrac, hQ, hP⟩
    rcases hbr b (List.mem_append_right _ (List.mem_singleton_self b)) with ⟨hb0, hbgcd⟩
    have hbranch : HasDetFraction (rationalTangle (ratToCF (-b.2) b.1)).2 b.1 (-b.2) := by
      have hraw := hasDetFraction_rationalTangle (ratToCF (-b.2) b.1)
      rw [rtlContinuedFraction_ratToCF] at hraw
      exact hasDetFraction_of_homogeneousSlope_eq hraw (gcd_slopeNum_slopeDen _)
        (by simpa [Int.gcd_comm] using hbgcd) (homogeneousSlope_slopeNum_slopeDen _)
    refine ⟨Q * b.1, P * b.1 + Q * (-b.2), ?_, ?_, ?_⟩
    · rw [montesinosTangle_append_singleton]
      exact hfrac.hsum hbranch
    · simp [List.map_append, List.prod_append, hQ]
    · simp only [List.map_append, List.prod_append, List.sum_append, List.map_singleton,
        List.prod_singleton, List.sum_singleton]
      push_cast
      rw [hQ, hP]
      have hb0q : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
      field_simp [hb0q]
      ring

/-- Exact determinant formula for Montesinos links:
`det(M(e; (p₁, q₁), …, (p_r, q_r))) = |(∏ p_i) · (e - ∑ q_i / p_i)|`. -/
theorem montesinosLink_numeratorClosure_detFormula (e : ℤ) (branches : List (ℤ × ℤ))
    (hbr : ∀ b ∈ branches, b.1 ≠ 0 ∧ Int.gcd b.1 b.2 = 1) :
    ((linkDeterminant (montesinosLink e branches).2 : ℚ)) =
      |(branches.map fun b ↦ (b.1 : ℚ)).prod *
        ((e : ℚ) - (branches.map fun b ↦ (b.2 : ℚ) / (b.1 : ℚ)).sum)| := by
  rcases hasDetFraction_montesinosTangle e branches hbr with ⟨Q, P, hfrac, _, hP⟩
  have hdet := (kauffmanBracket_numeratorClosure_hasDetFraction hfrac).1
  rw [montesinosLink_eq]
  change ((linkDeterminant (numeratorClosure (montesinosTangle e branches).2) : ℚ)) = _
  rw [hdet, ← hP, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Exact determinant formula for pretzel links `P(a₁, …, a_r)` with nonzero entries:
`det(P(a₁, …, a_r)) = |(∏ a_i) · (∑ a_i⁻¹)|`. -/
theorem pretzelLink_detFormula (a : List ℤ) (ha : ∀ x ∈ a, x ≠ 0) :
    ((linkDeterminant (pretzelLink a).2 : ℚ)) =
      |(a.map fun x : ℤ ↦ (x : ℚ)).prod * (a.map fun x : ℤ ↦ (x : ℚ)⁻¹).sum| := by
  have hbr : ∀ b ∈ a.map fun x ↦ (x, (1 : ℤ)), b.1 ≠ 0 ∧ Int.gcd b.1 b.2 = 1 := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    exact ⟨ha x hx, by simp⟩
  have hprod : (a.map ((fun b : ℤ × ℤ ↦ (b.1 : ℚ)) ∘ fun x ↦ (x, (1 : ℤ)))).prod =
      (a.map fun x : ℤ ↦ (x : ℚ)).prod := by
    congr 1
  have hsum : (a.map ((fun b : ℤ × ℤ ↦ (b.2 : ℚ) / (b.1 : ℚ)) ∘ fun x ↦ (x, (1 : ℤ)))).sum =
      (a.map fun x : ℤ ↦ (x : ℚ)⁻¹).sum := by
    congr 1
    exact List.map_congr_left fun x _ ↦ by simp
  rw [pretzelLink_eq, montesinosLink_numeratorClosure_detFormula 0 _ hbr]
  simp only [List.map_map, hprod, hsum, Int.cast_zero, zero_sub, mul_neg, abs_neg]

/-- Every odd pretzel knot (`PaperLib.KnotTheory.IsOddPretzel p`) has strictly positive
determinant. -/
theorem oddPretzel_det_pos {p : List ℤ} (hp : IsOddPretzel p) :
    0 < linkDeterminant (pretzelLink p).2 := by
  have hne : ((linkDeterminant (pretzelLink p).2 : ℚ)) ≠ 0 := by
    rw [pretzelLink_detFormula p fun _ hx ↦ hp.ne_zero_of_mem hx, abs_ne_zero]
    refine mul_ne_zero (List.prod_ne_zero fun h0 ↦ ?_) (sum_inv_rat_ne_zero hp)
    rcases List.mem_map.mp h0 with ⟨x, hx, hxq⟩
    exact hp.ne_zero_of_mem hx (Int.cast_eq_zero.mp hxq)
  exact Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])

/-- Determinant-one evaluation for the `(-2, 3, 7)` pretzel knot, together with its status as a
single-component pretzel knot (`PaperLib.KnotTheory.IsSingleComponentPretzel`) that is not an odd
pretzel (`¬ PaperLib.KnotTheory.IsOddPretzel`). -/
theorem pretzelNeg237_det_eq_one :
    linkDeterminant (pretzelLink [-2, 3, 7]).2 = 1 ∧
      IsSingleComponentPretzel [-2, 3, 7] ∧
      ¬ IsOddPretzel [-2, 3, 7] := by
  have hq : ((linkDeterminant (pretzelLink [-2, 3, 7]).2 : ℚ)) = 1 := by
    rw [pretzelLink_detFormula [-2, 3, 7] (by decide)]
    norm_num
  refine ⟨by exact_mod_cast hq, by rw [isSingleComponentPretzel_iff]; left; decide, ?_⟩
  rw [isOddPretzel_iff]
  rintro ⟨_, h⟩
  exact absurd (h (-2) (by simp)) (by decide)

/-- Odd pretzel determinant evaluation: `P(3, 5, 7)` satisfies `PaperLib.KnotTheory.IsOddPretzel`
and has `det = 71`. -/
theorem pretzel357_oddPretzel_det :
    IsOddPretzel [3, 5, 7] ∧ linkDeterminant (pretzelLink [3, 5, 7]).2 = 71 := by
  have hodd : IsOddPretzel [3, 5, 7] := by
    rw [isOddPretzel_iff]
    refine ⟨by decide, fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hq : ((linkDeterminant (pretzelLink [3, 5, 7]).2 : ℚ)) = 71 := by
    rw [pretzelLink_detFormula [3, 5, 7] (by decide)]
    norm_num
  exact ⟨hodd, by exact_mod_cast hq⟩

end PaperLib.KnotTheory.Tangle
