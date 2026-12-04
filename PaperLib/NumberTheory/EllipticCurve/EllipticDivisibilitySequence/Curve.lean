/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.Divisibility

import PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.Scaling
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# Discriminant, Associated Weierstrass Curve, and Finite-Field Periodicity

Every parameter triple `(b, c, d)` over a commutative ring `R` carries a polynomial discriminant
`normEDSDisc b c d` and an explicit Weierstrass model `wardCurve b c d` passing through the affine
origin `(0, 0)`. Evaluating the bivariate division polynomials of `wardCurve b c d` at `(0, 0)`
realises `normEDS b c d` up to a quadratic gauge twist by `b * c`, identifying the vanishing indices
of `normEDS b c d` over any field (with `b ≠ 0` and `c ≠ 0`) with the torsion multiples of the
origin point `wardOriginPoint` and yielding Hasse's explicit upper bound over finite fields.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.EllipticDivisibilitySequence.normEDSDisc`: the discriminant of a normalised elliptic
  divisibility sequence.
* `PaperLib.EllipticDivisibilitySequence.wardCurve`: Ward's associated Weierstrass model
  `E_{b, c, d}`.
* `PaperLib.EllipticDivisibilitySequence.wardOriginPoint`: the nonsingular origin `(0, 0)` in the
  Jacobian point group of `wardCurve b c d` over a field when `b ≠ 0` and `c ≠ 0`.

## Main results

* `PaperLib.EllipticDivisibilitySequence.normEDSDisc_def`,
  `PaperLib.EllipticDivisibilitySequence.map_normEDSDisc`,
  `PaperLib.EllipticDivisibilitySequence.normEDSDisc_scale`,
  `PaperLib.EllipticDivisibilitySequence.normEDSDisc_chebyshev`,
  `PaperLib.EllipticDivisibilitySequence.normEDSDisc_two_three_two`,
  `PaperLib.EllipticDivisibilitySequence.normEDSDisc_one_one_one`,
  `PaperLib.EllipticDivisibilitySequence.exists_normEDSDisc_ne_zero_int`,
  `PaperLib.EllipticDivisibilitySequence.exists_normEDSDisc_eq_zero_int`:
  defining formula, ring-homomorphism functoriality, weight-`48` homogeneity, vanishing on the
  nodal and cuspidal families, evaluation at `(1, 1, 1)`, and integer witnesses for `normEDSDisc`.
* `PaperLib.EllipticDivisibilitySequence.wardCurve_def`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_a₁`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_a₂`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_a₃`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_a₄`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_a₆`,
  `PaperLib.EllipticDivisibilitySequence.map_wardCurve`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_b₂`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_b₄`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_b₆`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_b₈`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_delta`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_isUnit_delta_iff`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_isElliptic_iff`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_equation_zero`,
  `PaperLib.EllipticDivisibilitySequence.wardCurve_nonsingular_zero_iff`:
  coefficients, base change, Tate invariants, discriminant factorisation
  `b ^ 8 * c ^ 9 * normEDSDisc b c d`, ellipticity criterion, and nonsingularity of `(0, 0)` on
  `wardCurve b c d`.
* `PaperLib.EllipticDivisibilitySequence.evalEval_psi₂_wardCurve_zero`,
  `PaperLib.EllipticDivisibilitySequence.eval_Psi₃_wardCurve_zero`,
  `PaperLib.EllipticDivisibilitySequence.eval_prePsi₄_wardCurve_zero`,
  `PaperLib.EllipticDivisibilitySequence.evalEval_psi_wardCurve_zero`,
  `PaperLib.EllipticDivisibilitySequence.mul_evalEval_psi_wardCurve_zero`,
  `PaperLib.EllipticDivisibilitySequence.evalEval_psi_wardCurve_zero_of_ne_zero`:
  division-polynomial realisation of `normEDS b c d` at the origin of `wardCurve b c d`.
* `PaperLib.EllipticDivisibilitySequence.wardOriginPoint_def`,
  `PaperLib.EllipticDivisibilitySequence.wardOriginPoint_ne_zero`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_eq_zero_iff_zsmul_wardOriginPoint_eq_zero`,
  `PaperLib.EllipticDivisibilitySequence.normEDS_eq_zero_iff_addOrderOf_wardOriginPoint_dvd`,
  `PaperLib.EllipticDivisibilitySequence.rankOfApparition_normEDS_eq_addOrderOf`,
  `PaperLib.EllipticDivisibilitySequence.two_le_addOrderOf_wardOriginPoint`,
  `PaperLib.EllipticDivisibilitySequence.addOrderOf_wardOriginPoint_dvd_card`,
  `PaperLib.EllipticDivisibilitySequence.addOrderOf_wardOriginPoint_le_hasse`,
  `PaperLib.EllipticDivisibilitySequence.two_le_rankOfApparition_normEDS`,
  `PaperLib.EllipticDivisibilitySequence.rankOfApparition_normEDS_dvd_card`,
  `PaperLib.EllipticDivisibilitySequence.rankOfApparition_normEDS_le_hasse`:
  geometric torsion characterisation of the zero locus and rank of apparition of `normEDS b c d`,
  together with Hasse's finite-field bound.

## References

* [M. Ward, *Memoir on elliptic divisibility sequences*][ward1948] (1948), American Journal of
  Mathematics 70(1), 31--74, doi:10.2307/2371930.
* [K. E. Stange, *Elliptic nets and elliptic curves*][stange2011] (2011), Algebra & Number Theory
  5(2), 197--229, doi:10.2140/ant.2011.5.197.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], 2nd ed., Graduate Texts
  in Mathematics 106, Springer, 2009, doi:10.1007/978-0-387-09494-6.

## Tags

elliptic divisibility sequence, Ward curve, division polynomial, rank of apparition, Hasse bound
-/

public section

namespace PaperLib.EllipticDivisibilitySequence

/-! ### Discriminant of a normalised elliptic divisibility sequence -/

section Discriminant

variable {R : Type*} [CommRing R]

/-- The polynomial discriminant `Δ(b, c, d)` of a normalised elliptic divisibility sequence with
parameters `(b, c, d)`. -/
def normEDSDisc (b c d : R) : R :=
  -d * (d + b ^ 4) ^ 3 - 8 * (d + b ^ 4) ^ 2 * c ^ 3 - 16 * c ^ 6 +
    36 * b ^ 4 * c ^ 3 * (d + b ^ 4) - 27 * b ^ 8 * c ^ 3

/-- Defining polynomial formula for `normEDSDisc`. -/
theorem normEDSDisc_def (b c d : R) :
    normEDSDisc b c d =
      -d * (d + b ^ 4) ^ 3 - 8 * (d + b ^ 4) ^ 2 * c ^ 3 - 16 * c ^ 6 +
        36 * b ^ 4 * c ^ 3 * (d + b ^ 4) - 27 * b ^ 8 * c ^ 3 := by
  rfl

/-- Ring homomorphisms preserve `normEDSDisc`. -/
@[simp]
theorem map_normEDSDisc {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (b c d : R) :
    f (normEDSDisc b c d) = normEDSDisc (f b) (f c) (f d) := by
  simp only [normEDSDisc, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]

/-- Weight-`48` homogeneity of `normEDSDisc` under `(b, c, d) ↦ (u ^ 3 * b, u ^ 8 * c, u ^ 12 * d)`.
-/
theorem normEDSDisc_scale (u b c d : R) :
    normEDSDisc (u ^ 3 * b) (u ^ 8 * c) (u ^ 12 * d) = u ^ 48 * normEDSDisc b c d := by
  simp only [normEDSDisc]
  ring1

/-- The sequence discriminant vanishes identically on the nodal Chebyshev--Vieta family
`(b, b ^ 2 - 1, b ^ 2 - 2)`. -/
@[simp, grind =]
theorem normEDSDisc_chebyshev (b : R) : normEDSDisc b (b ^ 2 - 1) (b ^ 2 - 2) = 0 := by
  simp only [normEDSDisc]
  ring1

/-- The sequence discriminant vanishes on the cuspidal triple `(2, 3, 2)`. -/
@[simp, grind =]
theorem normEDSDisc_two_three_two : normEDSDisc (2 : R) 3 2 = 0 := by
  norm_num [normEDSDisc]

/-- At `(1, 1, 1)`, the sequence discriminant evaluates to `-11`. -/
@[simp]
theorem normEDSDisc_one_one_one : normEDSDisc (1 : R) 1 1 = -11 := by
  norm_num [normEDSDisc]

end Discriminant

/-- Non-vacuity witness on `ℤ`: there exist integer parameters with nonzero discriminant. -/
theorem exists_normEDSDisc_ne_zero_int : ∃ b c d : ℤ, normEDSDisc b c d ≠ 0 :=
  ⟨1, 1, 1, by simp⟩

/-- Non-tautology witness on `ℤ`: there exist nonzero integer parameters with zero discriminant. -/
theorem exists_normEDSDisc_eq_zero_int :
    ∃ b c d : ℤ, b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ normEDSDisc b c d = 0 :=
  ⟨2, 3, 2, by decide, by decide, by decide, normEDSDisc_two_three_two⟩

/-! ### Ward's associated Weierstrass model -/

section WardCurve

variable {R : Type*} [CommRing R]

/-- Ward's associated Weierstrass curve `Y² + (d + b⁴) X Y + b⁴ c³ Y = X³ + c³ X²` attached to
normalised elliptic divisibility sequence parameters `(b, c, d)`. -/
def wardCurve (b c d : R) : WeierstrassCurve R :=
  ⟨d + b ^ 4, c ^ 3, b ^ 4 * c ^ 3, 0, 0⟩

/-- Defining coefficient tuple of `wardCurve`. -/
theorem wardCurve_def (b c d : R) :
    wardCurve b c d = ⟨d + b ^ 4, c ^ 3, b ^ 4 * c ^ 3, 0, 0⟩ := by
  rfl

/-- The `a₁` coefficient of `wardCurve b c d` is `d + b ^ 4`. -/
@[simp, grind =]
theorem wardCurve_a₁ (b c d : R) : (wardCurve b c d).a₁ = d + b ^ 4 := by
  rfl

/-- The `a₂` coefficient of `wardCurve b c d` is `c ^ 3`. -/
@[simp, grind =]
theorem wardCurve_a₂ (b c d : R) : (wardCurve b c d).a₂ = c ^ 3 := by
  rfl

/-- The `a₃` coefficient of `wardCurve b c d` is `b ^ 4 * c ^ 3`. -/
@[simp, grind =]
theorem wardCurve_a₃ (b c d : R) : (wardCurve b c d).a₃ = b ^ 4 * c ^ 3 := by
  rfl

/-- The `a₄` coefficient of `wardCurve b c d` vanishes. -/
@[simp, grind =]
theorem wardCurve_a₄ (b c d : R) : (wardCurve b c d).a₄ = 0 := by
  rfl

/-- The `a₆` coefficient of `wardCurve b c d` vanishes. -/
@[simp, grind =]
theorem wardCurve_a₆ (b c d : R) : (wardCurve b c d).a₆ = 0 := by
  rfl

/-- Mapping `wardCurve b c d` along a ring homomorphism maps each parameter. -/
@[simp]
theorem map_wardCurve {S : Type*} [CommRing S] (f : R →+* S) (b c d : R) :
    (wardCurve b c d).map f = wardCurve (f b) (f c) (f d) := by
  ext <;> simp

/-- Tate invariant `b₂` of `wardCurve b c d`. -/
@[simp]
theorem wardCurve_b₂ (b c d : R) : (wardCurve b c d).b₂ = (d + b ^ 4) ^ 2 + 4 * c ^ 3 := by
  simp [WeierstrassCurve.b₂]

/-- Tate invariant `b₄` of `wardCurve b c d`. -/
@[simp]
theorem wardCurve_b₄ (b c d : R) : (wardCurve b c d).b₄ = (d + b ^ 4) * b ^ 4 * c ^ 3 := by
  simp only [WeierstrassCurve.b₄, wardCurve_a₄, wardCurve_a₁, wardCurve_a₃]
  ring1

/-- Tate invariant `b₆` of `wardCurve b c d`. -/
@[simp]
theorem wardCurve_b₆ (b c d : R) : (wardCurve b c d).b₆ = b ^ 8 * c ^ 6 := by
  simp only [WeierstrassCurve.b₆, wardCurve_a₃, wardCurve_a₆]
  ring1

/-- Tate invariant `b₈` of `wardCurve b c d`. -/
@[simp]
theorem wardCurve_b₈ (b c d : R) : (wardCurve b c d).b₈ = b ^ 8 * c ^ 9 := by
  simp only [WeierstrassCurve.b₈, wardCurve_a₁, wardCurve_a₂, wardCurve_a₃, wardCurve_a₄,
    wardCurve_a₆]
  ring1

/-- The discriminant of `wardCurve b c d` factors as `b ^ 8 * c ^ 9 * normEDSDisc b c d`. -/
@[simp]
theorem wardCurve_delta (b c d : R) :
    (wardCurve b c d).Δ = b ^ 8 * c ^ 9 * normEDSDisc b c d := by
  simp only [WeierstrassCurve.Δ, wardCurve_b₂, wardCurve_b₄, wardCurve_b₆, wardCurve_b₈,
    normEDSDisc]
  ring1

/-- The discriminant of `wardCurve b c d` is a unit if and only if `b`, `c`, and
`normEDSDisc b c d` are all units. -/
theorem wardCurve_isUnit_delta_iff {b c d : R} :
    IsUnit (wardCurve b c d).Δ ↔ IsUnit b ∧ IsUnit c ∧ IsUnit (normEDSDisc b c d) := by
  rw [wardCurve_delta, IsUnit.mul_iff, IsUnit.mul_iff, isUnit_pow_iff (by decide),
    isUnit_pow_iff (by decide), and_assoc]

/-- `wardCurve b c d` is an elliptic curve over `R` if and only if `b`, `c`, and
`normEDSDisc b c d` are all units in `R`. -/
theorem wardCurve_isElliptic_iff {b c d : R} :
    (wardCurve b c d).IsElliptic ↔ IsUnit b ∧ IsUnit c ∧ IsUnit (normEDSDisc b c d) := by
  rw [(wardCurve b c d).isElliptic_iff, wardCurve_isUnit_delta_iff]

/-- The affine origin `(0, 0)` lies on `wardCurve b c d`. -/
theorem wardCurve_equation_zero (b c d : R) : (wardCurve b c d).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero, wardCurve_a₆]

end WardCurve

/-- Over a field, the affine origin `(0, 0)` is a nonsingular point of `wardCurve b c d` if and
only if `b ≠ 0` and `c ≠ 0`. -/
theorem wardCurve_nonsingular_zero_iff {F : Type*} [Field F] {b c d : F} :
    (wardCurve b c d).toAffine.Nonsingular 0 0 ↔ b ≠ 0 ∧ c ≠ 0 := by
  simp [WeierstrassCurve.Affine.nonsingular_zero]

/-! ### Division-polynomial realisation at the origin -/

section DivisionPolynomial

open Polynomial

variable {R : Type*} [CommRing R] (b c d : R)

/-- Evaluating `ψ₂` of `wardCurve b c d` at `(0, 0)` gives `(b * c) ^ 3 * b`. -/
theorem evalEval_psi₂_wardCurve_zero :
    (wardCurve b c d).ψ₂.evalEval 0 0 = (b * c) ^ 3 * b := by
  rw [WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY_zero, wardCurve_a₃]
  ring1

/-- Evaluating `Ψ₃` of `wardCurve b c d` at `0` gives `(b * c) ^ 8 * c`. -/
theorem eval_Psi₃_wardCurve_zero :
    (wardCurve b c d).Ψ₃.eval 0 = (b * c) ^ 8 * c := by
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
    wardCurve_b₈]
  ring1

/-- Evaluating `preΨ₄` of `wardCurve b c d` at `0` gives `(b * c) ^ 12 * d`. -/
theorem eval_prePsi₄_wardCurve_zero :
    (wardCurve b c d).preΨ₄.eval 0 = (b * c) ^ 12 * d := by
  simp only [WeierstrassCurve.preΨ₄, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    eval_ofNat, wardCurve_b₄, wardCurve_b₆, wardCurve_b₈]
  ring1

/-- Evaluating the `n`-th bivariate division polynomial `ψ n` of `wardCurve b c d` at `(0, 0)`
equals `normEDS` at the `b * c`-scaled parameters
`((b * c) ^ 3 * b, (b * c) ^ 8 * c, (b * c) ^ 12 * d)`. -/
theorem evalEval_psi_wardCurve_zero (n : ℤ) :
    ((wardCurve b c d).ψ n).evalEval 0 0 =
      normEDS ((b * c) ^ 3 * b) ((b * c) ^ 8 * c) ((b * c) ^ 12 * d) n := by
  have h := map_normEDS (Polynomial.evalEvalRingHom (0 : R) 0)
    (wardCurve b c d).ψ₂ (C (wardCurve b c d).Ψ₃) (C (wardCurve b c d).preΨ₄) n
  rw [WeierstrassCurve.ψ_eq_normEDS, ← Polynomial.coe_evalEvalRingHom, h]
  simp only [Polynomial.coe_evalEvalRingHom, Polynomial.evalEval_C,
    evalEval_psi₂_wardCurve_zero, eval_Psi₃_wardCurve_zero, eval_prePsi₄_wardCurve_zero]

/-- Multiplying `((wardCurve b c d).ψ n).evalEval 0 0` by `b * c` realises `normEDS b c d n`
twisted by `(b * c) ^ (n.natAbs ^ 2)` for every `n : ℤ`. -/
theorem mul_evalEval_psi_wardCurve_zero (n : ℤ) :
    b * c * ((wardCurve b c d).ψ n).evalEval 0 0 =
      (b * c) ^ (n.natAbs ^ 2) * normEDS b c d n := by
  rw [evalEval_psi_wardCurve_zero, mul_normEDS_scale]

/-- For nonzero `n : ℤ`, evaluating `ψ n` of `wardCurve b c d` at `(0, 0)` equals
`(b * c) ^ (n.natAbs ^ 2 - 1) * normEDS b c d n`. -/
theorem evalEval_psi_wardCurve_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ((wardCurve b c d).ψ n).evalEval 0 0 =
      (b * c) ^ (n.natAbs ^ 2 - 1) * normEDS b c d n := by
  rw [evalEval_psi_wardCurve_zero, normEDS_scale_of_ne_zero (b * c) b c d hn]

end DivisionPolynomial

/-! ### Torsion order of the origin and Hasse's finite-field bound -/

section Torsion

variable {F : Type*} [Field F] {b c d : F}

/-- The nonsingular origin `(0, 0)` in the Jacobian point group of `wardCurve b c d` over a field
when `b ≠ 0` and `c ≠ 0`. -/
noncomputable def wardOriginPoint (hb : b ≠ 0) (hc : c ≠ 0) :
    (wardCurve b c d).toJacobian.Point :=
  WeierstrassCurve.Jacobian.Point.fromAffine
    (WeierstrassCurve.Affine.Point.some 0 0 (wardCurve_nonsingular_zero_iff.mpr ⟨hb, hc⟩))

/-- Defining equation for `wardOriginPoint`. -/
theorem wardOriginPoint_def (hb : b ≠ 0) (hc : c ≠ 0) :
    wardOriginPoint (d := d) hb hc =
      WeierstrassCurve.Jacobian.Point.fromAffine
        (WeierstrassCurve.Affine.Point.some 0 0
          (wardCurve_nonsingular_zero_iff.mpr ⟨hb, hc⟩)) := by
  rfl

/-- The origin point `wardOriginPoint hb hc` is nonzero in the Jacobian point group. -/
theorem wardOriginPoint_ne_zero (hb : b ≠ 0) (hc : c ≠ 0) :
    wardOriginPoint (d := d) hb hc ≠ 0 :=
  WeierstrassCurve.Jacobian.Point.fromAffine_some_ne_zero
    (wardCurve_nonsingular_zero_iff.mpr ⟨hb, hc⟩)

/-- Over a field with `b ≠ 0` and `c ≠ 0`, `normEDS b c d n = 0` holds if and only if `n`
annihilates `wardOriginPoint hb hc` in the Jacobian point group of `wardCurve b c d`. -/
theorem normEDS_eq_zero_iff_zsmul_wardOriginPoint_eq_zero (hb : b ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    normEDS b c d n = 0 ↔ n • wardOriginPoint (d := d) hb hc = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  have hpow : (b * c) ^ (n.natAbs ^ 2 - 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero hb hc)
  have hns : (wardCurve b c d).toAffine.Nonsingular 0 0 :=
    wardCurve_nonsingular_zero_iff.mpr ⟨hb, hc⟩
  have hψ : ((wardCurve b c d).ψ n).evalEval 0 0 = 0 ↔ normEDS b c d n = 0 := by
    rw [evalEval_psi_wardCurve_zero_of_ne_zero b c d hn, mul_eq_zero_iff_left hpow]
  rw [← hψ, wardOriginPoint_def]
  exact ⟨WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero (wardCurve b c d) hns n,
    WeierstrassCurve.evalEval_ψ_eq_zero_of_zsmul_eq_zero (wardCurve b c d) hns n⟩

/-- Over a field with `b ≠ 0` and `c ≠ 0`, `normEDS b c d n = 0` holds if and only if the additive
order of `wardOriginPoint hb hc` divides `n`. -/
theorem normEDS_eq_zero_iff_addOrderOf_wardOriginPoint_dvd (hb : b ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    normEDS b c d n = 0 ↔ (addOrderOf (wardOriginPoint (d := d) hb hc) : ℤ) ∣ n := by
  rw [normEDS_eq_zero_iff_zsmul_wardOriginPoint_eq_zero hb hc n,
    addOrderOf_dvd_iff_zsmul_eq_zero]

/-- Over a field with `b ≠ 0` and `c ≠ 0`, the rank of apparition of `normEDS b c d` equals the
additive order of `wardOriginPoint hb hc` in the point group of `wardCurve b c d`. -/
theorem rankOfApparition_normEDS_eq_addOrderOf (hb : b ≠ 0) (hc : c ≠ 0) :
    rankOfApparition (normEDS b c d) = addOrderOf (wardOriginPoint (d := d) hb hc) :=
  ((forall_eq_zero_iff_dvd_iff_eq_rankOfApparition
      (normEDSZeroAddSubgroup (b := b) (d := d) (Or.inl hc))
      (fun _ ↦ mem_normEDSZeroAddSubgroup_iff _)).mp
    (normEDS_eq_zero_iff_addOrderOf_wardOriginPoint_dvd hb hc)).symm

end Torsion

section FiniteField

variable {F : Type*} [Field F] [Finite F] {b c d : F}

/-- Over a finite field with `b ≠ 0` and `c ≠ 0`, the origin point `wardOriginPoint hb hc` has
finite additive order at least `2`. -/
theorem two_le_addOrderOf_wardOriginPoint (hb : b ≠ 0) (hc : c ≠ 0) :
    2 ≤ addOrderOf (wardOriginPoint (d := d) hb hc) := by
  classical
  have : Finite (wardCurve b c d).toJacobian.Point :=
    Finite.of_equiv _
      (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv (wardCurve b c d)).symm.toEquiv
  have hpos : 0 < addOrderOf (wardOriginPoint (d := d) hb hc) :=
    addOrderOf_pos (wardOriginPoint (d := d) hb hc)
  have hne1 : addOrderOf (wardOriginPoint (d := d) hb hc) ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero (wardOriginPoint (d := d) hb hc)
    rw [h1, one_nsmul] at h0
    exact wardOriginPoint_ne_zero hb hc h0
  omega

/-- Over a finite field with `b ≠ 0` and `c ≠ 0`, the additive order of `wardOriginPoint hb hc`
divides the number of `F`-rational points of `wardCurve b c d`. -/
theorem addOrderOf_wardOriginPoint_dvd_card (hb : b ≠ 0) (hc : c ≠ 0) :
    addOrderOf (wardOriginPoint (d := d) hb hc) ∣
      Nat.card (wardCurve b c d).toAffine.Point := by
  classical
  let instA : Fintype (wardCurve b c d).toAffine.Point := Fintype.ofFinite _
  let instJ : Fintype (wardCurve b c d).toJacobian.Point :=
    Fintype.ofEquiv _
      (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv (wardCurve b c d)).symm.toEquiv
  rw [@Nat.card_eq_fintype_card _ instA, ← @Fintype.card_congr _ _ instJ instA
    (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv (wardCurve b c d)).toEquiv]
  exact @addOrderOf_dvd_card _ _ instJ (wardOriginPoint (d := d) hb hc)

/-- Hasse upper bound on the torsion order of `wardOriginPoint`: over a finite field `F` of
cardinality `q = Nat.card F`, whenever `b ≠ 0`, `c ≠ 0`, and `normEDSDisc b c d ≠ 0`, the additive
order of `wardOriginPoint hb hc` is at most `q + 1 + ⌊2 * √q⌋₊`. -/
theorem addOrderOf_wardOriginPoint_le_hasse (hb : b ≠ 0) (hc : c ≠ 0)
    (hΔ : normEDSDisc b c d ≠ 0) :
    addOrderOf (wardOriginPoint (d := d) hb hc) ≤
      Nat.card F + 1 + ⌊2 * Real.sqrt (Nat.card F)⌋₊ := by
  have : (wardCurve b c d).IsElliptic :=
    wardCurve_isElliptic_iff.mpr ⟨hb.isUnit, hc.isUnit, hΔ.isUnit⟩
  set q := Nat.card F
  set N := Nat.card (wardCurve b c d).toAffine.Point
  have hN_pos : 0 < N := Nat.card_pos
  have hr_le_N : addOrderOf (wardOriginPoint (d := d) hb hc) ≤ N :=
    Nat.le_of_dvd hN_pos (addOrderOf_wardOriginPoint_dvd_card hb hc)
  by_cases hNq : N ≤ q + 1
  · omega
  push Not at hNq
  set k : ℕ := N - (q + 1)
  have hk_cast : (k : ℤ) = (N : ℤ) - ((q : ℤ) + 1) := by omega
  have hhasse : (k : ℤ) ^ 2 ≤ 4 * (q : ℤ) := by
    rw [hk_cast]
    exact (wardCurve b c d).hasse_bound
  have hreal_sq : (k : ℝ) ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
    have h1 : (k : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast hhasse
    have h2 : (2 * Real.sqrt q) ^ 2 = 4 * (q : ℝ) := by
      calc (2 * Real.sqrt q) ^ 2 = 4 * Real.sqrt q ^ 2 := by ring1
        _ = 4 * (q : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
    linarith
  have hk_real : (k : ℝ) ≤ 2 * Real.sqrt q := by
    have h0 : 0 ≤ 2 * Real.sqrt q := by positivity
    nlinarith
  have hk_floor : k ≤ ⌊2 * Real.sqrt q⌋₊ := Nat.le_floor hk_real
  omega

/-- Over a finite field with `b ≠ 0` and `c ≠ 0`, the rank of apparition of `normEDS b c d` is at
least `2`. -/
theorem two_le_rankOfApparition_normEDS (hb : b ≠ 0) (hc : c ≠ 0) :
    2 ≤ rankOfApparition (normEDS b c d) := by
  rw [rankOfApparition_normEDS_eq_addOrderOf (d := d) hb hc]
  exact two_le_addOrderOf_wardOriginPoint hb hc

/-- Over a finite field with `b ≠ 0` and `c ≠ 0`, the rank of apparition of `normEDS b c d`
divides the number of `F`-rational points of `wardCurve b c d`. -/
theorem rankOfApparition_normEDS_dvd_card (hb : b ≠ 0) (hc : c ≠ 0) :
    rankOfApparition (normEDS b c d) ∣ Nat.card (wardCurve b c d).toAffine.Point := by
  rw [rankOfApparition_normEDS_eq_addOrderOf (d := d) hb hc]
  exact addOrderOf_wardOriginPoint_dvd_card hb hc

/-- Hasse upper bound on the rank of apparition: over a finite field `F` of cardinality
`q = Nat.card F`, whenever `b ≠ 0`, `c ≠ 0`, and `normEDSDisc b c d ≠ 0`, the rank of apparition of
`normEDS b c d` is at most `q + 1 + ⌊2 * √q⌋₊`. -/
theorem rankOfApparition_normEDS_le_hasse (hb : b ≠ 0) (hc : c ≠ 0)
    (hΔ : normEDSDisc b c d ≠ 0) :
    rankOfApparition (normEDS b c d) ≤
      Nat.card F + 1 + ⌊2 * Real.sqrt (Nat.card F)⌋₊ := by
  rw [rankOfApparition_normEDS_eq_addOrderOf (d := d) hb hc]
  exact addOrderOf_wardOriginPoint_le_hasse hb hc hΔ

end FiniteField

end PaperLib.EllipticDivisibilitySequence

end
