/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.FormalGroup.Verschiebung
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Rational
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Zeta

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.LaurentExpansion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic

/-!
# Elliptic Curve Division Polynomials, Weil Pairing, Hasse Bound, and Supersingularity

This module develops foundational arithmetic properties of elliptic curves over arbitrary fields
and finite fields under standard Lean axioms, building on `WeierstrassCurve`,
`TauCeti.Isogeny`, and `FormalGroup.verschiebungHom`:

1. **Division polynomials, torsion structure, and the Weil pairing**: separability and degree of
   division polynomials (`WeierstrassCurve.preΨ`, `WeierstrassCurve.ΨSq`), torsion cardinality
   `m ^ 2` and group structure `(ZMod m) × (ZMod m)`, the `G_K`-equivariant induced morphism
   `torsionCoeffMap`, and the full alternating, skew-symmetric, bilinear, nondegenerate,
   Galois-equivariant Weil pairing package for both `WeierstrassCurve.torsionCoeffWeilPairing`
   (over `SeparableClosure K`) and `TauCeti.Isogeny.weilPairing` /
   `TauCeti.Isogeny.rationalWeilPairing` (over arbitrary and Galois extensions `L / K`), together
   with dual-isogeny adjointness, degree scaling, and endomorphism determinants on `E[m]`.
2. **Cauchy–Schwarz on `Hom`, the Hasse bound, and Frobenius eigenvalues**: positive-definiteness,
   polar expansion, and Cauchy–Schwarz inequalities for the degree quadratic form
   `TauCeti.Isogeny.Hom.degreeForm`, applied to `-π + id` and the Frobenius quadratic form
   `q r² - a_q r s + s² ≥ 0` to establish Hasse's bound `|q + 1 - #E(𝔽_q)| ≤ 2√q`, together with
   the complex Frobenius eigenvalues `hasseWeilAlpha W, hasseWeilBeta W : ℂ` of absolute value
   `√q`, factorization of the Weil zeta-function numerator, the power-trace formula
   `frobeniusPowTrace r = α ^ r + β ^ r`, and the point-count formula over all finite extensions
   `E / F`.
3. **Formal-group Verschiebung, Hasse invariant, and supersingularity**: formal power series
   `X ^ p` of relative Frobenius, identification of the formal-group homomorphism of
   `TauCeti.Isogeny.verschiebungIsogeny` with `FormalGroup.verschiebungHom`, equality between
   `[X¹] V.formalSeries` and `W.formalGroup.hasseInvariant p`, Hasse-invariant and formal-group
   characterizations of supersingularity and ordinariness over arbitrary characteristic-`p` fields,
   the characteristic-`p` torsion bound `< p ^ 2`, and the four-way finite-field supersingularity
   equivalence (`List.TFAE`).

## Main definitions

* `PaperLib.NumberTheory.EllipticCurve.torsionCoeffMap`: restriction of `f : Hom W₁.toAffine
  W₂.toAffine` to a `G_K`-equivariant homomorphism
  `W₁.TorsionCoeff m →+[AbsoluteGaloisGroup K] W₂.TorsionCoeff m`.
* `PaperLib.NumberTheory.EllipticCurve.frobeniusQuadraticForm`: the integer quadratic form
  `q * r ^ 2 - a_q * (r * s) + s ^ 2` attached to `W` over a finite field `F`.
* `PaperLib.NumberTheory.EllipticCurve.hasseWeilAlpha`,
  `PaperLib.NumberTheory.EllipticCurve.hasseWeilBeta`: the complex Frobenius eigenvalues of an
  elliptic curve `W` over a finite field `F`.

## Main results

* `PaperLib.NumberTheory.EllipticCurve.preΨ_separable_and_natDegree`,
  `PaperLib.NumberTheory.EllipticCurve.eval_ΨSq_eq_zero_iff_torsion`,
  `PaperLib.NumberTheory.EllipticCurve.eval_preΨ_eq_zero_iff_torsion_of_odd`,
  `PaperLib.NumberTheory.EllipticCurve.torsionBy_natCard_eq_sq`,
  `PaperLib.NumberTheory.EllipticCurve.torsionBy_nonempty_addEquiv_prod`,
  `PaperLib.NumberTheory.EllipticCurve.nonempty_torsionCoeff_addEquiv_prod`,
  `PaperLib.NumberTheory.EllipticCurve.torsionCoeff_natCard_and_addEquiv_prod`.
* `PaperLib.NumberTheory.EllipticCurve.torsionCoeffWeilPairing_nondegenerate_right`,
  `PaperLib.NumberTheory.EllipticCurve.torsionCoeffWeilPairing_eq_dual`,
  `PaperLib.NumberTheory.EllipticCurve.torsionCoeffWeilPairing_degree_nsmul`,
  `PaperLib.NumberTheory.EllipticCurve.rationalWeilPairing_torsionGaloisAction`,
  `PaperLib.NumberTheory.EllipticCurve.rationalWeilPairing_alternatingBilinear_galoisEquiv`,
  `PaperLib.NumberTheory.EllipticCurve.weilPairing_eq_dual_and_det_degree`,
  `PaperLib.NumberTheory.EllipticCurve.weilPairing_alternatingBilinear_galoisEquiv`.
* `PaperLib.NumberTheory.EllipticCurve.degree_zsmul_add_zsmul`,
  `PaperLib.NumberTheory.EllipticCurve.polar_degree_sq_le_four_mul`,
  `PaperLib.NumberTheory.EllipticCurve.abs_polar_degree_le_two_mul_sqrt`,
  `PaperLib.NumberTheory.EllipticCurve.frobeniusQuadraticForm_eq_degree`,
  `PaperLib.NumberTheory.EllipticCurve.frobeniusQuadraticForm_nonneg`,
  `PaperLib.NumberTheory.EllipticCurve.abs_sub_pointCount_le_two_mul_sqrt`,
  `PaperLib.NumberTheory.EllipticCurve.abs_frobeniusTrace_le_two_mul_sqrt`,
  `PaperLib.NumberTheory.EllipticCurve.abs_card_point_sub_le_two_mul_sqrt`.
* `PaperLib.NumberTheory.EllipticCurve.hasseWeilAlpha_add_hasseWeilBeta`,
  `PaperLib.NumberTheory.EllipticCurve.hasseWeilAlpha_mul_hasseWeilBeta`,
  `PaperLib.NumberTheory.EllipticCurve.hasseWeilAlpha_sq_sub`,
  `PaperLib.NumberTheory.EllipticCurve.hasseWeilBeta_sq_sub`,
  `PaperLib.NumberTheory.EllipticCurve.norm_hasseWeilAlpha`,
  `PaperLib.NumberTheory.EllipticCurve.norm_hasseWeilBeta`,
  `PaperLib.NumberTheory.EllipticCurve.hasseWeil_zetaNumerator_factor`,
  `PaperLib.NumberTheory.EllipticCurve.zetaFunction_map_complex_mul_denom`,
  `PaperLib.NumberTheory.EllipticCurve.frobeniusPowTrace_eq_hasseWeil_pow_add`,
  `PaperLib.NumberTheory.EllipticCurve.pointCount_baseChange_eq_hasseWeil`,
  `PaperLib.NumberTheory.EllipticCurve.hasseBound_frobeniusQuadraticDegree_twoSqrtQ`.
* `PaperLib.NumberTheory.EllipticCurve.formalSeries_relativeFrobeniusIsogeny`,
  `PaperLib.NumberTheory.EllipticCurve.formalGroupHom_verschiebungIsogeny`,
  `PaperLib.NumberTheory.EllipticCurve.formalSeries_verschiebungIsogeny`,
  `PaperLib.NumberTheory.EllipticCurve.coeff_one_formalSeries_verschiebungIsogeny`,
  `PaperLib.NumberTheory.EllipticCurve.isSupersingular_iff_hasseInvariant_eq_zero`,
  `PaperLib.NumberTheory.EllipticCurve.isOrdinary_iff_formalGroup_isOrdinary`,
  `PaperLib.NumberTheory.EllipticCurve.natCard_torsionBy_le_and_lt_sq`,
  `PaperLib.NumberTheory.EllipticCurve.natCard_torsionBy_lt_sq`,
  `PaperLib.NumberTheory.EllipticCurve.isSupersingular_iff_traceDivByP_pTorsionZero`,
  `PaperLib.NumberTheory.EllipticCurve.isSupersingular_tfae`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, 2009, Chapters III and V, doi:10.1007/978-0-387-09494-6.
* L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, 2nd ed., Discrete
  Mathematics and Its Applications, Chapman & Hall/CRC, 2008.
* H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper I–III*, Journal für die
  reine und angewandte Mathematik 175 (1936), 55–62, 69–88, 193–208,
  doi:10.1515/crll.1936.175.193.
* M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*, Abhandlungen aus
  dem Mathematischen Seminar der Universität Hamburg 14 (1941), 197–272,
  doi:10.1007/BF02940746.

## Tags

elliptic curve, division polynomial, Weil pairing, Hasse bound, Frobenius eigenvalue,
zeta function, Verschiebung, Hasse invariant, supersingular
-/

public section

namespace PaperLib.NumberTheory.EllipticCurve

open WeierstrassCurve TauCeti TauCeti.Isogeny

/-! ### 1. Division Polynomials, Torsion Structure, and the Weil Pairing -/

section DivisionPolyAndWeilPairing

section DivisionPoly

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- For `n : ℤ` invertible in `K`, the division polynomial `W.preΨ n` is separable,
`(W.ΨSq n).natDegree = n.natAbs ^ 2 - 1`, `psiFunctionField W.toAffine n ≠ 0`, and its square
equals `W.ΨSq n` in the function field. -/
theorem preΨ_separable_and_natDegree [W.IsElliptic] {n : ℤ} (hn : (n : K) ≠ 0) :
    (W.preΨ n).Separable ∧
      (W.ΨSq n).natDegree = n.natAbs ^ 2 - 1 ∧
      psiFunctionField W.toAffine n ≠ 0 ∧
      psiFunctionField W.toAffine n ^ 2 =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine (Polynomial.C (W.ΨSq n))) :=
  ⟨W.separable_preΨ hn, W.natDegree_ΨSq hn, psiFunctionField_ne_zero W.toAffine hn,
    psiFunctionField_sq W.toAffine n⟩

/-- A nonsingular affine point `(x, y)` on `W` is killed by `n : ℤ` if and only if
`(W.ΨSq n).eval x = 0`. -/
theorem eval_ΨSq_eq_zero_iff_torsion [DecidableEq K] {x y : K}
    (hns : W.toAffine.Nonsingular x y) (n : ℤ) :
    (W.ΨSq n).eval x = 0 ↔ n • Affine.Point.some _ _ hns = 0 := by
  rw [W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero hns n, zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero]

/-- For odd `n : ℤ`, a nonsingular affine point `(x, y)` on `W` is killed by `n` if and only if
`(W.preΨ n).eval x = 0`. -/
theorem eval_preΨ_eq_zero_iff_torsion_of_odd [DecidableEq K] {n : ℤ} (hodd : ¬Even n)
    {x y : K} (hns : W.toAffine.Nonsingular x y) :
    (W.preΨ n).eval x = 0 ↔ n • Affine.Point.some _ _ hns = 0 := by
  rw [W.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd hodd hns,
    zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero]

/-- Over a separably closed field `K`, for an elliptic curve `W` and `m : ℕ` invertible in `K`,
the `m`-torsion subgroup `E[m]` has cardinality `m ^ 2`. -/
theorem torsionBy_natCard_eq_sq [DecidableEq K] [W.IsElliptic] [IsSepClosed K] (m : ℕ)
    (hm : (m : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (m : ℤ)) = m ^ 2 := by
  have h := W.natCard_torsionBy (n := (m : ℤ)) (by simpa using hm)
  rw [Int.natAbs_natCast] at h
  convert h

/-- Over a separably closed field `K`, for an elliptic curve `W` and `m : ℕ` invertible in `K`,
the `m`-torsion subgroup `E[m]` is additively isomorphic to `ZMod m × ZMod m`. -/
theorem torsionBy_nonempty_addEquiv_prod [DecidableEq K] [W.IsElliptic] [IsSepClosed K] (m : ℕ)
    (hm : (m : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (m : ℤ) ≃+ ZMod m × ZMod m) := by
  convert W.torsion_addEquiv_prod m hm

/-- Over an arbitrary field `K`, for an elliptic curve `W` and `m : ℕ` invertible in `K`, the
Galois coefficient module `W.TorsionCoeff m` is additively isomorphic to `ZMod m × ZMod m`. -/
theorem nonempty_torsionCoeff_addEquiv_prod [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    Nonempty (W.TorsionCoeff m ≃+ ZMod m × ZMod m) := by
  classical
  have he : Nonempty (AddSubgroup.torsionBy (W⁄(SeparableClosure K)).toAffine.Point (m : ℤ) ≃+
      ZMod m × ZMod m) := by
    have hI : (fun a b ↦ Subtype.instDecidableEq a b : DecidableEq (SeparableClosure K)) =
        fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
    rw [hI]
    exact (W⁄(SeparableClosure K)).torsion_addEquiv_prod m hm.natCast_ne_zero_of_algebra
  obtain ⟨e⟩ := he
  exact ⟨(AddEquiv.torsionByCongr W.pointCoeffEquiv (m : ℤ)).symm.trans e⟩

/-- Over an arbitrary field `K`, for an elliptic curve `W` and `m : ℕ` invertible in `K`, the
Galois coefficient module `W.TorsionCoeff m` has cardinality `m ^ 2` and is additively isomorphic
to `ZMod m × ZMod m`. -/
theorem torsionCoeff_natCard_and_addEquiv_prod [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    Nat.card (W.TorsionCoeff m) = m ^ 2 ∧
      Nonempty (W.TorsionCoeff m ≃+ ZMod m × ZMod m) :=
  ⟨W.natCard_torsionCoeff hm, nonempty_torsionCoeff_addEquiv_prod W m hm⟩

end DivisionPoly

section TorsionCoeffMapAndAdjoint

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- Restriction of a morphism `f : Hom W₁.toAffine W₂.toAffine` to a `G_K`-equivariant
homomorphism `W₁.TorsionCoeff m →+[AbsoluteGaloisGroup K] W₂.TorsionCoeff m`. -/
@[expose]
noncomputable def torsionCoeffMap (f : Hom W₁.toAffine W₂.toAffine) (m : ℕ) :
    W₁.TorsionCoeff m →+[AbsoluteGaloisGroup K] W₂.TorsionCoeff m where
  toFun P :=
    ⟨f.pointCoeffMap (P : W₁.PointCoeff), by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
        AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)
  map_smul' σ P := Subtype.ext (map_smul _ σ _)

/-- Definitional unfolding of `torsionCoeffMap` on underlying `PointCoeff` points. -/
theorem torsionCoeffMap_def (f : Hom W₁.toAffine W₂.toAffine) (m : ℕ)
    (P : W₁.TorsionCoeff m) :
    torsionCoeffMap f m P =
      ⟨f.pointCoeffMap (P : W₁.PointCoeff), by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩ :=
  rfl

/-- Coercion of `torsionCoeffMap f m P` to `W₂.PointCoeff` equals `f.pointCoeffMap P`. -/
@[simp, grind =]
theorem coe_torsionCoeffMap (f : Hom W₁.toAffine W₂.toAffine) (m : ℕ)
    (P : W₁.TorsionCoeff m) :
    (torsionCoeffMap f m P : W₂.PointCoeff) = f.pointCoeffMap (P : W₁.PointCoeff) :=
  rfl

/-- Compatibility of `torsionCoeffMap` with the base-point inclusion `baseTorsionCoeff`. -/
@[simp, grind =]
theorem torsionCoeffMap_baseTorsionCoeff [DecidableEq K] (f : Hom W₁.toAffine W₂.toAffine)
    (m : ℕ) (P : AddSubgroup.torsionBy W₁.toAffine.Point m) :
    torsionCoeffMap f m (W₁.baseTorsionCoeff m P) =
      W₂.baseTorsionCoeff m ⟨f.pointMap P, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← f.pointMap_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, f.pointMap_zero]⟩ := by
  apply Subtype.ext
  rw [coe_torsionCoeffMap, W₁.coe_baseTorsionCoeff, W₂.coe_baseTorsionCoeff,
    Hom.pointCoeffMap_basePointCoeff]

/-- The identity morphism induces the identity on `W₁.TorsionCoeff m`. -/
@[simp, grind =]
theorem torsionCoeffMap_id (m : ℕ) (P : W₁.TorsionCoeff m) :
    torsionCoeffMap (Hom.id W₁.toAffine) m P = P := by
  apply Subtype.ext
  rw [coe_torsionCoeffMap, Hom.pointCoeffMap_id, DistribMulActionHom.id_apply]

/-- Composition of morphisms induces composition on `TorsionCoeff m`. -/
@[simp, grind =]
theorem torsionCoeffMap_comp {W₃ : WeierstrassCurve K} [W₃.IsElliptic]
    (g : Hom W₂.toAffine W₃.toAffine) (f : Hom W₁.toAffine W₂.toAffine)
    (m : ℕ) (P : W₁.TorsionCoeff m) :
    torsionCoeffMap (g.comp f) m P = torsionCoeffMap g m (torsionCoeffMap f m P) := by
  apply Subtype.ext
  rw [coe_torsionCoeffMap, coe_torsionCoeffMap, coe_torsionCoeffMap, Hom.pointCoeffMap_comp,
    DistribMulActionHom.comp_apply]

/-- Right nondegeneracy of `WeierstrassCurve.torsionCoeffWeilPairing`: if `e_m(P, Q) = 0` for
every `P`, then `Q = 0`. -/
theorem torsionCoeffWeilPairing_nondegenerate_right (W : WeierstrassCurve K) [W.IsElliptic]
    (m : ℕ) (hm : IsUnit (m : K)) {Q : W.TorsionCoeff m}
    (hQ : ∀ P : W.TorsionCoeff m, W.torsionCoeffWeilPairing m hm P Q = 0) :
    Q = 0 := by
  refine W.torsionCoeffWeilPairing_nondegenerate m hm fun P ↦ ?_
  rw [← W.neg_torsionCoeffWeilPairing m hm P Q, hQ P, neg_zero]

/-- Adjointness of `WeierstrassCurve.torsionCoeffWeilPairing` under an isogeny `φ : W₁ → W₂` and
its dual `φ.dual`: `e_m(φ P, Q) = e_m(P, φ̂ Q)`. -/
theorem torsionCoeffWeilPairing_eq_dual (φ : Isogeny W₁.toAffine W₂.toAffine)
    (m : ℕ) (hm : IsUnit (m : K)) (P : W₁.TorsionCoeff m) (Q : W₂.TorsionCoeff m) :
    W₂.torsionCoeffWeilPairing m hm (torsionCoeffMap (Hom.ofIsogeny φ) m P) Q =
      W₁.torsionCoeffWeilPairing m hm P (torsionCoeffMap (Hom.ofIsogeny φ.dual) m Q) := by
  classical
  have := hm.neZero_natCast
  have hm' : (m : SeparableClosure K) ≠ 0 := hm.natCast_ne_zero_of_algebra
  rw [W₂.torsionCoeffWeilPairing_apply m hm hm', W₁.torsionCoeffWeilPairing_apply m hm hm']
  refine (φ.map (algebraMap K (SeparableClosure K))).weilPairing_eq_weilPairing_dual m hm' ?_ ?_
  · simp only [AddEquiv.torsionByCongr_symm_apply_coe, coe_torsionCoeffMap,
      Hom.pointCoeffEquiv_symm_pointCoeffMap, Hom.ofIsogeny_map]
    rfl
  · simp only [AddEquiv.torsionByCongr_symm_apply_coe, coe_torsionCoeffMap,
      Hom.pointCoeffEquiv_symm_pointCoeffMap, Hom.ofIsogeny_map, ← dual_map]
    rfl

/-- An isogeny `φ : W₁ → W₂` scales `torsionCoeffWeilPairing` by its degree:
`e_m(φ P, φ Q) = deg φ • e_m(P, Q)`. -/
theorem torsionCoeffWeilPairing_degree_nsmul (φ : Isogeny W₁.toAffine W₂.toAffine)
    (m : ℕ) (hm : IsUnit (m : K)) (P Q : W₁.TorsionCoeff m) :
    W₂.torsionCoeffWeilPairing m hm
        (torsionCoeffMap (Hom.ofIsogeny φ) m P)
        (torsionCoeffMap (Hom.ofIsogeny φ) m Q) =
      φ.degree • W₁.torsionCoeffWeilPairing m hm P Q := by
  rw [torsionCoeffWeilPairing_eq_dual φ m hm P (torsionCoeffMap (Hom.ofIsogeny φ) m Q)]
  have hcomp : torsionCoeffMap (Hom.ofIsogeny φ.dual) m
      (torsionCoeffMap (Hom.ofIsogeny φ) m Q) = φ.degree • Q := by
    apply Subtype.ext
    rw [← torsionCoeffMap_comp, coe_torsionCoeffMap, ofIsogeny_dual_comp_ofIsogeny,
      Hom.pointCoeffMap_nsmul, Hom.pointCoeffMap_id, DistribMulActionHom.id_apply,
      AddSubgroup.coe_nsmul]
  rw [hcomp, map_nsmul]

end TorsionCoeffMapAndAdjoint

section RationalWeilPairingGalois

private theorem rationalWeilPairing_map_ringHom {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [DecidableEq L₁] [DecidableEq L₂] (f : L₁ →+* L₂) (W₁ : WeierstrassCurve L₁)
    [W₁.IsElliptic] (m : ℕ) (hm : IsUnit (m : L₁))
    {P Q : AddSubgroup.torsionBy W₁.toAffine.Point (m : ℤ)}
    {P' Q' : AddSubgroup.torsionBy (W₁.map f).toAffine.Point (m : ℤ)}
    (hP : (P' : (W₁.map f).toAffine.Point) = (P : W₁.toAffine.Point).mapAlong f f.injective)
    (hQ : (Q' : (W₁.map f).toAffine.Point) = (Q : W₁.toAffine.Point).mapAlong f f.injective) :
    rationalWeilPairing (W₁.map f) m (by simpa only [map_natCast] using hm.map f) P' Q' =
      Additive.ofMul (restrictRootsOfUnity f m (rationalWeilPairing W₁ m hm P Q).toMul) := by
  let _ : Algebra L₁ L₂ := f.toAlgebra
  have hmap (R : W₁.toAffine.Point) :
      W₁.toAffine.pointMap L₂ R = R.mapAlong f f.injective := by
    rcases R with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, map_zero, Affine.Point.mapAlong_zero]
      rfl
    · simp only [Affine.pointMap_some, Affine.Point.mapAlong_some]
      rfl
  exact rationalWeilPairing_pointMap W₁ m hm (L := L₂) (P := P) (Q := Q) (P' := P') (Q' := Q')
    (hP.trans (hmap P).symm) (hQ.trans (hmap Q).symm)

private theorem rationalWeilPairing_cast {L : Type*} [Field L] [DecidableEq L]
    {V₁ V₂ : WeierstrassCurve L} [V₁.IsElliptic] [V₂.IsElliptic] (h : V₁ = V₂)
    (m : ℕ) (hm : IsUnit (m : L))
    (P Q : AddSubgroup.torsionBy V₁.toAffine.Point (m : ℤ))
    (P' Q' : AddSubgroup.torsionBy V₂.toAffine.Point (m : ℤ))
    (hP : (P' : V₂.toAffine.Point) =
      cast (congrArg (fun V : WeierstrassCurve L ↦ V.toAffine.Point) h) (P : V₁.toAffine.Point))
    (hQ : (Q' : V₂.toAffine.Point) =
      cast (congrArg (fun V : WeierstrassCurve L ↦ V.toAffine.Point) h) (Q : V₁.toAffine.Point)) :
    rationalWeilPairing V₂ m hm P' Q' = rationalWeilPairing V₁ m hm P Q := by
  subst h
  have hP' : P' = P := Subtype.ext hP
  have hQ' : Q' = Q := Subtype.ext hQ
  rw [hP', hQ']

/-- For ANY extension `L / K` (in particular any Galois extension, with no separable-closure
assumption), `TauCeti.Isogeny.rationalWeilPairing` on `W⁄L` is equivariant with respect to the
`K`-automorphism action `W.torsionGaloisAction m σ` and `restrictRootsOfUnity σ m`. -/
theorem rationalWeilPairing_torsionGaloisAction {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ)
    (hm : IsUnit (m : K)) (σ : L ≃ₐ[K] L)
    (S T : AddSubgroup.torsionBy (W⁄L).toAffine.Point (m : ℤ)) :
    rationalWeilPairing (W⁄L) m (by simpa using hm.map (algebraMap K L))
        (Multiplicative.toAdd (W.torsionGaloisAction m σ) S)
        (Multiplicative.toAdd (W.torsionGaloisAction m σ) T) =
      Additive.ofMul (restrictRootsOfUnity σ m
        (rationalWeilPairing (W⁄L) m (by simpa using hm.map (algebraMap K L)) S T).toMul) := by
  have hWL : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  have hW : (W⁄L).map σ.toRingEquiv.toRingHom = W⁄L := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    ext x
    exact σ.commutes x
  have hmL : IsUnit (m : L) := by simpa using hm.map (algebraMap K L)
  have hcast := rationalWeilPairing_cast hW m hmL
    ((W⁄L).torsionMapAlong σ.toRingEquiv.toRingHom m S)
    ((W⁄L).torsionMapAlong σ.toRingEquiv.toRingHom m T)
    (Multiplicative.toAdd (W.torsionGaloisAction m σ) S)
    (Multiplicative.toAdd (W.torsionGaloisAction m σ) T) ?_ ?_
  · rw [hcast]
    exact rationalWeilPairing_map_ringHom σ.toRingEquiv.toRingHom (W⁄L) m hmL
      (coe_torsionMapAlong_apply (W⁄L) σ.toRingEquiv.toRingHom m S)
      (coe_torsionMapAlong_apply (W⁄L) σ.toRingEquiv.toRingHom m T)
  · rw [torsionGaloisAction_apply_coe, pointGaloisAction_apply, coe_torsionMapAlong_apply]
    rcases (S : (W⁄L).toAffine.Point) with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, Affine.Point.map_zero, Affine.Point.mapAlong_zero,
        Affine.Point.cast_zero hW]
    · rw [Affine.Point.map_some, Affine.Point.mapAlong_some, Affine.Point.cast_some hW]
      rfl
  · rw [torsionGaloisAction_apply_coe, pointGaloisAction_apply, coe_torsionMapAlong_apply]
    rcases (T : (W⁄L).toAffine.Point) with _ | ⟨x, y, h⟩
    · rw [← Affine.Point.zero_def, Affine.Point.map_zero, Affine.Point.mapAlong_zero,
        Affine.Point.cast_zero hW]
    · rw [Affine.Point.map_some, Affine.Point.mapAlong_some, Affine.Point.cast_some hW]
      rfl

/-- Complete alternating bilinear Galois-equivariant package for `rationalWeilPairing` over ANY
field extension `L / K` (including any finite or infinite Galois extension `L / K` without assuming
`L` is separably closed). -/
theorem rationalWeilPairing_alternatingBilinear_galoisEquiv {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ)
    (hm : IsUnit (m : K)) :
    let hmL : IsUnit (m : L) := by simpa using hm.map (algebraMap K L)
    (∀ S₁ S₂ T, rationalWeilPairing (W⁄L) m hmL (S₁ + S₂) T =
        rationalWeilPairing (W⁄L) m hmL S₁ T + rationalWeilPairing (W⁄L) m hmL S₂ T) ∧
      (∀ S T₁ T₂, rationalWeilPairing (W⁄L) m hmL S (T₁ + T₂) =
        rationalWeilPairing (W⁄L) m hmL S T₁ + rationalWeilPairing (W⁄L) m hmL S T₂) ∧
      (∀ S, rationalWeilPairing (W⁄L) m hmL S S = 0) ∧
      (∀ S T, -rationalWeilPairing (W⁄L) m hmL S T = rationalWeilPairing (W⁄L) m hmL T S) ∧
      (∀ (σ : L ≃ₐ[K] L) S T,
        rationalWeilPairing (W⁄L) m hmL
            (Multiplicative.toAdd (W.torsionGaloisAction m σ) S)
            (Multiplicative.toAdd (W.torsionGaloisAction m σ) T) =
          Additive.ofMul (restrictRootsOfUnity σ m
            (rationalWeilPairing (W⁄L) m hmL S T).toMul)) := by
  intro hmL
  refine ⟨fun S₁ S₂ T ↦ by simp, fun S T₁ T₂ ↦ map_add (rationalWeilPairing (W⁄L) m hmL S) T₁ T₂,
    fun S ↦ rationalWeilPairing_self (W⁄L) m hmL S,
    fun S T ↦ by rw [rationalWeilPairing_swap (W⁄L) m hmL S T, neg_neg],
    fun σ S T ↦ rationalWeilPairing_torsionGaloisAction W m hm σ S T⟩

end RationalWeilPairingGalois

section HeadlineWeilPairing

/-- Companion theorem for the Weil pairing under isogenies: adjointness under dual isogenies,
scaling by `φ.degree`, and `det (f|_{E[m]}) = deg f (mod m)` over a separably closed field `L`
where `(m : L) ≠ 0`. -/
theorem weilPairing_eq_dual_and_det_degree {L : Type*} [Field L] [DecidableEq L] [IsSepClosed L]
    {W₁ W₂ : WeierstrassCurve.Affine L} [W₁.IsElliptic] [W₂.IsElliptic] (m : ℕ) [NeZero m]
    (hm : (m : L) ≠ 0) (φ : Isogeny W₁ W₂) (f : Hom W₁ W₁) :
    (∀ (S : Submodule.torsionBy ℤ W₁.Point (m : ℤ))
        (T : Submodule.torsionBy ℤ W₂.Point (m : ℤ))
        (S' : Submodule.torsionBy ℤ W₂.Point (m : ℤ))
        (T' : Submodule.torsionBy ℤ W₁.Point (m : ℤ)),
      (Hom.ofIsogeny φ).pointMap S = S' → (Hom.ofIsogeny φ.dual).pointMap T = T' →
        weilPairing W₂ m hm S' T = weilPairing W₁ m hm S T') ∧
      (∀ (S T : Submodule.torsionBy ℤ W₁.Point (m : ℤ))
          (S' T' : Submodule.torsionBy ℤ W₂.Point (m : ℤ)),
        (Hom.ofIsogeny φ).pointMap S = S' → (Hom.ofIsogeny φ).pointMap T = T' →
          weilPairing W₂ m hm S' T' = φ.degree • weilPairing W₁ m hm S T) ∧
      LinearMap.det (f.torsionLinearMap m) = (f.degree : ZMod m) :=
  ⟨fun _ _ _ _ hS hT ↦ φ.weilPairing_eq_weilPairing_dual m hm hS hT,
    fun _ _ _ _ hS hT ↦ φ.weilPairing_eq_degree_nsmul_weilPairing m hm hS hT,
    Hom.det_torsionLinearMap hm f⟩

/-- **Complete Weil pairing package (`weilPairing_alternatingBilinear_galoisEquiv`)**:
For an elliptic curve `W` over a field `K`, an integer `m : ℕ` invertible in `K`, and any
separably closed extension `L / K` (in particular any separably closed Galois extension such as
`SeparableClosure K`), both:
1. `W.torsionCoeffWeilPairing m hm` on `W.TorsionCoeff m` into `KummerCoeff K m` with
   `AbsoluteGaloisGroup K`-action, and
2. `TauCeti.Isogeny.weilPairing (W⁄L) m hmL` on `(W⁄L)[m]` into `Additive (rootsOfUnity m L)` with
   `W.torsionGaloisAction m`
are bilinear (`map_add` in both coordinates), alternating (`e(P, P) = 0`), skew-symmetric
(`-e(P, Q) = e(Q, P)`), nondegenerate in both arguments, and Galois-equivariant, with torsion
cardinality `m ^ 2` and group structure `(ZMod m) × (ZMod m)`. -/
theorem weilPairing_alternatingBilinear_galoisEquiv {K L : Type*} [Field K] [Field L]
    [DecidableEq L] [Algebra K L] [IsSepClosed L] (W : WeierstrassCurve K) [W.IsElliptic]
    (m : ℕ) [NeZero m] (hm : IsUnit (m : K)) :
    let hmL : (m : L) ≠ 0 := by simpa using (hm.map (algebraMap K L)).ne_zero
    ((∀ P₁ P₂ Q, W.torsionCoeffWeilPairing m hm (P₁ + P₂) Q =
        W.torsionCoeffWeilPairing m hm P₁ Q + W.torsionCoeffWeilPairing m hm P₂ Q) ∧
      (∀ P Q₁ Q₂, W.torsionCoeffWeilPairing m hm P (Q₁ + Q₂) =
        W.torsionCoeffWeilPairing m hm P Q₁ + W.torsionCoeffWeilPairing m hm P Q₂) ∧
      (∀ P, W.torsionCoeffWeilPairing m hm P P = 0) ∧
      (∀ P Q, -W.torsionCoeffWeilPairing m hm P Q = W.torsionCoeffWeilPairing m hm Q P) ∧
      (∀ P, (∀ Q, W.torsionCoeffWeilPairing m hm P Q = 0) → P = 0) ∧
      (∀ Q, (∀ P, W.torsionCoeffWeilPairing m hm P Q = 0) → Q = 0) ∧
      (∀ (σ : AbsoluteGaloisGroup K) P Q,
        W.torsionCoeffWeilPairing m hm (σ • P) (σ • Q) =
          σ • W.torsionCoeffWeilPairing m hm P Q) ∧
      Nat.card (W.TorsionCoeff m) = m ^ 2) ∧
    ((∀ S₁ S₂ T, weilPairing (W⁄L) m hmL (S₁ + S₂) T =
        weilPairing (W⁄L) m hmL S₁ T + weilPairing (W⁄L) m hmL S₂ T) ∧
      (∀ S T₁ T₂, weilPairing (W⁄L) m hmL S (T₁ + T₂) =
        weilPairing (W⁄L) m hmL S T₁ + weilPairing (W⁄L) m hmL S T₂) ∧
      (∀ S, weilPairing (W⁄L) m hmL S S = 0) ∧
      (∀ S T, -weilPairing (W⁄L) m hmL S T = weilPairing (W⁄L) m hmL T S) ∧
      (∀ S, (∀ T, weilPairing (W⁄L) m hmL S T = 0) → S = 0) ∧
      (∀ T, (∀ S, weilPairing (W⁄L) m hmL S T = 0) → T = 0) ∧
      (∀ (σ : L ≃ₐ[K] L) S T,
        weilPairing (W⁄L) m hmL
            (Multiplicative.toAdd (W.torsionGaloisAction m σ) S)
            (Multiplicative.toAdd (W.torsionGaloisAction m σ) T) =
          Additive.ofMul (restrictRootsOfUnity σ m
            (weilPairing (W⁄L) m hmL S T).toMul)) ∧
      Nat.card (AddSubgroup.torsionBy (W⁄L).toAffine.Point (m : ℤ)) = m ^ 2 ∧
      Nonempty (AddSubgroup.torsionBy (W⁄L).toAffine.Point (m : ℤ) ≃+ ZMod m × ZMod m)) := by
  have hmL : (m : L) ≠ 0 := by simpa using (hm.map (algebraMap K L)).ne_zero
  have hWL : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  refine ⟨⟨fun P₁ P₂ Q ↦ by simp,
    fun P Q₁ Q₂ ↦ map_add (W.torsionCoeffWeilPairing m hm P) Q₁ Q₂,
    fun P ↦ W.torsionCoeffWeilPairing_self m hm P,
    fun P Q ↦ W.neg_torsionCoeffWeilPairing m hm P Q,
    fun P hP ↦ W.torsionCoeffWeilPairing_nondegenerate m hm hP,
    fun Q hQ ↦ torsionCoeffWeilPairing_nondegenerate_right W m hm hQ,
    fun σ P Q ↦ W.torsionCoeffWeilPairing_smul m hm σ P Q,
    W.natCard_torsionCoeff hm⟩,
    ⟨fun S₁ S₂ T ↦ by simp, fun S T₁ T₂ ↦ map_add (weilPairing (W⁄L) m hmL S) T₁ T₂,
      fun S ↦ weilPairing_self (W⁄L) m hmL S,
      fun S T ↦ neg_weilPairing (W⁄L) m hmL S T,
      fun S hS ↦ weilPairing_nondegenerate (W⁄L) m hmL hS,
      fun T hT ↦ eq_zero_of_forall_weilPairing_eq_zero (W⁄L) m hmL hT,
      fun σ S T ↦ W.weilPairing_torsionGaloisAction m hmL σ S T,
      torsionBy_natCard_eq_sq (W⁄L) m hmL,
      torsionBy_nonempty_addEquiv_prod (W⁄L) m hmL⟩⟩

/-- Explicit `E[2]` non-triviality witness on the congruent number curve `y² = x³ - x` over any
field `K` with `(2 : K) ≠ 0`: the rational `2`-torsion points `P₀ = (0, 0)` and `P₁ = (1, 0)` are
distinct and nonzero, pair to `-1 ≠ 1` under `rationalWeilPairing`, and map to `TauCeti.mu2NegOne`
under `torsionCoeffWeilPairing`. -/
private theorem congruentNumberCurve_weilPairing_two_witness {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    let W : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩
    ∃ (_ : W.IsElliptic) (h2u : IsUnit ((2 : ℕ) : K))
      (P₀ P₁ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)),
      (P₀ : W.toAffine.Point).xCoord = 0 ∧ (P₀ : W.toAffine.Point).yCoord = 0 ∧
      (P₁ : W.toAffine.Point).xCoord = 1 ∧ (P₁ : W.toAffine.Point).yCoord = 0 ∧
      P₀ ≠ 0 ∧ P₁ ≠ 0 ∧ P₀ ≠ P₁ ∧
      W.torsionCoeffWeilPairing 2 h2u (W.baseTorsionCoeff 2 P₀) (W.baseTorsionCoeff 2 P₁) =
        mu2NegOne ∧
      W.torsionCoeffWeilPairing 2 h2u (W.baseTorsionCoeff 2 P₀) (W.baseTorsionCoeff 2 P₁) ≠ 0 ∧
      ((rationalWeilPairing W 2 h2u P₀ P₁).toMul : Kˣ) = (-1 : Kˣ) ∧
      ((rationalWeilPairing W 2 h2u P₀ P₁).toMul.1 : K) ≠ 1 := by
  intro W
  have hΔ : W.Δ = 64 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    ring
  have hEll : W.IsElliptic := by
    rw [isElliptic_iff, hΔ]
    convert (Ne.isUnit h2).pow 6 using 1
    norm_num
  have h2u : IsUnit ((2 : ℕ) : K) := by
    simpa only [Nat.cast_ofNat] using Ne.isUnit h2
  have hns0 : W.toAffine.Nonsingular 0 0 :=
    Affine.nonsingular_zero.mpr ⟨rfl, Or.inr (by simp [W])⟩
  have heq1 : W.toAffine.Equation 1 0 := by
    rw [Affine.equation_iff]
    simp only [W]
    ring
  have hns1 : W.toAffine.Nonsingular 1 0 :=
    (W.toAffine.equation_iff_nonsingular).mp heq1
  have ht0 : (2 : ℤ) • Affine.Point.some _ _ hns0 = 0 := by
    rw [ofNat_zsmul, two_nsmul, Affine.Point.some_add_self_eq_zero_iff]
    simp [Affine.polynomialY, W]
  have ht1 : (2 : ℤ) • Affine.Point.some _ _ hns1 = 0 := by
    rw [ofNat_zsmul, two_nsmul, Affine.Point.some_add_self_eq_zero_iff]
    simp [Affine.polynomialY, W]
  let P₀ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    ⟨.some 0 0 hns0, (Submodule.mem_torsionBy_iff _ _).mpr ht0⟩
  let P₁ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    ⟨.some 1 0 hns1, (Submodule.mem_torsionBy_iff _ _).mpr ht1⟩
  have hP0_ne : P₀ ≠ 0 := fun h ↦ Affine.Point.some_ne_zero hns0 (congrArg Subtype.val h)
  have hP1_ne : P₁ ≠ 0 := fun h ↦ Affine.Point.some_ne_zero hns1 (congrArg Subtype.val h)
  have hP01_ne : P₀ ≠ P₁ := fun h ↦ by
    have := congrArg Subtype.val h
    simp [P₀, P₁, Affine.Point.some.injEq] at this
  have hB0_ne : W.baseTorsionCoeff 2 P₀ ≠ 0 := fun h ↦
    hP0_ne (W.baseTorsionCoeff_injective 2 (h.trans (map_zero _).symm))
  have hB1_ne : W.baseTorsionCoeff 2 P₁ ≠ 0 := fun h ↦
    hP1_ne (W.baseTorsionCoeff_injective 2 (h.trans (map_zero _).symm))
  have hB01_ne : W.baseTorsionCoeff 2 P₀ ≠ W.baseTorsionCoeff 2 P₁ := fun h ↦
    hP01_ne (W.baseTorsionCoeff_injective 2 h)
  have hpair : W.torsionCoeffWeilPairing 2 h2u
      (W.baseTorsionCoeff 2 P₀) (W.baseTorsionCoeff 2 P₁) = mu2NegOne :=
    W.torsionCoeffWeilPairing_two_eq_mu2NegOne h2u hB0_ne hB1_ne hB01_ne
  let _ : Invertible (2 : K) := h2u.invertible
  have hpair_ne : W.torsionCoeffWeilPairing 2 h2u
      (W.baseTorsionCoeff 2 P₀) (W.baseTorsionCoeff 2 P₁) ≠ 0 := by
    rw [hpair]
    exact mu2NegOne_ne_zero
  have hrat : rationalWeilPairing W 2 h2u P₀ P₁ =
      Additive.ofMul (rootsOfUnity.mkOfPowEq (-1 : K) (by simp)) := by
    rw [rationalWeilPairing_eq_iff, hpair]
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    simp [toMul_mu2NegOne, restrictRootsOfUnity_coe_apply]
  have hrat_val : ((rationalWeilPairing W 2 h2u P₀ P₁).toMul : Kˣ) = (-1 : Kˣ) := by
    rw [hrat]
    exact Units.ext (by simp)
  have hneg1_ne : (-1 : K) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  refine ⟨hEll, h2u, P₀, P₁, Affine.Point.xCoord_some hns0, Affine.Point.yCoord_some hns0,
    Affine.Point.xCoord_some hns1, Affine.Point.yCoord_some hns1, hP0_ne, hP1_ne, hP01_ne,
    hpair, hpair_ne, hrat_val, ?_⟩
  rw [hrat_val, Units.val_neg, Units.val_one]
  exact hneg1_ne

/-- Rational specialization of `congruentNumberCurve_weilPairing_two_witness` over `ℚ`. -/
private theorem congruentNumberCurve_weilPairing_two_witness_rat :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
    ∃ (_ : W.IsElliptic) (h2u : IsUnit ((2 : ℕ) : ℚ))
      (P₀ P₁ : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)),
      P₀ ≠ 0 ∧ P₁ ≠ 0 ∧ P₀ ≠ P₁ ∧
      W.torsionCoeffWeilPairing 2 h2u (W.baseTorsionCoeff 2 P₀) (W.baseTorsionCoeff 2 P₁) =
        mu2NegOne ∧
      ((rationalWeilPairing W 2 h2u P₀ P₁).toMul : ℚˣ) = (-1 : ℚˣ) := by
  obtain ⟨hEll, h2u, P₀, P₁, _, _, _, _, h0, h1, h01, hpair, _, hrat, _⟩ :=
    congruentNumberCurve_weilPairing_two_witness (K := ℚ) (by norm_num)
  exact ⟨hEll, h2u, P₀, P₁, h0, h1, h01, hpair, hrat⟩

end HeadlineWeilPairing

end DivisionPolyAndWeilPairing

/-! ### 2. Cauchy–Schwarz on `Hom`, the Hasse Bound, and Frobenius Eigenvalues -/

section HasseBoundAndEigenvalues

section DegreeCauchySchwarz

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- **Polar expansion of the degree quadratic form** on `Hom W₁ W₂`:
`deg (r • f + s • g) = r² deg f + r s · polar deg f g + s² deg g`. -/
theorem degree_zsmul_add_zsmul (f g : Hom W₁ W₂) (r s : ℤ) :
    ((r • f + s • g).degree : ℤ) =
      (f.degree : ℤ) * r ^ 2 +
        QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g * (r * s) +
        (g.degree : ℤ) * s ^ 2 := by
  have h1 := Hom.degreeForm_apply (r • f + s • g)
  have h2 := QuadraticMap.map_add (Hom.degreeForm W₁ W₂) (r • f) (s • g)
  rw [h1, QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, Hom.degreeForm_apply, Hom.degreeForm_apply] at h2
  have hpol : QuadraticMap.polar ⇑(Hom.degreeForm W₁ W₂) f g =
      QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g := by
    simp [QuadraticMap.polar, Hom.degreeForm_apply]
  rw [hpol] at h2
  simp only [zsmul_eq_mul, Int.cast_id] at h2
  rw [h2]
  ring

/-- **Cauchy–Schwarz inequality for `Hom.degreeForm`** (integer square form):
`(polar deg f g)² ≤ 4 · deg f · deg g`. -/
theorem polar_degree_sq_le_four_mul (f g : Hom W₁ W₂) :
    QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g ^ 2 ≤
      4 * (f.degree : ℤ) * (g.degree : ℤ) := by
  set p := QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g
  rcases eq_or_ne f.degree 0 with hf0 | hf0
  · have hf : f = 0 := (Hom.degree_eq_zero_iff f).mp hf0
    have hp0 : p = 0 := by
      simp [p, hf, QuadraticMap.polar, Hom.degree_zero]
    rw [hp0, hf0]
    simp
  · have hfpos : (0 : ℤ) < f.degree := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf0)
    have hnn : (0 : ℤ) ≤ ((-p) • f + (2 * (f.degree : ℤ)) • g).degree := Int.natCast_nonneg _
    rw [degree_zsmul_add_zsmul f g (-p) (2 * (f.degree : ℤ))] at hnn
    have hfac : (f.degree : ℤ) * (-p) ^ 2 + p * (-p * (2 * (f.degree : ℤ))) +
        (g.degree : ℤ) * (2 * (f.degree : ℤ)) ^ 2 =
        (f.degree : ℤ) * (4 * (f.degree : ℤ) * (g.degree : ℤ) - p ^ 2) := by
      ring
    rw [hfac] at hnn
    nlinarith

/-- **Cauchy–Schwarz inequality for `Hom.degreeForm`** (real square-root form):
`|deg (f + g) - deg f - deg g| ≤ 2 √(deg f · deg g)`. -/
theorem abs_polar_degree_le_two_mul_sqrt (f g : Hom W₁ W₂) :
    |((f + g).degree : ℝ) - (f.degree : ℝ) - (g.degree : ℝ)| ≤
      2 * Real.sqrt ((f.degree : ℝ) * (g.degree : ℝ)) := by
  have hsq_int := polar_degree_sq_le_four_mul f g
  have hsq_real : (((f + g).degree : ℝ) - (f.degree : ℝ) - (g.degree : ℝ)) ^ 2 ≤
      (2 * Real.sqrt ((f.degree : ℝ) * (g.degree : ℝ))) ^ 2 := by
    have hpol : ((f + g).degree : ℝ) - (f.degree : ℝ) - (g.degree : ℝ) =
        ((QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g : ℤ) : ℝ) := by
      simp only [QuadraticMap.polar, Int.cast_sub, Int.cast_natCast]
    rw [hpol, mul_pow, Real.sq_sqrt (by positivity)]
    have hreal : ((QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g : ℤ) : ℝ) ^ 2 ≤
        4 * (f.degree : ℝ) * (g.degree : ℝ) := by
      have hc : ((QuadraticMap.polar (fun h : Hom W₁ W₂ ↦ (h.degree : ℤ)) f g ^ 2 : ℤ) : ℝ) ≤
          ((4 * (f.degree : ℤ) * (g.degree : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hsq_int
      rwa [Int.cast_pow, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_natCast] at hc
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_real (by positivity))

end DegreeCauchySchwarz

section FrobeniusQuadraticAndEigenvalues

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)

/-- The Frobenius quadratic form `q r² - a_q r s + s²` attached to a Weierstrass curve `W` over
a finite field `F` of cardinality `q = Nat.card F` and Frobenius trace `a_q = W.frobeniusTrace`. -/
noncomputable def frobeniusQuadraticForm (r s : ℤ) : ℤ :=
  (Nat.card F : ℤ) * r ^ 2 - W.frobeniusTrace * (r * s) + s ^ 2

/-- Defining formula for `frobeniusQuadraticForm`. -/
theorem frobeniusQuadraticForm_def (r s : ℤ) :
    frobeniusQuadraticForm W r s =
      (Nat.card F : ℤ) * r ^ 2 - W.frobeniusTrace * (r * s) + s ^ 2 :=
  (rfl)

/-- Evaluation formula for `frobeniusQuadraticForm`. -/
@[grind =]
theorem frobeniusQuadraticForm_apply (r s : ℤ) :
    frobeniusQuadraticForm W r s =
      (Nat.card F : ℤ) * r ^ 2 - W.frobeniusTrace * (r * s) + s ^ 2 :=
  (rfl)

/-- Over an elliptic curve `W`, `frobeniusQuadraticForm W r s` equals the degree of the
endomorphism `r • (-π) + s • id` directly over `F`. -/
theorem frobeniusQuadraticForm_eq_degree [W.IsElliptic] (r s : ℤ) :
    frobeniusQuadraticForm W r s =
      ((r • (-Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) +
        s • Hom.id W.toAffine).degree : ℤ) := by
  let f : Hom W.toAffine W.toAffine := -Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  let g : Hom W.toAffine W.toAffine := Hom.id W.toAffine
  have hf : f.degree = Nat.card F := by
    simp [f]
  have hg : g.degree = 1 := by
    simp [g]
  have hfg : (f + g).degree = W.pointCount := by
    have heq : f + g = Hom.ofIsogeny (oneSubFrobeniusIsogeny W.toAffine) := by
      rw [ofIsogeny_oneSubFrobeniusIsogeny, Hom.one_def]
      dsimp only [f, g]
      abel
    rw [heq, Hom.degree_ofIsogeny, degree_oneSubFrobeniusIsogeny_eq_pointCount]
  have hpol : QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f g =
      -W.frobeniusTrace := by
    simp [QuadraticMap.polar, hfg, hf, hg, frobeniusTrace_def]
    ring
  rw [degree_zsmul_add_zsmul f g r s, hf, hg, hpol, frobeniusQuadraticForm_apply]
  ring

/-- The Frobenius quadratic form is nonnegative everywhere on `ℤ × ℤ`. -/
theorem frobeniusQuadraticForm_nonneg [W.IsElliptic] (r s : ℤ) :
    0 ≤ frobeniusQuadraticForm W r s := by
  rw [frobeniusQuadraticForm_eq_degree]
  exact Int.natCast_nonneg _

/-- **Hasse's bound on `W.pointCount`**: `|q + 1 - #E(𝔽_q)| ≤ 2√q`. -/
theorem abs_sub_pointCount_le_two_mul_sqrt [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - W.pointCount| ≤ 2 * Real.sqrt (Nat.card F) := by
  let f : Hom W.toAffine W.toAffine := -Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  let g : Hom W.toAffine W.toAffine := Hom.id W.toAffine
  have hcs := abs_polar_degree_le_two_mul_sqrt f g
  have hf : f.degree = Nat.card F := by simp [f]
  have hg : g.degree = 1 := by simp [g]
  have hfg : (f + g).degree = W.pointCount := by
    have heq : f + g = Hom.ofIsogeny (oneSubFrobeniusIsogeny W.toAffine) := by
      rw [ofIsogeny_oneSubFrobeniusIsogeny, Hom.one_def]
      dsimp only [f, g]
      abel
    rw [heq, Hom.degree_ofIsogeny, degree_oneSubFrobeniusIsogeny_eq_pointCount]
  rw [hf, hg, hfg, Nat.cast_one, mul_one] at hcs
  have heq : |(Nat.card F : ℝ) + 1 - W.pointCount| =
      |(W.pointCount : ℝ) - (Nat.card F : ℝ) - 1| := by
    rw [← abs_neg]
    ring_nf
  rw [heq]
  exact hcs

/-- **Hasse's bound on the Frobenius trace**: `|a_q| ≤ 2√q`. -/
theorem abs_frobeniusTrace_le_two_mul_sqrt [W.IsElliptic] :
    |(W.frobeniusTrace : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
  have h := abs_sub_pointCount_le_two_mul_sqrt W
  rwa [show (W.frobeniusTrace : ℝ) = (Nat.card F : ℝ) + 1 - W.pointCount by
    simp [frobeniusTrace_def]]

/-- **Hasse's bound on `Nat.card W.toAffine.Point`**: `|#E(𝔽_q) - (q + 1)| ≤ 2√q`. -/
theorem abs_card_point_sub_le_two_mul_sqrt [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Nat.card F) := by
  rw [← W.pointCount_eq_card_point, ← abs_neg]
  simpa only [neg_sub, add_sub_assoc] using abs_sub_pointCount_le_two_mul_sqrt W

/-- First complex Frobenius eigenvalue `α` of `W`: a root of `X² - a_q X + q`. -/
noncomputable def hasseWeilAlpha : ℂ :=
  ((W.frobeniusTrace : ℂ) +
    Complex.I * ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ)) / 2

/-- Second complex Frobenius eigenvalue `β` of `W`: the conjugate root of `X² - a_q X + q`. -/
noncomputable def hasseWeilBeta : ℂ :=
  ((W.frobeniusTrace : ℂ) -
    Complex.I * ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ)) / 2

/-- Defining formula for `hasseWeilAlpha`. -/
theorem hasseWeilAlpha_def :
    hasseWeilAlpha W =
      ((W.frobeniusTrace : ℂ) +
        Complex.I *
          ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ)) / 2 :=
  (rfl)

/-- Defining formula for `hasseWeilBeta`. -/
theorem hasseWeilBeta_def :
    hasseWeilBeta W =
      ((W.frobeniusTrace : ℂ) -
        Complex.I *
          ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ)) / 2 :=
  (rfl)

/-- The sum of the Frobenius eigenvalues is the Frobenius trace: `α + β = a_q`. -/
@[simp, grind =]
theorem hasseWeilAlpha_add_hasseWeilBeta :
    hasseWeilAlpha W + hasseWeilBeta W = (W.frobeniusTrace : ℂ) := by
  rw [hasseWeilAlpha_def, hasseWeilBeta_def]
  ring

/-- The product of the Frobenius eigenvalues is `q`: `α * β = q`. -/
@[simp, grind =]
theorem hasseWeilAlpha_mul_hasseWeilBeta :
    hasseWeilAlpha W * hasseWeilBeta W = (Nat.card F : ℂ) := by
  have hHasse : 0 ≤ 4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2 := by
    have h : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
      exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
    linarith
  have hsq :
      ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 =
        4 * (Nat.card F : ℂ) - (W.frobeniusTrace : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hHasse]
    push_cast
    ring
  rw [hasseWeilAlpha_def, hasseWeilBeta_def]
  calc
    (((W.frobeniusTrace : ℂ) + Complex.I * _) / 2) *
        (((W.frobeniusTrace : ℂ) - Complex.I * _) / 2)
        = ((W.frobeniusTrace : ℂ) ^ 2 -
            Complex.I ^ 2 *
              ((Real.sqrt (4 * (Nat.card F : ℝ) - (W.frobeniusTrace : ℝ) ^ 2) : ℝ) : ℂ) ^ 2) /
            4 := by
          ring
    _ = ((W.frobeniusTrace : ℂ) ^ 2 + (4 * (Nat.card F : ℂ) - (W.frobeniusTrace : ℂ) ^ 2)) /
          4 := by
        rw [Complex.I_sq, hsq]
        ring
    _ = (Nat.card F : ℂ) := by ring

/-- `hasseWeilAlpha W` is a root of `X² - a_q X + q`. -/
theorem hasseWeilAlpha_sq_sub :
    hasseWeilAlpha W ^ 2 - (W.frobeniusTrace : ℂ) * hasseWeilAlpha W + (Nat.card F : ℂ) = 0 := by
  rw [← hasseWeilAlpha_add_hasseWeilBeta W, ← hasseWeilAlpha_mul_hasseWeilBeta W]
  ring

/-- `hasseWeilBeta W` is a root of `X² - a_q X + q`. -/
theorem hasseWeilBeta_sq_sub :
    hasseWeilBeta W ^ 2 - (W.frobeniusTrace : ℂ) * hasseWeilBeta W + (Nat.card F : ℂ) = 0 := by
  rw [← hasseWeilAlpha_add_hasseWeilBeta W, ← hasseWeilAlpha_mul_hasseWeilBeta W]
  ring

private theorem normSq_hasseWeil_aux (s : ℝ) (hs : s ^ 2 = 1) :
    let a : ℝ := W.frobeniusTrace
    let q : ℝ := Nat.card F
    let d : ℝ := Real.sqrt (4 * q - a ^ 2)
    Complex.normSq (((a : ℂ) + s * Complex.I * (d : ℂ)) / 2) = q := by
  intro a q d
  have hHasse : 0 ≤ 4 * q - a ^ 2 := by
    have h : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
      exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
    dsimp only [a, q]
    linarith
  have hd : d ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt hHasse
  have hz : ((a : ℂ) + s * Complex.I * (d : ℂ)) / 2 =
      ((a / 2 : ℝ) : ℂ) + ((s * d / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, Complex.normSq_add_mul_I]
  nlinarith [hd, hs]

/-- **Weil Riemann Hypothesis (absolute value of Frobenius eigenvalue)**: `‖hasseWeilAlpha W‖ = √q`.
-/
theorem norm_hasseWeilAlpha : ‖hasseWeilAlpha W‖ = Real.sqrt (Nat.card F) := by
  rw [Complex.norm_def, hasseWeilAlpha_def]
  have h := normSq_hasseWeil_aux W 1 (by norm_num)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_intCast] at h
  rw [h]

/-- **Weil Riemann Hypothesis (absolute value of conjugate Frobenius eigenvalue)**:
`‖hasseWeilBeta W‖ = √q`. -/
theorem norm_hasseWeilBeta : ‖hasseWeilBeta W‖ = Real.sqrt (Nat.card F) := by
  rw [Complex.norm_def, hasseWeilBeta_def]
  have h := normSq_hasseWeil_aux W (-1) (by norm_num)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg,
    Complex.ofReal_intCast] at h
  rw [h]

/-- Factorization of the Weil zeta-function numerator `1 - a_q T + q T² = (1 - α T)(1 - β T)`
over `ℂ`. -/
theorem hasseWeil_zetaNumerator_factor (T : ℂ) :
    1 - (W.frobeniusTrace : ℂ) * T + (Nat.card F : ℂ) * T ^ 2 =
      (1 - hasseWeilAlpha W * T) * (1 - hasseWeilBeta W * T) := by
  rw [← hasseWeilAlpha_add_hasseWeilBeta W, ← hasseWeilAlpha_mul_hasseWeilBeta W]
  ring

/-- Power-series factorization of the zeta-function numerator matching `W.zetaFunction` over `ℂ`:
`Z(W/F, T) * (1 - T)(1 - q T) = (1 - α T)(1 - β T)` in `ℂ⟦X⟧`. -/
theorem zetaFunction_map_complex_mul_denom [W.IsElliptic] :
    W.zetaFunction.map (algebraMap ℚ ℂ) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) =
      (1 - PowerSeries.C (hasseWeilAlpha W) * PowerSeries.X) *
        (1 - PowerSeries.C (hasseWeilBeta W) * PowerSeries.X) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    W.zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    map_intCast, map_natCast] at h
  rw [map_natCast (PowerSeries.C (R := ℂ)), h]
  symm
  calc (1 - PowerSeries.C (hasseWeilAlpha W) * PowerSeries.X) *
        (1 - PowerSeries.C (hasseWeilBeta W) * PowerSeries.X)
      = 1 - PowerSeries.C (hasseWeilAlpha W + hasseWeilBeta W) * PowerSeries.X +
          PowerSeries.C (hasseWeilAlpha W * hasseWeilBeta W) * PowerSeries.X ^ 2 := by
        simp only [map_add, map_mul]
        ring
    _ = 1 - (W.frobeniusTrace : PowerSeries ℂ) * PowerSeries.X +
          (Nat.card F : PowerSeries ℂ) * PowerSeries.X ^ 2 := by
        rw [hasseWeilAlpha_add_hasseWeilBeta, hasseWeilAlpha_mul_hasseWeilBeta,
          map_intCast, map_natCast]

/-- **Power-trace formula** by 2-step induction from `frobeniusPowTrace_add_two`: for every
`r : ℕ`, `(W.frobeniusPowTrace r : ℂ) = α^r + β^r`. -/
theorem frobeniusPowTrace_eq_hasseWeil_pow_add [W.IsElliptic] (r : ℕ) :
    (W.frobeniusPowTrace r : ℂ) = hasseWeilAlpha W ^ r + hasseWeilBeta W ^ r := by
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [W.frobeniusPowTrace_zero, pow_zero, pow_zero]
    norm_num
  | one =>
    rw [W.frobeniusPowTrace_one, pow_one, pow_one, hasseWeilAlpha_add_hasseWeilBeta]
  | more k ih0 ih1 =>
    have hrec := congrArg (Int.cast (R := ℂ)) (W.frobeniusPowTrace_add_two k)
    push_cast at hrec
    rw [hrec, ih0, ih1, ← hasseWeilAlpha_add_hasseWeilBeta W, ← hasseWeilAlpha_mul_hasseWeilBeta W]
    ring

/-- **Point count over any finite extension `E / F`** of degree `r = Module.finrank F E`:
`#E(𝔽_{qʳ}) = qʳ + 1 - αʳ - βʳ`. -/
theorem pointCount_baseChange_eq_hasseWeil [W.IsElliptic] (E : Type*) [Field E] [Finite E]
    [Algebra F E] :
    ((W⁄E).pointCount : ℂ) =
      (Nat.card F : ℂ) ^ Module.finrank F E + 1 -
        hasseWeilAlpha W ^ Module.finrank F E - hasseWeilBeta W ^ Module.finrank F E := by
  have htr := W.frobeniusPowTrace_finrank E
  rw [frobeniusTrace_def, Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.cast_pow] at htr
  have htrC := congrArg (Int.cast (R := ℂ)) htr
  push_cast at htrC
  rw [frobeniusPowTrace_eq_hasseWeil_pow_add] at htrC
  change _ = (Nat.card F : ℂ) ^ Module.finrank F E + 1 -
      ((W⁄E).pointCount : ℂ) at htrC
  linear_combination htrC

/-- **Hasse bound, Frobenius quadratic degree form, and Weil eigenvalues
(`hasseBound_frobeniusQuadraticDegree_twoSqrtQ`)**:
Bundles the Cauchy–Schwarz inequality for `Hom.degreeForm`, nonnegativity of
`frobeniusQuadraticForm`, Hasse's `2√q` bounds on `W.pointCount`, `W.frobeniusTrace`, and
`Nat.card W.toAffine.Point`, the complex Frobenius eigenvalues `α = hasseWeilAlpha W` and
`β = hasseWeilBeta W` of absolute value `√q` factoring `1 - a_q T + q T²` and `W.zetaFunction`,
the power-trace formula `(W.frobeniusPowTrace r : ℂ) = α^r + β^r` for all `r : ℕ`, and the
extension point-count formula over any finite extension `E / F`. -/
theorem hasseBound_frobeniusQuadraticDegree_twoSqrtQ [W.IsElliptic] :
    (Hom.degreeForm W.toAffine W.toAffine).PosDef ∧
      (∀ f g : Hom W.toAffine W.toAffine,
        QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f g ^ 2 ≤
          4 * (f.degree : ℤ) * (g.degree : ℤ)) ∧
      (∀ f g : Hom W.toAffine W.toAffine,
        |((f + g).degree : ℝ) - (f.degree : ℝ) - (g.degree : ℝ)| ≤
          2 * Real.sqrt ((f.degree : ℝ) * (g.degree : ℝ))) ∧
      (∀ r s : ℤ, 0 ≤ frobeniusQuadraticForm W r s) ∧
      |(Nat.card F : ℝ) + 1 - W.pointCount| ≤ 2 * Real.sqrt (Nat.card F) ∧
      |(W.frobeniusTrace : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) ∧
      |(Nat.card W.toAffine.Point : ℝ) - ((Nat.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Nat.card F) ∧
      hasseWeilAlpha W + hasseWeilBeta W = (W.frobeniusTrace : ℂ) ∧
      hasseWeilAlpha W * hasseWeilBeta W = (Nat.card F : ℂ) ∧
      ‖hasseWeilAlpha W‖ = Real.sqrt (Nat.card F) ∧
      ‖hasseWeilBeta W‖ = Real.sqrt (Nat.card F) ∧
      (∀ T : ℂ, 1 - (W.frobeniusTrace : ℂ) * T + (Nat.card F : ℂ) * T ^ 2 =
        (1 - hasseWeilAlpha W * T) * (1 - hasseWeilBeta W * T)) ∧
      (W.zetaFunction.map (algebraMap ℚ ℂ) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)) =
        (1 - PowerSeries.C (hasseWeilAlpha W) * PowerSeries.X) *
          (1 - PowerSeries.C (hasseWeilBeta W) * PowerSeries.X)) ∧
      (∀ r : ℕ, (W.frobeniusPowTrace r : ℂ) = hasseWeilAlpha W ^ r + hasseWeilBeta W ^ r) ∧
      (∀ (E : Type*) [Field E] [Finite E] [Algebra F E],
        ((W⁄E).pointCount : ℂ) =
          (Nat.card F : ℂ) ^ Module.finrank F E + 1 -
            hasseWeilAlpha W ^ Module.finrank F E - hasseWeilBeta W ^ Module.finrank F E) := by
  refine ⟨Hom.degreeForm_posDef, polar_degree_sq_le_four_mul, abs_polar_degree_le_two_mul_sqrt,
    frobeniusQuadraticForm_nonneg W, abs_sub_pointCount_le_two_mul_sqrt W,
    abs_frobeniusTrace_le_two_mul_sqrt W, abs_card_point_sub_le_two_mul_sqrt W,
    hasseWeilAlpha_add_hasseWeilBeta W, hasseWeilAlpha_mul_hasseWeilBeta W,
    norm_hasseWeilAlpha W, norm_hasseWeilBeta W, hasseWeil_zetaNumerator_factor W,
    zetaFunction_map_complex_mul_denom W, frobeniusPowTrace_eq_hasseWeil_pow_add W,
    fun E _ _ _ ↦ pointCount_baseChange_eq_hasseWeil W E⟩

end FrobeniusQuadraticAndEigenvalues

end HasseBoundAndEigenvalues

/-! ### 3. Formal-Group Verschiebung, Hasse Invariant, and Supersingularity -/

section SupersingularityAndVerschiebung

section ArbitraryCharPField

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- Over a field `K` of prime characteristic `p`, the formal power series of the relative
Frobenius isogeny `relativeFrobeniusIsogeny p W.toAffine` is `PowerSeries.X ^ p`. -/
theorem formalSeries_relativeFrobeniusIsogeny (W : WeierstrassCurve K) :
    (relativeFrobeniusIsogeny p W.toAffine).formalSeries = PowerSeries.X ^ p := by
  rw [formalSeries_eq_iff, map_div₀, map_neg]
  erw [fieldPullback_relativeFrobeniusIsogeny_genericX,
    fieldPullback_relativeFrobeniusIsogeny_genericY]
  have hneg : -(W.toAffine.genericX ^ p) / W.toAffine.genericY ^ p =
      (-W.toAffine.genericX / W.toAffine.genericY) ^ p := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : W.toAffine.FunctionField) = 0 := by
        rw [show (2 : W.toAffine.FunctionField) = algebraMap K W.toAffine.FunctionField 2 from
            (map_ofNat _ 2).symm,
          show (2 : K) = ((2 : ℕ) : K) from Nat.cast_ofNat.symm,
          CharP.cast_eq_zero K 2, map_zero]
      have h1 : (-W.toAffine.genericX : W.toAffine.FunctionField) = W.toAffine.genericX := by
        linear_combination -W.toAffine.genericX * h2
      have h2' : -(W.toAffine.genericX ^ 2 : W.toAffine.FunctionField) =
          W.toAffine.genericX ^ 2 := by
        linear_combination -(W.toAffine.genericX ^ 2) * h2
      rw [h2', h1, div_pow]
    · rw [neg_div, div_pow, neg_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), neg_one_mul, neg_div]
  rw [hneg, PowerSeries.coe_pow, map_pow,
    W.functionFieldLaurentExpansion_neg_genericX_div_genericY]

/-- Over a field `K` of prime characteristic `p`, the formal-group homomorphism of the elliptic
curve Verschiebung isogeny `TauCeti.Isogeny.verschiebungIsogeny p W.toAffine` agrees (after
transporting source along `W.map_formalGroup (frobenius K p)`) with the formal-group
Verschiebung homomorphism `(W.formalGroup).verschiebungHom p`. -/
theorem formalGroupHom_verschiebungIsogeny (W : WeierstrassCurve K) [W.IsElliptic] :
    FormalGroupHom.ofSourceEq (W.map_formalGroup (frobenius K p))
        (verschiebungIsogeny p W.toAffine).formalGroupHom =
      W.formalGroup.verschiebungHom p := by
  rw [← W.formalGroup.comp_frobeniusHom_eq_nsmulHom_iff (p := p)]
  ext1
  have hcomp : (verschiebungIsogeny p W.toAffine).comp (relativeFrobeniusIsogeny p W.toAffine) =
      mulByIntIsogenyOfNeZero W.toAffine (n := p) (mod_cast hp.out.ne_zero) :=
    verschiebungIsogeny_comp_relativeFrobeniusIsogeny p W.toAffine
  have hser := congrArg TauCeti.Isogeny.formalSeries hcomp
  rw [formalSeries_comp, formalSeries_relativeFrobeniusIsogeny p W,
    formalSeries_mulByIntIsogenyOfNeZero_natCast W hp.out.ne_zero] at hser
  simpa only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.ofSourceEq_toPowerSeries,
    formalGroupHom_toPowerSeries, FormalGroup.frobeniusHom_toPowerSeries,
    FormalGroup.nsmulHom_toPowerSeries] using hser

/-- Over a field `K` of prime characteristic `p`, the underlying power series of
`verschiebungIsogeny p W.toAffine` equals `(W.formalGroup.verschiebungHom p).toPowerSeries`. -/
theorem formalSeries_verschiebungIsogeny (W : WeierstrassCurve K) [W.IsElliptic] :
    (verschiebungIsogeny p W.toAffine).formalSeries =
      (W.formalGroup.verschiebungHom p).toPowerSeries := by
  have h := congrArg FormalGroupHom.toPowerSeries (formalGroupHom_verschiebungIsogeny p W)
  simpa only [FormalGroupHom.ofSourceEq_toPowerSeries, formalGroupHom_toPowerSeries] using h

/-- The linear coefficient of `(verschiebungIsogeny p W.toAffine).formalSeries` equals the Hasse
invariant `W.formalGroup.hasseInvariant p`. -/
theorem coeff_one_formalSeries_verschiebungIsogeny (W : WeierstrassCurve K) [W.IsElliptic] :
    PowerSeries.coeff 1 (verschiebungIsogeny p W.toAffine).formalSeries =
      W.formalGroup.hasseInvariant p := by
  rw [formalSeries_verschiebungIsogeny p W, W.formalGroup.coeff_one_verschiebungHom]

/-- Over ANY field `K` of prime characteristic `p`, an elliptic curve `W` is supersingular at `p`
if and only if its formal-group Hasse invariant `W.formalGroup.hasseInvariant p` vanishes. -/
theorem isSupersingular_iff_hasseInvariant_eq_zero (W : WeierstrassCurve K) [W.IsElliptic] :
    W.IsSupersingular p ↔ W.formalGroup.hasseInvariant p = 0 := by
  rw [W.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero (p := p),
    ← W.coeff_nsmulSeries_formalGroup_eq_coeff_invariantDifferential hp.out,
    ← FormalGroup.hasseInvariant_def]

/-- Over ANY field `K` of prime characteristic `p`, an elliptic curve `W` is `p`-ordinary if and
only if its formal group `W.formalGroup` is `p`-ordinary. -/
theorem isOrdinary_iff_formalGroup_isOrdinary (W : WeierstrassCurve K) [W.IsElliptic] :
    W.IsOrdinary p ↔ W.formalGroup.IsOrdinary p := by
  rw [← W.not_isSupersingular, isSupersingular_iff_hasseInvariant_eq_zero,
    FormalGroup.isOrdinary_iff, isUnit_iff_ne_zero, ne_eq]

/-- In prime characteristic `p`, `W.toAffine.Point` has at most `p` (and strictly fewer than
`p ^ 2`) points of order dividing `p`. -/
theorem natCard_torsionBy_le_and_lt_sq [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point p) ≤ p ∧
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point p) < p ^ 2 := by
  have hle : Nat.card (AddSubgroup.torsionBy W.toAffine.Point p) ≤ p := by
    convert W.natCard_torsionBy_le p
  have hp2 : 2 ≤ p := hp.out.two_le
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  nlinarith

/-- In prime characteristic `p`, `W.toAffine.Point` has strictly fewer than `p ^ 2` points of
order dividing `p`. -/
theorem natCard_torsionBy_lt_sq [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point p) < p ^ 2 :=
  (natCard_torsionBy_le_and_lt_sq p W).2

end ArbitraryCharPField

section FiniteFieldTFAE

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- **Main supersingularity equivalence over a finite field
(`isSupersingular_iff_traceDivByP_pTorsionZero`)**:
An elliptic curve `W` over a finite field `F` of prime characteristic `p` is supersingular if and
only if `(p : ℤ) ∣ W.frobeniusTrace`, every `p`-torsion point over `AlgebraicClosure F` is `0`,
and the formal-group Hasse invariant `W.formalGroup.hasseInvariant p` vanishes. -/
theorem isSupersingular_iff_traceDivByP_pTorsionZero :
    W.IsSupersingular p ↔
      (p : ℤ) ∣ W.frobeniusTrace ∧
        (∀ [DecidableEq (AlgebraicClosure F)]
          (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point), p • P = 0 → P = 0) ∧
        W.formalGroup.hasseInvariant p = 0 := by
  have h1 : W.IsSupersingular p ↔ (p : ℤ) ∣ W.frobeniusTrace :=
    W.isSupersingular_iff_dvd_frobeniusTrace p
  have h2 : W.IsSupersingular p ↔
      ∀ [DecidableEq (AlgebraicClosure F)]
        (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point), p • P = 0 → P = 0 := by
    refine ⟨fun h inst P hP ↦ ?_,
      fun h ↦ W.isSupersingular_iff_forall.mpr
        (@h (fun a b ↦ Classical.propDecidable (a = b)))⟩
    have hI : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
    rw [hI] at hP
    exact W.isSupersingular_iff_forall.mp h P hP
  have h3 : W.IsSupersingular p ↔ W.formalGroup.hasseInvariant p = 0 :=
    isSupersingular_iff_hasseInvariant_eq_zero p W
  exact ⟨fun h ↦ ⟨h1.mp h, h2.mp h, h3.mp h⟩, fun h ↦ h1.mpr h.1⟩

/-- **Four-way `List.TFAE` equivalence for supersingularity over finite fields**:
1. `W.IsSupersingular p`
2. `(p : ℤ) ∣ W.frobeniusTrace`
3. `∀ [DecidableEq (AlgebraicClosure F)] (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point),
   p • P = 0 → P = 0`
4. `W.formalGroup.hasseInvariant p = 0` -/
theorem isSupersingular_tfae :
    List.TFAE [W.IsSupersingular p,
      (p : ℤ) ∣ W.frobeniusTrace,
      ∀ [DecidableEq (AlgebraicClosure F)]
        (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point), p • P = 0 → P = 0,
      W.formalGroup.hasseInvariant p = 0] := by
  have h2 : W.IsSupersingular p ↔
      ∀ [DecidableEq (AlgebraicClosure F)]
        (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point), p • P = 0 → P = 0 := by
    refine ⟨fun h inst P hP ↦ ?_,
      fun h ↦ W.isSupersingular_iff_forall.mpr
        (@h (fun a b ↦ Classical.propDecidable (a = b)))⟩
    have hI : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
    rw [hI] at hP
    exact W.isSupersingular_iff_forall.mp h P hP
  tfae_have 1 ↔ 2 := W.isSupersingular_iff_dvd_frobeniusTrace p
  tfae_have 1 ↔ 3 := h2
  tfae_have 1 ↔ 4 := isSupersingular_iff_hasseInvariant_eq_zero p W
  tfae_finish

end FiniteFieldTFAE

section FiniteFieldWitnesses

private theorem pointCount_zmod_of_card {q n : ℕ} [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) (Q : ZMod q × ZMod q → Prop) [DecidablePred Q]
    (hiff : ∀ P : ZMod q × ZMod q, W.toAffine.Equation P.1 P.2 ↔ Q P)
    (hcard : Fintype.card {P : ZMod q × ZMod q // Q P} + 1 = n) :
    W.pointCount = n := by
  rw [W.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight hiff),
    Nat.card_eq_fintype_card]
  exact hcard

private theorem card_zmod3_x3_sub_x :
    Fintype.card {P : ZMod 3 × ZMod 3 // P.2 ^ 2 = P.1 ^ 3 - P.1} + 1 = 4 := by
  decide

private theorem card_zmod3_x3_add_x2_add_1 :
    Fintype.card {P : ZMod 3 × ZMod 3 // P.2 ^ 2 = P.1 ^ 3 + P.1 ^ 2 + 1} + 1 = 6 := by
  decide

private theorem card_zmod5_x3_add_1 :
    Fintype.card {P : ZMod 5 × ZMod 5 // P.2 ^ 2 = P.1 ^ 3 + 1} + 1 = 6 := by
  decide

private theorem card_zmod5_x3_sub_x :
    Fintype.card {P : ZMod 5 × ZMod 5 // P.2 ^ 2 = P.1 ^ 3 - P.1} + 1 = 8 := by
  decide

private theorem card_zmod7_x3_sub_x :
    Fintype.card {P : ZMod 7 × ZMod 7 // P.2 ^ 2 = P.1 ^ 3 - P.1} + 1 = 8 := by
  decide

private theorem card_zmod7_x3_add_1 :
    Fintype.card {P : ZMod 7 × ZMod 7 // P.2 ^ 2 = P.1 ^ 3 + 1} + 1 = 12 := by
  decide

/-- Over `ZMod 3`, `y² = x³ - x` is an elliptic curve with `4` points, Frobenius trace `0`,
supersingular at `p = 3`, and vanishing Hasse invariant. -/
private theorem supersingular_witness_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
    ∃ _ : W.IsElliptic,
      W.pointCount = 4 ∧ W.frobeniusTrace = 0 ∧ (3 : ℤ) ∣ W.frobeniusTrace ∧
        W.IsSupersingular 3 ∧ W.formalGroup.hasseInvariant 3 = 0 := by
  intro h3 W
  have hΔ : W.Δ = 1 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hEll : W.IsElliptic := by
    rw [isElliptic_iff, hΔ]
    exact isUnit_one
  have hcnt : W.pointCount = 4 :=
    pointCount_zmod_of_card W _ (fun P ↦ by rw [Affine.equation_iff]; simp [W])
      card_zmod3_x3_sub_x
  have htr : W.frobeniusTrace = 0 := by
    rw [W.frobeniusTrace_def, hcnt, Nat.card_zmod]
    norm_num
  have hss : W.IsSupersingular 3 := by
    rw [W.isSupersingular_iff_dvd_frobeniusTrace 3, htr]
    exact dvd_zero 3
  have hhasse : W.formalGroup.hasseInvariant 3 = 0 :=
    (isSupersingular_iff_hasseInvariant_eq_zero 3 W).mp hss
  exact ⟨hEll, hcnt, htr, htr ▸ dvd_zero 3, hss, hhasse⟩

/-- Over `ZMod 3`, `y² = x³ + x² + 1` is an elliptic curve with `6` points, Frobenius trace `-2`,
ordinary at `p = 3`, and nonzero Hasse invariant. -/
private theorem ordinary_witness_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 0, 1⟩
    ∃ _ : W.IsElliptic,
      W.pointCount = 6 ∧ W.frobeniusTrace = -2 ∧ ¬(3 : ℤ) ∣ W.frobeniusTrace ∧
        W.IsOrdinary 3 ∧ ¬W.IsSupersingular 3 ∧ W.formalGroup.hasseInvariant 3 ≠ 0 := by
  intro h3 W
  have hΔ : W.Δ = 2 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hEll : W.IsElliptic := by
    rw [isElliptic_iff, hΔ]
    exact ⟨⟨2, 2, rfl, rfl⟩, rfl⟩
  have hcnt : W.pointCount = 6 :=
    pointCount_zmod_of_card W _ (fun P ↦ by rw [Affine.equation_iff]; simp [W])
      card_zmod3_x3_add_x2_add_1
  have htr : W.frobeniusTrace = -2 := by
    rw [W.frobeniusTrace_def, hcnt, Nat.card_zmod]
    norm_num
  have hdvd : ¬(3 : ℤ) ∣ W.frobeniusTrace := by
    rw [htr]
    omega
  have hord : W.IsOrdinary 3 :=
    (W.isOrdinary_iff_not_dvd_frobeniusTrace 3).mpr hdvd
  have hnotss : ¬W.IsSupersingular 3 := W.not_isSupersingular.mpr hord
  have hhasse : W.formalGroup.hasseInvariant 3 ≠ 0 := fun h ↦
    hnotss ((isSupersingular_iff_hasseInvariant_eq_zero 3 W).mpr h)
  exact ⟨hEll, hcnt, htr, hdvd, hord, hnotss, hhasse⟩

/-- Over `ZMod 5`, `y² = x³ + 1` is supersingular (`pointCount = 6`, `frobeniusTrace = 0`,
`hasseInvariant 5 = 0`), while `y² = x³ - x` is ordinary (`pointCount = 8`, `frobeniusTrace = -2`,
`hasseInvariant 5 ≠ 0`). -/
private theorem supersingular_and_ordinary_witness_zmodFive :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Ws : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 0, 1⟩
    let Wo : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, -1, 0⟩
    ∃ (_ : Ws.IsElliptic) (_ : Wo.IsElliptic),
      Ws.pointCount = 6 ∧ Ws.frobeniusTrace = 0 ∧
        Ws.IsSupersingular 5 ∧ Ws.formalGroup.hasseInvariant 5 = 0 ∧
      Wo.pointCount = 8 ∧ Wo.frobeniusTrace = -2 ∧
        Wo.IsOrdinary 5 ∧ ¬Wo.IsSupersingular 5 ∧ Wo.formalGroup.hasseInvariant 5 ≠ 0 := by
  intro h5 Ws Wo
  have hΔs : Ws.Δ = 3 := by
    simp only [Ws, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hElls : Ws.IsElliptic := by
    rw [isElliptic_iff, hΔs]
    exact ⟨⟨3, 2, rfl, rfl⟩, rfl⟩
  have hΔo : Wo.Δ = 4 := by
    simp only [Wo, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hEllo : Wo.IsElliptic := by
    rw [isElliptic_iff, hΔo]
    exact ⟨⟨4, 4, rfl, rfl⟩, rfl⟩
  have hcnts : Ws.pointCount = 6 :=
    pointCount_zmod_of_card Ws _ (fun P ↦ by rw [Affine.equation_iff]; simp [Ws])
      card_zmod5_x3_add_1
  have htrs : Ws.frobeniusTrace = 0 := by
    rw [Ws.frobeniusTrace_def, hcnts, Nat.card_zmod]
    norm_num
  have hcnto : Wo.pointCount = 8 :=
    pointCount_zmod_of_card Wo _ (fun P ↦ by
      rw [Affine.equation_iff]; dsimp only [Wo]; constructor <;> intro h <;> linear_combination h)
      card_zmod5_x3_sub_x
  have htro : Wo.frobeniusTrace = -2 := by
    rw [Wo.frobeniusTrace_def, hcnto, Nat.card_zmod]
    norm_num
  have hss : Ws.IsSupersingular 5 := by
    rw [Ws.isSupersingular_iff_dvd_frobeniusTrace 5, htrs]
    exact dvd_zero 5
  have hhasse_s : Ws.formalGroup.hasseInvariant 5 = 0 :=
    (isSupersingular_iff_hasseInvariant_eq_zero 5 Ws).mp hss
  have hdvd_o : ¬(5 : ℤ) ∣ Wo.frobeniusTrace := by
    rw [htro]
    omega
  have hord : Wo.IsOrdinary 5 :=
    (Wo.isOrdinary_iff_not_dvd_frobeniusTrace 5).mpr hdvd_o
  have hnotss : ¬Wo.IsSupersingular 5 := Wo.not_isSupersingular.mpr hord
  have hhasse_o : Wo.formalGroup.hasseInvariant 5 ≠ 0 := fun h ↦
    hnotss ((isSupersingular_iff_hasseInvariant_eq_zero 5 Wo).mpr h)
  exact ⟨hElls, hEllo, hcnts, htrs, hss, hhasse_s, hcnto, htro, hord, hnotss, hhasse_o⟩

/-- Over `ZMod 7`, `y² = x³ - x` is supersingular (`pointCount = 8`, `frobeniusTrace = 0`,
`hasseInvariant 7 = 0`), while `y² = x³ + 1` is ordinary (`pointCount = 12`, `frobeniusTrace = -4`,
`hasseInvariant 7 ≠ 0`). -/
private theorem supersingular_and_ordinary_witness_zmodSeven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let Ws : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, -1, 0⟩
    let Wo : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 0, 1⟩
    ∃ (_ : Ws.IsElliptic) (_ : Wo.IsElliptic),
      Ws.pointCount = 8 ∧ Ws.frobeniusTrace = 0 ∧
        Ws.IsSupersingular 7 ∧ Ws.formalGroup.hasseInvariant 7 = 0 ∧
      Wo.pointCount = 12 ∧ Wo.frobeniusTrace = -4 ∧
        Wo.IsOrdinary 7 ∧ ¬Wo.IsSupersingular 7 ∧ Wo.formalGroup.hasseInvariant 7 ≠ 0 := by
  intro h7 Ws Wo
  have hΔs : Ws.Δ = 1 := by
    simp only [Ws, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hElls : Ws.IsElliptic := by
    rw [isElliptic_iff, hΔs]
    exact isUnit_one
  have hΔo : Wo.Δ = 2 := by
    simp only [Wo, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    rfl
  have hEllo : Wo.IsElliptic := by
    rw [isElliptic_iff, hΔo]
    exact ⟨⟨2, 4, rfl, rfl⟩, rfl⟩
  have hcnts : Ws.pointCount = 8 :=
    pointCount_zmod_of_card Ws _ (fun P ↦ by
      rw [Affine.equation_iff]; dsimp only [Ws]; constructor <;> intro h <;> linear_combination h)
      card_zmod7_x3_sub_x
  have htrs : Ws.frobeniusTrace = 0 := by
    rw [Ws.frobeniusTrace_def, hcnts, Nat.card_zmod]
    norm_num
  have hcnto : Wo.pointCount = 12 :=
    pointCount_zmod_of_card Wo _ (fun P ↦ by rw [Affine.equation_iff]; simp [Wo])
      card_zmod7_x3_add_1
  have htro : Wo.frobeniusTrace = -4 := by
    rw [Wo.frobeniusTrace_def, hcnto, Nat.card_zmod]
    norm_num
  have hss : Ws.IsSupersingular 7 := by
    rw [Ws.isSupersingular_iff_dvd_frobeniusTrace 7, htrs]
    exact dvd_zero 7
  have hhasse_s : Ws.formalGroup.hasseInvariant 7 = 0 :=
    (isSupersingular_iff_hasseInvariant_eq_zero 7 Ws).mp hss
  have hdvd_o : ¬(7 : ℤ) ∣ Wo.frobeniusTrace := by
    rw [htro]
    omega
  have hord : Wo.IsOrdinary 7 :=
    (Wo.isOrdinary_iff_not_dvd_frobeniusTrace 7).mpr hdvd_o
  have hnotss : ¬Wo.IsSupersingular 7 := Wo.not_isSupersingular.mpr hord
  have hhasse_o : Wo.formalGroup.hasseInvariant 7 ≠ 0 := fun h ↦
    hnotss ((isSupersingular_iff_hasseInvariant_eq_zero 7 Wo).mpr h)
  exact ⟨hElls, hEllo, hcnts, htrs, hss, hhasse_s, hcnto, htro, hord, hnotss, hhasse_o⟩

end FiniteFieldWitnesses

end SupersingularityAndVerschiebung

end PaperLib.NumberTheory.EllipticCurve

end
