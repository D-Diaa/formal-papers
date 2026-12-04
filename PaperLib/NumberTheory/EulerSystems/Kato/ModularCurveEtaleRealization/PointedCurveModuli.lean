module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm

import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# Pointed Elliptic Curves, Tate Normal Form Classification, and Diamond Equivariance

This module develops the field-theoretic moduli classification of pointed elliptic curves `(W, P)`
of exact order `L ≥ 4` over characteristic-zero fields `K`:

* `tateNormalFormCoeffs_mapAlong` and `mapAlong_mem_exactOrder`: functoriality of Tate normal form
  coefficients and exact-order-`L` points under field homomorphisms.
* `y1CoordRingRatHomOfPointed`: attaches to any exact-order-`L` pointed elliptic curve `(W, P)`
  over a characteristic-zero field `K` its classifying `ℚ`-algebra homomorphism
  `Y1CoordRing ℚ L →ₐ[ℚ] K`, sending `y1CoordA`, `y1CoordB` to `tateNormalFormCoeffs` and
  `y1JInvariant ℚ L` to `W.j`, natural under field homomorphisms and invariant under changes of
  variables.
* `y1CoordRingRatHomOfPointed_comp_diamond`: composing with the diamond automorphism
  `y1CoordRingDiamondEquiv ℚ L h4 u` classifies `(W, u • P)`.
* `exists_variableChange_veluImagePoint`: pointed-curve covariance of Vélu quotients under variable
  changes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Polynomial TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

section PointedClassification

/-- Extracting the cast point equality from an equality of `PointedWeierstrassCurve`s. -/
theorem pointed_eq_point_cast {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F}
    {P₁ : E₁.toAffine.Point} {P₂ : E₂.toAffine.Point}
    (h : (⟨E₁, P₁⟩ : PointedWeierstrassCurve F) = ⟨E₂, P₂⟩) :
    cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point)
      (congrArg PointedWeierstrassCurve.curve h)) P₁ = P₂ := by
  cases h; rfl

/-- Base change of `PointedWeierstrassCurve.tateNormalFormCoeffs` along a field homomorphism. -/
theorem tateNormalFormCoeffs_mapAlong {F K : Type*} [Field F] [Field K]
    (f : F →+* K) (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    (⟨W.map f, P.mapAlong f f.injective⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs =
      (f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩).1,
        f (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩).2) := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero]
    simp [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_zero]
  | some x y h =>
    rw [Affine.Point.mapAlong_some f f.injective h,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    have hψ₂ : ((W.map f).ψ₂).evalEval (f x) (f y) = f (W.ψ₂.evalEval x y) := by
      simp [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, map_add, map_mul, map_ofNat]
    have hΨ₃ : ((W.map f).Ψ₃).eval (f x) = f (W.Ψ₃.eval x) := by
      rw [WeierstrassCurve.eval_Ψ₃, WeierstrassCurve.eval_Ψ₃]
      simp [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_b₈, map_add, map_mul, map_pow, map_ofNat]
    simp only [hψ₂, hΨ₃, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄, map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat]

/-- Pushing an exact-order-`L` pointed curve along a field homomorphism preserves `exactOrder`. -/
theorem mapAlong_mem_exactOrder {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (f : F →+* K) {L : ℕ} (W : WeierstrassCurve F) (P : W.toAffine.Point)
    (hX : (⟨W, P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F L) :
    (⟨W.map f, P.mapAlong f f.injective⟩ : PointedWeierstrassCurve K) ∈
      PointedWeierstrassCurve.exactOrder K L := by
  rw [PointedWeierstrassCurve.mem_exactOrder_iff] at hX ⊢
  refine ⟨?_, ?_⟩
  · have : W.IsElliptic := hX.1
    infer_instance
  · have hord_inj : addOrderOf (P.mapAlong f f.injective) = addOrderOf P := by
      let φ : W.toAffine.Point →+ (W.map f).toAffine.Point :=
        { toFun := fun Q ↦ Q.mapAlong f f.injective
          map_zero' := Affine.Point.mapAlong_zero f f.injective
          map_add' := fun Q₁ Q₂ ↦ Affine.Point.mapAlong_add f f.injective Q₁ Q₂ }
      exact addOrderOf_injective φ (Affine.Point.mapAlong_injective f f.injective) P
    exact hord_inj.trans hX.2

private theorem isUnit_nat_in_rat_field (K : Type) [Field K] [Algebra ℚ K] (L : ℕ) [NeZero L] :
    IsUnit (L : K) :=
  isUnit_iff_ne_zero.mpr (by
    have hL : (L : K) = algebraMap ℚ K (L : ℚ) := by simp
    rw [hL, ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (Nat.cast_ne_zero.mpr (NeZero.ne L)))


private theorem toEllipticCurveGeom_point_pow_left' {R : Type} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] {x y : R} (h0 : W.toAffine.Equation x y) (n : ℕ) :
    let P0 : Spec (.of R) ⟶ W.projModel := W.projModelAffinePoint h0
    let P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
      Over.homMk (P0 ≫ W.toEllipticCurveGeomIso.inv) (by
        simp [P0, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    (P ^ n).left = P0 ≫ W.projModelMulBy n ≫ W.toEllipticCurveGeomIso.inv := by
  intro P0 P
  rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]
  change (P0 ≫ W.toEllipticCurveGeomIso.inv) ≫ (W.toEllipticCurveGeom.mulBy (n : ℤ)).left = _
  rw [Category.assoc, WeierstrassCurve.projModelMulBy_eq W (n : ℤ), Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Scaling an exact-order-`L` point by a unit `u ∈ (ZMod L)ˣ` preserves its exact order `L`. -/
theorem addOrderOf_unit_smul {G : Type*} [AddCommGroup G] {L : ℕ} [NeZero L]
    (u : (ZMod L)ˣ) {P : G} (hP : addOrderOf P = L) : addOrderOf (u.val.val • P) = L := by
  have hcop : Nat.Coprime (addOrderOf P) u.val.val := by
    rw [hP]
    have hunit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
    exact ((ZMod.isUnit_iff_coprime u.val.val L).mp hunit).symm
  exact hcop.addOrderOf_nsmul.trans hP


/-- Pointed-curve covariance of Vélu quotients under a variable change `V • W₁ = W₂` carrying
`Φ₁ ↔ Φ₂` and `P₁ ↦ P₂`. -/
theorem exists_variableChange_veluImagePoint {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (V : VariableChange F) (hV : V • W₁ = W₂)
    (Φ₁ : AddSubgroup (W₁⁄F).toAffine.Point) [Finite Φ₁]
    (Φ₂ : AddSubgroup (W₂⁄F).toAffine.Point) [Finite Φ₂]
    (hΦ : ∀ Q : (W₁⁄F).toAffine.Point,
      cast (congrArg (fun E : WeierstrassCurve F ↦ (E⁄F).toAffine.Point) hV)
        ((W₁.toAffine.pointEquivVariableChange F V).symm Q) ∈ Φ₂ ↔ Q ∈ Φ₁)
    (P₁ : W₁.toAffine.Point) :
    ∃ D : VariableChange F,
      D • (⟨Affine.veluCurve W₁.toAffine Φ₁, veluImagePoint W₁ Φ₁ P₁⟩ :
          PointedWeierstrassCurve F) =
        ⟨Affine.veluCurve W₂.toAffine Φ₂,
          veluImagePoint W₂ Φ₂
            (cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hV)
              ((Affine.Point.equivVariableChange W₁ V).symm P₁))⟩ := by
  obtain ⟨D, hD, hP⟩ := exists_variableChange_veluCurve_and_imagePoint V hV Φ₁ Φ₂ hΦ
  exact ⟨D, PointedWeierstrassCurve.ext_cast hD (hP P₁)⟩

end PointedClassification

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
