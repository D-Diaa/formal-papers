/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveQuotient
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalCuspPlace

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalCuspPlace
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Rational Weierstrass Classifying Helpers and Field-Embedding Compatibility of Vélu's Quotient

This module provides two reusable algebraic building blocks for rational Hecke correspondences on
$Y_1(L)$ over $\mathbb{Q}$:

1. **Rational Weierstrass classifying helpers over $\mathrm{Spec}\,\mathbb{Q}$**: morphisms
   `toUniversalTateOfTateQ`, `ellObjOfWeierstrassEqQ`, and `ellObjMapOfAlgHomQ` together with
   their action on affine sections and `EllObj.yOneι specQ L`.
2. **Generic field-embedding compatibility of Vélu's quotient**: for any field embedding
   $\varphi : F \hookrightarrow E$, an elliptic Weierstrass curve $W / F$, a point $Q \in W(F)$ of
   exact order $\ell \ge 2$, and a point $P \in W(F)$ with $P, 2P, 3P \notin \langle Q \rangle$,
   the Tate normal form coefficients of the Vélu quotient $(W / \langle Q \rangle, \pi(P))$ commute
   with $\varphi$ (`veluCurve_tateNormalFormCoeffs_map`).

All results are proved under standard Lean axioms.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A-B **273**
  (1971), A238–A241.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Princeton Univ. Press, 1985.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalCuspPlace

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalVeluBase

/-! ### Section 1: Rational Weierstrass Classifying Helpers over `Spec ℚ` -/

section RationalWeierstrassHelpers

/-- Classifying morphism from the Tate normal form curve `tateNormalForm a b` over a `ℚ`-algebra
`R` into `EllObj.universalTate specQ`. -/
def toUniversalTateOfTateQ {R : Type} [CommRing R] [Algebra ℚ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    ellObjOfWeierstrassQ (tateNormalForm a b) ⟶ EllObj.universalTate specQ := by
  let φ : ULift.{0} UniversalTate.Ring →+* R :=
    (UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom
  have hmap : UniversalTate.curveULift.{0}.map φ = tateNormalForm a b := by
    simp [φ, ULift.ringEquiv]
  refine (EllObj.homProdCurveEquiv (ellObjOfWeierstrassQ (tateNormalForm a b))).symm
    ⟨(Spec.map (CommRingCat.ofHom φ),
      (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
        eqToHom (congrArg projModel hmap.symm) ≫
          UniversalTate.curveULift.{0}.projModelBaseChange φ ≫
            (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv), ?_, ?_⟩
  · have hpb := UniversalTate.curveULift.{0}.isPullback_projModelBaseChange φ
    refine hpb.of_iso
      ((toEllipticCurveGeomIso (tateNormalForm a b)) ≪≫
        eqToIso (congrArg projModel hmap.symm)).symm
      (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).symm (.refl _) (.refl _)
      (by simp)
      (by
        simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv, Category.assoc,
          ← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
        exact (eqToHom_projModel_over hmap).symm)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp)
  · change (tateNormalForm a b).toEllipticCurveGeom.zero ≫
      (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
        eqToHom (congrArg projModel hmap.symm) ≫
          UniversalTate.curveULift.{0}.projModelBaseChange φ ≫
            (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv =
      Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, eqToHom_projModel_zero_assoc hmap.symm,
      projModelZero_projModelBaseChange_assoc, ← zero_toEllipticCurveGeomIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Projection of `toUniversalTateOfTateQ` onto the second factor `Spec UniversalTate.Ring`. -/
@[simp]
theorem toUniversalTateOfTateQ_base_snd {R : Type} [CommRing R] [Algebra ℚ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    (toUniversalTateOfTateQ h).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom
        ((UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom)) := by
  rw [← EllObj.homProdCurveEquiv_apply_fst]
  dsimp only [toUniversalTateOfTateQ]
  rw [Equiv.apply_symm_apply]

/-- Pulling back the universal Tate point along `toUniversalTateOfTateQ` yields `(0, 0)`. -/
@[simp]
theorem pointsPullback_toUniversalTateOfTateQ {R : Type} [CommRing R] [Algebra ℚ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    EllipticCurveGeom.pointsPullback (toUniversalTateOfTateQ h).isPullback
        (toUniversalTateOfTateQ h).zero_total (EllObj.universalTatePoint specQ) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
  let φ : ULift.{0} UniversalTate.Ring →+* R :=
    (UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom
  have hmap : UniversalTate.curveULift.{0}.map φ = tateNormalForm a b := by
    simp [φ, ULift.ringEquiv]
  refine (EllObj.pointsPullback_prodCurvePoint_eq_iff (toUniversalTateOfTateQ h)
    UniversalTate.pointHom _).mpr ?_
  dsimp only [toUniversalTateOfTateQ]
  rw [Equiv.apply_symm_apply, affineSection_left]
  rw [Category.assoc, Iso.inv_hom_id_assoc, projModelAffinePoint_eqToHom_assoc _ hmap.symm]
  have hpt : (UniversalTate.curveULift.{0}.map φ).projModelAffinePoint
        (hmap.symm ▸ equation_tateNormalForm_zero a b) =
      (UniversalTate.curveULift.{0}.map φ).projModelAffinePoint
        (UniversalTate.equation_curveULift_zero.map φ) :=
    (projModelAffinePoint_inj _).mpr ⟨(map_zero φ).symm, (map_zero φ).symm⟩
  rw [hpt, projModelAffinePoint_projModelBaseChange_assoc, UniversalTate.pointHom_left,
    UniversalTate.point_def]

/-- Equality transport morphism in `EllObj specQ` between equal Weierstrass curves over `R`. -/
def ellObjOfWeierstrassEqQ {R : Type} [CommRing R] [Algebra ℚ R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    ellObjOfWeierstrassQ W₂ ⟶ ellObjOfWeierstrassQ W₁ where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := (toEllipticCurveGeomIso W₂).hom ≫ eqToHom (congrArg projModel h.symm) ≫
    (toEllipticCurveGeomIso W₁).inv
  isPullback := IsPullback.of_horiz_isIso ⟨by
    simp only [Category.assoc, ← toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc, Category.comp_id]
    rw [eqToHom_projModel_over h.symm, toEllipticCurveGeomIso_hom_projModelOver]⟩
  zero_total := by
    change W₂.toEllipticCurveGeom.zero ≫ (toEllipticCurveGeomIso W₂).hom ≫
        eqToHom (congrArg projModel h.symm) ≫ (toEllipticCurveGeomIso W₁).inv =
      𝟙 (Spec (.of R)) ≫ W₁.toEllipticCurveGeom.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, Category.id_comp,
      eqToHom_projModel_zero_assoc h.symm, ← zero_toEllipticCurveGeomIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pullback of an affine section along `ellObjOfWeierstrassEqQ`. -/
theorem pointsPullback_ellObjOfWeierstrassEqQ_affineSection {R : Type} [CommRing R]
    [Algebra ℚ R] {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {x₁ y₁ x₂ y₂ : R} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h1 : W₁.toAffine.Equation x₁ y₁) (h2 : W₂.toAffine.Equation x₂ y₂) :
    EllipticCurveGeom.pointsPullback (ellObjOfWeierstrassEqQ h).isPullback
        (ellObjOfWeierstrassEqQ h).zero_total (affineSection W₁ h1) =
      affineSection W₂ h2 := by
  subst h; subst hx; subst hy
  symm
  rw [EllipticCurveGeom.eq_pointsPullback_iff]
  simp [ellObjOfWeierstrassEqQ]

/-- Base-change morphism in `EllObj specQ` induced by a `ℚ`-algebra homomorphism `ρ : R →ₐ[ℚ] S`. -/
def ellObjMapOfAlgHomQ {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (W : WeierstrassCurve R) [W.IsElliptic] (ρ : R →ₐ[ℚ] S) :
    ellObjOfWeierstrassQ (W.map ρ.toRingHom) ⟶ ellObjOfWeierstrassQ W where
  base := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  base_structureMap := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ S))
    rw [← Spec.map_comp]
    congr 1; ext q; exact ρ.commutes q
  total := (toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
    (toEllipticCurveGeomIso W).inv
  isPullback := by
    have hpb := W.isPullback_projModelBaseChange ρ.toRingHom
    refine hpb.of_iso (toEllipticCurveGeomIso (W.map ρ.toRingHom)).symm
      (toEllipticCurveGeomIso W).symm (.refl _) (.refl _)
      (by simp)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp)
  zero_total := by
    change (W.map ρ.toRingHom).toEllipticCurveGeom.zero ≫
      (toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
        (toEllipticCurveGeomIso W).inv =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ W.toEllipticCurveGeom.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, projModelZero_projModelBaseChange_assoc,
      ← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pullback of an affine section along `ellObjMapOfAlgHomQ`. -/
theorem pointsPullback_ellObjMapOfAlgHomQ_affineSection {R S : Type} [CommRing R]
    [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (W : WeierstrassCurve R) [W.IsElliptic]
    (ρ : R →ₐ[ℚ] S) {x y : R} (h : W.toAffine.Equation x y) :
    EllipticCurveGeom.pointsPullback (ellObjMapOfAlgHomQ W ρ).isPullback
        (ellObjMapOfAlgHomQ W ρ).zero_total (affineSection W h) =
      affineSection (W.map ρ.toRingHom) (h.map ρ.toRingHom) := by
  symm
  rw [EllipticCurveGeom.eq_pointsPullback_iff, affineSection_left, affineSection_left]
  change ((W.map ρ.toRingHom).projModelAffinePoint (h.map ρ.toRingHom) ≫
      (toEllipticCurveGeomIso (W.map ρ.toRingHom)).inv) ≫
        ((toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
          (toEllipticCurveGeomIso W).inv) =
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      (W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv)
  rw [Category.assoc, Iso.inv_hom_id_assoc, projModelAffinePoint_projModelBaseChange_assoc]

/-- Functoriality of `EllipticCurveGeom.pointsPullback` for morphisms in `EllObj specQ`. -/
theorem pointsPullback_comp_ellObjQ {X Y Z : EllObj specQ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P) := by
  symm
  rw [EllipticCurveGeom.eq_pointsPullback_iff]
  change (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
      (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P)).left ≫
      (f.total ≫ g.total) = (f.base ≫ g.base) ≫ P.left
  rw [← Category.assoc, EllipticCurveGeom.pointsPullback_left_comp, Category.assoc,
    EllipticCurveGeom.pointsPullback_left_comp, Category.assoc]

/-- Pullback of a section along a composition `ellObjOfWeierstrassEqQ hW ≫ ellObjMapOfAlgHomQ ≫ k`.
-/
theorem pointsPullback_comp_map_eq_affineSectionQ {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (W : WeierstrassCurve R) [W.IsElliptic] (φ : R →ₐ[ℚ] S)
    {W₂ : WeierstrassCurve S} [W₂.IsElliptic] (hW : W.map φ.toRingHom = W₂)
    {Z : EllObj specQ} (k : ellObjOfWeierstrassQ W ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap)
    {x y : R} {x₂ y₂ : S} (hx : φ x = x₂) (hy : φ y = y₂)
    (h1 : W.toAffine.Equation x y) (h2 : W₂.toAffine.Equation x₂ y₂)
    (hk : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total P = affineSection W h1) :
    EllipticCurveGeom.pointsPullback
        (ellObjOfWeierstrassEqQ hW ≫ ellObjMapOfAlgHomQ W φ ≫ k).isPullback
        (ellObjOfWeierstrassEqQ hW ≫ ellObjMapOfAlgHomQ W φ ≫ k).zero_total P =
      affineSection W₂ h2 := by
  rw [pointsPullback_comp_ellObjQ (ellObjOfWeierstrassEqQ hW) (ellObjMapOfAlgHomQ W φ ≫ k),
    pointsPullback_comp_ellObjQ (ellObjMapOfAlgHomQ W φ) k, hk,
    pointsPullback_ellObjMapOfAlgHomQ_affineSection]
  exact pointsPullback_ellObjOfWeierstrassEqQ_affineSection hW hx hy _ h2

/-- Composition of `specOfAlgHomQ φ` with the universal Tate projection of `EllObj.yOne specQ L`.
-/
theorem specOfAlgHomQ_comp_yOneι_snd {L : ℕ} [NeZero L] {R : Type} [CommRing R]
    [Algebra ℚ R] (φ : Y1RatCoordRing L →ₐ[ℚ] R) :
    specOfAlgHomQ φ ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom))) :=
  RationalBaseModel.specOfAlgHomQ_comp_yOneι_snd φ

/-- Base change of `UniversalTate.curveULift` along `φ : Y1RatCoordRing L →ₐ[ℚ] R` equals
`tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L))`. -/
theorem map_universalTate_curveULift_yOneQ {L : ℕ} [NeZero L] {R : Type} [CommRing R]
    [Algebra ℚ R] (φ : Y1RatCoordRing L →ₐ[ℚ] R) :
    UniversalTate.curveULift.{0}.map (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)) =
      tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L)) :=
  RationalBaseModel.map_universalTate_curveULift_yOneQ φ

end RationalWeierstrassHelpers

/-! ### Section 2: Generic Field-Embedding Compatibility of Vélu's Quotient -/

section VeluFieldCompatibility

/-- The cyclic subgroup generated by an element of finite order `ℓ ≥ 2` is finite. -/
theorem finite_zmultiples_of_addOrderOf {G : Type*} [AddCommGroup G] {g : G} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hord : addOrderOf g = ℓ) : Finite (AddSubgroup.zmultiples g) := by
  have _ : NeZero ℓ := ⟨by omega⟩
  refine Finite.of_surjective (fun k : ZMod ℓ ↦
    (⟨k.val • g, ⟨k.val, natCast_zsmul _ _⟩⟩ : AddSubgroup.zmultiples g)) ?_
  rintro ⟨_, ⟨m, rfl⟩⟩
  refine ⟨(m : ZMod ℓ), Subtype.ext ?_⟩
  dsimp only
  have hℓ0 : (ℓ : ℤ) • g = 0 := by rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((m : ZMod ℓ).val : ℤ) m ℓ).mp (by simp)
  have hm : m = ((m : ZMod ℓ).val : ℤ) + q * (ℓ : ℤ) := by linarith
  conv_rhs => rw [hm, add_zsmul, mul_zsmul, hℓ0, zsmul_zero, add_zero]
  exact (natCast_zsmul _ _).symm

/-- Additive homomorphism `W(F) →+ (W.map φ)(E)` induced by a field embedding `φ : F →+* E`. -/
def mapAlongHom {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F) :
    W.toAffine.Point →+ (W.map φ).toAffine.Point :=
  AddMonoidHom.mk' (Affine.Point.mapAlong φ φ.injective) (Affine.Point.mapAlong_add φ φ.injective)

private lemma yCoord_mapAlong {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    (W : WeierstrassCurve F) (R : W.toAffine.Point) :
    (R.mapAlong φ φ.injective).yCoord = φ R.yCoord := by
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.yCoord_zero]
  | some x y h => simp [Affine.Point.mapAlong_some, Affine.Point.yCoord_some]

private lemma xCoord_equivBaseChangeSelf_symm {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (T : (W.toAffine⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T).xCoord = T.xCoord := by
  rcases (Affine.Point.equivBaseChangeSelf W.toAffine).surjective T with ⟨R, rfl⟩
  rw [AddEquiv.symm_apply_apply]
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.xCoord_zero]
  | some x y h => simp [Affine.Point.equivBaseChangeSelf_some, Affine.Point.xCoord_some]

private lemma yCoord_equivBaseChangeSelf_symm {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (T : (W.toAffine⁄F).toAffine.Point) :
    ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T).yCoord = T.yCoord := by
  rcases (Affine.Point.equivBaseChangeSelf W.toAffine).surjective T with ⟨R, rfl⟩
  rw [AddEquiv.symm_apply_apply]
  cases R with
  | zero => simp [← Affine.Point.zero_def, Affine.Point.yCoord_zero]
  | some x y h => simp [Affine.Point.equivBaseChangeSelf_some, Affine.Point.yCoord_some]

/-- Compatibility of `veluImageX` and `veluImageY` with field embeddings `φ : F →+* E`. -/
theorem veluImage_mapAlong {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F)
    (Q : W.toAffine.Point) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ) (R : W.toAffine.Point) :
    let W_E := W.map φ
    let Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    let Q_E : W_E.toAffine.Point := mapAlongHom φ W Q
    let Φ_E : AddSubgroup (W_E.toAffine⁄E).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_E.toAffine Q_E)
    have hfinΦ_E : Finite Φ_E :=
      finite_zmultiples_of_addOrderOf hℓ (by
        rw [AddEquiv.addOrderOf_eq]
        exact (addOrderOf_injective (mapAlongHom φ W)
          (Affine.Point.mapAlong_injective φ φ.injective) Q).trans hordQ)
    let _ : Fintype Φ_E := Fintype.ofFinite Φ_E
    φ (veluImageX W.toAffine Φ R) = veluImageX W_E.toAffine Φ_E (mapAlongHom φ W R) ∧
    φ (veluImageY W.toAffine Φ R) = veluImageY W_E.toAffine Φ_E (mapAlongHom φ W R) := by
  intro W_E Φ hfinΦ _ Q_E Φ_E hfinΦ_E _
  let eΦ : Φ ≃ Φ_E := Equiv.ofBijective
    (fun T : Φ ↦ (⟨Affine.Point.equivBaseChangeSelf W_E.toAffine
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)), by
      rcases T.2 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change m • Affine.Point.equivBaseChangeSelf W_E.toAffine (mapAlongHom φ W Q) = _
      rw [← hm, map_zsmul, AddEquiv.symm_apply_apply, map_zsmul, map_zsmul]⟩ : Φ_E))
    ⟨fun a b hab ↦ Subtype.ext ((Affine.Point.equivBaseChangeSelf W.toAffine).symm.injective
        (Affine.Point.mapAlong_injective φ φ.injective
          ((Affine.Point.equivBaseChangeSelf W_E.toAffine).injective
            (congrArg Subtype.val hab)))), by
      rintro ⟨_, ⟨m, rfl⟩⟩
      refine ⟨⟨m • Affine.Point.equivBaseChangeSelf W.toAffine Q, ⟨m, rfl⟩⟩, Subtype.ext ?_⟩
      change Affine.Point.equivBaseChangeSelf W_E.toAffine
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm
          (m • Affine.Point.equivBaseChangeSelf W.toAffine Q))) =
        m • Affine.Point.equivBaseChangeSelf W_E.toAffine (mapAlongHom φ W Q)
      rw [map_zsmul, AddEquiv.symm_apply_apply, map_zsmul, map_zsmul]⟩
  have hT1 (T : Φ) : (Affine.Point.equivBaseChangeSelf W_E.toAffine).symm (eΦ T).1 =
      mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1) :=
    AddEquiv.symm_apply_apply _ _
  constructor
  · rw [veluImageX_eq_sum, veluImageX_eq_sum, map_sum]
    refine Fintype.sum_equiv eΦ _ _ fun T ↦ ?_
    rw [map_sub, ← Affine.Point.xCoord_mapAlong φ φ.injective,
      ← xCoord_equivBaseChangeSelf_symm W T.1, ← Affine.Point.xCoord_mapAlong φ φ.injective,
      ← xCoord_equivBaseChangeSelf_symm W_E (eΦ T).1]
    change (mapAlongHom φ W (R + (Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).xCoord -
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).xCoord = _
    rw [map_add, hT1 T]
  · rw [veluImageY_eq_sum, veluImageY_eq_sum, map_sum]
    refine Fintype.sum_equiv eΦ _ _ fun T ↦ ?_
    rw [map_sub, ← yCoord_mapAlong φ W, ← yCoord_equivBaseChangeSelf_symm W T.1,
      ← yCoord_mapAlong φ W, ← yCoord_equivBaseChangeSelf_symm W_E (eΦ T).1]
    change (mapAlongHom φ W (R + (Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).yCoord -
        (mapAlongHom φ W ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1)).yCoord = _
    rw [map_add, hT1 T]

private theorem veluImage_nondeg_of_isSepClosed {K : Type*} [Field K] [DecidableEq K]
    [IsSepClosed K] (Wk : WeierstrassCurve K) [Wk.IsElliptic]
    (Φk : AddSubgroup (Wk.toAffine⁄K).toAffine.Point) [Fintype Φk] {xk yk : K}
    (hnsk : Wk.toAffine.Nonsingular xk yk)
    (hn1 : Affine.Point.equivBaseChangeSelf Wk.toAffine (.some xk yk hnsk) ∉ Φk)
    (hn2 : Affine.Point.equivBaseChangeSelf Wk.toAffine
      ((2 : ℕ) • (Affine.Point.some xk yk hnsk : Wk.toAffine.Point)) ∉ Φk)
    (hn3 : Affine.Point.equivBaseChangeSelf Wk.toAffine
      ((3 : ℕ) • (Affine.Point.some xk yk hnsk : Wk.toAffine.Point)) ∉ Φk) :
    veluImageY Wk.toAffine Φk (-(Affine.Point.some xk yk hnsk)) ≠
      veluImageY Wk.toAffine Φk (.some xk yk hnsk) ∧
    veluImageX Wk.toAffine Φk (.some xk yk hnsk) ≠
      veluImageX Wk.toAffine Φk ((2 : ℕ) • (.some xk yk hnsk)) := by
  let Pk : Wk.toAffine.Point := .some xk yk hnsk
  let φk := Affine.veluIsogeny Wk.toAffine Φk
  have hφ1 : φk.toPointHom Pk = .some (veluImageX Wk.toAffine Φk Pk)
      (veluImageY Wk.toAffine Φk Pk) (nonsingular_veluImage Wk.toAffine Φk hnsk hn1) :=
    veluIsogeny_toPointHom_some Wk.toAffine Φk hnsk hn1
  have h2ne0 : (2 : ℕ) • Pk ≠ 0 := fun h0 ↦ hn2 (by rw [h0, map_zero]; exact Φk.zero_mem)
  obtain ⟨x2, y2, hns2, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne0
  have hφ2 : (2 : ℕ) • φk.toPointHom Pk = .some (veluImageX Wk.toAffine Φk ((2 : ℕ) • Pk))
      (veluImageY Wk.toAffine Φk ((2 : ℕ) • Pk))
      (h2eq ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (h2eq ▸ hn2)) := by
    have htr : ∀ {R : Wk.toAffine.Point} (hR : R = .some x2 y2 hns2)
        (hnot : Affine.Point.equivBaseChangeSelf Wk.toAffine R ∉ Φk),
        φk.toPointHom R = .some (veluImageX Wk.toAffine Φk R) (veluImageY Wk.toAffine Φk R)
          (hR ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (hR ▸ hnot)) := by
      rintro _ rfl hnot; exact veluIsogeny_toPointHom_some Wk.toAffine Φk hns2 hnot
    rw [← map_nsmul]; exact htr h2eq hn2
  have h3ne0 : (3 : ℕ) • Pk ≠ 0 := fun h0 ↦ hn3 (by rw [h0, map_zero]; exact Φk.zero_mem)
  obtain ⟨x3, y3, hns3, h3eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h3ne0
  have hφ3_ne : (3 : ℕ) • φk.toPointHom Pk ≠ 0 := by
    rw [← map_nsmul, h3eq, veluIsogeny_toPointHom_some Wk.toAffine Φk hns3 (h3eq ▸ hn3)]
    exact Affine.Point.some_ne_zero _
  have hφ1_ne : φk.toPointHom Pk ≠ 0 := by rw [hφ1]; exact Affine.Point.some_ne_zero _
  have hφ2_ne : (2 : ℕ) • φk.toPointHom Pk ≠ 0 := by
    rw [hφ2]; exact Affine.Point.some_ne_zero _
  have hneg_ns : Wk.toAffine.Nonsingular xk (Wk.toAffine.negY xk yk) :=
    (Wk.toAffine.nonsingular_neg xk yk).mpr hnsk
  have hneg_eq : -Pk = .some xk (Wk.toAffine.negY xk yk) hneg_ns := Affine.Point.neg_some hnsk
  have hnot_neg : Affine.Point.equivBaseChangeSelf Wk.toAffine
      (.some xk (Wk.toAffine.negY xk yk) hneg_ns) ∉ Φk := by
    rw [← hneg_eq, map_neg]
    exact fun hm ↦ hn1 (neg_neg (Affine.Point.equivBaseChangeSelf Wk.toAffine Pk) ▸ Φk.neg_mem hm)
  have hφneg : -(φk.toPointHom Pk) = .some (veluImageX Wk.toAffine Φk (-Pk))
      (veluImageY Wk.toAffine Φk (-Pk))
      (hneg_eq ▸ nonsingular_veluImage Wk.toAffine Φk hneg_ns hnot_neg) := by
    rw [← map_neg]
    have htr : ∀ {R : Wk.toAffine.Point} (hR : R = .some xk (Wk.toAffine.negY xk yk) hneg_ns)
        (hnot : Affine.Point.equivBaseChangeSelf Wk.toAffine R ∉ Φk),
        φk.toPointHom R = .some (veluImageX Wk.toAffine Φk R) (veluImageY Wk.toAffine Φk R)
          (hR ▸ nonsingular_veluImage Wk.toAffine Φk hneg_ns (hR ▸ hnot)) := by
      rintro _ rfl hnot; exact veluIsogeny_toPointHom_some Wk.toAffine Φk hneg_ns hnot
    exact htr hneg_eq (hneg_eq.symm ▸ hnot_neg)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hne : -(φk.toPointHom Pk) = φk.toPointHom Pk := by
      rw [hφneg, hφ1, Affine.Point.some.injEq]
      exact ⟨veluImageX_neg Wk.toAffine Φk Pk, heq⟩
    exact hφ2_ne (by
      rw [two_nsmul]
      calc φk.toPointHom Pk + φk.toPointHom Pk
          = -(φk.toPointHom Pk) + φk.toPointHom Pk := by rw [hne]
        _ = 0 := neg_add_cancel _)
  · rcases (Affine.Point.X_eq_iff (h₁ := nonsingular_veluImage Wk.toAffine Φk hnsk hn1)
      (h₂ := h2eq ▸ nonsingular_veluImage Wk.toAffine Φk hns2 (h2eq ▸ hn2))).mp heq
      with hEq | hNeg
    · rw [← hφ1, ← hφ2] at hEq
      exact hφ1_ne (add_right_cancel (b := φk.toPointHom Pk)
        (by rw [zero_add, ← two_nsmul]; exact hEq.symm))
    · rw [← hφ1, ← hφ2] at hNeg
      exact hφ3_ne (by
        conv_lhs => rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul]; lhs; rw [hNeg]
        exact neg_add_cancel _)

private theorem notMem_zmultiples_mapAlong {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F)
    (Q : W.toAffine.Point) {xP yP : F} (hnsP : W.toAffine.Nonsingular xP yP) (r : ℕ)
    (hr : Affine.Point.equivBaseChangeSelf W.toAffine
      (r • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    Affine.Point.equivBaseChangeSelf (W.map φ).toAffine
      (r • (Affine.Point.some (φ xP) (φ yP)
        ((W.toAffine.map_nonsingular φ.injective xP yP).mpr hnsP) :
          (W.map φ).toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine
        (mapAlongHom φ W Q)) := by
  rintro ⟨m, hm⟩
  apply hr; refine ⟨m, ?_⟩
  change m • Affine.Point.equivBaseChangeSelf (W.map φ).toAffine (mapAlongHom φ W Q) = _ at hm
  rw [← map_zsmul] at hm
  have h1 := (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine).injective hm
  rw [← map_zsmul, ← Affine.Point.mapAlong_some φ φ.injective hnsP] at h1
  change mapAlongHom φ W (m • Q) = r • mapAlongHom φ W (.some xP yP hnsP) at h1
  rw [← map_nsmul] at h1
  have h2 := Affine.Point.mapAlong_injective φ φ.injective h1
  change m • Affine.Point.equivBaseChangeSelf W.toAffine Q = _
  rw [← map_zsmul, h2]

/-- Non-degeneracy of the Vélu image of `P` over an arbitrary field `K` when `P, 2P, 3P ∉ ⟨Q⟩`. -/
theorem veluImage_nondeg {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {xP yP : K} (hnsP : W.toAffine.Nonsingular xP yP)
    (Q : W.toAffine.Point) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ)
    (hn1 : Affine.Point.equivBaseChangeSelf W.toAffine (.some xP yP hnsP) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hn2 : Affine.Point.equivBaseChangeSelf W.toAffine
      ((2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hn3 : Affine.Point.equivBaseChangeSelf W.toAffine
      ((3 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    let Φ : AddSubgroup (W.toAffine⁄K).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    veluImageY W.toAffine Φ (-(Affine.Point.some xP yP hnsP)) ≠
      veluImageY W.toAffine Φ (.some xP yP hnsP) ∧
    veluImageX W.toAffine Φ (.some xP yP hnsP) ≠
      veluImageX W.toAffine Φ ((2 : ℕ) • (.some xP yP hnsP)) := by
  classical
  intro Φ hfinΦ _
  let Kbar := AlgebraicClosure K
  let j := algebraMap K Kbar
  have hnsP_bar : (W.map j).toAffine.Nonsingular (j xP) (j yP) :=
    (W.toAffine.map_nonsingular j.injective xP yP).mpr hnsP
  have hmap_neg := (veluImage_mapAlong j W Q hℓ hordQ (-(.some xP yP hnsP))).2
  have hmap_pos := veluImage_mapAlong j W Q hℓ hordQ (.some xP yP hnsP)
  have hmap_two := (veluImage_mapAlong j W Q hℓ hordQ ((2 : ℕ) • (.some xP yP hnsP))).1
  have hQbar_ord : addOrderOf (mapAlongHom j W Q) = ℓ :=
    (addOrderOf_injective (mapAlongHom j W)
      (Affine.Point.mapAlong_injective j j.injective) Q).trans hordQ
  let Φbar : AddSubgroup ((W.map j).toAffine⁄Kbar).toAffine.Point :=
    AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf (W.map j).toAffine (mapAlongHom j W Q))
  have hfinΦbar : Finite Φbar :=
    finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hQbar_ord)
  let _ : Fintype Φbar := Fintype.ofFinite Φbar
  have hn1_bar := by
    have h := notMem_zmultiples_mapAlong j W Q hnsP 1 (by simpa using hn1)
    simpa only [one_nsmul] using h
  have hn2_bar := notMem_zmultiples_mapAlong j W Q hnsP 2 hn2
  have hn3_bar := notMem_zmultiples_mapAlong j W Q hnsP 3 hn3
  have hbar := veluImage_nondeg_of_isSepClosed (W.map j) Φbar hnsP_bar hn1_bar hn2_bar hn3_bar
  have hPbar : mapAlongHom j W (.some xP yP hnsP) = .some (j xP) (j yP) hnsP_bar :=
    Affine.Point.mapAlong_some j j.injective hnsP
  refine ⟨fun heq ↦ hbar.1 ?_, fun heq ↦ hbar.2 ?_⟩
  · have h := congrArg j heq; rw [hmap_neg, hmap_pos.2, map_neg, hPbar] at h; exact h
  · have h := congrArg j heq; rw [hmap_pos.1, hmap_two, map_nsmul, hPbar] at h; exact h

/-- **Field-embedding compatibility of Vélu quotient Tate normal form coefficients**: for any field
embedding `φ : F →+* E`, the Tate normal form parameters `(a, b)` of the Vélu quotient
`(W / ⟨Q⟩, π(P))` map under `φ` to the Tate normal form parameters of
`((W.map φ) / ⟨φ(Q)⟩, π(φ(P)))`. -/
theorem veluCurve_tateNormalFormCoeffs_map {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F) [W.IsElliptic]
    {xP yP : F} (hnsP : W.toAffine.Nonsingular xP yP) (Q : W.toAffine.Point)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hordQ : addOrderOf Q = ℓ)
    (hnot1 : Affine.Point.equivBaseChangeSelf W.toAffine (.some xP yP hnsP) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hnot2 : Affine.Point.equivBaseChangeSelf W.toAffine
        ((2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q))
    (hnot3 : Affine.Point.equivBaseChangeSelf W.toAffine
        ((3 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)) :
    let W_E := W.map φ
    have hW_E : W_E.IsElliptic := inferInstance
    let Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine Q)
    have hfinΦ : Finite Φ :=
      finite_zmultiples_of_addOrderOf hℓ (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
    let _ : Fintype Φ := Fintype.ofFinite Φ
    let Q_E : W_E.toAffine.Point := mapAlongHom φ W Q
    let Φ_E : AddSubgroup (W_E.toAffine⁄E).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_E.toAffine Q_E)
    have hfinΦ_E : Finite Φ_E :=
      finite_zmultiples_of_addOrderOf hℓ (by
        rw [AddEquiv.addOrderOf_eq]
        exact (addOrderOf_injective (mapAlongHom φ W)
          (Affine.Point.mapAlong_injective φ φ.injective) Q).trans hordQ)
    let _ : Fintype Φ_E := Fintype.ofFinite Φ_E
    have hnsP_E : W_E.toAffine.Nonsingular (φ xP) (φ yP) :=
      (W.toAffine.map_nonsingular φ.injective xP yP).mpr hnsP
    have hnot1_E : Affine.Point.equivBaseChangeSelf W_E.toAffine (.some (φ xP) (φ yP) hnsP_E) ∉
        Φ_E := by
      have h := notMem_zmultiples_mapAlong φ W Q hnsP 1 (by simpa using hnot1)
      simpa only [one_nsmul] using h
    φ (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W.toAffine Φ,
          .some (veluImageX W.toAffine Φ (.some xP yP hnsP))
            (veluImageY W.toAffine Φ (.some xP yP hnsP))
            (nonsingular_veluImage W.toAffine Φ hnsP hnot1)⟩).1 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W_E.toAffine Φ_E,
          .some (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (nonsingular_veluImage W_E.toAffine Φ_E hnsP_E hnot1_E)⟩).1 ∧
    φ (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W.toAffine Φ,
          .some (veluImageX W.toAffine Φ (.some xP yP hnsP))
            (veluImageY W.toAffine Φ (.some xP yP hnsP))
            (nonsingular_veluImage W.toAffine Φ hnsP hnot1)⟩).2 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W_E.toAffine Φ_E,
          .some (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
            (nonsingular_veluImage W_E.toAffine Φ_E hnsP_E hnot1_E)⟩).2 := by
  intro W_E hW_E Φ hfinΦ _ Q_E Φ_E hfinΦ_E _ hnsP_E hnot1_E
  have hmp_P : mapAlongHom φ W (.some xP yP hnsP) = .some (φ xP) (φ yP) hnsP_E :=
    Affine.Point.mapAlong_some φ φ.injective hnsP
  have hveluX (R : W.toAffine.Point) :
      φ (veluImageX W.toAffine Φ R) = veluImageX W_E.toAffine Φ_E (mapAlongHom φ W R) :=
    (veluImage_mapAlong φ W Q hℓ hordQ R).1
  have hveluY (R : W.toAffine.Point) :
      φ (veluImageY W.toAffine Φ R) = veluImageY W_E.toAffine Φ_E (mapAlongHom φ W R) :=
    (veluImage_mapAlong φ W Q hℓ hordQ R).2
  have hordQ_E : addOrderOf Q_E = ℓ :=
    (addOrderOf_injective (mapAlongHom φ W)
      (Affine.Point.mapAlong_injective φ φ.injective) Q).trans hordQ
  have hnot2_E := notMem_zmultiples_mapAlong φ W Q hnsP 2 hnot2
  have hnot3_E := notMem_zmultiples_mapAlong φ W Q hnsP 3 hnot3
  have hnondegF := veluImage_nondeg W hnsP Q hℓ hordQ hnot1 hnot2 hnot3
  have hnondegE := veluImage_nondeg W_E hnsP_E Q_E hℓ hordQ_E hnot1_E hnot2_E hnot3_E
  have h2ne0 : (2 : ℕ) • (Affine.Point.some xP yP hnsP : W.toAffine.Point) ≠ 0 :=
    fun h0 ↦ hnot2 (by rw [h0, map_zero]; exact Φ.zero_mem)
  obtain ⟨x2, y2, hns2, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne0
  have hns2_E : W_E.toAffine.Nonsingular (φ x2) (φ y2) :=
    (W.toAffine.map_nonsingular φ.injective x2 y2).mpr hns2
  have hmp2 : mapAlongHom φ W (.some x2 y2 hns2) = .some (φ x2) (φ y2) hns2_E :=
    Affine.Point.mapAlong_some φ φ.injective hns2
  have h2eq_E : (2 : ℕ) • (Affine.Point.some (φ xP) (φ yP) hnsP_E : W_E.toAffine.Point) =
      .some (φ x2) (φ y2) hns2_E := by
    have := congrArg (mapAlongHom φ W) h2eq
    rw [map_nsmul, hmp_P, hmp2] at this; exact this
  have ha1 : φ (Affine.veluCurve W.toAffine Φ).a₁ = (Affine.veluCurve W_E.toAffine Φ_E).a₁ := by
    rw [veluCurve_a₁, veluCurve_a₁]; rfl
  have ha2 : φ (Affine.veluCurve W.toAffine Φ).a₂ = (Affine.veluCurve W_E.toAffine Φ_E).a₂ := by
    rw [veluCurve_a₂, veluCurve_a₂]; rfl
  have ha3_F : (Affine.veluCurve W.toAffine Φ).a₃ = W.a₃ :=
    veluCurve_a₃ W.toAffine Φ hnsP hnot1 hnondegF.1
  have ha3_E : (Affine.veluCurve W_E.toAffine Φ_E).a₃ = W_E.a₃ :=
    veluCurve_a₃ W_E.toAffine Φ_E hnsP_E hnot1_E hnondegE.1
  have ha3 : φ (Affine.veluCurve W.toAffine Φ).a₃ = (Affine.veluCurve W_E.toAffine Φ_E).a₃ := by
    rw [ha3_F, ha3_E]; rfl
  have ha4 : φ (Affine.veluCurve W.toAffine Φ).a₄ = (Affine.veluCurve W_E.toAffine Φ_E).a₄ := by
    rw [veluCurve_a₄_eq W.toAffine Φ hnsP hns2 hnot1 (h2eq ▸ hnot2) ha3_F (h2eq ▸ hnondegF.2),
      veluCurve_a₄_eq W_E.toAffine Φ_E hnsP_E hns2_E hnot1_E (h2eq_E ▸ hnot2_E) ha3_E
        (h2eq_E ▸ hnondegE.2)]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, hveluX, hveluY, hmp_P, hmp2]; rfl
  have ha6 : φ (Affine.veluCurve W.toAffine Φ).a₆ = (Affine.veluCurve W_E.toAffine Φ_E).a₆ := by
    rw [veluCurve_a₆_eq W.toAffine Φ hnsP hnot1 ha3_F,
      veluCurve_a₆_eq W_E.toAffine Φ_E hnsP_E hnot1_E ha3_E]
    simp only [map_sub, map_add, map_mul, map_pow, hveluX, hveluY, hmp_P, ha4]; rfl
  have hVmap : (Affine.veluCurve W.toAffine Φ).map φ = Affine.veluCurve W_E.toAffine Φ_E := by
    ext <;> assumption
  have hψ2_map : φ ((Affine.veluCurve W.toAffine Φ).ψ₂.evalEval
      (veluImageX W.toAffine Φ (.some xP yP hnsP))
      (veluImageY W.toAffine Φ (.some xP yP hnsP))) =
      (Affine.veluCurve W_E.toAffine Φ_E).ψ₂.evalEval
        (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E))
        (veluImageY W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E)) := by
    have h := Polynomial.map_mapRingHom_evalEval φ (Affine.veluCurve W.toAffine Φ).ψ₂
      (veluImageX W.toAffine Φ (.some xP yP hnsP)) (veluImageY W.toAffine Φ (.some xP yP hnsP))
    rw [← WeierstrassCurve.map_ψ₂, hVmap, hveluX, hveluY, hmp_P] at h
    exact h.symm
  have hΨ3_map : φ ((Affine.veluCurve W.toAffine Φ).Ψ₃.eval
      (veluImageX W.toAffine Φ (.some xP yP hnsP))) =
      (Affine.veluCurve W_E.toAffine Φ_E).Ψ₃.eval
        (veluImageX W_E.toAffine Φ_E (.some (φ xP) (φ yP) hnsP_E)) := by
    have h := Polynomial.eval_map_apply (f := φ)
      (x := veluImageX W.toAffine Φ (.some xP yP hnsP)) (p := (Affine.veluCurve W.toAffine Φ).Ψ₃)
    rw [← WeierstrassCurve.map_Ψ₃, hVmap, hveluX, hmp_P] at h
    exact h.symm
  constructor
  · rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    simp only [map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat, ha1, ha2, ha4,
      hveluX, hveluY, hmp_P, hψ2_map, hΨ3_map]
  · rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    simp only [map_mul, map_pow, map_inv₀, hψ2_map, hΨ3_map]

end VeluFieldCompatibility

end PaperLib.GaloisRepresentation.ModularNewform.RationalVeluBase
