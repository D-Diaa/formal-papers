/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.LaurentSeries
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
import TauCeti.FieldTheory.RatFunc.Transcendental

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Degree-One Rational Cusp Place on $X_1(L)_{\mathbb{Q}}$ via $(\mathrm{Tate}(q^L), q)$

For every integer $L \ge 5$, this module constructs the $\mathbb{Q}(\!(q)\!)$-rational pointed Tate
curve $(\mathrm{Tate}(q^L), q)$, proves that the point $P = q \in \mathbb{G}_m / q^L \mathbb{Z}$
has exact order $L$, induces an injective $\mathbb{Q}$-algebra homomorphism
`Y1RatFunctionField L →ₐ[ℚ] RatLaurent` sending the universal $j$-invariant to $j(q^L)$ of norm
$2^L > 1$, and pulls back the $q$-adic valuation ring $\mathbb{Q}\llbracket q \rrbracket$ to a
$\mathbb{Q}$-rational place `ratCuspPlace L hL` of degree $1$.

## Main definitions

* `RatLaurent`: the complete ultrametric field `WithAbs (laurentSeriesAbs ℚ)`.
* `ellObjOfWeierstrassQ`: elliptic Weierstrass curves over a $\mathbb{Q}$-algebra as objects of
  `Ell/Spec ℚ`.
* `ratTateParamPow L`, `ratTateCuspAffPoint L`: the Tate parameter $q^L$ and the torsion point
  $P = q$ of exact order $L$ on $\mathrm{Tate}(q^L)$.
* `ratCuspCoordHom`, `ratCuspFuncHom`: classifying $\mathbb{Q}$-algebra embeddings of
  `Y1RatCoordRing L` and `Y1RatFunctionField L` into `RatLaurent`.
* `ratCuspValSubring`, `ratCuspPlace`: the pulled-back valuation subring and rational cusp place of
  `Y1RatFunctionField L / ℚ`.

## Main results

* `algHomOfSpecQ_yOne_tate_universalA_B`, `algHomOfSpecQ_yOne_field_universalJ`: universal Tate
  coordinate and $j$-invariant formulas over $\mathrm{Spec}\,\mathbb{Q}$.
* `addOrderOf_ratTateCuspAffPoint`: `addOrderOf (ratTateCuspAffPoint L) = L`.
* `ratCuspCoordHom_injective`: injectivity of the classifying map into $\mathbb{Q}(\!(q)\!)$.
* `degree_ratCuspPlace`: `(ratCuspPlace L hL).degree = 1`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 2 and 4.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, Chapter V.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 1.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
  PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback

open scoped LaurentSeries WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalCuspPlace

/-! ### Section 1: Universal Tate Coordinates and $j$-Invariant over `Spec ℚ` -/

section RationalWeierstrass

open MonObj

/-- The complete ultrametric Laurent-series field $\mathbb{Q}(\!(q)\!)$. -/
abbrev RatLaurent : Type := WithAbs (laurentSeriesAbs ℚ)

theorem ofAbs_algebraMap_ratLaurent (q : ℚ) :
    WithAbs.ofAbs (algebraMap ℚ RatLaurent q) = HahnSeries.C q := by
  have h1 : (WithAbs.equiv (laurentSeriesAbs ℚ)).toRingHom (algebraMap ℚ RatLaurent q) =
      (q : ℚ⸨X⸩) := by
    rw [eq_ratCast (algebraMap ℚ RatLaurent) q, map_ratCast]
  have h2 : HahnSeries.C q = (q : ℚ⸨X⸩) := by
    simpa only [Rat.cast_id] using map_ratCast (HahnSeries.C (Γ := ℤ) (R := ℚ)) q
  exact h1.trans h2.symm

/-- An elliptic Weierstrass curve over a $\mathbb{Q}$-algebra `R`, packaged as an object of
`Ell/Spec ℚ`. -/
abbrev ellObjOfWeierstrassQ {R : Type} [CommRing R] [Algebra ℚ R]
    (W : WeierstrassCurve R) [W.IsElliptic] : EllObj specQ where
  base := Spec (.of R)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
  curve := W.toEllipticCurveGeom

private def toUniversalTateOfTateQ {R : Type} [CommRing R] [Algebra ℚ R]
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

private theorem toUniversalTateOfTateQ_base_snd {R : Type} [CommRing R] [Algebra ℚ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    (toUniversalTateOfTateQ h).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom
        ((UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom)) := by
  rw [← EllObj.homProdCurveEquiv_apply_fst]
  dsimp only [toUniversalTateOfTateQ]
  rw [Equiv.apply_symm_apply]

private theorem pointsPullback_toUniversalTateOfTateQ {R : Type} [CommRing R] [Algebra ℚ R]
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

/-- Over a $\mathbb{Q}$-algebra `R`, a classifying morphism from `(tateNormalForm a b, (0, 0))` to
`EllObj.yOne specQ L` sends `y1RatUniversalA L ↦ a` and `y1RatUniversalB L ↦ b`. -/
theorem algHomOfSpecQ_yOne_tate_universalA_B {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {R : Type} [CommRing R] [Algebra ℚ R] {a b : R} (h : (tateNormalForm a b).IsElliptic)
    (hord : (tateNormalForm a b).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) L)
    (k : ellObjOfWeierstrassQ (tateNormalForm a b) ⟶ EllObj.yOne specQ L)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specQ L).isPullback
      (k ≫ EllObj.yOneι specQ L).zero_total (EllObj.universalTatePoint specQ) =
        affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) :
    algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap
        (y1RatUniversalA L) = a ∧
    algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap
        (y1RatUniversalB L) = b := by
  have hmul_ne (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
      ∀ s, ((affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)).left ≫
        ((tateNormalForm a b).toEllipticCurveGeom.mulBy m).left) s ≠
        (tateNormalForm a b).toEllipticCurveGeom.zero s := fun s hs ↦ by
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 m hm0 hmL
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    refine hnot s ?_
    change ((affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) ^ m).left s = _
    rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]; exact hs
  have h1 : ∀ s, (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)).left s ≠
      (tateNormalForm a b).toEllipticCurveGeom.zero s := fun s hs ↦ by
    have hnot :=
      (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 1 one_pos (by omega)
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    exact hnot s (by simpa using hs)
  have hcomp : k ≫ EllObj.yOneι specQ L = toUniversalTateOfTateQ h :=
    (EllObj.existsUnique_hom_universalTate (X := ellObjOfWeierstrassQ (tateNormalForm a b))
      _ h1 (hmul_ne 2 two_pos (by omega)) (hmul_ne 3 three_pos (by omega))).unique hk
      (pointsPullback_toUniversalTateOfTateQ h)
  have hbase : k.base ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom
        ((UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom)) := by
    rw [← Category.assoc, ← EllObj.comp_base, hcomp, toUniversalTateOfTateQ_base_snd]
  have happ (x : ULift.{0} UniversalTate.Ring) :
      algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) x) =
        UniversalTate.lift h.isUnit x.down := by
    change ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop ≫ k.base.appTop ≫
        (Scheme.ΓSpecIso (.of R)).hom) x = _
    rw [← Scheme.Hom.comp_appTop_assoc, hbase, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]; rfl
  refine ⟨?_, ?_⟩
  · rw [y1RatUniversalA_eq, happ, UniversalTate.curveULift_a₁]
    simp only [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
    exact UniversalTate.lift_algebraMap_X_zero h.isUnit
  · rw [y1RatUniversalB_eq, happ, UniversalTate.curveULift_a₃]
    simp only [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
    exact UniversalTate.lift_algebraMap_X_one h.isUnit

private def ellObjOfVarChangeQ {K : Type} [Field K] [Algebra ℚ K]
    (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) :
    let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
    ellObjOfWeierstrassQ (tateNormalForm a b) ⟶ ellObjOfWeierstrassQ W :=
  let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
  let e_proj : (tateNormalForm a b).projModel ≅ W.projModel :=
    eqToIso (congrArg projModel hCW.symm) ≪≫ W.projModelVariableChangeIso C
  { base := 𝟙 _
    base_structureMap := Category.id_comp _
    total := (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫ e_proj.hom ≫
      (toEllipticCurveGeomIso W).inv
    isPullback := IsPullback.of_horiz_isIso ⟨by
      have he_over : e_proj.hom ≫ W.projModelOver = (tateNormalForm a b).projModelOver := by
        dsimp only [e_proj]
        rw [Iso.trans_hom, eqToIso.hom, Category.assoc,
          projModelVariableChangeIso_hom_projModelOver, eqToHom_projModel_over hCW.symm]
      simp only [Category.assoc, ← toEllipticCurveGeomIso_hom_projModelOver,
        Iso.inv_hom_id_assoc, Category.comp_id]
      rw [he_over, toEllipticCurveGeomIso_hom_projModelOver]⟩
    zero_total := by
      have he_zero : (tateNormalForm a b).projModelZero ≫ e_proj.hom = W.projModelZero := by
        dsimp only [e_proj]
        rw [Iso.trans_hom, eqToIso.hom, eqToHom_projModel_zero_assoc hCW.symm,
          projModelZero_projModelVariableChangeIso_hom]
      change (tateNormalForm a b).toEllipticCurveGeom.zero ≫
        (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫ e_proj.hom ≫
          (toEllipticCurveGeomIso W).inv = 𝟙 _ ≫ W.toEllipticCurveGeom.zero
      rw [zero_toEllipticCurveGeomIso_hom_assoc, Category.id_comp, ← Category.assoc, he_zero,
        ← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] }

private theorem pointsPullback_ellObjOfVarChangeQ {K : Type} [Field K] [Algebra ℚ K]
    [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) {x y : K} (hns : W.toAffine.Nonsingular x y)
    (hCr : C.r = x) (hCt : C.t = y) :
    let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
    EllipticCurveGeom.pointsPullback (ellObjOfVarChangeQ W C hCW).isPullback
      (ellObjOfVarChangeQ W C hCW).zero_total
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hns))) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
  intro _
  symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
  have hsec : W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hns)) =
      affineSection W hns.1 := W.toEllipticCurveGeomPointsMulEquiv.injective
    (Multiplicative.toAdd.injective (by
      rw [MulEquiv.apply_symm_apply, toAdd_ofAdd,
        toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]))
  rw [hsec, affineSection_left, affineSection_left]
  have htot : (ellObjOfVarChangeQ W C hCW).total =
      (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
        eqToHom (congrArg projModel hCW.symm) ≫ (W.projModelVariableChangeIso C).hom ≫
          (toEllipticCurveGeomIso W).inv := by
    simp only [ellObjOfVarChangeQ, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [htot]
  have hbase : (ellObjOfVarChangeQ W C hCW).base = 𝟙 _ := rfl
  rw [hbase, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
    projModelAffinePoint_eqToHom_assoc _ hCW.symm,
    projModelAffinePoint_projModelVariableChangeIso_hom_assoc]
  congr 1; rw [projModelAffinePoint_inj]; simp [hCr, hCt]

/-- Over a field `K` (a $\mathbb{Q}$-algebra), a classifying morphism
`k : ellObjOfWeierstrassQ W ⟶ EllObj.yOne specQ L` for a point `P` of exact order `L ≥ 4`
sends `y1RatUniversalJ L` to `W.j`. -/
theorem algHomOfSpecQ_yOne_field_universalJ {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) (hordP : addOrderOf P = L)
    (k : ellObjOfWeierstrassQ W ⟶ EllObj.yOne specQ L)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specQ L).isPullback
      (k ≫ EllObj.yOneι specQ L).zero_total (EllObj.universalTatePoint specQ) =
        W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)) :
    algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap
        (y1RatUniversalJ L) = W.j := by
  have hP0 : P ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hordP; omega
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  have hψ₂ : IsUnit (W.ψ₂.evalEval x y) := isUnit_iff_ne_zero.mpr
    ((WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero W hns).not.mpr
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)))
  have hΨ₃ : IsUnit (W.Ψ₃.eval x) := isUnit_iff_ne_zero.mpr
    ((WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W hns).not.mpr
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)))
  let C := WeierstrassCurve.toTateNormalForm hψ₂ hΨ₃
  let a := (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, .some x y hns⟩).1
  let b := (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, .some x y hns⟩).2
  have hCW : C • W = tateNormalForm a b := by
    simpa [C, a, b, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      WeierstrassCurve.toTateNormalForm_s] using
      WeierstrassCurve.toTateNormalForm_smul hψ₂ hΨ₃ hns.1
  have hW_tate_ell : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
  let isoHom := ellObjOfVarChangeQ W C hCW
  have hpt_iso := pointsPullback_ellObjOfVarChangeQ W C hCW hns (by simp [C]) (by simp [C])
  have hk_comp : EllipticCurveGeom.pointsPullback
        ((isoHom ≫ k) ≫ EllObj.yOneι specQ L).isPullback
      ((isoHom ≫ k) ≫ EllObj.yOneι specQ L).zero_total (EllObj.universalTatePoint specQ) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
    rw [pointsPullback_yOneι_comp_gen hL, hk, hpt_iso]
  have hord_tate : (tateNormalForm a b).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) L := by
    rw [← hpt_iso]
    refine EllipticCurveGeom.IsOfNaiveExactOrder.pointsPullback isoHom.isPullback
      isoHom.zero_total ?_
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W.toEllipticCurveGeomPointsMulEquiv.injective]
    simpa [orderOf_ofAdd_eq_addOrderOf] using hordP
  have hAB := algHomOfSpecQ_yOne_tate_universalA_B hL hW_tate_ell hord_tate (isoHom ≫ k) hk_comp
  have hbase_eq : (isoHom ≫ k).base = k.base := Category.id_comp k.base
  let φ := algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap
  have hφ_eq : algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L)
      (isoHom ≫ k).base (isoHom ≫ k).base_structureMap = φ :=
    algHomOfSpecQ_congr_base (y1RatCoordRing_algebraMap_eq L) _ _ hbase_eq
  have hφA : φ (y1RatUniversalA L) = a := by rw [← hφ_eq]; exact hAB.1
  have hφB : φ (y1RatUniversalB L) = b := by rw [← hφ_eq]; exact hAB.2
  have hφ_ell : (tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L))).IsElliptic := by
    rw [hφA, hφB]; exact hW_tate_ell
  rw [map_y1RatUniversalJ φ hφ_ell]
  have heq_W : tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L)) = C • W := by
    rw [hφA, hφB, ← hCW]
  rw [j_eq_of_eq heq_W, WeierstrassCurve.variableChange_j]

end RationalWeierstrass

/-! ### Section 2: Rational Tate Curve `(Tate(q^L), q)` and Degree-One Cusp Place -/

section RationalCuspConstruction

open MonObj

/-- The Tate parameter $q^L \in \mathbb{Q}(\!(q)\!)^\times$. -/
def ratTateParamPow (L : ℕ) : RatLaurentˣ :=
  (laurentSeriesParam ℚ) ^ L

@[simp]
theorem norm_ratTateParamPow (L : ℕ) :
    ‖(ratTateParamPow L : RatLaurent)‖ = (1 / 2 : ℝ) ^ L := by
  simp [ratTateParamPow, norm_laurentSeriesParam]

theorem norm_ratTateParamPow_lt_one {L : ℕ} [NeZero L] :
    ‖(ratTateParamPow L : RatLaurent)‖ < 1 := by
  rw [norm_ratTateParamPow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne L)

/-- The $\mathbb{Q}(\!(q)\!)$-rational point $P = q \in \mathbb{G}_m / q^L \mathbb{Z}$ on
$\mathrm{Tate}(q^L)$. -/
def ratTateCuspAffPoint (L : ℕ) [NeZero L] :
    (tateCurveAt (ratTateParamPow L) norm_ratTateParamPow_lt_one).toAffine.Point := by
  classical
  exact tateUniformizationHom (ratTateParamPow L) norm_ratTateParamPow_lt_one
    (.ofMul (laurentSeriesParam ℚ : RatLaurentˣ ⧸ Subgroup.zpowers (ratTateParamPow L)))

theorem addOrderOf_ratTateCuspAffPoint (L : ℕ) [NeZero L] :
    let _ := Classical.decEq RatLaurent
    addOrderOf (ratTateCuspAffPoint L) = L := by
  classical
  let q := laurentSeriesParam ℚ
  let qL := ratTateParamPow L
  let _ : CommGroup RatLaurentˣ := inferInstance
  let _ : CommGroup (RatLaurentˣ ⧸ Subgroup.zpowers qL) := QuotientGroup.Quotient.commGroup _
  let _ : AddCommGroup (Additive (RatLaurentˣ ⧸ Subgroup.zpowers qL)) := inferInstance
  let qbar : RatLaurentˣ ⧸ Subgroup.zpowers qL := (q : RatLaurentˣ ⧸ Subgroup.zpowers qL)
  have hord_qbar : orderOf qbar = L := by
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hpL ↦ ?_
    · change ((q ^ L : RatLaurentˣ) : RatLaurentˣ ⧸ Subgroup.zpowers qL) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers qL
    · intro hdiv
      set m := L / p with _hm_def
      have hmem : q ^ m ∈ Subgroup.zpowers qL := (QuotientGroup.eq_one_iff _).mp hdiv
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hnorm := congrArg (fun u : RatLaurentˣ ↦ ‖(u : RatLaurent)‖) ha
      simp only [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, norm_zpow, norm_pow,
        qL, norm_ratTateParamPow, q, norm_laurentSeriesParam] at hnorm
      have hexp : ((1 / 2 : ℝ) ^ (L : ℤ)) ^ a = (1 / 2 : ℝ) ^ (m : ℤ) := by
        simpa [zpow_natCast] using hnorm
      rw [← zpow_mul] at hexp
      have hlog : (L : ℤ) * a = (m : ℤ) := by
        have h2 : (2 : ℝ) ^ (-((L : ℤ) * a)) = (2 : ℝ) ^ (-(m : ℤ)) := by
          simpa [one_div, inv_zpow, zpow_neg] using hexp
        have hinj : -((L : ℤ) * a) = -(m : ℤ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).ne h2
          · exact (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt).ne' h2
        omega
      have hdvd : L ∣ m := Int.natCast_dvd_natCast.mp ⟨a, hlog.symm⟩
      have hpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) hpL) hp.pos
      have hlt : m < L := Nat.div_lt_self (NeZero.pos L) hp.one_lt
      exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)
  have hinj_add := tateUniformizationHom_injective qL (norm_ratTateParamPow_lt_one (L := L))
  have hadd := @addOrderOf_injective (Additive (RatLaurentˣ ⧸ Subgroup.zpowers qL)) _
    (tateCurveAt qL norm_ratTateParamPow_lt_one).toAffine.Point _
    (tateUniformizationHom qL norm_ratTateParamPow_lt_one) hinj_add (.ofMul qbar)
  exact hadd.trans (by simpa only [addOrderOf_ofMul_eq_orderOf] using hord_qbar)

/-- The $\mathbb{Q}$-algebra homomorphism `Y1RatCoordRing L →ₐ[ℚ] RatLaurent` classifying
$(\mathrm{Tate}(q^L), q)$. -/
def ratCuspCoordHom {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    Y1RatCoordRing L →ₐ[ℚ] RatLaurent := by
  classical
  let W := tateCurveAt (ratTateParamPow L) (norm_ratTateParamPow_lt_one (L := L))
  let P := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (ratTateCuspAffPoint L))
  have hord : W.toEllipticCurveGeom.IsOfNaiveExactOrder P L := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W.toEllipticCurveGeomPointsMulEquiv.injective]
    simpa [P, orderOf_ofAdd_eq_addOrderOf] using addOrderOf_ratTateCuspAffPoint L
  let k := (EllObj.existsUnique_hom_yOne (B := specQ) (N := L) (X := ellObjOfWeierstrassQ W)
    hL hord).choose
  exact algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) k.base k.base_structureMap

@[simp]
theorem ratCuspCoordHom_universalJ {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    ratCuspCoordHom hL (y1RatUniversalJ L) =
      (tateCurveAt (ratTateParamPow L) (norm_ratTateParamPow_lt_one (L := L))).j := by
  classical
  let W := tateCurveAt (ratTateParamPow L) (norm_ratTateParamPow_lt_one (L := L))
  let P := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (ratTateCuspAffPoint L))
  have hord : W.toEllipticCurveGeom.IsOfNaiveExactOrder P L := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W.toEllipticCurveGeomPointsMulEquiv.injective]
    simpa [P, orderOf_ofAdd_eq_addOrderOf] using addOrderOf_ratTateCuspAffPoint L
  exact algHomOfSpecQ_yOne_field_universalJ hL W (ratTateCuspAffPoint L)
    (addOrderOf_ratTateCuspAffPoint L)
    (EllObj.existsUnique_hom_yOne (B := specQ) (N := L) (X := ellObjOfWeierstrassQ W)
      hL hord).choose
    (EllObj.existsUnique_hom_yOne (B := specQ) (N := L) (X := ellObjOfWeierstrassQ W)
      hL hord).choose_spec.1

theorem norm_ratCuspCoordHom_universalJ {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    ‖ratCuspCoordHom hL (y1RatUniversalJ L)‖ = (2 : ℝ) ^ L := by
  rw [ratCuspCoordHom_universalJ hL, norm_tateCurveAt_j, norm_ratTateParamPow]
  simp [inv_pow]

end RationalCuspConstruction

section RationalCuspPlaceProof

private theorem norm_algebraMap_ratLaurent (q : ℚ) (hq : q ≠ 0) :
    ‖algebraMap ℚ RatLaurent q‖ = 1 := by
  rw [WithAbs.norm_eq_apply_ofAbs, ofAbs_algebraMap_ratLaurent]
  have hne : (HahnSeries.C q : ℚ⸨X⸩) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) h0
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc
    exact hq (by simpa using hc)
  rw [laurentSeriesAbs_apply_of_ne_zero hne, HahnSeries.order_C, neg_zero, zpow_zero]

private theorem norm_algebraMap_ratLaurent_le_one (q : ℚ) :
    ‖algebraMap ℚ RatLaurent q‖ ≤ 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [norm_algebraMap_ratLaurent q hq]

private theorem aeval_ne_zero_of_one_lt_norm {y : RatLaurent} (hy : 1 < ‖y‖)
    {P : Polynomial ℚ} (hP : P ≠ 0) : Polynomial.aeval y P ≠ 0 := by
  set d := P.natDegree with hd_def
  have hlead_ne : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlead_norm : ‖algebraMap ℚ RatLaurent (P.coeff d) * y ^ d‖ = ‖y‖ ^ d := by
    rw [norm_mul, norm_pow, norm_algebraMap_ratLaurent _ hlead_ne, one_mul]
  have hsum_eq : Polynomial.aeval y P =
      (∑ k ∈ Finset.range d, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k) +
        algebraMap ℚ RatLaurent (P.coeff d) * y ^ d := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
    simp [hd_def, Algebra.smul_def]
  have hlt : ‖∑ k ∈ Finset.range d, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ < ‖y‖ ^ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · simp [hd0]
    · have hle : ∀ k ∈ Finset.range d,
          ‖algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ ≤ ‖y‖ ^ (d - 1) := fun k hk ↦ by
        rw [norm_mul, norm_pow]
        have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
        calc ‖algebraMap ℚ RatLaurent (P.coeff k)‖ * ‖y‖ ^ k
            ≤ 1 * ‖y‖ ^ k := by gcongr; exact norm_algebraMap_ratLaurent_le_one _
          _ = ‖y‖ ^ k := one_mul _
          _ ≤ ‖y‖ ^ (d - 1) := pow_le_pow_right₀ hy.le hk'
      have hult : ‖∑ k ∈ Finset.range d, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ ≤
          ‖y‖ ^ (d - 1) := by
        have hsum_le : ∀ s : Finset ℕ, (∀ k ∈ s,
            ‖algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ ≤ ‖y‖ ^ (d - 1)) →
            ‖∑ k ∈ s, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ ≤ ‖y‖ ^ (d - 1) := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | insert a t ha ih =>
            intro hmem
            rw [Finset.sum_insert ha]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (hmem a (Finset.mem_insert_self a t))
                (ih fun k hk ↦ hmem k (Finset.mem_insert_of_mem hk)))
        exact hsum_le (Finset.range d) hle
      exact hult.trans_lt (pow_lt_pow_right₀ hy (by omega))
  rw [hsum_eq]
  intro h0
  have heq : ‖algebraMap ℚ RatLaurent (P.coeff d) * y ^ d‖ =
      ‖∑ k ∈ Finset.range d, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k‖ := by
    have : algebraMap ℚ RatLaurent (P.coeff d) * y ^ d =
        -(∑ k ∈ Finset.range d, algebraMap ℚ RatLaurent (P.coeff k) * y ^ k) :=
      eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg]
  linarith [hlead_norm]

/-- `ratCuspCoordHom hL` is injective for $L \ge 5$, hence extends to a $\mathbb{Q}$-algebra
embedding of `Y1RatFunctionField L` into $\mathbb{Q}(\!(q)\!)$. -/
theorem ratCuspCoordHom_injective {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    Function.Injective (ratCuspCoordHom (L := L) (by omega)) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  have hF₀ := isFunctionField_y1RatFunctionField hL
  let φ := ratCuspCoordHom (L := L) (by omega)
  let j₀ : Y1RatFunctionField L := algebraMap (Y1RatCoordRing L) _ (y1RatUniversalJ L)
  have hy_gt : 1 < ‖φ (y1RatUniversalJ L)‖ := by
    rw [norm_ratCuspCoordHom_universalJ (by omega)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have htr : Transcendental ℚ j₀ := by
    intro halg
    obtain ⟨P, hP0, hPeval⟩ := halg
    have hP0_ring : Polynomial.aeval (y1RatUniversalJ L) P = 0 := by
      apply IsFractionRing.injective (Y1RatCoordRing L) (Y1RatFunctionField L)
      rw [map_zero, ← hPeval]
      exact (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom ℚ (Y1RatCoordRing L) (Y1RatFunctionField L))
        (y1RatUniversalJ L) P).symm
    have hkill := congrArg φ hP0_ring
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at hkill
    exact aeval_ne_zero_of_one_lt_norm hy_gt hP0 hkill
  let _ := ratFuncAlgebraOfTranscendental htr
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental htr
  have _ : FiniteDimensional (RatFunc ℚ) (Y1RatFunctionField L) :=
    isFunctionField_iff_functionField.mp hF₀
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  let xF : Y1RatFunctionField L := algebraMap (Y1RatCoordRing L) _ x
  have hxF0 : xF ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx0
  have hint : IsIntegral (RatFunc ℚ) xF := Algebra.IsIntegral.isIntegral xF
  let m := minpoly (RatFunc ℚ) xF
  have hm0 : m.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ m := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨Q, hQ⟩ := hX_dvd
    rcases (minpoly.irreducible hint).isUnit_or_isUnit hQ with hXu | hQu
    · exact Polynomial.not_isUnit_X hXu
    · have hroot : Polynomial.aeval xF m = 0 := minpoly.aeval _ _
      rw [hQ, map_mul, Polynomial.aeval_X] at hroot
      have hQ_ne : Polynomial.aeval xF Q ≠ 0 :=
        (hQu.map (Polynomial.aeval xF).toRingHom).ne_zero
      exact hxF0 ((mul_eq_zero.mp hroot).resolve_right hQ_ne)
  have hex_num (i : Fin (m.natDegree + 1)) : ∃ (p q : Polynomial ℚ), q ≠ 0 ∧
      m.coeff i.1 = algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hmi⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ)) (m.coeff i.1)
    change IsLocalization.mk' (RatFunc ℚ) p ⟨q, hq⟩ = m.coeff i.1 at hmi
    exact ⟨p, q, nonZeroDivisors.ne_zero hq, by rw [← hmi, IsFractionRing.mk'_eq_div]⟩
  choose p q hq0 hm_eq using hex_num
  let D : Polynomial ℚ := ∏ i : Fin (m.natDegree + 1), q i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq0 i
  let P : Fin (m.natDegree + 1) → Polynomial ℚ := fun i ↦
    p i * ∏ j ∈ Finset.univ.erase i, q j
  have hP_eq (i : Fin (m.natDegree + 1)) :
      algebraMap (Polynomial ℚ) (RatFunc ℚ) D * m.coeff i.1 =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (P i) := by
    have hqi_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hq0 i)
    have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    rw [hm_eq i, hD_split, map_mul]
    field_simp [hqi_ne]
    simp [P, map_mul, mul_comm]
  have hP0_ne : P ⟨0, Nat.zero_lt_succ _⟩ ≠ 0 := by
    intro h0
    have h1 := hP_eq ⟨0, Nat.zero_lt_succ _⟩
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) D * m.coeff 0 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P ⟨0, Nat.zero_lt_succ _⟩) at h1
    rw [h0, RingHom.map_zero] at h1
    rcases mul_eq_zero.mp h1 with hD' | hm'
    · exact hD0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hD')
    · exact hm0 hm'
  have hsum_F : ∑ i : Fin (m.natDegree + 1),
      Polynomial.aeval j₀ (P i) * xF ^ i.1 = 0 := by
    have hmul := congrArg (fun z : Y1RatFunctionField L ↦
      algebraMap (RatFunc ℚ) (Y1RatFunctionField L)
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) D) * z) (minpoly.aeval (RatFunc ℚ) xF)
    rw [mul_zero, Polynomial.aeval_eq_sum_range, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range] at hmul
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
    have haeval (Q : Polynomial ℚ) :
        algebraMap (RatFunc ℚ) (Y1RatFunctionField L) (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) =
          Polynomial.aeval j₀ Q := by
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        rw [RingHom.map_add, RingHom.map_add, map_add, ih₁, ih₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, RingHom.map_mul, RingHom.map_mul, map_mul,
          RingHom.map_pow, RingHom.map_pow, map_pow, RatFunc.algebraMap_X,
          algebraMap_ratFuncAlgebraOfTranscendental_X htr, Polynomial.aeval_C, Polynomial.aeval_X]
        congr 1
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ),
          ← IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) (Y1RatFunctionField L)]
    rw [← haeval (P i), ← hP_eq i, RingHom.map_mul, mul_assoc, Algebra.smul_def]
  have hsum_R : ∑ i : Fin (m.natDegree + 1),
      Polynomial.aeval (y1RatUniversalJ L) (P i) * x ^ i.1 = 0 := by
    apply IsFractionRing.injective (Y1RatCoordRing L) (Y1RatFunctionField L)
    rw [map_zero, map_sum, ← hsum_F]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]
    have h1 := Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom ℚ (Y1RatCoordRing L) (Y1RatFunctionField L))
      (y1RatUniversalJ L) (P i)
    exact congrArg (· * xF ^ i.1) h1.symm
  have hkill := congrArg φ hsum_R
  rw [map_zero, map_sum] at hkill
  have honly0 : ∑ i : Fin (m.natDegree + 1),
      φ (Polynomial.aeval (y1RatUniversalJ L) (P i) * x ^ i.1) =
      Polynomial.aeval (φ (y1RatUniversalJ L)) (P ⟨0, Nat.zero_lt_succ _⟩) := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
    · simp [Polynomial.aeval_algHom_apply]
    · intro i _ hi
      have hi_pos : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [map_mul, map_pow, hx, zero_pow hi_pos, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [honly0] at hkill
  exact aeval_ne_zero_of_one_lt_norm hy_gt hP0_ne hkill

/-- The $\mathbb{Q}$-algebra embedding `Y1RatFunctionField L →ₐ[ℚ] RatLaurent` induced by
$(\mathrm{Tate}(q^L), q)$. -/
def ratCuspFuncHom {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    Y1RatFunctionField L →ₐ[ℚ] RatLaurent :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  IsFractionRing.liftAlgHom (g := ratCuspCoordHom (L := L) (by omega))
    (ratCuspCoordHom_injective hL)

theorem ratCuspFuncHom_algebraMap {L : ℕ} (hL : 5 ≤ L) [NeZero L] (a : Y1RatCoordRing L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    ratCuspFuncHom hL (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a) =
      ratCuspCoordHom (L := L) (by omega) a :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  IsFractionRing.lift_algebraMap (K := Y1RatFunctionField L)
    (g := (ratCuspCoordHom (L := L) (by omega)).toRingHom)
    (ratCuspCoordHom_injective hL) a

/-- The valuation subring of `Y1RatFunctionField L` pulled back from
$\mathbb{Q}\llbracket q \rrbracket \subset \mathbb{Q}(\!(q)\!)$ along `ratCuspFuncHom hL`. -/
def ratCuspValSubring {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    ValuationSubring (Y1RatFunctionField L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  { toSubring :=
      { carrier := {x | ‖ratCuspFuncHom hL x‖ ≤ 1}
        zero_mem' := by
          change ‖(ratCuspFuncHom hL).toRingHom 0‖ ≤ 1
          rw [RingHom.map_zero]; simp
        one_mem' := by
          change ‖(ratCuspFuncHom hL).toRingHom 1‖ ≤ 1
          rw [RingHom.map_one]; simp
        add_mem' := fun {a b} ha hb ↦ by
          change ‖(ratCuspFuncHom hL).toRingHom (a + b)‖ ≤ 1
          rw [RingHom.map_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
        neg_mem' := fun {a} ha ↦ by
          change ‖(ratCuspFuncHom hL).toRingHom (-a)‖ ≤ 1
          rw [RingHom.map_neg, norm_neg]
          exact ha
        mul_mem' := fun {a b} ha hb ↦ by
          change ‖(ratCuspFuncHom hL).toRingHom (a * b)‖ ≤ 1
          rw [RingHom.map_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simpa using hb) }
    mem_or_inv_mem' := fun x ↦ by
      by_cases hx : ‖ratCuspFuncHom hL x‖ ≤ 1
      · exact Or.inl hx
      · right
        push Not at hx
        change ‖(ratCuspFuncHom hL).toRingHom x⁻¹‖ ≤ 1
        rw [map_inv₀, norm_inv]
        exact inv_le_one_of_one_le₀ hx.le }

private theorem ratCuspValSubring_hk {L : ℕ} (hL : 5 ≤ L) [NeZero L] (q : ℚ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    algebraMap ℚ (Y1RatFunctionField L) q ∈ ratCuspValSubring hL := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  change ‖ratCuspFuncHom hL (algebraMap ℚ (Y1RatFunctionField L) q)‖ ≤ 1
  rw [(ratCuspFuncHom hL).commutes q]
  exact norm_algebraMap_ratLaurent_le_one q

private theorem ratCuspValSubring_ne_top {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    ratCuspValSubring hL ≠ ⊤ := by
  intro _ htop
  have hmem : algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) (y1RatUniversalJ L) ∈
      ratCuspValSubring hL := htop.symm ▸ trivial
  change ‖ratCuspFuncHom hL (algebraMap (Y1RatCoordRing L) _ (y1RatUniversalJ L))‖ ≤ 1 at hmem
  rw [ratCuspFuncHom_algebraMap, norm_ratCuspCoordHom_universalJ (by omega)] at hmem
  have hgt : (1 : ℝ) < (2 : ℝ) ^ L := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-- **Degree-one $\mathbb{Q}$-rational cusp place on `Y1RatFunctionField L`**: the place of
`Y1RatFunctionField L / ℚ` attached to the valuation subring `ratCuspValSubring hL` coming from
$(\mathrm{Tate}(q^L), q)$ over $\mathbb{Q}(\!(q)\!)$. -/
def ratCuspPlace (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    Place ℚ (Y1RatFunctionField L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  Place.ofValuationSubring (isFunctionField_y1RatFunctionField hL)
    (ratCuspValSubring_hk hL) (ratCuspValSubring_ne_top hL)

theorem integers_ratCuspPlace {L : ℕ} [NeZero L] (hL : 5 ≤ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    (ratCuspPlace L hL).integers = ratCuspValSubring hL :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  Place.integers_ofValuationSubring (isFunctionField_y1RatFunctionField hL)
    (ratCuspValSubring_hk hL) (ratCuspValSubring_ne_top hL)

/-- **The rational cusp place `ratCuspPlace L hL` has degree `1` over $\mathbb{Q}$.** -/
theorem degree_ratCuspPlace (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    (ratCuspPlace L hL).degree = 1 := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  rw [Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
  intro f hf
  rw [integers_ratCuspPlace hL] at hf
  let g : ℚ⸨X⸩ := WithAbs.ofAbs (ratCuspFuncHom hL f)
  refine ⟨g.coeff 0, ?_⟩
  let h : Y1RatFunctionField L := f - algebraMap ℚ (Y1RatFunctionField L) (g.coeff 0)
  have hnorm_lt : ‖ratCuspFuncHom hL h‖ < 1 := by
    have hsub : WithAbs.ofAbs (ratCuspFuncHom hL h) = g - HahnSeries.C (g.coeff 0) := by
      have hmap : ratCuspFuncHom hL h =
          ratCuspFuncHom hL f - algebraMap ℚ RatLaurent (g.coeff 0) := by
        dsimp only [h]
        change (ratCuspFuncHom hL).toRingHom _ = _
        rw [RingHom.map_sub]
        exact congrArg (ratCuspFuncHom hL f - ·) ((ratCuspFuncHom hL).commutes (g.coeff 0))
      rw [hmap, WithAbs.ofAbs_sub, ofAbs_algebraMap_ratLaurent]
    rw [WithAbs.norm_eq_apply_ofAbs, hsub]
    by_cases h0 : g - HahnSeries.C (g.coeff 0) = 0
    · rw [h0, map_zero]; norm_num
    · rw [laurentSeriesAbs_apply_of_ne_zero h0]
      have hg_nonneg : ∀ m : ℤ, m < 0 → g.coeff m = 0 := fun m hm ↦ by
        by_contra hmc
        have hg0 : g ≠ 0 := fun h' ↦ hmc (by simp [h'])
        have hord_le : g.order ≤ m := HahnSeries.order_le_of_coeff_ne_zero hmc
        have hnorm_g : ‖ratCuspFuncHom hL f‖ = (2 : ℝ) ^ (-g.order) := by
          rw [WithAbs.norm_eq_apply_ofAbs]; exact laurentSeriesAbs_apply_of_ne_zero hg0
        have hle1 : (2 : ℝ) ^ (-g.order) ≤ 1 := hnorm_g ▸ hf
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (-g.order) := by
          have : (0 : ℤ) < -g.order := by omega
          simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) this
        linarith
      have hord_pos : (0 : ℤ) < (g - HahnSeries.C (g.coeff 0)).order := by
        set m := (g - HahnSeries.C (g.coeff 0)).order with hm_def
        by_contra hle; push Not at hle
        have hne_lead : (g - HahnSeries.C (g.coeff 0)).coeff m ≠ 0 := by
          rw [hm_def, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr h0
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single] at hne_lead
        rcases lt_or_eq_of_le hle with hlt | heq0
        · simp [hg_nonneg m hlt, hlt.ne] at hne_lead
        · simp [heq0] at hne_lead
      have : (2 : ℝ) ^ (-(g - HahnSeries.C (g.coeff 0)).order) < (2 : ℝ) ^ (0 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      simpa using this
  change (ratCuspPlace L hL).valuation h < 1
  by_cases hh0 : h = 0
  · rw [hh0, map_zero]; exact zero_lt_one
  · have hmem : h ∈ (ratCuspPlace L hL).integers := by
      rw [integers_ratCuspPlace hL]; exact hnorm_lt.le
    have hinv_not : h⁻¹ ∉ (ratCuspPlace L hL).integers := by
      rw [integers_ratCuspPlace hL]
      change ¬ ‖(ratCuspFuncHom hL).toRingHom h⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      have hpos : 0 < ‖(ratCuspFuncHom hL).toRingHom h‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff (ratCuspFuncHom hL).toRingHom
          (ratCuspFuncHom hL).toRingHom.injective).mpr hh0)
      exact not_le.mpr ((one_lt_inv₀ hpos).mpr hnorm_lt)
    have hle1 : (ratCuspPlace L hL).valuation h ≤ 1 :=
      (ratCuspPlace L hL).mem_integers_iff.mp hmem
    refine lt_of_le_of_ne hle1 fun heq1 ↦ hinv_not ?_
    rw [(ratCuspPlace L hL).mem_integers_iff, map_inv₀, heq1, inv_one]

end RationalCuspPlaceProof

end PaperLib.GaloisRepresentation.ModularNewform.RationalCuspPlace
