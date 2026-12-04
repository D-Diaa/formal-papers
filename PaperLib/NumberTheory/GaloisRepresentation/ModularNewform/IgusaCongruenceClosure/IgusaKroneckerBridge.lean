/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.PicardReductionInjective
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CanonicalSubgroupReduction
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DualIsogenyLift
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalTubeLifting
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveQuotient
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalCuspPlace
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeCorr
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ResidueValuationExtension
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.VeluQuotientSpan
import TauCeti.NumberTheory.LocalField.Henselian
/-! # Ordinary-Lift Hecke Root Reduction on `Y₁(L)`
Universal Tate coordinates, Hensel lifting, diamond Tate action, and ordinary-lift Hecke root
reduction (`L ≥ 5`, `ℓ ∤ L`), under standard Lean axioms. Refs: Shimura (1971), Katz–Mazur. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CongruenceSubgroup IsLocalRing Limits MonObj MonoidalCategory
  Opposite PaperLib.GaloisRepresentation.ModularNewform CanonicalSubgroupReduction
  CastelnuovoCorrespondence CorrSpanFunctoriality DualIsogenyLift FormalTubeLifting
  HeckeCorrRepresentation ModularCurveAffine ModularCurveComparison ModularCurveCover
  ModularCurveHecke ModularCurveIsogeny ModularCurveLevel ModularCurveModel ModularCurveQuotient
  ModularCurveReduction ModularCurveSpan ModularCurveVelu ModularFiberIntegrality
  ModularInfinityChart ModularInfinitySmooth ModularJLine ModularProperModel ModularRigidifier
  RationalBaseModel RationalCuspPlace RationalHeckeBase RationalHeckeCorr RationalHeckeModel
  SimCurveBase SimCurveField TateFieldPoints TateTubeSpecialization VeluQuotientSpan TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Isogeny ValuativeRel WeierstrassCurve PointedWeierstrassCurve
open scoped IntermediateField NumberField Polynomial TensorProduct ValuativeRel WeierstrassCurve
namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
section ModEllCharpoly
private lemma specMap_isoSpec_inv_appTop {X : Scheme.{0}} [IsAffine X] {R : Type} [CommRing R] (f :
  Γ(X, ⊤) →+* R) (x : Γ(X, ⊤)) : (Scheme.ΓSpecIso (.of R)).hom.hom ((Spec.map (CommRingCat.ofHom f)
  ≫ X.isoSpec.inv).appTop.hom x) = f x := by
  have hiso : X.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom = 𝟙 Γ(X, ⊤) := by
    rw [← Scheme.toSpecΓ_appTop X, ← Scheme.Hom.comp_appTop]
    exact (congrArg Scheme.Hom.appTop X.isoSpec.hom_inv_id).trans Scheme.Hom.id_appTop
  have hcomp : X.isoSpec.inv.appTop ≫ (Spec.map (CommRingCat.ofHom f)).appTop ≫
      (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom f := by
    rw [Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f), ← Category.assoc]
    change (X.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom) ≫ _ = _
    rw [hiso, Category.id_comp]
  rw [Scheme.Hom.comp_appTop]; exact congrArg (fun g : Γ(X, ⊤) ⟶ .of R ↦ g.hom x) hcomp
private lemma tateZeroPoint_symm_eq_affineSection {K : Type} [Field K] [DecidableEq K] {a b : K}
  [(tateNormalForm a b).IsElliptic] : (tateNormalForm a b).toEllipticCurveGeomPointsMulEquiv.symm
  (Multiplicative.ofAdd (tateZeroPoint (a := a) (b := b))) = affineSection (tateNormalForm a b)
  (equation_tateNormalForm_zero a b) :=
  (tateNormalForm a b).toEllipticCurveGeomPointsMulEquiv.injective <|
    Multiplicative.toAdd.injective <| by
      rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, tateZeroPoint_eq]
      exact (toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateNormalForm a b) _).symm
private lemma y1CoordA_and_B_eq_yOneTate (k : Type) [Field k] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLk : IsUnit (L : k)) [IsDomain (Y1Ring k L)] :
    y1CoordA k L h4 = yOneTateA k L ∧ y1CoordB k L h4 = yOneTateB k L := by classical
  let f := IsScalarTower.toAlgHom k (Y1Ring k L) (Y1Field k L); have hf_inj :=
    IsFractionRing.injective (Y1Ring k L) (Y1Field k L)
  have _ := EllObj.isAffine_yOne_base (Spec (.of k)) L (natCast_residueField_ne_zero_of_isUnit hLk)
  let kHom := yOneEllHomOfAlgHom hLk f
  have hbase (x : Y1Ring k L) := (yOneEllHomOfAlgHom_base hLk f ▸ specMap_isoSpec_inv_appTop
    f.toRingHom x : (Scheme.ΓSpecIso (.of (Y1Field k L))).hom.hom (kHom.base.appTop.hom x) = f x)
  have hAB := appTop_y1Coord_of_hom_tateNormalForm (R := k) (A := Y1Field k L) (a := f (yOneTateA
    k L)) (b := f (yOneTateB k L)) L h4 kHom ((yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hLk
    f).trans <| Over.OverMorphism.ext ((congrArg Over.Hom.left (tateZeroPoint_symm_eq_affineSection
    (a := f (yOneTateA k L)) (b := f (yOneTateB k L)))).trans (affineSection_left _ _)))
  exact ⟨hf_inj ((hbase _).symm.trans hAB.1), hf_inj ((hbase _).symm.trans hAB.2)⟩
private lemma yOneTateA_and_B_rat_eq_y1RatUniversal (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    yOneTateA ℚ L = y1RatUniversalA L ∧ yOneTateB ℚ L = y1RatUniversalB L := by classical
  let _ := isDomain_y1RatCoordRing hL
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let f := IsScalarTower.toAlgHom ℚ (Y1RatCoordRing L) (Y1RatFunctionField L); let kHom :=
    yOneEllHomOfAlgHom hLQ f; have hf_inj : Function.Injective f := IsFractionRing.injective _ _
  have hord := (EllObj.isOfNaiveExactOrder_yOnePoint (B := specQ) (N := L)).pointsPullback
    kHom.isPullback kHom.zero_total; rw [yOneEllHomOfAlgHom_pointsPullback_yOnePoint (by omega) hLQ
    f, tateZeroPoint_symm_eq_affineSection] at hord
  have hAB := algHomOfSpecQ_yOne_tate_universalA_B (L := L) (by omega) (h := (inferInstance :
    (yOneCurveOfAlgHom f).IsElliptic)) hord kHom ((yOneEllHomOfAlgHom_pointsPullback_universalTate
    hLQ f).trans tateZeroPoint_symm_eq_affineSection)
  rw [show algHomOfSpecQ (y1RatCoordRing_algebraMap_eq L) kHom.base kHom.base_structureMap = f from
    AlgHom.ext fun x ↦ by rw [algHomOfSpecQ_apply, yOneEllHomOfAlgHom_base hLQ f]
                          exact specMap_isoSpec_inv_appTop f.toRingHom x] at hAB
  exact ⟨hf_inj hAB.1.symm, hf_inj hAB.2.symm⟩
/-- Equates `y1CoordA ℚ L`, `y1CoordB ℚ L` with `y1RatUniversalA L`, `y1RatUniversalB L`. -/
public theorem y1RatUniversalA_and_B_eq_y1Coord (L : ℕ) [NeZero L] (hL : 5 ≤ L) (h4 : 4 ≤ L) :
    y1CoordA ℚ L h4 = y1RatUniversalA L ∧ y1CoordB ℚ L h4 = y1RatUniversalB L :=
  let _ := isDomain_y1RatCoordRing hL
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  ⟨(y1CoordA_and_B_eq_yOneTate ℚ L h4 hLQ).1.trans (yOneTateA_and_B_rat_eq_y1RatUniversal L hL).1,
    (y1CoordA_and_B_eq_yOneTate ℚ L h4 hLQ).2.trans (yOneTateA_and_B_rat_eq_y1RatUniversal L hL).2⟩
private lemma pointCast_mapAlong_eq {F K : Type*} [Field F] [Field K] [DecidableEq F]
    [DecidableEq K] {W₁ W₂ : WeierstrassCurve F} (e : W₁ = W₂) (f : F →+* K)
    (P : W₁.toAffine.Point) : (pointCast e P).mapAlong f f.injective = pointCast
      (congrArg (fun W ↦ W.map f) e) (P.mapAlong f f.injective) := by subst e; rfl
private lemma pointCast_zero {F : Type*} [Field F] [DecidableEq F] {U₁ U₂ : WeierstrassCurve F}
    (e : U₁ = U₂) : pointCast e (0 : U₁.toAffine.Point) = 0 := by subst e; rfl
private lemma pointCast_some_eq {F : Type*} [Field F] [DecidableEq F] {U₁ U₂ : WeierstrassCurve F}
    (e : U₁ = U₂) {u v : F} (h1 : U₁.toAffine.Nonsingular u v) (h2 : U₂.toAffine.Nonsingular u v) :
    Affine.Point.some u v h2 = pointCast e (Affine.Point.some u v h1) := by subst e; rfl
private lemma pointCast_tateZeroPoint_doubleMap {E K Ω : Type*} [Field E] [Field K] [Field Ω]
  [Algebra E K] [DecidableEq Ω] {a b : E} [(tateNormalForm a b).IsElliptic] (φ : K →+* Ω) {V :
  WeierstrassCurve Ω} (hV : ((tateNormalForm a b)⁄K).map φ = V) (hns : V.toAffine.Nonsingular 0 0) :
  Affine.Point.some 0 0 hns = pointCast hV (((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap
  E K) (algebraMap E K).injective).mapAlong φ φ.injective) := by classical
  subst hV; rw [pointCast_refl, tateZeroPoint_eq, Affine.Point.mapAlong_some]
  exact ((Affine.Point.mapAlong_some (W := (tateNormalForm a b)⁄K) φ φ.injective _).trans
    (by simp only [map_zero])).symm
private lemma tateNormalFormCoeffs_velu_congr {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} [W.IsElliptic] {Φ₁ Φ₂ : AddSubgroup (W.toAffine⁄F).toAffine.Point}
    [Finite Φ₁] [Finite Φ₂] (hΦ : Φ₁ = Φ₂) (P : W.toAffine.Point) :
    tateNormalFormCoeffs ⟨Affine.veluCurve W.toAffine Φ₁, (Affine.veluIsogeny W.toAffine
      Φ₁).toPointHom P⟩ = tateNormalFormCoeffs ⟨Affine.veluCurve W.toAffine Φ₂,
      (Affine.veluIsogeny W.toAffine Φ₂).toPointHom P⟩ := by subst hΦ; rfl
private lemma finite_zmultiples_of_addOrderOf {G : Type*} [AddGroup G] {g : G} {n : ℕ}
    (hn : 2 ≤ n) (hord : addOrderOf g = n) : Finite (AddSubgroup.zmultiples g) :=
  Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord]; omega)
private lemma finite_map_equivBaseChangeSelf {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} {C : AddSubgroup W.toAffine.Point} (_ : Finite C) :
    Finite (C.map (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom) :=
  Finite.of_surjective (fun x : C ↦ (⟨_, ⟨x.1, x.2, rfl⟩⟩ : _)) fun y ↦
    let ⟨x, hx, hxy⟩ := y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩
private lemma tateNormalFormCoeffs_of_variableChange {F : Type*} [Field F] [DecidableEq F]
    {V : WeierstrassCurve F} {Q : V.toAffine.Point} (C : VariableChange F)
    {a' b' : F} [(tateNormalForm a' b').IsElliptic] (hC : C • V = tateNormalForm a' b')
    (hQ : pointCast hC ((Affine.Point.addEquivVariableChange V C).symm Q) =
      tateZeroPoint (a := a') (b := b')) : tateNormalFormCoeffs ⟨V, Q⟩ = (a', b') := by
  have hb' := (isUnit_of_isUnit_tateNormalForm_Δ (tateNormalForm a' b').isUnit_Δ).ne_zero
  rw [← tateNormalFormCoeffs_smul C ⟨V, Q⟩, show C • (⟨V, Q⟩ : PointedWeierstrassCurve F) =
    PointedWeierstrassCurve.tateNormalForm a' hb' by
      rw [tateNormalForm_def]; refine PointedWeierstrassCurve.ext_cast hC ?_
      rw [← cast_point_eq_pointCast, Affine.Point.coe_addEquivVariableChange_symm] at hQ
      exact hQ.trans (by rw [tateZeroPoint_eq]), tateNormalFormCoeffs_tateNormalForm]
private lemma veluImage_mapAlong_direct {F E : Type} [Field F] [Field E] [DecidableEq F]
  [DecidableEq E] (φ : F →+* E) (W : WeierstrassCurve F) (Φ : AddSubgroup
  (W.toAffine⁄F).toAffine.Point) [Fintype Φ] (Φ' : AddSubgroup ((W.map
  φ).toAffine⁄E).toAffine.Point) [Fintype Φ'] (hΦ' : Φ' = Φ.map ((Affine.Point.equivBaseChangeSelf
  (W.map φ).toAffine).toAddMonoidHom.comp ((pointMapAlongAddHom W φ).comp
  (Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom))) (R : W.toAffine.Point) : φ
  (veluImageX W.toAffine Φ R) = veluImageX (W.map φ).toAffine Φ' (R.mapAlong φ φ.injective) ∧ φ
  (veluImageY W.toAffine Φ R) = veluImageY (W.map φ).toAffine Φ' (R.mapAlong φ φ.injective) := by
  have hxy_b {K : Type} [Field K] [DecidableEq K] (V : WeierstrassCurve K) (T) :
      ((Affine.Point.equivBaseChangeSelf V.toAffine).symm T).xCoord = T.xCoord ∧
      ((Affine.Point.equivBaseChangeSelf V.toAffine).symm T).yCoord = T.yCoord := by
    rcases (Affine.Point.equivBaseChangeSelf V.toAffine).surjective T with ⟨P, rfl⟩
    rw [AddEquiv.symm_apply_apply]; cases P <;> simp
  let fwd := (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine).toAddMonoidHom.comp
    ((pointMapAlongAddHom W φ).comp (Affine.Point.equivBaseChangeSelf
      W.toAffine).symm.toAddMonoidHom)
  let eΦ : Φ ≃ Φ' := Equiv.ofBijective (fun T ↦ ⟨fwd T.1, hΦ'.symm ▸ ⟨T.1, T.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (((Affine.Point.equivBaseChangeSelf _).injective.comp
      ((pointMapAlongAddHom_injective W φ).comp
        (Affine.Point.equivBaseChangeSelf _).symm.injective)) (Subtype.mk.inj h)),
      fun ⟨_, hU⟩ ↦ by rw [hΦ'] at hU; rcases hU with ⟨T, hT, rfl⟩; exact ⟨⟨T, hT⟩, rfl⟩⟩
  have hsymm (T : Φ) : (Affine.Point.equivBaseChangeSelf (W.map φ).toAffine).symm (eΦ T).1 =
      ((Affine.Point.equivBaseChangeSelf W.toAffine).symm T.1).mapAlong φ φ.injective :=
    (AddEquiv.symm_apply_apply _ _).trans (pointMapAlongAddHom_apply W φ _)
  refine ⟨?_, ?_⟩ <;> [rw [veluImageX_eq_sum, veluImageX_eq_sum, map_sum, ← Equiv.sum_comp eΦ];
    rw [veluImageY_eq_sum, veluImageY_eq_sum, map_sum, ← Equiv.sum_comp eΦ]] <;>
    exact Finset.sum_congr rfl fun T _ ↦ by
      rw [map_sub, hsymm, ← Affine.Point.mapAlong_add φ φ.injective]
      first | rw [Affine.Point.xCoord_mapAlong, ← (hxy_b (W.map φ) _).1, hsymm,
                Affine.Point.xCoord_mapAlong, (hxy_b W _).1]
            | rw [yCoord_mapAlong, ← (hxy_b (W.map φ) _).2, hsymm, yCoord_mapAlong, (hxy_b W _).2]
private lemma pointed_tateNormalForm_smul_pt {F : Type*} [Field F] [DecidableEq F] {V :
  WeierstrassCurve F} {P : V.toAffine.Point} {C : VariableChange F} {a b : F} [(tateNormalForm a
  b).IsElliptic] {hns : (tateNormalForm a b).toAffine.Nonsingular 0 0} (hCX : C • (⟨V, P⟩ :
  PointedWeierstrassCurve F) = ⟨tateNormalForm a b, .some 0 0 hns⟩) (hC : C • V = tateNormalForm a
  b) : pointCast hC ((Affine.Point.addEquivVariableChange V C).symm P) = tateZeroPoint (a := a) (b
  := b) := by
  have hpt := (show ∀ {X₁ X₂ : PointedWeierstrassCurve F} (h : X₁ = X₂), Equiv.cast (congrArg
    (fun W : WeierstrassCurve F ↦ W.toAffine.Point) (congrArg curve h))
    X₁.point = X₂.point from by rintro _ _ rfl; rfl) hCX
  rw [Equiv.cast_apply, cast_point_eq_pointCast hC] at hpt
  rw [Affine.Point.coe_addEquivVariableChange_symm]; exact hpt.trans tateZeroPoint_eq.symm
private lemma tateNormalFormCoeffs_map_eq {F E : Type} [Field F] [Field E] [DecidableEq F]
    (φ : F →+* E) (V : WeierstrassCurve F) [V.IsElliptic] (P : V.toAffine.Point)
    (h2 : 2 • P ≠ 0) (h3 : 3 • P ≠ 0) : tateNormalFormCoeffs ⟨V.map φ, P.mapAlong φ φ.injective⟩ =
      (φ (tateNormalFormCoeffs ⟨V, P⟩).1, φ (tateNormalFormCoeffs ⟨V, P⟩).2) := by classical
  obtain ⟨_, C, hCX, -⟩ := existsUnique_smul_eq_tateNormalForm
    (⟨V, P⟩ : PointedWeierstrassCurve F) h2 h3
  set a := (⟨V, P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.1
  rw [tateNormalForm_def] at hCX
  set b := (⟨V, P⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs.2
  have hC : C • V = tateNormalForm a b := congrArg curve hCX
  have _ : (tateNormalForm a b).IsElliptic := hC ▸ inferInstance
  have hC_map : C.map φ • V.map φ = tateNormalForm (φ a) (φ b) := by rw [map_variableChange, hC,
    map_tateNormalForm]
  have _ : (tateNormalForm (φ a) (φ b)).IsElliptic := hC_map ▸ inferInstance
  refine tateNormalFormCoeffs_of_variableChange (C.map φ) hC_map ?_
  have h1 := Hom.pointMap_map (Hom.ofIsogeny (variableChangeIsogeny C hC)) φ P
  rw [Hom.ofIsogeny_map, variableChangeIsogeny_map, pointMap_variableChangeIsogeny,
    pointMap_variableChangeIsogeny] at h1
  have h2 := congrArg (pointCast (map_tateNormalForm a b φ)) h1; rw [pointCast_trans] at h2
  refine h2.trans ?_; rw [pointed_tateNormalForm_smul_pt hCX hC, tateZeroPoint_eq,
    Affine.Point.mapAlong_some, tateZeroPoint_eq]; simp only [map_zero]
  exact (pointCast_some_eq (map_tateNormalForm a b φ) _ _).symm
private theorem veluTate_map_a_b_eq_velu {E K Ω : Type*} [Field E] [Field K] [Field Ω] [Algebra E K]
  [DecidableEq E] [DecidableEq K] [DecidableEq Ω] [IsSepClosed Ω] {a b a' b' : E}
  [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic] (ψ : Isogeny (tateNormalForm
  a b).toAffine (tateNormalForm a' b').toAffine) (hψ_pt : (Hom.ofIsogeny ψ).pointMap (tateZeroPoint
  (a := a) (b := b)) = tateZeroPoint) (Q_sim : ((tateNormalForm a b)⁄K).toAffine.Point) [Finite
  (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf ((tateNormalForm a b)⁄K).toAffine
  Q_sim))] (veluChange : VariableChange K) (hCK : veluChange • Affine.veluCurve ((tateNormalForm a
  b)⁄K).toAffine (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf _ Q_sim)) =
  (tateNormalForm a' b')⁄K) (hψ_mapK : ψ.map (algebraMap E K) = (variableChangeIsogeny veluChange
  hCK).comp (Affine.veluIsogeny ((tateNormalForm a b)⁄K).toAffine (AddSubgroup.zmultiples
  (Affine.Point.equivBaseChangeSelf _ Q_sim)))) (φ : K →+* Ω) (W_Ω : WeierstrassCurve Ω)
  [W_Ω.IsElliptic] (hW : ((tateNormalForm a b)⁄K).map φ = W_Ω) (P_Ω : W_Ω.toAffine.Point) (hP : P_Ω
  = pointCast hW (((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E K) (algebraMap E
  K).injective).mapAlong φ φ.injective)) (Q_Ω : W_Ω.toAffine.Point) (hQ : Q_Ω = pointCast hW
  (Q_sim.mapAlong φ φ.injective)) [Finite (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
  W_Ω.toAffine Q_Ω))] : let Φ_Ω := AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
  W_Ω.toAffine Q_Ω); tateNormalFormCoeffs ⟨Affine.veluCurve W_Ω.toAffine Φ_Ω, (Affine.veluIsogeny
  W_Ω.toAffine Φ_Ω).toPointHom P_Ω⟩ = (φ (algebraMap E K a'), φ (algebraMap E K b')) := by
  intro Φ_Ω; let W_E := tateNormalForm a b
  let Φ_sim := AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim)
  have hmap_ab : ((tateNormalForm a' b')⁄K).map φ =
      tateNormalForm (φ (algebraMap E K a')) (φ (algebraMap E K b')) := by
    rw [WeierstrassCurve.baseChange, map_tateNormalForm, map_tateNormalForm]
  have _ : (tateNormalForm (φ (algebraMap E K a')) (φ (algebraMap E K b'))).IsElliptic :=
    hmap_ab ▸ inferInstance; subst hW hP hQ; simp only [pointCast_refl]
  have hΦ_eq : mapSubgroup (W_E⁄K) φ Φ_sim = Φ_Ω := by
    dsimp only [Φ_Ω]; rw [pointCast_refl]; exact mapSubgroup_zmultiples (W_E⁄K) φ Q_sim
  refine (tateNormalFormCoeffs_velu_congr hΦ_eq.symm _).trans ?_
  have hV := veluCurve_map (W_E⁄K) φ Φ_sim; refine tateNormalFormCoeffs_of_variableChange
    (veluChange.map φ) (by rw [← hV, map_variableChange, hCK, hmap_ab]) ?_
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
  have h1 := Hom.pointMap_map (Hom.ofIsogeny ψ) (algebraMap E K) tateZeroPoint; rw [hψ_pt,
    Hom.ofIsogeny_map] at h1
  have h2 := Hom.pointMap_map (Hom.ofIsogeny (ψ.map (algebraMap E K))) φ
    ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E K) (algebraMap E K).injective)
  rw [h1, Hom.ofIsogeny_map, hψ_mapK] at h2
  have hC1 : veluChange.map φ • (Affine.veluCurve (W_E⁄K).toAffine Φ_sim).map φ =
      ((tateNormalForm a' b')⁄K).map φ := by rw [map_variableChange, hCK]
  have hmap_comp : ((variableChangeIsogeny veluChange hCK).comp (Affine.veluIsogeny
      (W_E⁄K).toAffine Φ_sim)).map φ = (variableChangeIsogeny (veluChange.map φ) (hV ▸ hC1)).comp
      (Affine.veluIsogeny ((W_E⁄K).map φ).toAffine (mapSubgroup (W_E⁄K) φ Φ_sim)) := by
    rw [Isogeny.comp_map, variableChangeIsogeny_map veluChange hCK φ,
      ← veluIsogeny_map (W_E⁄K) φ Φ_sim, ← comp_assoc, variableChangeIsogeny_comp]
    congr 1; exact (variableChangeIsogeny_inj _ _ _ _).mpr (_root_.mul_one _).symm
  change (Hom.ofIsogeny (((variableChangeIsogeny veluChange hCK).comp
      (Affine.veluIsogeny (W_E⁄K).toAffine Φ_sim)).map φ)).pointMap _ = _ at h2
  rw [hmap_comp, ← Hom.ofIsogeny_comp_ofIsogeny] at h2
  have h2' := (Hom.comp_pointMap (Hom.ofIsogeny (variableChangeIsogeny (veluChange.map φ)
    (hV ▸ hC1))) (Hom.ofIsogeny (Affine.veluIsogeny ((W_E⁄K).map φ).toAffine
      (mapSubgroup (W_E⁄K) φ Φ_sim))) _).symm.trans h2; rw [pointMap_variableChangeIsogeny] at h2'
  exact ((pointCast_trans _ _ _).symm.trans (congrArg (pointCast hmap_ab) h2')).trans
    ((pointCast_tateZeroPoint_doubleMap φ hmap_ab _).symm.trans tateZeroPoint_eq.symm)
private lemma addSubgroup_eq_of_le_of_natCard_eq {G : Type*} [AddGroup G] {A B : AddSubgroup G} (hle
  : A ≤ B) (hB : Finite B) (hcard : Nat.card A = Nat.card B) : A = B := by
  let _ := hB; have _ : Finite A := Finite.of_injective (fun x : A ↦ (⟨x.1, hle x.2⟩ : B))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h); let _ := Fintype.ofFinite A; let _ :=
    Fintype.ofFinite B; have hbij := (Fintype.bijective_iff_injective_and_card (fun x : A ↦
      (⟨x.1, hle x.2⟩ : B))).mpr ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h), by
        simpa [Nat.card_eq_fintype_card] using hcard⟩
  exact le_antisymm hle fun x hx ↦ let ⟨⟨_, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩; (Subtype.mk.inj hyx) ▸ hy
private lemma normal_algHom_fieldRange_eq {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F
  E] [Algebra F Ω] [hN : Normal F E] (f g : E →ₐ[F] Ω) : f.fieldRange = g.fieldRange := by
  have hle (f₁ f₂ : E →ₐ[F] Ω) : f₁.fieldRange ≤ f₂.fieldRange := fun y ⟨x, hx⟩ ↦ by
    subst hx; have hroot : (((minpoly F x).map (algebraMap F E)).map f₂.toRingHom).IsRoot
        (f₁ x) := by rw [Polynomial.map_map, show f₂.toRingHom.comp (algebraMap F E) = algebraMap
      F Ω from AlgHom.comp_algebraMap f₂, Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hmap := congrArg (Polynomial.map f₂.toRingHom) ((hN.splits x).eq_prod_roots_of_monic
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map (algebraMap F E)))
    rw [Polynomial.map_multiset_prod] at hmap; rw [hmap, Polynomial.IsRoot,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
    obtain ⟨_, hq, hq0⟩ := hroot; obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp; simp only [Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hq0; exact ⟨r, hq0.symm⟩
  exact le_antisymm (hle f g) (hle g f)
private lemma exists_ringHom_extend_of_finite {H K Ω : Type*} [Field H] [Field K] [Field Ω]
    [Algebra H K] [FiniteDimensional H K] [IsAlgClosed Ω] (σ : H →+* Ω) :
    ∃ β : K →+* Ω, ∀ x : H, β (algebraMap H K x) = σ x :=
  let _ := σ.toAlgebra; have _ := Algebra.IsAlgebraic.of_finite H K
  ⟨(IsAlgClosed.lift : K →ₐ[H] Ω).toRingHom, (IsAlgClosed.lift : K →ₐ[H] Ω).commutes⟩
private theorem not_countable_padicInt (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : ¬ Countable ℤ_[ℓ] := by
  have hperf : Perfect (Set.univ : Set ℤ_[ℓ]) := ⟨isClosed_univ, fun x _ ↦ by
    rw [accPt_iff_nhds]; intro U hU; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.out.one_lt : (1 : ℝ) < ℓ))
    refine ⟨x + (ℓ : ℤ_[ℓ]) ^ n, ⟨hball (by rw [Metric.mem_ball, dist_eq_norm,
      add_sub_cancel_left, norm_pow, PadicInt.norm_p]; simpa only [inv_pow] using hn), trivial⟩,
      fun h ↦ pow_ne_zero n (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
        (show ((ℓ : ℤ_[ℓ]) ^ n : ℤ_[ℓ]) = 0 by simpa using congrArg (· - x) h)⟩⟩
  obtain ⟨_, -, -, hinj⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty; intro _
  have _ := Function.Injective.countable hinj
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool); obtain ⟨n, hn⟩ := he fun m ↦ !(e m m)
  have hnn := congrFun hn n; cases h : e n n <;> simp [h] at hnn
private theorem exists_transcendental_lift_localField (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (K_loc : Type)
  [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc]
  [Algebra ℚ_[ℓ] K_loc] [ValuativeExtension ℚ_[ℓ] K_loc] [CharZero K_loc] (c₀ : 𝒪[K_loc]) : ∃ c :
  𝒪[K_loc], residue 𝒪[K_loc] c = residue 𝒪[K_loc] c₀ ∧ Transcendental ℚ (c : K_loc) := by
  classical
  have _ : Countable ℚ[X] := Function.Injective.countable
    (f := fun p : ℚ[X] ↦ List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1) fun p q hpq ↦ by
      have hlen : p.natDegree + 1 = q.natDegree + 1 := by simpa using congrArg List.length hpq
      ext i; by_cases hi : i < p.natDegree + 1
      · simpa only [List.getElem?_ofFn, hi, ↓reduceDIte, hlen ▸ hi, Option.some.injEq] using
          congrArg (fun l : List ℚ ↦ l[i]?) hpq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have halg_count : {x : K_loc | IsAlgebraic ℚ x}.Countable := (Set.countable_iUnion
    (t := fun p : {p : ℚ[X] // p ≠ 0} ↦ {x : K_loc | Polynomial.aeval x p.1 = 0}) fun p ↦
      ((p.1.map (algebraMap ℚ K_loc)).roots.toFinset.finite_toSet.countable).mono fun x hx ↦ by
        rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.map_ne_zero p.2), Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]).mono
      fun x ⟨p, hp0, hpx⟩ ↦ Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpx⟩
  let ιZ : ℤ_[ℓ] →+* 𝒪[K_loc] := (algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc]).comp
    (Padic.integerRingEquiv ℓ).symm.toRingHom
  have hιZ_inj : Function.Injective ιZ := fun x y hxy ↦ by
    have hcoe (z : ℤ_[ℓ]) : (ιZ z : K_loc) = algebraMap ℚ_[ℓ] K_loc (z : ℚ_[ℓ]) := by
      change algebraMap 𝒪[K_loc] K_loc (algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc] _) = _
      rw [← IsScalarTower.algebraMap_apply 𝒪[ℚ_[ℓ]] 𝒪[K_loc] K_loc,
        IsScalarTower.algebraMap_apply 𝒪[ℚ_[ℓ]] ℚ_[ℓ] K_loc]
      exact congrArg _ (Padic.coe_integerRingEquiv_symm_apply ℓ z)
    have h1 := congrArg (fun z : 𝒪[K_loc] ↦ (z : K_loc)) hxy; rw [hcoe, hcoe] at h1
    exact Subtype.ext ((algebraMap ℚ_[ℓ] K_loc).injective h1)
  let liftFn (t : ℤ_[ℓ]) : 𝒪[K_loc] := c₀ + (ℓ : 𝒪[K_loc]) * ιZ t
  have hlift_inj : Function.Injective fun t : ℤ_[ℓ] ↦ (liftFn t : K_loc) := fun t₁ t₂ h12 ↦ by
    have hsub : ((ℓ : 𝒪[K_loc]) : K_loc) * (ιZ t₁ : K_loc) =
        ((ℓ : 𝒪[K_loc]) : K_loc) * (ιZ t₂ : K_loc) := by
      simpa only [liftFn, Subring.coe_add, Subring.coe_mul, add_right_inj] using h12
    exact hιZ_inj <| Subtype.ext <| mul_left_cancel₀ (by
      rw [show ((ℓ : 𝒪[K_loc]) : K_loc) = (ℓ : K_loc) from
        map_natCast (algebraMap 𝒪[K_loc] K_loc) ℓ]; exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hsub
  have hnot_sub : ¬ Set.range (fun t : ℤ_[ℓ] ↦ (liftFn t : K_loc)) ⊆ {x | IsAlgebraic ℚ x} :=
    fun hsub ↦ by
      have _ := Set.countable_coe_iff.mpr (halg_count.mono hsub)
      exact not_countable_padicInt ℓ <| Function.Injective.countable (f := fun t : ℤ_[ℓ] ↦
        (⟨(liftFn t : K_loc), Set.mem_range_self t⟩ : Set.range _)) fun _ _ h ↦
          hlift_inj (Subtype.mk.inj h)
  obtain ⟨_, ⟨t, rfl⟩, ht_not⟩ := Set.not_subset.mp hnot_sub; refine ⟨liftFn t, ?_, ht_not⟩
  have hℓ_mem : (ℓ : 𝒪[K_loc]) ∈ 𝓂[K_loc] := by
    have hnon : ¬ IsUnit (ℓ : 𝒪[ℚ_[ℓ]]) := (mem_maximalIdeal _).mp <|
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
        (TauCeti.Padic.irreducible_natCast_self ℓ) ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa only [map_natCast] using (mem_maximalIdeal (R := 𝒪[K_loc])
      ((algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc]) (ℓ : 𝒪[ℚ_[ℓ]]))).mpr fun hu ↦
        hnon (IsLocalHom.map_nonunit (f := algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc]) _ hu)
  have hres0 : residue 𝒪[K_loc] (ℓ : 𝒪[K_loc]) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hℓ_mem
  simp only [liftFn, map_add, map_mul, hres0, zero_mul, add_zero]
private theorem ringHom_injective_of_comp_injective_of_isIntegral {A B C : Type*} [CommRing A]
    [Nontrivial A] [CommRing B] [IsDomain B] [CommRing C] [Algebra A B] [Algebra.IsIntegral A B]
    (φ : B →+* C) (hcomp : Function.Injective (φ.comp (algebraMap A B))) :
    Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha ↦ by_contra fun ha0 ↦ by
  have hkill (p : A[X]) (hp0 : p ≠ 0) (hpa : Polynomial.aeval a p = 0) : False := by
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      by_cases hc0 : p.coeff 0 = 0
      · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
        have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [hq, h, mul_zero])
        have hdeg := Polynomial.natDegree_mul_X hq0; rw [mul_comm, ← hq] at hdeg
        exact ih q.natDegree (by omega) q hq0 (by
          rw [hq, map_mul, Polynomial.aeval_X] at hpa; exact (mul_eq_zero.mp hpa).resolve_left ha0)
          rfl
      · have hd : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
          simpa only [add_comm] using (Polynomial.X_mul_divX_add p).symm
        have h1 := congrArg φ (by
          simpa only [map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] using
            (congrArg (Polynomial.aeval a) hd).symm.trans hpa)
        rw [map_add, map_mul, ha, zero_mul, add_zero] at h1
        have h0 : (φ.comp (algebraMap A B)) 0 = φ 0 := by rw [RingHom.comp_apply, map_zero]
        exact hc0 (hcomp (h1.trans h0.symm))
  obtain ⟨p, hpm, hpa⟩ := Algebra.IsIntegral.isIntegral (R := A) a
  exact hkill p hpm.ne_zero (by rwa [← Polynomial.aeval_def] at hpa)
/-- Hensel lift of a mod-`ℓ` modular point (`j ≠ 0, 1728`) into `𝒪[K_loc]`. -/
public theorem exists_injective_unramified_hensel_lift (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (hL
  : 5 ≤ L) (hℓL : ¬ ℓ ∣ L) (K_loc : Type) [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace
  K_loc] [IsNonarchimedeanLocalField K_loc] [Algebra ℚ_[ℓ] K_loc] [ValuativeExtension ℚ_[ℓ] K_loc]
  [CharZero K_loc] (P_k : Y1CoordRing (ZLocAt ℓ) L →+* 𝓀[K_loc]) (hj0 : P_k
  (y1JInvariant (ZLocAt ℓ) L) ≠ 0) (hj1728 : P_k (y1JInvariant (ZLocAt ℓ) L) ≠ 1728) : ∃ P_O :
  Y1CoordRing (ZLocAt ℓ) L →+* 𝒪[K_loc], (∀ a, residue 𝒪[K_loc] (P_O a) = P_k a) ∧
  Function.Injective P_O := by
  let R := ZLocAt ℓ; let A := Y1CoordRing R L; let φZ := zLocAtToLocalInt ℓ K_loc
  let _ : Algebra R 𝒪[K_loc] := φZ.toAlgebra; let _ : Algebra R 𝓀[K_loc] :=
    ((residue 𝒪[K_loc]).comp φZ).toAlgebra
  have _ : IsScalarTower R 𝒪[K_loc] 𝓀[K_loc] := IsScalarTower.of_algebraMap_eq' rfl
  let Pk_alg : A →ₐ[R] 𝓀[K_loc] := ⟨P_k, fun r ↦ RingHom.congr_fun
    (zLocAt_ringHom_eq (P_k.comp (algebraMap R A)) ((residue 𝒪[K_loc]).comp φZ)) r⟩
  have h4 : 4 ≤ L := (by omega); let dPoly : R[X] := Polynomial.X * (Polynomial.X - 1728)
  let d_A : A := y1JAlgHom R L h4 dPoly
  obtain ⟨c₀, hc₀⟩ := residue_surjective (P_k (y1JInvariant R L)); obtain ⟨c, hc_res, hc_tr⟩ :=
    exists_transcendental_lift_localField ℓ K_loc c₀; have hc_res' := hc_res.trans hc₀
  let Rd := Localization.Away dPoly; let Ad := Localization.Away d_A
  let _ : Algebra R[X] A := (y1JAlgHom R L h4).toRingHom.toAlgebra
  have _ : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (y1JAlgHom_C R L h4 r).symm
  let _ : Algebra Rd Ad :=
    (IsLocalization.Away.map Rd Ad (y1JAlgHom R L h4).toRingHom dPoly).toAlgebra
  have hmaps : Submonoid.powers dPoly ≤ Submonoid.comap (y1JAlgHom R L h4).toRingHom
    (Submonoid.powers d_A) := fun _ ⟨n, hn⟩ ↦ ⟨n, hn ▸ (map_pow _ _ _).symm⟩
  have hloc (p : R[X]) : algebraMap Rd Ad (algebraMap R[X] Rd p) =
      algebraMap A Ad (y1JAlgHom R L h4 p) := IsLocalization.map_eq hmaps p
  have _ : IsScalarTower R Rd Ad := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R R[X] Rd, IsScalarTower.algebraMap_apply R A Ad,
      hloc, Polynomial.algebraMap_eq, y1JAlgHom_C]
  have _ := RingHom.etale_algebraMap.mp <| etale_y1JAlgHom_away R L h4 (isUnit_natCast_zLocAt
    L ℓ hℓL)
  let ev_cd : Rd →ₐ[R] 𝒪[K_loc] := awayLiftAlgHom dPoly (Polynomial.aeval c) (by
    simpa only [dPoly, map_mul, map_sub, map_ofNat, Polynomial.aeval_X] using
      (residue_ne_zero_iff_isUnit (c * (c - 1728))).mp (by
        rw [map_mul, map_sub, map_ofNat, hc_res']; exact mul_ne_zero hj0 (sub_ne_zero.mpr hj1728)))
  let _ : Algebra Rd 𝒪[K_loc] := ev_cd.toRingHom.toAlgebra; have _ : IsScalarTower R Rd 𝒪[K_loc] :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ev_cd.commutes r).symm
  let _ : Algebra Rd 𝓀[K_loc] := ((residue 𝒪[K_loc]).comp ev_cd.toRingHom).toAlgebra
  have _ : IsScalarTower Rd 𝒪[K_loc] 𝓀[K_loc] := IsScalarTower.of_algebraMap_eq' rfl
  let Pk_d : Ad →ₐ[R] 𝓀[K_loc] := awayLiftAlgHom d_A Pk_alg (isUnit_iff_ne_zero.mpr (by
    change P_k (y1JAlgHom R L h4 dPoly) ≠ 0; simp only [dPoly, map_mul, map_sub, map_ofNat,
      y1JAlgHom_X]; exact mul_ne_zero hj0 (sub_ne_zero.mpr hj1728)))
  have hPk_d_ring : Pk_d.toRingHom.comp (algebraMap Rd Ad) = algebraMap Rd 𝓀[K_loc] :=
    IsLocalization.ringHom_ext (Submonoid.powers dPoly) (Polynomial.ringHom_ext' (RingHom.ext fun
      r ↦ by change Pk_d (algebraMap Rd Ad (algebraMap R[X] Rd (.C r))) = residue 𝒪[K_loc] (ev_cd
               (algebraMap R[X] Rd (.C r)))
             rw [hloc, awayLiftAlgHom_algebraMap, awayLiftAlgHom_algebraMap, y1JAlgHom_C,
               Polynomial.aeval_C, Pk_alg.commutes]; rfl) (by
      change Pk_d (algebraMap Rd Ad (algebraMap R[X] Rd .X)) = residue 𝒪[K_loc] (ev_cd _)
      rw [hloc, awayLiftAlgHom_algebraMap, awayLiftAlgHom_algebraMap, y1JAlgHom_X,
        Polynomial.aeval_X, hc_res']; rfl))
  let Pk_Rd : Ad →ₐ[Rd] 𝓀[K_loc] := { Pk_d with commutes' := RingHom.congr_fun hPk_d_ring }
  let qK : (𝒪[K_loc] ⧸ 𝓂[K_loc]) ≃ₐ[Rd] 𝓀[K_loc] := AlgEquiv.ofRingEquiv (f := .refl _) fun _ ↦ rfl
  let _ := IsTopologicalAddGroup.rightUniformSpace K_loc
  let _ := isUniformAddGroup_of_addCommGroup (G := K_loc)
  obtain ⟨PO_Rd, hPO_Rd⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := 𝓂[K_loc]) (qK.symm.toAlgHom.comp Pk_Rd)
  let P_O : A →ₐ[R] 𝒪[K_loc] := (PO_Rd.restrictScalars R).comp (IsScalarTower.toAlgHom R A Ad)
  refine ⟨P_O.toRingHom, fun a ↦ by
    have h2 := congrArg qK (AlgHom.congr_fun hPO_Rd (algebraMap A Ad a))
    change residue 𝒪[K_loc] (P_O a) = qK (qK.symm (Pk_d (algebraMap A Ad a))) at h2
    rwa [AlgEquiv.apply_symm_apply, awayLiftAlgHom_algebraMap] at h2, ?_⟩
  have _ := ModularCurveCover.isDomain_y1CoordRing_rat L h4
  have _ := (y1CoordRingMap_fractionRing_injective (R := R) (K := ℚ) h4 (isUnit_natCast_zLocAt L
    ℓ hℓL)).isDomain; have _ := RingHom.finite_algebraMap.mp <| finite_y1JAlgHom R L h4
    (isUnit_natCast_zLocAt L ℓ hℓL)
  have hPO_ring : P_O.toRingHom.comp (algebraMap R[X] A) = (Polynomial.aeval c).toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext fun r ↦ by
      change P_O (y1JAlgHom R L h4 (Polynomial.C r)) = Polynomial.aeval c (Polynomial.C r)
      rw [y1JAlgHom_C, P_O.commutes, Polynomial.aeval_C]) (by
      change PO_Rd (algebraMap A Ad (y1JAlgHom R L h4 Polynomial.X)) = Polynomial.aeval c _
      rw [← hloc, PO_Rd.commutes]
      change ev_cd (algebraMap R[X] Rd Polynomial.X) = Polynomial.aeval c _
      rw [awayLiftAlgHom_algebraMap])
  refine ringHom_injective_of_comp_injective_of_isIntegral (A := R[X]) P_O.toRingHom <|
    (injective_iff_map_eq_zero _).mpr fun q hq ↦ by_contra fun hq0 ↦ hc_tr ⟨q.map (algebraMap R ℚ),
      fun h ↦ hq0 <| Polynomial.map_injective (algebraMap R ℚ) (IsFractionRing.injective R ℚ)
        (h.trans (Polynomial.map_zero _).symm), by
      rw [← show ((P_O (algebraMap R[X] A q) : 𝒪[K_loc]) : K_loc) =
          Polynomial.aeval (c : K_loc) (q.map (algebraMap R ℚ)) by
        have hq' := RingHom.congr_fun hPO_ring q
        dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq'
        rw [hq', Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
          ← zLocAt_ringHom_eq ((algebraMap 𝒪[K_loc] K_loc).comp φZ)
            ((algebraMap ℚ K_loc).comp (algebraMap R ℚ))]
        exact Polynomial.hom_eval₂ q φZ (algebraMap 𝒪[K_loc] K_loc) c,
        show P_O (algebraMap R[X] A q) = 0 from hq, ZeroMemClass.coe_zero]⟩
section HeckeSubgroupEquiv
variable {L ℓ : ℕ} [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  (hLQ : IsUnit (L : ℚ)) (hℓQ : IsUnit (ℓ : ℚ)) [IsDomain (Y1RatCoordRing L)]
  [IsDomain (yOneSimCoordRing ℚ L ℓ)] [DecidableEq (yOneHeckeField ℚ L ℓ h4 hℓQ)]
  [DecidableEq (yOneSimFuncField ℚ L ℓ)] (d : HeckeVeluQuotient ℚ L ℓ h4 hℓ.out hℓL hLQ hℓQ)
omit hℓ [IsDomain (Y1RatCoordRing L)] [IsDomain (yOneSimCoordRing ℚ L ℓ)]
  [DecidableEq (yOneSimFuncField ℚ L ℓ)] in
private lemma yOneSimPoint_cast_congr {Ω : Type} [Field Ω] [Algebra ℚ Ω] [DecidableEq Ω]
    {W : WeierstrassCurve Ω} (α₁ α₂ : yOneSimCoordRing ℚ L ℓ →ₐ[ℚ] Ω) (hα : α₁ = α₂)
    (e₁ : yOneCurveOfAlgHom (α₁.comp (yOneSimForgetCoordHom ℚ L ℓ)) = W)
    (e₂ : yOneCurveOfAlgHom (α₂.comp (yOneSimForgetCoordHom ℚ L ℓ)) = W) :
    pointCast e₁ (yOneSimPointOfAlgHom hLQ α₁) = pointCast e₂ (yOneSimPointOfAlgHom hLQ α₂) := by
  subst hα; rfl
private theorem hecke_algHom_mk_of_point (Ω : Type) [Field Ω] [DecidableEq Ω] [CharZero Ω]
    (P_Q : Y1RatCoordRing L →ₐ[ℚ] Ω) (hPQ_inj : Function.Injective P_Q)
    (Q : (yOneCurveOfAlgHom P_Q).toAffine.Point) (hordQ : addOrderOf Q = ℓ) :
    let F₀ := Y1RatFunctionField L; let K := yOneSimFuncField ℚ L ℓ
    let P_F : F₀ →ₐ[ℚ] Ω := IsFractionRing.liftAlgHom hPQ_inj
    have hordP : addOrderOf (tateZeroPoint (a := P_Q (yOneTateA ℚ L)) (b := P_Q (yOneTateB ℚ L))) =
        L := addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hLQ P_Q
    ∃ (βK : K →ₐ[ℚ] Ω) (hWβ : ((heckeUnivCurve ℚ L ℓ h4 hLQ hℓQ)⁄K).map βK.toRingHom =
        yOneCurveOfAlgHom P_Q), (∀ z : F₀, βK (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ z) = P_F z) ∧
      Q = pointCast hWβ (d.simPoint.mapAlong βK.toRingHom βK.injective) ∧
      (∀ b : yOneSimCoordRing ℚ L ℓ, βK (algebraMap _ K b) =
        (existsUnique_yOneSimAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hℓQ hordP
          hordQ).choose b) := by classical
  intro F₀ K P_F hordP; let W := yOneCurveOfAlgHom P_Q; let H := yOneHeckeField ℚ L ℓ h4 hℓQ
  let hex := existsUnique_yOneSimAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hℓQ hordP hordQ
  let β := hex.choose; have hβ_spec := hex.choose_spec.1
  have hβ_fg : β.comp (yOneSimForgetCoordHom ℚ L ℓ) = P_Q := by
    obtain ⟨_, -, huniq⟩ := existsUnique_yOneAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hordP
    exact (huniq _ ⟨by dsimp only [β]; simpa [yOneCurveOfAlgHom_a₁] using congrArg (·.a₁) hβ_spec.1,
      by dsimp only [β]; simpa [yOneCurveOfAlgHom_a₃] using congrArg (·.a₃) hβ_spec.1⟩).trans
        (huniq P_Q ⟨rfl, rfl⟩).symm
  have hβ_inj : Function.Injective β := by
    let _ := (yOneSimForgetCoordHom ℚ L ℓ).toRingHom.toAlgebra
    have _ := RingHom.finite_algebraMap.mp (finite_yOneSimForgetCoordHom ℚ L ℓ hLQ)
    exact ringHom_injective_of_comp_injective_of_isIntegral β.toRingHom (by
      change Function.Injective (β.comp (yOneSimForgetCoordHom ℚ L ℓ)).toRingHom; rwa [hβ_fg])
  let βK : K →ₐ[ℚ] Ω := IsFractionRing.liftAlgHom hβ_inj
  have hβ_alg (b : yOneSimCoordRing ℚ L ℓ) : βK (algebraMap _ K b) = β b :=
    IsFractionRing.lift_algebraMap hβ_inj b
  have hβ_F (z : F₀) : βK (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ z) = P_F z := RingHom.congr_fun
    (IsFractionRing.ringHom_ext (A := Y1Ring ℚ L) (f1 := βK.toRingHom.comp
      (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ).toRingHom) (f2 := P_F.toRingHom) fun a ↦ by
      change βK (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ (algebraMap (Y1Ring ℚ L) F₀ a)) = _
      rw [yOneSimForgetFieldHom_algebraMap, hβ_alg]; change (β.comp (yOneSimForgetCoordHom ℚ L ℓ))
        a = _; rw [hβ_fg]; exact (IsFractionRing.lift_algebraMap hPQ_inj a).symm) z
  have hWβ : ((heckeUnivCurve ℚ L ℓ h4 hLQ hℓQ)⁄K).map βK.toRingHom = W := by
    rw [WeierstrassCurve.baseChange, map_tateNormalForm, map_tateNormalForm, heckeUnivA_eq,
      heckeUnivB_eq]
    have hab (c : Y1Ring ℚ L) : βK (algebraMap H K (heckeFirstMap ℚ L ℓ h4 hLQ hℓQ
        (algebraMap (Y1Ring ℚ L) F₀ c))) = P_Q c := by
      change βK ((heckeFirstMap ℚ L ℓ h4 hLQ hℓQ _ : K)) = _
      rw [coe_heckeFirstMap, hβ_F]; exact IsFractionRing.lift_algebraMap hPQ_inj c
    exact congrArg₂ tateNormalForm (hab _) (hab _)
  refine ⟨βK, hWβ, hβ_F, ?_, hβ_alg⟩; rw [d.hQ_sim_eq, pointCast_mapAlong_eq, pointCast_trans,
    yOneSimPointOfAlgHom_mapAlong h4 hLQ (IsScalarTower.toAlgHom ℚ (yOneSimCoordRing ℚ L ℓ) K) βK,
    pointCast_trans, yOneSimPoint_cast_congr hLQ _ β (AlgHom.ext hβ_alg) _ hβ_spec.1, hβ_spec.2]
private theorem velu_upper1_ab_eq_heckeComap₂ (hL : 5 ≤ L) (hcop : Nat.Coprime ℓ L) [DecidableEq
  (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] (β₁_K : yOneSimFuncField ℚ L ℓ →+*
  RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) (hW_βK : ((heckeUnivCurve ℚ L ℓ h4 hLQ
  hℓQ)⁄(yOneSimFuncField ℚ L ℓ)).map β₁_K = tateCurveUpper1 L ℓ) (hQ_βK : meromorphicPointQ (L := L)
  (ℓ := ℓ) h4 hℓ.out.two_le = pointCast hW_βK (d.simPoint.mapAlong β₁_K β₁_K.injective)) : (β₁_K
  (algebraMap (yOneHeckeField ℚ L ℓ h4 hℓQ) (yOneSimFuncField ℚ L ℓ) d.a'), β₁_K (algebraMap
  (yOneHeckeField ℚ L ℓ h4 hℓQ) (yOneSimFuncField ℚ L ℓ) d.b')) = (comapUpper1ToUpper0 L ℓ
  (heckeComap₂ hcop (tateA L)), comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L)))
  := by classical
  let H := yOneHeckeField ℚ L ℓ h4 hℓQ; let K := yOneSimFuncField ℚ L ℓ
  let K₁ := RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ); let K₁bar := AlgebraicClosure K₁
  have _ := charZero_of_injective_algebraMap (algebraMap ℂ K₁).injective; have _ :=
    charZero_of_injective_algebraMap (algebraMap K₁ K₁bar).injective
  let W₁ := tateCurveUpper1 L ℓ; have _ : W₁.IsElliptic := isElliptic_tateCurveUpper1 h4
  let j : K₁ →+* K₁bar := algebraMap K₁ K₁bar; let W₁bar := W₁.map j
  have hns0 := nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) h4; let P₀ : W₁.toAffine.Point :=
    .some 0 0 hns0; let Q₀ := meromorphicPointQ h4 hℓ.out.two_le
  have hordQ₀ := addOrderOf_meromorphicPointQ h4 hℓ.out.two_le; let Φ₁ :=
    AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₁.toAffine Q₀)
  have _ : Finite Φ₁ := finite_zmultiples_of_addOrderOf hℓ.out.two_le
    ((AddEquiv.addOrderOf_eq _ _).trans hordQ₀); let _ := Fintype.ofFinite Φ₁
  have hUeq := upper1KernelSubgroup_eq (L := L) (ℓ := ℓ) h4 hℓ.out.two_le
  have hnotr (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
      Affine.Point.equivBaseChangeSelf W₁.toAffine (r • P₀) ∉ Φ₁ := by
    dsimp only [Φ₁, W₁, Q₀]; rw [← hUeq]; simpa only [meromorphicPointP_eq] using
      nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.out.two_le hcop hr0 hrL
  have hnot1 : Affine.Point.equivBaseChangeSelf W₁.toAffine P₀ ∉ Φ₁ := by
    simpa only [one_nsmul] using hnotr 1 (by omega) (by omega)
  let X₁ : PointedWeierstrassCurve K₁ := ⟨W₁.toAffine.veluCurve Φ₁, .some (veluImageX
    W₁.toAffine Φ₁ P₀) (veluImageY W₁.toAffine Φ₁ P₀) (nonsingular_veluImage _ Φ₁ hns0 hnot1)⟩
  have htop' : X₁.tateNormalFormCoeffs = (comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L)),
      comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L))) :=
    ((show ∀ {Φ₁' Φ₂' : AddSubgroup (W₁.toAffine⁄K₁).toAffine.Point} [Fintype Φ₁'] [Fintype Φ₂']
        (_ : Φ₁' = Φ₂') (h1 : _ ∉ Φ₁') (h2 : _ ∉ Φ₂'),
        tateNormalFormCoeffs ⟨W₁.toAffine.veluCurve Φ₁', .some (veluImageX W₁.toAffine Φ₁' P₀)
          (veluImageY W₁.toAffine Φ₁' P₀) (nonsingular_veluImage W₁.toAffine Φ₁' hns0 h1)⟩ =
        tateNormalFormCoeffs ⟨W₁.toAffine.veluCurve Φ₂', .some (veluImageX W₁.toAffine Φ₂' P₀)
          (veluImageY W₁.toAffine Φ₂' P₀) (nonsingular_veluImage W₁.toAffine Φ₂' hns0 h2)⟩ from by
      rintro _ _ _ _ rfl _ _; convert rfl) hUeq.symm hnot1 (hUeq.symm ▸ hnot1)).trans
      (tateNormalFormCoeffs_veluQuotient_upper1 hL hℓ.out hcop)
  have hW_bar : ((heckeUnivCurve ℚ L ℓ h4 hLQ hℓQ)⁄K).map (j.comp β₁_K) = W₁bar :=
    (WeierstrassCurve.map_map _ β₁_K j).symm.trans (congrArg (·.map j) hW_βK)
  let P₀bar := P₀.mapAlong j j.injective; let Q₀bar := Q₀.mapAlong j j.injective
  have hP_bar : P₀bar = pointCast hW_bar (((tateZeroPoint (a := heckeUnivA ℚ L ℓ h4 hLQ hℓQ)
      (b := heckeUnivB ℚ L ℓ h4 hLQ hℓQ)).mapAlong (algebraMap H K)
      (algebraMap H K).injective).mapAlong (j.comp β₁_K) (j.comp β₁_K).injective) :=
    ((Affine.Point.mapAlong_some j j.injective _).trans (by simp only [map_zero])).trans
      (pointCast_tateZeroPoint_doubleMap _ hW_bar
        (by have h := (W₁.toAffine.map_nonsingular j.injective 0 0).mpr hns0; rwa [map_zero] at h))
  have hQ_bar : Q₀bar = pointCast hW_bar (d.simPoint.mapAlong (j.comp β₁_K)
      (j.comp β₁_K).injective) := by
    rw [(show ∀ (W : WeierstrassCurve K) (P : W.toAffine.Point), P.mapAlong (j.comp β₁_K)
      (j.comp β₁_K).injective = pointCast (W.map_map β₁_K j) ((P.mapAlong β₁_K
        β₁_K.injective).mapAlong j j.injective) from fun W P ↦ by cases P <;>
      simp [← Affine.Point.zero_def, Affine.Point.mapAlong_some, pointCast_zero]) _ d.simPoint,
      pointCast_trans, ← pointCast_mapAlong_eq hW_βK j, ← hQ_βK]
  let _ := d.isElliptic; have _ := finite_zmultiples_of_addOrderOf hℓ.out.two_le
    ((AddEquiv.addOrderOf_eq (Affine.Point.equivBaseChangeSelf _) d.simPoint).trans d.hordQ_sim)
  let Φ_bar := AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₁bar.toAffine Q₀bar)
  let mapJ : W₁.toAffine.Point →+ (W₁.map j).toAffine.Point :=
    AddMonoidHom.mk' (Affine.Point.mapAlong j j.injective) (Affine.Point.mapAlong_add j j.injective)
  have _ : Finite Φ_bar := finite_zmultiples_of_addOrderOf hℓ.out.two_le
    ((AddEquiv.addOrderOf_eq (Affine.Point.equivBaseChangeSelf W₁bar.toAffine) Q₀bar).trans
      ((addOrderOf_injective mapJ (Affine.Point.mapAlong_injective j j.injective) Q₀).trans
        hordQ₀)); let _ := Fintype.ofFinite Φ_bar
  have hvelu := veluTate_map_a_b_eq_velu d.ψ d.ψ_pt d.simPoint d.veluChange d.hCK d.ψ_mapK
    (j.comp β₁_K) W₁bar hW_bar P₀bar hP_bar Q₀bar hQ_bar
  have hV : (W₁.toAffine.veluCurve Φ₁).map j = W₁bar.toAffine.veluCurve Φ_bar :=
    (veluCurve_map W₁ j Φ₁).trans ((show ∀ (A B : AddSubgroup _) [Finite A] [Finite B], A = B →
      W₁bar.toAffine.veluCurve A = W₁bar.toAffine.veluCurve B from fun _ _ _ _ h ↦ by
        subst h; rfl) _ _ (mapSubgroup_zmultiples W₁ j Q₀))
  have hxy := veluImage_mapAlong_direct j W₁ Φ₁ Φ_bar (by
    simp only [Φ_bar, Φ₁, AddMonoidHom.map_zmultiples, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, pointMapAlongAddHom_apply]; rfl) P₀
  have hnotr_bar (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
      Affine.Point.equivBaseChangeSelf W₁bar.toAffine (r • P₀bar) ∉ Φ_bar := fun ⟨n, hn⟩ ↦ by
    have h1 := (congrArg (Affine.Point.equivBaseChangeSelf W₁bar.toAffine).symm hn).trans
      (AddEquiv.symm_apply_apply _ (r • P₀bar)); rw [map_zsmul, AddEquiv.symm_apply_apply] at h1
    exact hnotr r hr0 hrL ⟨n, (map_zsmul _ n Q₀).symm.trans (congrArg _
      (Affine.Point.mapAlong_injective j j.injective ((map_zsmul mapJ n Q₀).trans
        (h1.trans (map_nsmul mapJ r P₀).symm))))⟩
  have hpt_map : pointCast hV (X₁.point.mapAlong j j.injective) =
      (W₁bar.toAffine.veluIsogeny Φ_bar).toPointHom P₀bar := by
    have hnsb := (W₁.toAffine.map_nonsingular j.injective 0 0).mpr hns0
    have hP₀b : P₀bar = .some (j 0) (j 0) hnsb := Affine.Point.mapAlong_some j j.injective hns0
    rw [hP₀b, veluIsogeny_toPointHom_some W₁bar.toAffine Φ_bar hnsb
      (hP₀b ▸ by simpa only [one_nsmul] using hnotr_bar 1 (by omega) (by omega))]
    change pointCast hV ((Affine.Point.some _ _ _).mapAlong j j.injective) = _
    rw [Affine.Point.mapAlong_some, pointCast_some]; simp only [hxy.1, hxy.2, ← hP₀b]; rfl
  have hru (r : ℕ) (hr0 : 0 < r) (hrL : r < L) : r • X₁.point ≠ 0 := fun h0 ↦ by
    have hn (U₁ U₂ : WeierstrassCurve K₁bar) (e : U₁ = U₂) (R : U₁.toAffine.Point) :
        r • pointCast e R = pointCast e (r • R) := by subst e; rfl
    have h1 : (W₁bar.toAffine.veluIsogeny Φ_bar).toPointHom (r • P₀bar) = 0 := by
      rw [map_nsmul, ← hpt_map, hn _ _ hV, ← pointMapAlongAddHom_apply (W₁.toAffine.veluCurve Φ₁) j,
        ← map_nsmul, h0, map_zero, pointCast_zero]
    cases hrP : r • P₀bar with
    | zero => exact hnotr_bar r hr0 hrL (by rw [hrP, ← Affine.Point.zero_def, map_zero]; simp)
    | some _ _ hns => rw [hrP, veluIsogeny_toPointHom_some W₁bar.toAffine Φ_bar hns
        (hrP ▸ hnotr_bar r hr0 hrL)] at h1; exact absurd h1 (by simp)
  have hpc : tateNormalFormCoeffs ⟨(W₁.toAffine.veluCurve Φ₁).map j, X₁.point.mapAlong j
      j.injective⟩ = tateNormalFormCoeffs ⟨W₁bar.toAffine.veluCurve Φ_bar,
      (W₁bar.toAffine.veluIsogeny Φ_bar).toPointHom P₀bar⟩ := hpt_map ▸ (show ∀ {U₁ U₂ :
    WeierstrassCurve K₁bar} (e : U₁ = U₂) (R : U₁.toAffine.Point), tateNormalFormCoeffs ⟨U₁, R⟩ =
    tateNormalFormCoeffs ⟨U₂, pointCast e R⟩ by rintro _ _ rfl _; rfl) hV _
  have heq_j := hvelu.symm.trans (hpc.symm.trans ((tateNormalFormCoeffs_map_eq j
    (W₁.toAffine.veluCurve Φ₁) X₁.point (hru 2 (by omega) (by omega))
    (hru 3 (by omega) (by omega))).trans (by rw [htop'])))
  exact Prod.ext (j.injective (congrArg Prod.fst heq_j)) (j.injective (congrArg Prod.snd heq_j))
private lemma minpoly_eq_of_ringHom_eq {F E H K : Type} [Field F] [Field E] [Field H] [Field K]
    [Algebra F E] [Algebra F H] (f : F →+* K) (gE : E →+* K) (gH : H →+* K)
    (hgE : ∀ x, gE (algebraMap F E x) = f x) (hgH : ∀ x, gH (algebraMap F H x) = f x)
    (xE : E) (xH : H) (heq : gE xE = gH xH) : minpoly F xE = minpoly F xH :=
  let _ : Algebra F K := f.toAlgebra; let e : E →ₐ[F] K := { toRingHom := gE, commutes' := hgE }
  let h : H →ₐ[F] K := { toRingHom := gH, commutes' := hgH }
  (minpoly.algHom_eq e e.injective xE).symm.trans <|
    (congrArg (minpoly F) heq).trans (minpoly.algHom_eq h h.injective xH)
private theorem charpoly_y1RatHeckeComap₂_eq_heckeVeluQuotient (hL : 5 ≤ L) (cA cB : ℤ) (hcop :
  Nat.Coprime ℓ L) [IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le)] [Algebra (Y1RatFunctionField L)
  (Y1EllRatFunctionField hL hℓ.out.two_le)] (hAlgE : ∀ z, algebraMap (Y1RatFunctionField L)
  (Y1EllRatFunctionField hL hℓ.out.two_le) z = y1RatHeckeComap₁ hL hℓ.out hcop z) [Algebra
  (Y1RatFunctionField L) (yOneHeckeField ℚ L ℓ h4 hℓQ)] (hAlgH : ∀ z, algebraMap (Y1RatFunctionField
  L) (yOneHeckeField ℚ L ℓ h4 hℓQ) z = heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z) : minpoly
  (Y1RatFunctionField L) (y1RatHeckeComap₂ hL hℓ.out hcop (algebraMap (Y1RatCoordRing L)
  (Y1RatFunctionField L) (cA • y1RatUniversalA L + cB • y1RatUniversalB L))) = minpoly
  (Y1RatFunctionField L) (cA • d.a' + cB • d.b') ∧ Module.finrank (Y1RatFunctionField L)
  (Y1EllRatFunctionField hL hℓ.out.two_le) = Module.finrank (Y1RatFunctionField L) (yOneHeckeField ℚ
  L ℓ h4 hℓQ) := by classical
  let F₀ := Y1RatFunctionField L; let E₀ := Y1EllRatFunctionField hL hℓ.out.two_le; let H :=
    yOneHeckeField ℚ L ℓ h4 hℓQ; let K := yOneSimFuncField ℚ L ℓ; let K₁ :=
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)
  let eEH : E₀ ≃ₐ[F₀] H := AlgEquiv.ofRingEquiv
    (f := (y1EllRatEquivYOneHeckeField hL hℓ.out hcop hℓQ).toRingEquiv) fun z ↦ by
      rw [hAlgE, hAlgH]; exact y1EllRatEquivYOneHeckeField_comp_heckeComap₁ hL hℓ.out hcop hLQ hℓQ z
  let _ := isDomain_complex_tensorProduct_y1Rat hL
  let _ := isDomain_complex_tensorProduct_y1EllRat hL hℓ.out hcop
  let ψ_F : F₀ →+* K₁ := (comapUpper1ToX1 L ℓ).toRingHom.comp ((y1RatComplexEquiv hL).toRingHom.comp
    ((algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀))).comp
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := F₀)).toRingHom))
  let ψ_E : E₀ →+* K₁ := (comapUpper1ToUpper0 L ℓ).toRingHom.comp ((y1EllRatComplexEquiv hL hℓ.out
    hcop).toRingHom.comp ((algebraMap (ℂ ⊗[ℚ] E₀) (FractionRing (ℂ ⊗[ℚ] E₀))).comp
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := E₀)).toRingHom))
  have hAB := yOneTateA_and_B_rat_eq_y1RatUniversal L hL
  have hψ_F_a : ψ_F (algebraMap _ F₀ (yOneTateA ℚ L)) = comapUpper1ToX1 L ℓ (tateA L) := by
    change comapUpper1ToX1 L ℓ (y1RatComplexEquiv hL (algebraMap (ℂ ⊗[ℚ] F₀) _ ((1 : ℂ) ⊗ₜ[ℚ]
      algebraMap _ F₀ (yOneTateA ℚ L)))) = _
    rw [hAB.1, y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalA,
      y1CoordRingToMeromorphicX1_universalA]
  have hψ_F_b : ψ_F (algebraMap _ F₀ (yOneTateB ℚ L)) = comapUpper1ToX1 L ℓ (tateB L) := by
    change comapUpper1ToX1 L ℓ (y1RatComplexEquiv hL (algebraMap (ℂ ⊗[ℚ] F₀) _ ((1 : ℂ) ⊗ₜ[ℚ]
      algebraMap _ F₀ (yOneTateB ℚ L)))) = _
    rw [hAB.2, y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalB,
      y1CoordRingToMeromorphicX1_universalB]
  have _ := charZero_of_injective_algebraMap (algebraMap ℂ K₁).injective
  let P_K1 : Y1RatCoordRing L →ₐ[ℚ] K₁ := ⟨ψ_F.comp (algebraMap _ F₀), fun q ↦
    RingHom.congr_fun (Subsingleton.elim ((ψ_F.comp (algebraMap _ F₀)).comp (algebraMap ℚ _))
      (algebraMap ℚ K₁)) q⟩
  have hPK1_inj : Function.Injective P_K1 := ψ_F.injective.comp (IsFractionRing.injective _ F₀)
  have hW_PK1 : yOneCurveOfAlgHom P_K1 = tateCurveUpper1 L ℓ := by
    change tateNormalForm (ψ_F _) (ψ_F _) = _; rw [hψ_F_a, hψ_F_b, tateCurveUpper1_eq]
  obtain ⟨β₁_K_alg, hW_β1, hβ₁_F0, hQ_β1, -⟩ := hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d K₁ P_K1
    hPK1_inj (pointCast hW_PK1.symm (meromorphicPointQ h4 hℓ.out.two_le))
    (by rw [addOrderOf_pointCast]; exact addOrderOf_meromorphicPointQ h4 hℓ.out.two_le)
  let β₁_K : K →+* K₁ := β₁_K_alg.toRingHom; have hW_βK := hW_β1.trans hW_PK1
  have hβ₁_F (z : F₀) : β₁_K (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ z) = ψ_F z :=
    (hβ₁_F0 z).trans (RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Y1RatCoordRing L)
      fun a ↦ IsFractionRing.lift_algebraMap hPK1_inj a) z)
  have hQ_βK : meromorphicPointQ h4 hℓ.out.two_le =
      pointCast hW_βK (d.simPoint.mapAlong β₁_K β₁_K.injective) := by
    have h1 := congrArg (pointCast hW_PK1) hQ_β1; rwa [pointCast_trans, pointCast_refl,
      pointCast_trans] at h1
  have hβ₁_ab := velu_upper1_ab_eq_heckeComap₂ h4 hℓL hLQ hℓQ d hL hcop β₁_K hW_βK hQ_βK
  have hlin {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x y : R) : f (cA • x + cB • y) =
      cA • f x + cB • f y := by rw [map_add, map_zsmul, map_zsmul]
  have hval_eq : ψ_E (y1RatHeckeComap₂ hL hℓ.out hcop (algebraMap (Y1RatCoordRing L) F₀
      (cA • y1RatUniversalA L + cB • y1RatUniversalB L))) =
      (β₁_K.comp (algebraMap H K)) (cA • d.a' + cB • d.b') := by
    have hL1 := hlin (ψ_E.comp ((y1RatHeckeComap₂ hL hℓ.out hcop).toRingHom.comp
      (algebraMap (Y1RatCoordRing L) F₀))) (y1RatUniversalA L) (y1RatUniversalB L)
    refine hL1.trans ((congrArg₂ (fun u v ↦ cA • u + cB • v) ?_ ?_).trans
      (hlin (β₁_K.comp (algebraMap H K)) d.a' d.b').symm)
    · refine Eq.trans (by
        change comapUpper1ToUpper0 L ℓ (y1EllRatComplexEquiv hL hℓ.out hcop (algebraMap _ _
          ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₂ hL hℓ.out hcop _))) = _
        rw [y1EllRatComplexEquiv_heckeComap₂_tmul, y1RatComplexEquiv_algebraMap_tmul,
          y1RatBaseChangeCoordEquiv_universalA, y1CoordRingToMeromorphicX1_universalA])
        (congrArg Prod.fst hβ₁_ab).symm
    · refine Eq.trans (by
        change comapUpper1ToUpper0 L ℓ (y1EllRatComplexEquiv hL hℓ.out hcop (algebraMap _ _
          ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₂ hL hℓ.out hcop _))) = _
        rw [y1EllRatComplexEquiv_heckeComap₂_tmul, y1RatComplexEquiv_algebraMap_tmul,
          y1RatBaseChangeCoordEquiv_universalB, y1CoordRingToMeromorphicX1_universalB])
        (congrArg Prod.snd hβ₁_ab).symm
  refine ⟨minpoly_eq_of_ringHom_eq ψ_F ψ_E (β₁_K.comp (algebraMap H K)) (fun z ↦ by
    rw [hAlgE]
    change comapUpper1ToUpper0 L ℓ (y1EllRatComplexEquiv hL hℓ.out hcop (algebraMap _ _
      ((1 : ℂ) ⊗ₜ[ℚ] y1RatHeckeComap₁ hL hℓ.out hcop z))) = _
    rw [y1EllRatComplexEquiv_heckeComap₁_tmul]
    exact Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ by
      rw [comapUpper1ToUpper0_apply_ofQuotient_mk, heckeComap₁_apply_ofQuotient_mk]
      exact (comapUpper1ToX1_apply_ofQuotient_mk L ℓ _ τ).symm) (fun z ↦ by
    rw [hAlgH]; change β₁_K ((heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z : K)) = ψ_F z
    rw [coe_heckeFirstMap]; exact hβ₁_F z) _ _ hval_eq, eEH.toLinearEquiv.finrank_eq⟩
private theorem hecke_algHom_inj_of_point (Ω : Type) [Field Ω] [DecidableEq Ω] [CharZero Ω] (P_Q :
  Y1RatCoordRing L →ₐ[ℚ] Ω) (hPQ_inj : Function.Injective P_Q) (Q₁ Q₂ : (yOneCurveOfAlgHom
  P_Q).toAffine.Point) (hord1 : addOrderOf Q₁ = ℓ) (hord2 : addOrderOf Q₂ = ℓ) (heq : ∀ x :
  yOneHeckeField ℚ L ℓ h4 hℓQ, (hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj Q₁
  hord1).choose (algebraMap _ (yOneSimFuncField ℚ L ℓ) x) = (hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ
  d Ω P_Q hPQ_inj Q₂ hord2).choose (algebraMap _ (yOneSimFuncField ℚ L ℓ) x)) :
  AddSubgroup.zmultiples Q₁ = AddSubgroup.zmultiples Q₂ := by classical
  let H := yOneHeckeField ℚ L ℓ h4 hℓQ; let K := yOneSimFuncField ℚ L ℓ; have hordP :=
    addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hLQ P_Q
  let mk1 := hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj Q₁ hord1
  let mk2 := hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj Q₂ hord2
  let _ : Algebra H Ω := (mk1.choose.toRingHom.comp (algebraMap H K)).toAlgebra
  let β1H : K →ₐ[H] Ω := { mk1.choose with commutes' := fun _ ↦ rfl }; let β2H : K →ₐ[H] Ω :=
    { mk2.choose with commutes' := fun x ↦ (heq x).symm }
  have _ := isGalois_yOneHeckeField ℚ L ℓ h4 hℓQ; have hrg := normal_algHom_fieldRange_eq β1H β2H
  let τ : K ≃ₐ[H] K := (AlgEquiv.ofInjectiveField β2H).trans
    ((IntermediateField.equivOfEq hrg.symm).trans (AlgEquiv.ofInjectiveField β1H).symm)
  obtain ⟨c, hc⟩ := exists_yOneSimDeckFuncAut_eq_of_gal ℚ L ℓ h4 hℓQ τ
  let ex1 := existsUnique_yOneSimAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hℓQ hordP hord1
  let ex2 := existsUnique_yOneSimAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hℓQ hordP hord2
  have hβ_eq : ex2.choose = ex1.choose.comp (yOneSimDeckCoordAut ℚ L ℓ h4 hℓQ c).toAlgHom :=
    AlgHom.ext fun b ↦ by
      have hmem : β2H (algebraMap _ K b) ∈ β1H.fieldRange := hrg.symm ▸ ⟨algebraMap _ K b, rfl⟩
      have hτ : mk1.choose (τ (algebraMap _ K b)) = mk2.choose (algebraMap _ K b) :=
        congrArg Subtype.val (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField β1H) ⟨_, hmem⟩)
      rw [← mk2.choose_spec.choose_spec.2.2 b, ← hτ, hc, yOneSimDeckFuncAut_algebraMap,
        mk1.choose_spec.choose_spec.2.2]; rfl
  have hQ2_eq : Q₂ = c.val.val • Q₁ := by
    have h1 := ex1.choose_spec.1; have h2 := ex2.choose_spec.1
    have hWdeck : yOneCurveOfAlgHom ((ex1.choose.comp (yOneSimDeckCoordAut ℚ L ℓ h4 hℓQ c).toAlgHom
        ).comp (yOneSimForgetCoordHom ℚ L ℓ)) = yOneCurveOfAlgHom (ex1.choose.comp
        (yOneSimForgetCoordHom ℚ L ℓ)) := by
      rw [AlgHom.comp_assoc]; congr 1; exact AlgHom.ext fun a ↦
        congrArg ex1.choose (yOneSimDeckCoordAut_forget ℚ L ℓ h4 hℓQ c a)
    rw [← h2.2, yOneSimPoint_cast_congr hLQ _ _ hβ_eq _ (hWdeck.trans h1.1), ← pointCast_trans
      hWdeck h1.1, yOneSimPointOfAlgHom_comp_deck h4 hLQ hℓQ ex1.choose c, map_nsmul, h1.2]
  rw [hQ2_eq]; exact (addSubgroup_eq_of_le_of_natCard_eq (AddSubgroup.zmultiples_le.mpr
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val.val : ℤ), natCast_zsmul _ _⟩))
    (Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord1]; exact hℓ.out.ne_zero))
    (by rw [Nat.card_zmultiples, Nat.card_zmultiples, ← hQ2_eq, hord2, hord1])).symm
private theorem hecke_algHom_surj_of_point (Ω : Type) [Field Ω] [DecidableEq Ω] [CharZero Ω]
  [IsAlgClosed Ω] (P_Q : Y1RatCoordRing L →ₐ[ℚ] Ω) (hPQ_inj : Function.Injective P_Q) [Algebra
  (Y1RatFunctionField L) (yOneHeckeField ℚ L ℓ h4 hℓQ)] (hAlgH : ∀ z, algebraMap (Y1RatFunctionField
  L) (yOneHeckeField ℚ L ℓ h4 hℓQ) z = heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z) [Algebra
  (Y1RatFunctionField L) Ω] (hAlgΩ : ∀ z, algebraMap (Y1RatFunctionField L) Ω z =
  IsFractionRing.liftAlgHom hPQ_inj z) (σ : yOneHeckeField ℚ L ℓ h4 hℓQ →ₐ[Y1RatFunctionField L] Ω)
  : ∃ (Q : (yOneCurveOfAlgHom P_Q).toAffine.Point), addOrderOf Q = ℓ ∧ ∀ (QC : (yOneCurveOfAlgHom
  P_Q).toAffine.Point) (hordQC : addOrderOf QC = ℓ), AddSubgroup.zmultiples QC =
  AddSubgroup.zmultiples Q → ∀ x : yOneHeckeField ℚ L ℓ h4 hℓQ, (hecke_algHom_mk_of_point h4 hℓL hLQ
  hℓQ d Ω P_Q hPQ_inj QC hordQC).choose (algebraMap _ (yOneSimFuncField ℚ L ℓ) x) = σ x
  := by classical
  let F₀ := Y1RatFunctionField L; let H := yOneHeckeField ℚ L ℓ h4 hℓQ
  let K := yOneSimFuncField ℚ L ℓ; let W := yOneCurveOfAlgHom P_Q
  have hordP := addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hLQ P_Q; let L₀ :=
    (yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ).fieldRange
  let incL₀H : L₀ →+* H :=
    { toFun := fun x ↦ ⟨x.1, by
        rcases x.2 with ⟨z, hz⟩; rw [← hz]; change yOneSimForgetFieldHom ℚ L ℓ hLQ hℓQ z ∈ H
        rw [← coe_heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z]; exact (heckeFirstMap _ _ _ _ _ _ z).2⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let _ : Algebra L₀ H := incL₀H.toAlgebra; have _ : IsScalarTower L₀ H K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have _ := finiteDimensional_yOneSimFuncField ℚ L ℓ
    hLQ hℓQ; have _ := FiniteDimensional.right L₀ H K
  obtain ⟨βK, hβK_H⟩ := exists_ringHom_extend_of_finite (H := H) (K := K) (Ω := Ω) σ.toRingHom
  let β : yOneSimCoordRing ℚ L ℓ →ₐ[ℚ] Ω :=
    { toRingHom := βK.comp (algebraMap _ K), commutes' := fun q ↦ by
        change βK (algebraMap _ K (algebraMap ℚ _ q)) = _; rw [← IsScalarTower.algebraMap_apply]
        exact RingHom.congr_fun (Subsingleton.elim (βK.comp (algebraMap ℚ K)) _) q }
  have hβ_fg : β.comp (yOneSimForgetCoordHom ℚ L ℓ) = P_Q := AlgHom.ext fun a ↦ by
    change βK (algebraMap (yOneSimCoordRing ℚ L ℓ) K (yOneSimForgetCoordHom ℚ L ℓ a)) = P_Q a
    rw [← yOneSimForgetFieldHom_algebraMap (k := ℚ) (M := L) (q := ℓ) hLQ hℓQ a,
      ← coe_heckeFirstMap ℚ L ℓ h4 hLQ hℓQ, ← hAlgH]
    change βK (algebraMap H K _) = P_Q a; rw [hβK_H, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      σ.commutes, hAlgΩ]; exact IsFractionRing.lift_algebraMap hPQ_inj a
  have hWβ : yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom ℚ L ℓ)) = W := by rw [hβ_fg]
  let Q : W.toAffine.Point := pointCast hWβ (yOneSimPointOfAlgHom hLQ β)
  have hordQ := (addOrderOf_pointCast hWβ _).trans (addOrderOf_yOneSimPointOfAlgHom hLQ hℓQ β)
  refine ⟨Q, hordQ, fun QC hordQC hCeq x ↦ ?_⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hCeq ▸ AddSubgroup.mem_zmultiples QC)
  let c : (ZMod ℓ)ˣ := (isUnit_iff_ne_zero.mpr fun h0 ↦ hℓ.out.ne_one <| hordQC.symm.trans <| by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).mp h0; rw [show QC = 0 by rw [← hm,
      hk, mul_comm, mul_zsmul, natCast_zsmul, ← hordQ, addOrderOf_nsmul_eq_zero, smul_zero],
      addOrderOf_zero]).unit
  have hQ_eq : QC = c.val.val • Q := by
    rw [← hm]; obtain ⟨k, hk⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by simp [c] : ((c.val.val : ℤ) : ZMod ℓ) = m)).symm.dvd
    rw [show m = (c.val.val : ℤ) + (ℓ : ℤ) * (-k) by linarith, add_zsmul, mul_comm (ℓ : ℤ) (-k),
      mul_zsmul, show (ℓ : ℤ) • Q = 0 by rw [natCast_zsmul, ← hordQ, addOrderOf_nsmul_eq_zero],
      smul_zero, add_zero, natCast_zsmul]
  let exC := existsUnique_yOneSimAlgHom_of_tate (k := ℚ) (K := Ω) h4 hLQ hℓQ hordP hordQC
  have hβC_eq : exC.choose = β.comp (yOneSimDeckCoordAut ℚ L ℓ h4 hℓQ c).toAlgHom := by
    have hdeck_fg : (yOneSimDeckCoordAut ℚ L ℓ h4 hℓQ c).toAlgHom.comp (yOneSimForgetCoordHom ℚ L ℓ)
      = yOneSimForgetCoordHom ℚ L ℓ := AlgHom.ext (yOneSimDeckCoordAut_forget ℚ L ℓ h4 hℓQ c)
    refine (exC.choose_spec.2 _ exC.choose_spec.1).trans (exC.choose_spec.2 _ ⟨by
      rw [AlgHom.comp_assoc, hdeck_fg, hWβ], by rw [← pointCast_trans (by rw [AlgHom.comp_assoc,
        hdeck_fg]) hWβ, yOneSimPointOfAlgHom_comp_deck h4 hLQ hℓQ β c, map_nsmul, hQ_eq]⟩).symm
  let mkC := hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj QC hordQC
  have hβCK_eq : mkC.choose.toRingHom = βK.comp (yOneSimDeckFuncAut ℚ L ℓ h4 hℓQ c).toRingHom :=
    IsFractionRing.ringHom_ext (A := yOneSimCoordRing ℚ L ℓ) fun b ↦ by
      change mkC.choose (algebraMap _ K b) = βK (yOneSimDeckFuncAut _ _ _ _ _ c (algebraMap _ K b))
      rw [mkC.choose_spec.choose_spec.2.2 b]; change exC.choose b = _
      rw [hβC_eq, yOneSimDeckFuncAut_algebraMap]; rfl
  change mkC.choose.toRingHom (algebraMap H K x) = σ x; rw [RingHom.congr_fun hβCK_eq]
  change βK (yOneSimDeckFuncAut ℚ L ℓ h4 hℓQ c (algebraMap H K x)) = σ x
  rw [(mem_yOneHeckeField_iff ℚ L ℓ h4 hℓQ (algebraMap H K x)).mp x.2 c]; exact hβK_H x
private theorem hecke_algHom_equiv_ellSubgroups (Ω : Type) [Field Ω] [DecidableEq Ω] [CharZero Ω]
    [IsAlgClosed Ω] (P_Q : Y1RatCoordRing L →ₐ[ℚ] Ω) (hPQ_inj : Function.Injective P_Q)
    [Algebra (Y1RatFunctionField L) (yOneHeckeField ℚ L ℓ h4 hℓQ)]
    (hAlgH : ∀ z, algebraMap (Y1RatFunctionField L) (yOneHeckeField ℚ L ℓ h4 hℓQ) z =
      heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z) [Algebra (Y1RatFunctionField L) Ω]
    (hAlgΩ : ∀ z, algebraMap (Y1RatFunctionField L) Ω z = IsFractionRing.liftAlgHom hPQ_inj z) :
    let F₀ := Y1RatFunctionField L; let H := yOneHeckeField ℚ L ℓ h4 hℓQ
    let W := yOneCurveOfAlgHom P_Q; let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
    ∃ e : {C : AddSubgroup W.toAffine.Point // C ≤ T ∧ Nat.card C = ℓ} ≃ (H →ₐ[F₀] Ω), ∀ C,
      let C_bc : AddSubgroup (W.toAffine⁄Ω).toAffine.Point :=
        C.1.map (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom
      have _ : Finite C_bc := finite_map_equivBaseChangeSelf
        (Nat.finite_of_card_ne_zero (by rw [C.2.2]; exact hℓ.out.ne_zero))
      tateNormalFormCoeffs ⟨Affine.veluCurve W.toAffine C_bc, (Affine.veluIsogeny W.toAffine
        C_bc).toPointHom (tateZeroPoint (a := P_Q (yOneTateA ℚ L)) (b := P_Q (yOneTateB ℚ L)))⟩ =
        (e C d.a', e C d.b') := by classical
  intro F₀ H W T; let K := yOneSimFuncField ℚ L ℓ
  let SubEll := {C : AddSubgroup W.toAffine.Point // C ≤ T ∧ Nat.card C = ℓ}
  have hexQ (C : SubEll) : ∃ Q : W.toAffine.Point, addOrderOf Q = ℓ ∧
      AddSubgroup.zmultiples Q = C.1 := by
    have hfinC := Nat.finite_of_card_ne_zero (by rw [C.2.2]; exact hℓ.out.ne_zero)
    have _ := Finite.one_lt_card_iff_nontrivial.mp (by rw [C.2.2]; exact hℓ.out.one_lt)
    obtain ⟨⟨Q, hQmem⟩, hQne⟩ := exists_ne (0 : C.1)
    have hordQ : addOrderOf Q = ℓ := ((hℓ.out.dvd_iff_eq fun h1 ↦ hQne (Subtype.ext (by
      simpa [h1] using addOrderOf_nsmul_eq_zero Q))).mp
      (addOrderOf_dvd_of_nsmul_eq_zero (natCast_zsmul Q ℓ ▸ C.2.1 hQmem))).symm
    exact ⟨Q, hordQ, addSubgroup_eq_of_le_of_natCard_eq (AddSubgroup.zmultiples_le.mpr hQmem) hfinC
      (by rw [Nat.card_zmultiples, hordQ, C.2.2])⟩
  let toF (C : SubEll) : H →ₐ[F₀] Ω :=
    let mk := hecke_algHom_mk_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj (hexQ C).choose
      (hexQ C).choose_spec.1
    { toRingHom := mk.choose.toRingHom.comp (algebraMap H K), commutes' := fun z ↦ by
        rw [hAlgH, hAlgΩ]; change mk.choose ((heckeFirstMap ℚ L ℓ h4 hLQ hℓQ z : K)) = _
        rw [coe_heckeFirstMap]; exact mk.choose_spec.choose_spec.1 z }
  refine ⟨Equiv.ofBijective toF ⟨fun C₁ C₂ h12 ↦ Subtype.ext <| (hexQ C₁).choose_spec.2.symm.trans
    ((hecke_algHom_inj_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj _ _ (hexQ C₁).choose_spec.1
      (hexQ C₂).choose_spec.1 (AlgHom.congr_fun h12)).trans (hexQ C₂).choose_spec.2), fun σ ↦ by
    obtain ⟨Q, hordQ, hspec⟩ :=
      hecke_algHom_surj_of_point h4 hℓL hLQ hℓQ d Ω P_Q hPQ_inj hAlgH hAlgΩ σ
    let C : SubEll := ⟨AddSubgroup.zmultiples Q, AddSubgroup.zmultiples_le.mpr (by
      change (ℓ : ℤ) • Q = 0; rw [natCast_zsmul, ← hordQ, addOrderOf_nsmul_eq_zero]),
      by rw [Nat.card_zmultiples, hordQ]⟩
    exact ⟨C, AlgHom.ext fun x ↦ hspec _ (hexQ C).choose_spec.1 (hexQ C).choose_spec.2 x⟩⟩,
    fun C ↦ ?_⟩
  dsimp only; let hQC := hexQ C; let QC := hQC.choose; let mk := hecke_algHom_mk_of_point h4 hℓL
    hLQ hℓQ d Ω P_Q hPQ_inj QC hQC.choose_spec.1; let _ := d.isElliptic
  have _ : Finite (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
      ((heckeUnivCurve ℚ L ℓ h4 hLQ hℓQ)⁄K).toAffine d.simPoint)) :=
    finite_zmultiples_of_addOrderOf hℓ.out.two_le ((AddEquiv.addOrderOf_eq _ _).trans d.hordQ_sim)
  have hΦ_eq : C.1.map (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom =
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine QC) := by
    rw [← hQC.choose_spec.2, AddMonoidHom.map_zmultiples]; rfl
  have _ : Finite (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W.toAffine QC)) :=
    finite_zmultiples_of_addOrderOf hℓ.out.two_le ((AddEquiv.addOrderOf_eq
      (Affine.Point.equivBaseChangeSelf W.toAffine) QC).trans hQC.choose_spec.1)
  have _ : Finite (C.1.map (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom) :=
    hΦ_eq ▸ inferInstance
  exact (tateNormalFormCoeffs_velu_congr hΦ_eq _).trans (veluTate_map_a_b_eq_velu d.ψ d.ψ_pt
    d.simPoint d.veluChange d.hCK d.ψ_mapK mk.choose.toRingHom W mk.choose_spec.choose _
    (tateZeroPoint_eq.trans (pointCast_tateZeroPoint_doubleMap mk.choose.toRingHom
      mk.choose_spec.choose _)) QC mk.choose_spec.choose_spec.2.1)
end HeckeSubgroupEquiv
private theorem exists_valuation_extension_algClosure (K_loc : Type) [Field K_loc] [ValuativeRel
  K_loc] [TopologicalSpace K_loc] [IsNonarchimedeanLocalField K_loc] (ℓ : ℕ) [CharP
  𝓀[K_loc] ℓ] : ∃ (Γ₀ : Type) (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation
  (AlgebraicClosure K_loc) Γ₀), (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
  (ValuativeRel.valuation K_loc) ∧ CharP (ResidueField v.valuationSubring) ℓ ∧ IsAlgClosed
  (ResidueField v.valuationSubring) := by
  let Ω := AlgebraicClosure K_loc; let E₀ : Subfield Ω := (algebraMap K_loc Ω).fieldRange
  let A_loc := (ValuativeRel.valuation K_loc).valuationSubring
  let e₀ : K_loc ≃+* E₀ := RingEquiv.ofBijective (algebraMap K_loc Ω).rangeRestrictField ⟨fun _ _ h
    ↦ (algebraMap K_loc Ω).injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let V₀ : ValuationSubring E₀ := A_loc.comap e₀.symm.toRingHom
  obtain ⟨V, hVcomap, -⟩ := exists_valuationSubring_dominating_isAlgebraic_residueField E₀ V₀
  have hV_eq := ValuationSubring.valuationSubring_valuation V; have _ :=
    isAlgClosed_residueField_of_isAlgClosed V; let eV : ResidueField V.valuation.valuationSubring
    ≃+* ResidueField V := ResidueField.mapEquiv (RingEquiv.subringCongr (congrArg _ hV_eq))
  refine ⟨V.ValueGroup, inferInstance, V.valuation, by
    rw [Valuation.isEquiv_iff_val_le_one]; intro x
    change V.valuation (algebraMap K_loc Ω x) ≤ 1 ↔ ValuativeRel.valuation K_loc x ≤ 1
    rw [← Valuation.mem_valuationSubring_iff, hV_eq]
    exact (show e₀ x ∈ V.comap E₀.subtype ↔ e₀ x ∈ V₀ by rw [hVcomap]).trans (by simp [V₀]; rfl),
    ?_, IsAlgClosed.of_ringEquiv _ _ eV.symm⟩
  let e0sub : V₀ ≃+* A_loc :=
    { toFun := fun x ↦ ⟨e₀.symm x.1, x.2⟩, invFun := fun x ↦ ⟨e₀ x.1, by simp [V₀]⟩,
      left_inv := fun _ ↦ Subtype.ext (e₀.apply_symm_apply _), right_inv := fun _ ↦ Subtype.ext
        (e₀.symm_apply_apply _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have _ := ((ResidueField.mapEquiv (e0sub.trans (RingEquiv.subringCongr (show A_loc.toSubring =
    𝒪[K_loc] from Subring.ext fun x ↦ (Valuation.mem_integer_iff (ValuativeRel.valuation K_loc)
      x).symm)))).toRingHom.charP_iff_charP ℓ).mpr inferInstance
  have _ := isLocalHom_restrict_of_comap_eq E₀.subtype V₀ V hVcomap
  have _ := ((ResidueField.map (valSubringRestrict E₀.subtype V₀ V fun _ hx ↦
    mem_of_comap_eq hVcomap hx)).charP_iff_charP ℓ).mp inferInstance
  exact (eV.toRingHom.charP_iff_charP ℓ).mpr inferInstance
/-- Every element of `ℚ ⊗[ZLocAt ℓ] A` has a positive natural multiple of the form `1 ⊗ₜ x`. -/
public theorem exists_nat_smul_eq_one_tmul {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A]
    [Algebra (ZLocAt ℓ) A] (t : ℚ ⊗[ZLocAt ℓ] A) :
    ∃ (n : ℕ) (_ : n ≠ 0) (x : A), (n : ℚ) • t = (1 : ℚ) ⊗ₜ[ZLocAt ℓ] x := by
  have hq (m : ℤ) : (m : ℚ) = (m : ZLocAt ℓ) • 1 := by simp [Algebra.smul_def]
  have hqN (n : ℕ) : (n : ℚ) = (n : ZLocAt ℓ) • 1 := by simp [Algebra.smul_def]
  exact TensorProduct.inductionOn t (fun q a ↦ ⟨q.den, q.den_ne_zero, (q.num : A) * a, by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, Rat.mul_den_eq_num, hq q.num,
      TensorProduct.smul_tmul, Algebra.smul_def, map_intCast]⟩) fun _ _ ⟨n₁, hn₁, x₁, h₁⟩
      ⟨n₂, hn₂, x₂, h₂⟩ ↦ ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, (n₂ : A) * x₁ + (n₁ : A) * x₂, by
    rw [Nat.cast_mul, smul_add, mul_comm (n₁ : ℚ) n₂, mul_smul, h₁, mul_comm (n₂ : ℚ) n₁,
      mul_smul, h₂, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      _root_.mul_one, _root_.mul_one, hqN n₂, hqN n₁, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_add, Algebra.smul_def, Algebra.smul_def,
      map_natCast, map_natCast]⟩
private theorem y1CoordRing_extend_rat_of_localInt (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4
  ≤ L) (hℓL : ¬ ℓ ∣ L) (K_loc : Type) [Field K_loc] [ValuativeRel K_loc]
  [CharZero K_loc] (P_O : Y1CoordRing (ZLocAt ℓ) L →+* 𝒪[K_loc]) (hPO_inj : Function.Injective P_O)
  : ∃ P_Q : Y1RatCoordRing L →ₐ[ℚ] K_loc, Function.Injective P_Q ∧ ∀ x : Y1CoordRing (ZLocAt ℓ) L,
  P_Q (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4 x) = algebraMap 𝒪[K_loc] K_loc (P_O x) := by
  let A_Z := Y1CoordRing (ZLocAt ℓ) L
  let _ : Algebra (ZLocAt ℓ) K_loc := ((algebraMap ℚ K_loc).comp (algebraMap _ ℚ)).toAlgebra
  have _ : IsScalarTower (ZLocAt ℓ) ℚ K_loc := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P_K_alg : A_Z →ₐ[ZLocAt ℓ] K_loc := ⟨(algebraMap 𝒪[K_loc] K_loc).comp P_O, fun r ↦
    RingHom.congr_fun (zLocAt_ringHom_eq (((algebraMap 𝒪[K_loc] K_loc).comp P_O).comp
      (algebraMap _ A_Z)) (algebraMap _ K_loc)) r⟩
  let f_Q := Algebra.TensorProduct.lift (Algebra.ofId ℚ K_loc) P_K_alg fun _ _ ↦ Commute.all _ _
  let eBC := y1CoordRingBaseChangeEquiv (ZLocAt ℓ) ℚ L h4 (isUnit_natCast_zLocAt L ℓ hℓL)
  have hfQ_tmul (x : A_Z) : f_Q ((1 : ℚ) ⊗ₜ[ZLocAt ℓ] x) = algebraMap 𝒪[K_loc] K_loc (P_O x) :=
    by rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]; rfl
  have hfQ_inj : Function.Injective f_Q := (injective_iff_map_eq_zero f_Q).mpr fun t ht ↦ by
    obtain ⟨n, hn0, x, hnt⟩ := exists_nat_smul_eq_one_tmul (ℓ := ℓ) t
    have hfx : f_Q ((1 : ℚ) ⊗ₜ[ZLocAt ℓ] x) = 0 := by rw [← hnt, map_smul, ht, smul_zero]
    rw [hfQ_tmul] at hfx; have hx0 : x = 0 := hPO_inj (IsFractionRing.injective 𝒪[K_loc] K_loc
      (by rw [map_zero, map_zero]; exact hfx))
    rw [hx0, TensorProduct.tmul_zero] at hnt; rw [← show (n : ℚ)⁻¹ • ((n : ℚ) • t) = t by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_smul], hnt, smul_zero]
  exact ⟨f_Q.comp eBC.symm.toAlgHom, hfQ_inj.comp eBC.symm.injective, fun x ↦ (congrArg f_Q
    (eBC.symm_apply_eq.mpr (by rw [y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]))
    ).trans (hfQ_tmul x)⟩
/-- `Y1EllRatFunctionField` is finite-dimensional over `Y1RatFunctionField`. -/
public theorem finiteDimensional_y1EllRat_over_rat {L ℓ : ℕ} [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) [hd1 : IsDomain (Y1RatCoordRing L)]
    [hd2 : IsDomain (Y1EllRatCoordRing hL hℓ.two_le)] :
    let _ : Algebra (Y1RatFunctionField L) (Y1EllRatFunctionField hL hℓ.two_le) :=
      (y1RatHeckeComap₁ hL hℓ hcop).toAlgebra
    FiniteDimensional (Y1RatFunctionField L) (Y1EllRatFunctionField hL hℓ.two_le) :=
  (show ∀ {d1 d1' : IsDomain (Y1RatCoordRing L)} {d2 d2' : IsDomain (Y1EllRatCoordRing hL
      hℓ.two_le)}, d1 = d1' → d2 = d2' →
      ( let _ := d1; let _ := d2
        let _ : Algebra (Y1RatFunctionField L) _ := (y1RatHeckeComap₁ hL hℓ hcop).toAlgebra
        FiniteDimensional (Y1RatFunctionField L) (Y1EllRatFunctionField hL hℓ.two_le)) →
      ( let _ := d1'; let _ := d2'
        let _ : Algebra (Y1RatFunctionField L) _ := (y1RatHeckeComap₁ hL hℓ hcop).toAlgebra
        FiniteDimensional (Y1RatFunctionField L) (Y1EllRatFunctionField hL hℓ.two_le)) from by
    rintro _ _ _ _ rfl rfl h; exact h)
    (@Subsingleton.elim _ _ hd1 (ModularCurveCover.isDomain_y1CoordRing_rat L (by omega)))
    (@Subsingleton.elim _ _ hd2 (isDomain_y1EllRatCoordRing hL hℓ hcop)) (by
    let _ := ModularCurveCover.isDomain_y1CoordRing_rat L (by omega); let _ :=
      isDomain_y1EllRatCoordRing hL hℓ hcop; let φ := y1RatHeckeComap₁ hL hℓ hcop
    let _ : Algebra (Y1RatFunctionField L) (Y1EllRatFunctionField hL hℓ.two_le) := φ.toAlgebra
    have _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
    let e0 := (AlgEquiv.ofInjectiveField φ).toRingEquiv
    let _ : Algebra (Y1RatFunctionField L) φ.fieldRange := e0.toRingHom.toAlgebra
    have _ : IsScalarTower (Y1RatFunctionField L) φ.fieldRange
        (Y1EllRatFunctionField hL hℓ.two_le) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ := Module.Finite.of_surjective (⟨⟨e0, e0.map_add⟩, e0.map_mul⟩ :
      Y1RatFunctionField L →ₗ[Y1RatFunctionField L] φ.fieldRange) e0.surjective
    exact FiniteDimensional.trans (Y1RatFunctionField L) φ.fieldRange _)
/-- Local ring inclusion `𝒪[K_loc] →+* v.valuationSubring` for `v` extending `K_loc`. -/
public def localIntInc {K_loc : Type} [Field K_loc] [ValuativeRel K_loc] {Γv : Type}
    [LinearOrderedCommGroupWithZero Γv] (v : Valuation (AlgebraicClosure K_loc) Γv)
    (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
      (ValuativeRel.valuation K_loc)) : 𝒪[K_loc] →+* v.valuationSubring where
  toFun a := ⟨algebraMap K_loc (AlgebraicClosure K_loc) a.1, (v.mem_valuationSubring_iff _).mpr <|
      hv.le_one_iff_le_one.mpr ((Valuation.mem_integer_iff _ _).mp a.2)⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
/-- Coercion of `localIntInc v hv` agrees with `algebraMap K_loc (AlgebraicClosure K_loc)`. -/
@[simp] public theorem coe_localIntInc {K_loc : Type} [Field K_loc] [ValuativeRel K_loc]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] (v : Valuation (AlgebraicClosure K_loc) Γv)
    (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
      (ValuativeRel.valuation K_loc)) (a : 𝒪[K_loc]) : ((localIntInc v hv a : v.valuationSubring) :
      AlgebraicClosure K_loc) = algebraMap K_loc (AlgebraicClosure K_loc) a.1 := by rfl
/-- `localIntInc v hv` is a local ring homomorphism. -/
public theorem isLocalHom_localIntInc {K_loc : Type} [Field K_loc] [ValuativeRel K_loc]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] (v : Valuation (AlgebraicClosure K_loc) Γv)
    (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
      (ValuativeRel.valuation K_loc)) : IsLocalHom (localIntInc v hv) := ⟨fun a ha ↦ by
  by_contra hnu; have hvlt : v (localIntInc v hv a : AlgebraicClosure K_loc) < 1 :=
    hv.lt_one_iff_lt_one.mpr ((Valuation.Integer.not_isUnit_iff_valuation_lt_one
      (v := ValuativeRel.valuation K_loc) (x := a)).mp hnu)
  exact (mem_maximalIdeal _).mp ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hvlt) ha⟩
/-- Universal Tate evaluation under `localDiamondCoordAut` for a variable change `C`. -/
public theorem localDiamond_tate {k K : Type} [CommRing k] [Field K] [Algebra k K] [DecidableEq K]
  {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (f : Y1CoordRing k M →ₐ[k] K) (u : (ZMod
  M)ˣ) (C : VariableChange K) {a' b' : K} [(tateNormalForm a' b').IsElliptic] (hC : C •
  yOneCurveOfAlgHom f = tateNormalForm a' b') (hCu : (Affine.Point.addEquivVariableChange
  (yOneCurveOfAlgHom f) C).symm (u.val.val • tateZeroPoint) = pointCast hC.symm (tateZeroPoint (a :=
  a') (b := b'))) : f (localDiamondCoordAut k M h4 u (yOneTateA k M)) = a' ∧ f (localDiamondCoordAut
  k M h4 u (yOneTateB k M)) = b' := by
  have _ : IsAffine (EllObj.yOne (Spec (.of k)) M).base :=
    EllObj.isAffine_yOne_base _ M (natCast_residueField_ne_zero_of_isUnit hMk)
  let W := yOneCurveOfAlgHom f; have hcop : Nat.Coprime u.val.val M := (ZMod.natCast_zmod_val
    u.val ▸ ZMod.isUnit_iff_coprime u.val.val M).mp u.isUnit
  have hordu : addOrderOf (u.val.val • (tateZeroPoint (a := f (yOneTateA k M))
      (b := f (yOneTateB k M)))) = M := by rw [addOrderOf_nsmul' _ fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop; omega, addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4
    hMk f, Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
  have hord' : addOrderOf (tateZeroPoint (a := a') (b := b')) = M := by
    have h1 := AddEquiv.addOrderOf_eq (Affine.Point.addEquivVariableChange W C).symm
      (u.val.val • tateZeroPoint); rw [hCu, addOrderOf_pointCast] at h1; exact h1.trans hordu
  obtain ⟨fu, ⟨hfua, hfub⟩, _⟩ := existsUnique_yOneAlgHom_of_tate h4 hMk hord'
  let W' := yOneCurveOfAlgHom fu; have hW : W' = C • W := by
    rw [hC]; simp [W', yOneCurveOfAlgHom, hfua, hfub]
  let tot : W.toEllipticCurveGeom.carrier ⟶ W'.toEllipticCurveGeom.carrier :=
    (toEllipticCurveGeomIso W).hom ≫ (W.projModelVariableChangeIso C).inv ≫
      eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫ (toEllipticCurveGeomIso W').inv
  have hinv_str (V : WeierstrassCurve K) [V.IsElliptic] :=
    (Iso.inv_comp_eq _).mpr (toEllipticCurveGeomIso_hom_projModelOver V).symm
  have hzero_inv (V : WeierstrassCurve K) [V.IsElliptic] :=
    (Iso.comp_inv_eq _).mpr (zero_toEllipticCurveGeomIso_hom V).symm
  have hpb : IsPullback tot W.toEllipticCurveGeom.structureMap W'.toEllipticCurveGeom.structureMap
      (𝟙 (Spec (.of K))) := IsPullback.of_horiz_isIso ⟨by
    simp only [tot, Category.assoc, hinv_str, Category.comp_id]
    rw [(show ∀ (V : WeierstrassCurve K) (hV : V = C • W), eqToHom
      (congrArg WeierstrassCurve.projModel hV.symm) ≫ V.projModelOver = (C • W).projModelOver
      from by rintro _ rfl; simp) W' hW, (Iso.inv_comp_eq _).mpr
      (projModelVariableChangeIso_hom_projModelOver W C).symm,
      toEllipticCurveGeomIso_hom_projModelOver]⟩
  have hzero : W.toEllipticCurveGeom.zero ≫ tot = 𝟙 _ ≫ W'.toEllipticCurveGeom.zero := by
    have hinv0 := (Iso.comp_inv_eq (W.projModelVariableChangeIso C)).mpr
      (projModelZero_projModelVariableChangeIso_hom W C).symm; have h1 := (show ∀ (V :
      WeierstrassCurve K) (hV : V = C • W), (C • W).projModelZero ≫ eqToHom (congrArg
      WeierstrassCurve.projModel hV.symm) = V.projModelZero by rintro _ rfl; simp) W' hW
    simp only [tot, Category.id_comp, zero_toEllipticCurveGeomIso_hom_assoc, reassoc_of% hinv0,
      reassoc_of% h1, hzero_inv]
  let e : yOneEllObjOfAlgHom f ⟶ yOneEllObjOfAlgHom fu :=
    ⟨𝟙 _, Category.id_comp _, tot, hpb, hzero⟩
  have he_pt (R : W'.toAffine.Point) : (W.toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback e.isPullback e.zero_total
        (W'.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R)))).toAdd =
        Affine.Point.addEquivVariableChange W C (pointCast hW R) := by
    apply (Affine.Point.addEquivVariableChange W C).symm.injective; rw [AddEquiv.symm_apply_apply,
      ← toEllipticCurveGeomPointsMulEquiv_pointsPullback_variableChange W C]
    let tot_inv := (toEllipticCurveGeomIso (C • W)).hom ≫ (W.projModelVariableChangeIso C).hom ≫
      (toEllipticCurveGeomIso W).inv
    have hpb_inv : IsPullback tot_inv (C • W).toEllipticCurveGeom.structureMap
        W.toEllipticCurveGeom.structureMap (𝟙 _) := IsPullback.of_horiz_isIso
      ⟨by simp [tot_inv, hinv_str]⟩; have h0_inv : (C • W).toEllipticCurveGeom.zero ≫ tot_inv =
      𝟙 _ ≫ W.toEllipticCurveGeom.zero := by simp [tot_inv, hzero_inv]
    rw [show EllipticCurveGeom.pointsPullback hpb_inv h0_inv (EllipticCurveGeom.pointsPullback
        e.isPullback e.zero_total (W'.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R))) =
        (C • W).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (pointCast hW R)) by
      rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]; apply (cancel_mono e.total).mp
      rw [Category.assoc, show tot_inv ≫ e.total = (toEllipticCurveGeomIso (C • W)).hom ≫ eqToHom
          (congrArg WeierstrassCurve.projModel hW.symm) ≫ (toEllipticCurveGeomIso W').inv by
          simp [tot_inv, e, tot], Category.id_comp,
        EllipticCurveGeom.pointsPullback_left_comp e.isPullback e.zero_total]
      simp only [e, Category.id_comp, toAdd_ofAdd, Category.assoc, Iso.inv_hom_id_assoc,
        WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
      rw [← Category.assoc]; exact congrArg (· ≫ (toEllipticCurveGeomIso W').inv) ((show ∀
        (V : WeierstrassCurve K) [V.IsElliptic] (hV : V = C • W) (S : V.toAffine.Point),
          ((C • W).projModelPointsEquiv.symm (pointCast hV S)).1 ≫
            eqToHom (congrArg WeierstrassCurve.projModel hV.symm) =
          (V.projModelPointsEquiv.symm S).1 from by rintro _ _ rfl _; simp) W' hW R),
      MulEquiv.apply_symm_apply, toAdd_ofAdd]
  have hpp_comp {X Y Z : EllObj (Spec (.of k))} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (P) :
      EllipticCurveGeom.pointsPullback g₁.isPullback g₁.zero_total (EllipticCurveGeom.pointsPullback
        g₂.isPullback g₂.zero_total P) = EllipticCurveGeom.pointsPullback
        (g₁ ≫ g₂).isPullback (g₁ ≫ g₂).zero_total P := by
    rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base,
      ← Category.assoc, EllipticCurveGeom.pointsPullback_left_comp, Category.assoc,
      EllipticCurveGeom.pointsPullback_left_comp, Category.assoc]
  have hPu : (yOneEllObjOfAlgHom f).curve.IsOfNaiveExactOrder
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (u.val.val • tateZeroPoint))) M := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      W.toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd (u.val.val • tateZeroPoint))
    rwa [orderOf_ofAdd_eq_addOrderOf, hordu] at h1
  have heq_hom : e ≫ yOneEllHomOfAlgHom hMk fu =
      yOneEllHomOfAlgHom hMk f ≫ yOneDiamondEllHom (Spec (.of k)) M h4 u :=
    (EllObj.existsUnique_hom_yOne h4 hPu).unique (by
      rw [Category.assoc, ← hpp_comp, yOneEllHomOfAlgHom_pointsPullback_universalTate hMk fu]
      apply W.toEllipticCurveGeomPointsMulEquiv.injective; rw [MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, he_pt]
      apply (Affine.Point.addEquivVariableChange W C).symm.injective
      rw [AddEquiv.symm_apply_apply, hCu, tateZeroPoint_eq, tateZeroPoint_eq, pointCast_some,
        pointCast_some]) (by rw [Category.assoc, ← hpp_comp, yOneDiamondEllHom_pointsPullback _ M h4
      u, map_pow, yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk f, ← map_pow, ← ofAdd_nsmul])
  have hbase := congrArg EllObj.Hom.base heq_hom; simp only [EllObj.comp_base, e,
    Category.id_comp] at hbase
  rw [yOneEllHomOfAlgHom_base hMk fu, yOneEllHomOfAlgHom_base hMk f, Category.assoc,
    show (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv ≫ (yOneDiamondEllHom (Spec (.of k)) M
        h4 u).base = Spec.map (CommRingCat.ofHom (localDiamondCoordAut k M h4 u).toRingHom) ≫
        (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, show CommRingCat.ofHom
          (localDiamondCoordAut k M h4 u).toRingHom = (yOneDiamondEllHom _ M h4 u).base.appTop from
          CommRingCat.hom_ext (RingHom.ext (localDiamondCoordAut_apply k M h4 u))]
      exact Scheme.toSpecΓ_naturality (yOneDiamondEllHom (Spec (.of k)) M h4 u).base,
    ← Category.assoc, ← Spec.map_comp] at hbase
  have hfeq (x : Y1CoordRing k M) : f (localDiamondCoordAut k M h4 u x) = fu x := (congrArg (fun
    g : CommRingCat.of _ ⟶ .of K ↦ g.hom x) (Spec.map_injective ((cancel_mono (EllObj.yOne
      (Spec (.of k)) M).base.isoSpec.inv).mp hbase))).symm
  exact ⟨(hfeq _).trans hfua, (hfeq _).trans hfub⟩
private lemma ordinary_lift_tate_reductions {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
  (hL_zmod : IsUnit (L : ZMod ℓ)) {k_res : Type} [Field k_res] [DecidableEq k_res] [Algebra (ZMod ℓ)
  k_res] (ψ_res : Y1CoordRing (ZMod ℓ) L →ₐ[ZMod ℓ] k_res) {W_k : WeierstrassCurve k_res}
  [W_k.IsElliptic] (hW_k_eq : W_k = yOneCurveOfAlgHom ψ_res) (P_k P₀_k : W_k.toAffine.Point) (u_ℓ :
  (ZMod L)ˣ) (hu_ℓ : (u_ℓ.val.val : ZMod L) = ℓ) (hredP₀ : P₀_k = pointCast hW_k_eq.symm
  (tateZeroPoint (a := ψ_res (yOneTateA (ZMod ℓ) L)) (b := ψ_res (yOneTateB (ZMod ℓ) L)))) (hPk_eq :
  P_k = ℓ • P₀_k) (h2P : 2 • P_k ≠ 0) (h3P : 3 • P_k ≠ 0) : tateNormalFormCoeffs ⟨W_k, P₀_k⟩ =
  (ψ_res (yOneTateA (ZMod ℓ) L), ψ_res (yOneTateB (ZMod ℓ) L)) ∧ tateNormalFormCoeffs ⟨W_k, P_k⟩ =
  (ψ_res (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (yOneTateA (ZMod ℓ) L)), ψ_res
  (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (yOneTateB (ZMod ℓ) L))) := by
  subst hW_k_eq; simp only [pointCast_refl] at hredP₀; refine ⟨?_, ?_⟩
  · rw [hredP₀]
    have hb := (isUnit_of_isUnit_tateNormalForm_Δ (yOneCurveOfAlgHom ψ_res).isUnit_Δ).ne_zero
    rw [show (⟨yOneCurveOfAlgHom ψ_res, tateZeroPoint⟩ : PointedWeierstrassCurve k_res) =
      PointedWeierstrassCurve.tateNormalForm (ψ_res (yOneTateA (ZMod ℓ) L)) hb by
        rw [tateNormalForm_def]
        exact PointedWeierstrassCurve.ext_cast rfl (by simp [tateZeroPoint_eq]),
      tateNormalFormCoeffs_tateNormalForm]
  · have hPk_cast : P_k = u_ℓ.val.val • tateZeroPoint (a := ψ_res (yOneTateA (ZMod ℓ) L))
        (b := ψ_res (yOneTateB (ZMod ℓ) L)) := (hPk_eq.trans (congrArg (ℓ • ·) hredP₀)).trans
      (nsmul_eq_nsmul_iff_modEq.mpr ((addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hL_zmod
        ψ_res).symm ▸ (ZMod.natCast_eq_natCast_iff _ _ _).mp hu_ℓ)).symm
    let X_u : PointedWeierstrassCurve k_res := ⟨yOneCurveOfAlgHom ψ_res,
      u_ℓ.val.val • tateZeroPoint⟩; rw [hPk_cast]
    obtain ⟨_, C, hCX, -⟩ := existsUnique_smul_eq_tateNormalForm X_u
      (by dsimp only [X_u]; rwa [← hPk_cast]) (by dsimp only [X_u]; rwa [← hPk_cast])
    rw [tateNormalForm_def] at hCX; have hC : C • yOneCurveOfAlgHom ψ_res = tateNormalForm
      X_u.tateNormalFormCoeffs.1 X_u.tateNormalFormCoeffs.2 := congrArg curve hCX
    have _ : (tateNormalForm X_u.tateNormalFormCoeffs.1 X_u.tateNormalFormCoeffs.2).IsElliptic :=
      hC ▸ inferInstance
    have hdiam := localDiamond_tate h4 hL_zmod ψ_res u_ℓ C hC (by
      have h2 := congrArg (pointCast hC.symm) (pointed_tateNormalForm_smul_pt hCX hC)
      rwa [pointCast_trans, pointCast_refl] at h2)
    exact Prod.ext hdiam.1.symm hdiam.2.symm
/-- Lifts ordinary `ψ_k` (`j ≠ 0, 1728`) and reduces all `ℓ + 1` Hecke conjugates modulo `v`. -/
public theorem ordinary_lift_hecke_roots_spec (L ℓ : ℕ) [NeZero L] [NeZero ℓ] [hℓ : Fact ℓ.Prime]
    (hL : 5 ≤ L) (hℓL : ¬ ℓ ∣ L)
    (K_loc : Type) [Field K_loc] [ValuativeRel K_loc] [TopologicalSpace K_loc]
    [IsNonarchimedeanLocalField K_loc] [Algebra ℚ_[ℓ] K_loc] [ValuativeExtension ℚ_[ℓ] K_loc]
    [CharZero K_loc] [CharP 𝓀[K_loc] ℓ] [Algebra (ZMod ℓ) 𝓀[K_loc]]
    (hℓ_unram : Irreducible (ℓ : 𝒪[K_loc]))
    (ψ_k : Y1CoordRing (ZMod ℓ) L →ₐ[ZMod ℓ] 𝓀[K_loc])
    (hj0 : ψ_k (y1JInvariant (ZMod ℓ) L) ≠ 0) (hj1728 : ψ_k (y1JInvariant (ZMod ℓ) L) ≠ 1728)
    (hord : (tateNormalForm (ψ_k (y1CoordA (ZMod ℓ) L (by omega)))
      (ψ_k (y1CoordB (ZMod ℓ) L (by omega)))).IsOrdinary ℓ)
    [IsDomain (Y1RatCoordRing L)] [IsDomain (Y1EllRatCoordRing hL hℓ.out.two_le)] :
    have h4 : 4 ≤ L := Nat.le_of_succ_le hL
    have hcop : Nat.Coprime ℓ L := hℓ.out.coprime_iff_not_dvd.mpr hℓL
    let u_ℓ : (ZMod L)ˣ := ZMod.unitOfCoprime ℓ hcop; let A_Z := Y1CoordRing (ZLocAt ℓ) L
    let A_F := Y1CoordRing (ZMod ℓ) L; let F₀ := Y1RatFunctionField L
    let E₀ := Y1EllRatFunctionField hL hℓ.out.two_le
    let redA : A_Z →+* A_F := y1CoordRingMap (zLocAtToZMod ℓ) L h4
    let ιZ : A_Z →+* F₀ :=
      (algebraMap (Y1RatCoordRing L) F₀).comp (y1CoordRingMap (algebraMap (ZLocAt ℓ) ℚ) L h4)
    let _ : Algebra F₀ E₀ := (y1RatHeckeComap₁ hL hℓ.out hcop).toAlgebra
    ∃ (P_O : A_Z →+* 𝒪[K_loc]) (P_K : F₀ →+* K_loc)
      (H : Type) (_ : Field H) (_ : Algebra F₀ H) (_ : FiniteDimensional F₀ H)
      (aH bH : H) (Γv : Type) (_ : LinearOrderedCommGroupWithZero Γv)
      (v : Valuation (AlgebraicClosure K_loc) Γv)
      (hv : (v.comap (algebraMap K_loc (AlgebraicClosure K_loc))).IsEquiv
        (ValuativeRel.valuation K_loc)) (_ : CharP (ResidueField v.valuationSubring) ℓ),
      let _ : Algebra F₀ (AlgebraicClosure K_loc) :=
        ((algebraMap K_loc (AlgebraicClosure K_loc)).comp P_K).toAlgebra
      have _ := isLocalHom_localIntInc v hv
      let ι_res := ResidueField.map (localIntInc v hv)
      (∀ x : A_Z, residue 𝒪[K_loc] (P_O x) = ψ_k (redA x)) ∧
      (∀ x : A_Z, P_K (ιZ x) = algebraMap 𝒪[K_loc] K_loc (P_O x)) ∧
      Module.finrank F₀ E₀ = ℓ + 1 ∧ Module.finrank F₀ E₀ = Module.finrank F₀ H ∧
      (∀ c_a c_b : ℤ, minpoly F₀ (y1RatHeckeComap₂ hL hℓ.out hcop (algebraMap (Y1RatCoordRing L) F₀
        (c_a • y1RatUniversalA L + c_b • y1RatUniversalB L))) = minpoly F₀ (c_a • aH + c_b • bH)) ∧
      ∃ σ₀ : H →ₐ[F₀] AlgebraicClosure K_loc, Nat.card (H →ₐ[F₀] AlgebraicClosure K_loc) = ℓ + 1 ∧
        ∀ σ : H →ₐ[F₀] AlgebraicClosure K_loc, ∃ aO bO : v.valuationSubring,
          ((aO : AlgebraicClosure K_loc), (bO : AlgebraicClosure K_loc)) = (σ aH, σ bH) ∧
          (σ = σ₀ → (residue v.valuationSubring aO, residue v.valuationSubring bO) =
            (ι_res (ψ_k (y1CoordA (ZMod ℓ) L h4)) ^ ℓ, ι_res (ψ_k (y1CoordB (ZMod ℓ) L h4)) ^ ℓ)) ∧
          (σ ≠ σ₀ → (residue v.valuationSubring aO ^ ℓ, residue v.valuationSubring bO ^ ℓ) =
            (ι_res (ψ_k (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (y1CoordA (ZMod ℓ) L h4))),
            ι_res (ψ_k (localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ (y1CoordB (ZMod ℓ) L h4))))) := by
  classical
  intro h4 hcop u_ℓ A_Z A_F F₀ E₀ redA ιZ _
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)); have hℓQ :
    IsUnit (ℓ : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hL_zmod : IsUnit (L : ZMod ℓ) := isUnit_iff_ne_zero.mpr fun h ↦ hℓL
    ((ZMod.natCast_eq_zero_iff L ℓ).mp h)
  have _ := isDomain_y1CoordRing_zmod L ℓ h4 hℓL; have _ := isDomain_yOneSimCoordRing_rat hL
    hℓ.out hcop; have hAB_Z := y1CoordA_and_B_eq_yOneTate (ZMod ℓ) L h4 hL_zmod
  obtain ⟨P_O, hPO_res, hPO_inj⟩ := exists_injective_unramified_hensel_lift L ℓ hL hℓL K_loc
    (ψ_k.toRingHom.comp redA) (by change ψ_k (redA _) ≠ 0; rwa [y1CoordRingMap_y1JInvariant])
    (by change ψ_k (redA _) ≠ 1728; rwa [y1CoordRingMap_y1JInvariant])
  obtain ⟨P_Q, hPQ_inj, hPQ_comp⟩ := y1CoordRing_extend_rat_of_localInt L ℓ h4 hℓL K_loc P_O hPO_inj
  let P_F : F₀ →+* K_loc := IsFractionRing.lift hPQ_inj; let H := yOneHeckeField ℚ L ℓ h4 hℓQ
  let Ω := AlgebraicClosure K_loc; let d := buildHeckeVeluQuotient ℚ L ℓ h4 hℓ.out hℓL hLQ hℓQ
  let _ : Algebra F₀ H := (heckeFirstMap ℚ L ℓ h4 hLQ hℓQ).toAlgebra
  let _ : Algebra F₀ Ω := ((algebraMap K_loc Ω).comp P_F).toAlgebra
  let P_Ω : Y1RatCoordRing L →ₐ[ℚ] Ω := (IsScalarTower.toAlgHom ℚ K_loc Ω).comp P_Q
  have hPΩ_inj : Function.Injective P_Ω := (algebraMap K_loc Ω).injective.comp hPQ_inj
  have _ := charZero_of_injective_algebraMap (algebraMap K_loc Ω).injective
  obtain ⟨Γv, _, v, hv, hchar_res, halgCl_res⟩ := exists_valuation_extension_algClosure (ℓ := ℓ)
    K_loc; let _ := hchar_res; let _ := halgCl_res; let W₀ := yOneCurveOfAlgHom P_Q
  have hAB_Q := y1CoordA_and_B_eq_yOneTate ℚ L h4 hLQ
  have hW₀_bc : (tateNormalForm (P_O (y1CoordA (ZLocAt ℓ) L h4))
      (P_O (y1CoordB (ZLocAt ℓ) L h4))).baseChange K_loc = W₀ := by
    rw [WeierstrassCurve.baseChange, map_tateNormalForm, ← hPQ_comp, ← hPQ_comp,
      y1CoordRingMap_y1CoordA, y1CoordRingMap_y1CoordB, hAB_Q.1, hAB_Q.2]
  have _ : WeierstrassCurve.IsIntegral 𝒪[K_loc] W₀ := ⟨_, hW₀_bc.symm⟩
  have hW₀_im := integralModel_eq_of_baseChange_eq hW₀_bc
  have _ : (integralModel 𝒪[K_loc] W₀).IsElliptic := ⟨by
    rw [hW₀_im, ← map_tateNormalForm]; simpa only [← map_Δ] using
      (isUnit_tateNormalForm_y1Coord_Δ (ZLocAt ℓ) L h4).map P_O⟩
  have _ : W₀.IsElliptic := ⟨by
    have hΔ := (isUnit_tateNormalForm_y1Coord_Δ ℚ L h4).map P_Q.toRingHom
    rwa [← map_Δ, map_tateNormalForm, hAB_Q.1, hAB_Q.2] at hΔ⟩
  have hW₀_red : (integralModel 𝒪[K_loc] W₀).map (residue 𝒪[K_loc]) = yOneCurveOfAlgHom ψ_k := by
    rw [hW₀_im, map_tateNormalForm, hPO_res, hPO_res]; change tateNormalForm (ψ_k _) (ψ_k _) = _
    rw [y1CoordRingMap_y1CoordA, y1CoordRingMap_y1CoordB, hAB_Z.1, hAB_Z.2]
  let _ := isIntegral_baseChange_valSubring v hv W₀
  let _ := isElliptic_integralModel_valSubring v hv W₀
  have hWΩ_eq : yOneCurveOfAlgHom P_Ω = W₀⁄Ω := by
    rw [WeierstrassCurve.baseChange, yOneCurveOfAlgHom, map_tateNormalForm]; rfl
  let W_bc := (W₀⁄Ω).toAffine; let P₀ : W_bc.Point := pointCast hWΩ_eq
    (tateZeroPoint (a := P_Ω (yOneTateA ℚ L)) (b := P_Ω (yOneTateB ℚ L)))
  have hordP₀ : addOrderOf P₀ = L :=
    (addOrderOf_pointCast hWΩ_eq _).trans (addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hLQ P_Ω)
  let P : W_bc.Point := ℓ • P₀; let m : ℕ := (u_ℓ⁻¹).val.val; have hm_mod : m * ℓ ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (m : ZMod L) = (u_ℓ⁻¹ : (ZMod L)ˣ).val from ZMod.natCast_zmod_val _]
    exact Units.inv_mul u_ℓ
  have hmP : m • P = P₀ := (mul_smul m ℓ P₀).symm ▸
    (nsmul_eq_nsmul_iff_modEq.mpr (hordP₀.symm ▸ hm_mod)).trans (one_nsmul _)
  have _ := isLocalHom_localIntInc v hv; let ι_res := ResidueField.map (localIntInc v hv)
  let _ : Algebra (ZMod ℓ) (ResidueField v.valuationSubring) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueField v.valuationSubring)).toAlgebra
  let ψ_res : Y1CoordRing (ZMod ℓ) L →ₐ[ZMod ℓ] ResidueField v.valuationSubring :=
    { toRingHom := ι_res.comp ψ_k.toRingHom, commutes' := fun c ↦ by
        change ι_res (ψ_k (algebraMap (ZMod ℓ) _ c)) = _; rw [ψ_k.commutes]
        exact RingHom.congr_fun (Subsingleton.elim (ι_res.comp (algebraMap _ 𝓀[K_loc])) _) c }
  have hW_k_eq : (integralModel v.valuationSubring W_bc).map (residue v.valuationSubring) =
      yOneCurveOfAlgHom ψ_res := by
    rw [integralModel_eq_of_baseChange_eq (W₀ := (integralModel 𝒪[K_loc] W₀).map (localIntInc v hv))
      <| by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, show
          (algebraMap v.valuationSubring Ω).comp (localIntInc v hv) =
            (algebraMap K_loc Ω).comp (algebraMap 𝒪[K_loc] K_loc) by ext; rfl,
          ← WeierstrassCurve.map_map]
        change ((integralModel 𝒪[K_loc] W₀)⁄K_loc).map (algebraMap K_loc Ω) = W_bc
        rw [baseChange_integralModel_eq 𝒪[K_loc] W₀]; rfl, WeierstrassCurve.map_map,
      ← ResidueField.map_comp_residue (localIntInc v hv), ← WeierstrassCurve.map_map,
      hW₀_red, yOneCurveOfAlgHom, map_tateNormalForm]; rfl
  let W_k := (integralModel v.valuationSubring W_bc).map (residue v.valuationSubring)
  have hns_tate {F : Type} [Field F] {a b : F} [(tateNormalForm a b).IsElliptic] :
      (tateNormalForm a b).toAffine.Nonsingular 0 0 := by
    cases h : tateZeroPoint (a := a) (b := b) with
    | zero => exact absurd (h.symm.trans tateZeroPoint_eq) (by simp)
    | some _ _ hns => rcases Affine.Point.some.inj (h.symm.trans tateZeroPoint_eq) with ⟨rfl, rfl⟩
                      exact hns
  have hredP₀ : Affine.Point.reductionHom v (W := W_bc) P₀ =
      pointCast hW_k_eq.symm (tateZeroPoint (a := ψ_res (yOneTateA (ZMod ℓ) L))
        (b := ψ_res (yOneTateB (ZMod ℓ) L))) := by
    have _ : (yOneCurveOfAlgHom ψ_res).IsElliptic := hW_k_eq ▸ inferInstance; have _ :
      (yOneCurveOfAlgHom P_Ω).IsElliptic := hWΩ_eq.symm ▸ inferInstance
    have hns_k : W_k.toAffine.Nonsingular 0 0 := by
      change ((integralModel _ W_bc).map _).toAffine.Nonsingular 0 0; rw [hW_k_eq]; exact hns_tate
    have hns_bc : W_bc.Nonsingular 0 0 := by
      change (W₀⁄Ω).toAffine.Nonsingular 0 0; rw [← hWΩ_eq]; exact hns_tate
    have hres0 : residue v.valuationSubring ⟨0, by simp⟩ = 0 := map_zero _
    rw [show P₀ = .some 0 0 hns_bc from (congrArg (pointCast hWΩ_eq) tateZeroPoint_eq).trans
      (pointCast_some_eq hWΩ_eq _ hns_bc).symm, Affine.Point.reductionHom_some_of_valuation_le_one
      v hns_bc (by simp) (hres0.symm ▸ hns_k), tateZeroPoint_eq]
    exact (show Affine.Point.some _ _ (hres0.symm ▸ hns_k) = .some 0 0 hns_k by
      simp only [hres0]).trans (pointCast_some_eq hW_k_eq.symm _ hns_k)
  let P_k := Affine.Point.reductionHom v (W := W_bc) P
  have hrPk (r : ℕ) (hr0 : 0 < r) (hrL : r < L) : r • P_k ≠ 0 := fun h0 ↦ absurd (Nat.le_of_dvd hr0
    ((by rw [show P_k = ℓ • Affine.Point.reductionHom v (W := W_bc) P₀ from map_nsmul _ _ _,
      addOrderOf_nsmul' _ hℓ.out.ne_zero, hredP₀, addOrderOf_pointCast,
      addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hL_zmod ψ_res, Nat.gcd_comm, hcop.gcd_eq_one,
      Nat.div_one] : addOrderOf P_k = L) ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)) (by omega)
  have h2P := hrPk 2 (by omega) (by omega); have h3P := hrPk 3 (by omega) (by omega)
  have hsum := ordinary_ell_isogeny_reduction_summary v hv hℓ_unram hm_mod W₀ (hW₀_red.symm ▸
    (show (yOneCurveOfAlgHom ψ_k).IsOrdinary ℓ by
      change (WeierstrassCurve.tateNormalForm _ _).IsOrdinary ℓ; rwa [← hAB_Z.1, ← hAB_Z.2])) P (by
    rw [smul_comm, ← hordP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]) h2P h3P
  have _ := finiteDimensional_y1EllRat_over_rat hL hℓ.out hcop; have _ :=
    charZero_of_injective_algebraMap (algebraMap ℚ F₀).injective
  have _ : FiniteDimensional F₀ H := LinearEquiv.finiteDimensional (AlgEquiv.ofRingEquiv (f :=
    (y1EllRatEquivYOneHeckeField hL hℓ.out hcop hℓQ).toRingEquiv) fun z ↦
    y1EllRatEquivYOneHeckeField_comp_heckeComap₁ hL hℓ.out hcop hLQ hℓQ z).toLinearEquiv
  obtain ⟨eSub, heSub⟩ := hecke_algHom_equiv_ellSubgroups h4 hℓL hLQ hℓQ d Ω P_Ω hPΩ_inj
    (fun _ ↦ rfl) fun z ↦ RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Y1RatCoordRing L)
      fun a ↦ by
        change algebraMap K_loc Ω (IsFractionRing.lift hPQ_inj (algebraMap _ F₀ a)) =
          IsFractionRing.lift hPΩ_inj (algebraMap _ F₀ a)
        rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl) z
  have hcard_hom : Nat.card (H →ₐ[F₀] Ω) = ℓ + 1 := (Nat.card_congr eSub).symm.trans (hWΩ_eq ▸
    hsum.1); have hch (c_a c_b : ℤ) := charpoly_y1RatHeckeComap₂_eq_heckeVeluQuotient h4 hℓL hLQ
    hℓQ d hL c_a c_b hcop (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hmPk0, hPk_tate⟩ := ordinary_lift_tate_reductions h4 hL_zmod ψ_res hW_k_eq P_k
    (Affine.Point.reductionHom v (W := W_bc) P₀) u_ℓ (by rw [ZMod.natCast_zmod_val]; rfl)
    hredP₀ (map_nsmul _ _ _) h2P h3P
  have hmPk_tate : tateNormalFormCoeffs ⟨W_k, m • P_k⟩ =
      (ψ_res (yOneTateA (ZMod ℓ) L), ψ_res (yOneTateB (ZMod ℓ) L)) := by
    rwa [show m • P_k = Affine.Point.reductionHom v (W := W_bc) P₀ by rw [← map_nsmul, hmP]]
  let SubT (U : WeierstrassCurve Ω) := {C : AddSubgroup U.toAffine.Point //
    C ≤ AddSubgroup.torsionBy U.toAffine.Point (ℓ : ℤ) ∧ Nat.card C = ℓ}
  let C₀_sub : SubT (W₀⁄Ω) := ⟨AddSubgroup.torsionBy W_bc.Point (ℓ : ℤ) ⊓
    (Affine.Point.reductionHom v (W := W_bc)).ker, inf_le_left, hsum.2.1⟩
  let e_bc : SubT (W₀⁄Ω) ≃ (H →ₐ[F₀] Ω) := (Equiv.cast (congrArg SubT hWΩ_eq)).symm.trans eSub
  have he_bc_spec (C : SubT (W₀⁄Ω)) (_ : Finite (C.1.map
      (Affine.Point.equivBaseChangeSelf W_bc).toAddMonoidHom)) :
      let C_bc := C.1.map (Affine.Point.equivBaseChangeSelf W_bc).toAddMonoidHom
      tateNormalFormCoeffs ⟨W_bc.veluCurve C_bc, (W_bc.veluIsogeny C_bc).toPointHom (m • P)⟩ =
        (e_bc C d.a', e_bc C d.b') := by
    dsimp only [e_bc, Equiv.trans_apply]; rw [hmP]
    have _ : (yOneCurveOfAlgHom P_Ω).IsElliptic := hWΩ_eq.symm ▸ inferInstance; let C₁ :=
      (Equiv.cast (congrArg SubT hWΩ_eq)).symm C; have _ := finite_map_equivBaseChangeSelf
      (W := W₀⁄Ω) (Nat.finite_of_card_ne_zero (by rw [C.2.2]; exact hℓ.out.ne_zero)); have _ :=
      finite_map_equivBaseChangeSelf (W := yOneCurveOfAlgHom P_Ω) (Nat.finite_of_card_ne_zero
        (by rw [C₁.2.2]; exact hℓ.out.ne_zero))
    exact (tateNormalFormCoeffs_velu_congr (Φ₁ := _) (Φ₂ := _) rfl P₀).trans <| ((show ∀ {U₁ U₂ :
      WeierstrassCurve Ω} [U₁.IsElliptic] [U₂.IsElliptic] (hU : U₁ = U₂) (R₁ : U₁.toAffine.Point)
      (C₂ : SubT U₂) (S₁ : AddSubgroup (U₁.toAffine⁄Ω).toAffine.Point)
      (S₂ : AddSubgroup (U₂.toAffine⁄Ω).toAffine.Point) [Finite S₁] [Finite S₂],
      S₁ = ((Equiv.cast (congrArg SubT hU)).symm C₂).1.map
        (Affine.Point.equivBaseChangeSelf U₁.toAffine).toAddMonoidHom →
      S₂ = C₂.1.map (Affine.Point.equivBaseChangeSelf U₂.toAffine).toAddMonoidHom →
      tateNormalFormCoeffs ⟨U₂.toAffine.veluCurve S₂, (U₂.toAffine.veluIsogeny S₂).toPointHom
      (pointCast hU R₁)⟩ = tateNormalFormCoeffs ⟨U₁.toAffine.veluCurve S₁,
      (U₁.toAffine.veluIsogeny S₁).toPointHom R₁⟩ from by
        rintro U₁ _ _ _ rfl R₁ C₂ S₁ S₂ _ _ h1 h2; rw [pointCast_refl]
        have hC : (Equiv.cast (congrArg SubT (rfl : U₁ = U₁))).symm C₂ = C₂ := by simp
        exact tateNormalFormCoeffs_velu_congr (h2.trans (by rw [hC] at h1; exact h1.symm)) R₁)
      hWΩ_eq (tateZeroPoint (a := P_Ω (yOneTateA ℚ L)) (b := P_Ω (yOneTateB ℚ L))) C _ _ rfl
      rfl).trans (heSub C₁)
  refine ⟨P_O, P_F, H, inferInstance, inferInstance, inferInstance, d.a', d.b', Γv, inferInstance,
    v, hv, hchar_res, hPO_res, fun x ↦ (IsFractionRing.lift_algebraMap hPQ_inj _).trans
      (hPQ_comp x), by have _ : Algebra.IsSeparable F₀ H := inferInstance; rw [(hch 0 0).2,
        ← AlgHom.card F₀ H Ω, ← Nat.card_eq_fintype_card, hcard_hom], (hch 0 0).2, fun c_a c_b ↦
      (hch c_a c_b).1, e_bc C₀_sub, hcard_hom, fun σ ↦ ?_⟩
  let C := e_bc.symm σ; have hσC := e_bc.apply_symm_apply σ; have hsp := hsum.2.2 C.1 C.2.1 C.2.2
  by_cases hC0 : C = C₀_sub
  · obtain ⟨aO, bO, hK, hres⟩ := hsp.1 (congrArg Subtype.val hC0); refine ⟨aO, bO, hK.trans
      ((he_bc_spec C _).trans (by rw [hσC])), fun _ ↦ hres.trans (Prod.ext (congrArg (· ^ ℓ)
      ((congrArg Prod.fst hmPk_tate).trans (congrArg (ι_res ∘ ψ_k) hAB_Z.1.symm))) (congrArg
      (· ^ ℓ) ((congrArg Prod.snd hmPk_tate).trans (congrArg (ι_res ∘ ψ_k) hAB_Z.2.symm)))),
      fun hne ↦ absurd (hσC ▸ congrArg e_bc hC0) hne⟩
  · obtain ⟨aO, bO, hK, hres⟩ := hsp.2 (fun h ↦ hC0 (Subtype.ext h)); refine ⟨aO, bO, hK.trans
      ((he_bc_spec C _).trans (by rw [hσC])), fun heq ↦ absurd (e_bc.injective (hσC.trans heq))
      hC0, fun _ ↦ hres.trans (hPk_tate.trans (Prod.ext (congrArg (ι_res ∘ ψ_k ∘
      localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ) hAB_Z.1.symm) (congrArg (ι_res ∘ ψ_k ∘
      localDiamondCoordAut (ZMod ℓ) L h4 u_ℓ) hAB_Z.2.symm)))⟩
end ModEllCharpoly
end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
