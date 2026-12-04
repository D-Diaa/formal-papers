module

public import Mathlib.Basic.Complex.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.FieldTheory.FunctionField.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Modular Curve Cover: Tate Coordinates, Field Points, and Characteristic-Zero Integrality

Building on `ModularCurveReduction`, this module establishes the coordinate-level and point-level
properties of the fine modular curve `Y₁(L)` (`4 ≤ L`):

1. **Tate normal form coordinates and field points**: the universal pullback
   `y1ToUniversalTateRingHom`, coordinates `y1CoordA`, `y1CoordB`, `y1JInvariant`, `R`-algebra
   generation `adjoin_range_y1ToUniversalTateRingHom`, extensionality `y1CoordRing_algHom_ext`,
   and the bijection `y1CoordRingAlgHomEquivTateNormalForm` between `K`-points
   `Y1CoordRing K L →ₐ[K] K` and `PointedWeierstrassCurve.tateNormalFormExactOrder K L`.
2. **Characteristic-zero geometric integrality**: complex uniformization of Tate normal forms
   (`TauCeti.gamma1QuotientEquivTateNormalForm`) and holomorphic connectedness of `ℍ` establish
   `IsDomain (Y1CoordRing ℂ L)` and `IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)`.

## References

* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Polynomial TensorProduct
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover

universe u

/-! ### 1. Tate Normal Form Coordinates, `j`-Invariant, and Field Points -/

section TateCoordinatesAndPoints

/-- Non-vanishing of multiples `k • P` (`0 < k < L`) for any point of naive exact order `L`. -/
private theorem pow_left_ne_zero_of_isOfNaiveExactOrder {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {L : ℕ} [NeZero L]
    (hP : E.IsOfNaiveExactOrder P L) {k : ℕ} (hk0 : 0 < k) (hkL : k < L) (s : S) :
    (P ^ k).left s ≠ E.zero s := by
  let φ := (TauCeti.zmodMonoidHomEquiv L _).symm ⟨P, hP.pow_eq_one⟩
  have hφ1 : φ (.ofAdd 1) = P := TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  have hφ : E.IsFiberwiseInjective φ :=
    EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by rwa [hφ1])
  have hmem := EllipticCurveGeom.isFiberwiseInjective_zmod_iff.mp hφ k hk0 hkL s
  rwa [hφ1] at hmem

/-- Universal classifying morphism `(EllObj.yOne B L).base ⟶ UniversalTate.yOne L` and cartesian
curve morphism `(EllObj.yOne B L).curve ⟶ UniversalTate.curveGeom` (`4 ≤ L`). -/
noncomputable def yOneClassifyingPair (B : Scheme.{u}) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    ((EllObj.yOne B L).base ⟶ UniversalTate.yOne.{u} L) ×
      ((EllObj.yOne B L).curve.carrier ⟶ UniversalTate.curveGeom.{u}.carrier) :=
  (EllipticCurveGeom.existsUnique_yOne h4
    (E := (EllObj.yOne B L).curve) (P := EllObj.yOnePoint (B := B) (N := L))
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)).pow_eq_one
    (fun _ hk0 hkL s ↦
      pow_left_ne_zero_of_isOfNaiveExactOrder
        (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)) hk0 hkL s)).choose

theorem yOneClassifyingPair_spec (B : Scheme.{u}) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let fg := yOneClassifyingPair B L h4
    IsPullback fg.2 (EllObj.yOne B L).curve.structureMap UniversalTate.curveGeom.{u}.structureMap
      (fg.1 ≫ UniversalTate.yOneι.{u} L) ∧
    (EllObj.yOne B L).curve.zero ≫ fg.2 =
      (fg.1 ≫ UniversalTate.yOneι.{u} L) ≫ UniversalTate.curveGeom.{u}.zero ∧
    (EllObj.yOnePoint (B := B) (N := L)).left ≫ fg.2 =
      (fg.1 ≫ UniversalTate.yOneι.{u} L) ≫ UniversalTate.pointHom.{u}.left :=
  (EllipticCurveGeom.existsUnique_yOne h4
    (E := (EllObj.yOne B L).curve) (P := EllObj.yOnePoint (B := B) (N := L))
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)).pow_eq_one
    (fun _ hk0 hkL s ↦
      pow_left_ne_zero_of_isOfNaiveExactOrder
        (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L)) hk0 hkL s)).choose_spec.1

/-- Canonical morphism `(EllObj.yOne B L).base ⟶ Spec (ULift ℤ[A, B][Δ⁻¹])` (`4 ≤ L`). -/
noncomputable def yOneToUniversalTateBase (B : Scheme.{u}) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    (EllObj.yOne B L).base ⟶ Spec (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring)) :=
  (yOneClassifyingPair B L h4).1 ≫ UniversalTate.yOneι.{u} L

/-- Canonical ring homomorphism `ℤ[A, B][Δ⁻¹] →+* Y1CoordRing R L` pulling back the universal
Tate normal form coordinates to `Y₁(L)_R` (`4 ≤ L`). -/
noncomputable def y1ToUniversalTateRingHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) : WeierstrassCurve.UniversalTate.Ring →+* Y1CoordRing R L :=
  let φ := yOneToUniversalTateBase (Spec (.of R)) L h4
  let eUL : ULift.{u} WeierstrassCurve.UniversalTate.Ring ≃+*
      WeierstrassCurve.UniversalTate.Ring := ULift.ringEquiv
  (φ.appTop.hom.comp
    (Scheme.ΓSpecIso (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))).inv.hom).comp
    eUL.symm.toRingHom

/-- The universal Tate normal form coordinate `A` on `Y₁(L)_R` (`4 ≤ L`). -/
noncomputable def y1CoordA (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1CoordRing R L :=
  y1ToUniversalTateRingHom R L h4 WeierstrassCurve.UniversalTate.curve.a₁

/-- The universal Tate normal form coordinate `B` on `Y₁(L)_R` (`4 ≤ L`). -/
noncomputable def y1CoordB (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Y1CoordRing R L :=
  y1ToUniversalTateRingHom R L h4 WeierstrassCurve.UniversalTate.curve.a₃

/-- The `j`-invariant of the universal elliptic curve on `Y₁(L)_R`. -/
noncomputable def y1JInvariant (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : Y1CoordRing R L :=
  EllipticCurveGeom.j (EllObj.yOne (Spec (.of R)) L).curve

/-- Characterization of `y1JInvariant R L` as the `j`-invariant of the universal curve. -/
theorem y1JInvariant_eq_curve_j (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    y1JInvariant R L = EllipticCurveGeom.j (EllObj.yOne (Spec (.of R)) L).curve := by
  rfl

/-- Pullback of `WeierstrassCurve.UniversalTate.curve.j` along `y1ToUniversalTateRingHom` equals
`y1JInvariant`. -/
theorem y1JInvariant_eq_map_universalTate_j (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    y1JInvariant R L = y1ToUniversalTateRingHom R L h4 WeierstrassCurve.UniversalTate.curve.j := by
  have hspec := yOneClassifyingPair_spec (Spec (.of R)) L h4
  have hj := EllipticCurveGeom.appTop_j_of_isPullback hspec.1 hspec.2.1
  rw [WeierstrassCurve.j_toEllipticCurveGeom] at hj
  let eUL : ULift.{u} WeierstrassCurve.UniversalTate.Ring ≃+*
      WeierstrassCurve.UniversalTate.Ring := ULift.ringEquiv
  have hj_eq : WeierstrassCurve.UniversalTate.curveULift.{u}.j =
      eUL.symm.toRingHom WeierstrassCurve.UniversalTate.curve.j := by
    have hcurv : WeierstrassCurve.UniversalTate.curveULift.{u} =
        WeierstrassCurve.UniversalTate.curve.map eUL.symm.toRingHom :=
      WeierstrassCurve.UniversalTate.curveULift_eq
    have hgen : ∀ (W : WeierstrassCurve (ULift.{u} WeierstrassCurve.UniversalTate.Ring))
        [W.IsElliptic], W = WeierstrassCurve.UniversalTate.curve.map eUL.symm.toRingHom →
        W.j = eUL.symm.toRingHom WeierstrassCurve.UniversalTate.curve.j := by
      intro W _ hW
      subst hW
      exact WeierstrassCurve.map_j (W := WeierstrassCurve.UniversalTate.curve) eUL.symm.toRingHom
    exact hgen _ hcurv
  change EllipticCurveGeom.j (EllObj.yOne (Spec (.of R)) L).curve = _
  rw [← hj, hj_eq]
  rfl

/-- The Tate normal form discriminant is a unit in `Y1CoordRing R L` (`4 ≤ L`). -/
theorem isUnit_tateNormalForm_y1Coord_Δ (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    IsUnit (WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4)).Δ := by
  have hcurv : WeierstrassCurve.UniversalTate.curve.map (y1ToUniversalTateRingHom R L h4) =
      WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4) := by
    ext <;> simp [WeierstrassCurve.UniversalTate.curve, WeierstrassCurve.UniversalTate.polyCurve,
      y1CoordA, y1CoordB]
  rw [← hcurv, WeierstrassCurve.map_Δ]
  exact (WeierstrassCurve.IsElliptic.isUnit (W := WeierstrassCurve.UniversalTate.curve)).map _

/-- `y1JInvariant R L` is the `j`-invariant of `WeierstrassCurve.tateNormalForm A B`. -/
theorem y1JInvariant_eq_tateNormalForm_j (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L)
    [(WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4)).IsElliptic] :
    y1JInvariant R L =
      (WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4)).j := by
  have hcurv : WeierstrassCurve.UniversalTate.curve.map (y1ToUniversalTateRingHom R L h4) =
      WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4) := by
    ext <;> simp [WeierstrassCurve.UniversalTate.curve, WeierstrassCurve.UniversalTate.polyCurve,
      y1CoordA, y1CoordB]
  have hgen : ∀ (W : WeierstrassCurve (Y1CoordRing R L)) [W.IsElliptic],
      W = WeierstrassCurve.UniversalTate.curve.map (y1ToUniversalTateRingHom R L h4) →
      y1ToUniversalTateRingHom R L h4 WeierstrassCurve.UniversalTate.curve.j = W.j := by
    intro W _ hW
    subst hW
    exact (WeierstrassCurve.map_j (W := WeierstrassCurve.UniversalTate.curve)
      (y1ToUniversalTateRingHom R L h4)).symm
  rw [y1JInvariant_eq_map_universalTate_j R L h4]
  exact hgen _ hcurv.symm

/-- The universal Tate normal form coordinate `B` is a unit in `Y1CoordRing R L` (`4 ≤ L`). -/
theorem isUnit_y1CoordB (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsUnit (y1CoordB R L h4) :=
  WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ (isUnit_tateNormalForm_y1Coord_Δ R L h4)

/-- Functoriality of `y1ToUniversalTateRingHom` under `y1CoordRingMap`. -/
theorem y1CoordRingMap_comp_y1ToUniversalTateRingHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1CoordRingMap φ L h4).comp (y1ToUniversalTateRingHom R L h4) =
      y1ToUniversalTateRingHom S L h4 := by
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  let pHom := yOnePushHom f L h4
  have hspecR := yOneClassifyingPair_spec (Spec (.of R)) L h4
  have hspecS := yOneClassifyingPair_spec (Spec (.of S)) L h4
  have hu := EllipticCurveGeom.existsUnique_yOne h4
    (E := (EllObj.yOne (Spec (.of S)) L).curve)
    (P := EllObj.yOnePoint (B := Spec (.of S)) (N := L))
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of S)) (N := L)).pow_eq_one
    (fun _ hk0 hkL s ↦
      pow_left_ne_zero_of_isOfNaiveExactOrder
        (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of S)) (N := L)) hk0 hkL s)
  have hpair1 :
      IsPullback (pHom.total ≫ (yOneClassifyingPair (Spec (.of R)) L h4).2)
        (EllObj.yOne (Spec (.of S)) L).curve.structureMap
        UniversalTate.curveGeom.{u}.structureMap
        ((yOneBaseMap f L h4 ≫ (yOneClassifyingPair (Spec (.of R)) L h4).1) ≫
          UniversalTate.yOneι.{u} L) ∧
      (EllObj.yOne (Spec (.of S)) L).curve.zero ≫
          (pHom.total ≫ (yOneClassifyingPair (Spec (.of R)) L h4).2) =
        ((yOneBaseMap f L h4 ≫ (yOneClassifyingPair (Spec (.of R)) L h4).1) ≫
          UniversalTate.yOneι.{u} L) ≫ UniversalTate.curveGeom.{u}.zero ∧
      (EllObj.yOnePoint (B := Spec (.of S)) (N := L)).left ≫
          (pHom.total ≫ (yOneClassifyingPair (Spec (.of R)) L h4).2) =
        ((yOneBaseMap f L h4 ≫ (yOneClassifyingPair (Spec (.of R)) L h4).1) ≫
          UniversalTate.yOneι.{u} L) ≫ UniversalTate.pointHom.{u}.left := by
    refine ⟨?_, ?_, ?_⟩
    · have hp := pHom.isPullback.paste_horiz hspecR.1
      simpa only [pHom, yOnePushHom_base, Category.assoc] using hp
    · rw [← Category.assoc, pHom.zero_total, Category.assoc, hspecR.2.1, ← Category.assoc,
        ← Category.assoc]
      simp [pHom, yOnePushHom_base]
    · have hl := EllipticCurveGeom.pointsPullback_left_comp pHom.isPullback pHom.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
      rw [pointsPullback_yOnePushHom f L h4] at hl
      rw [← Category.assoc, hl, Category.assoc, hspecR.2.2, ← Category.assoc, ← Category.assoc]
      simp [pHom, yOnePushHom_base]
  have hfst : yOneBaseMap f L h4 ≫ (yOneClassifyingPair (Spec (.of R)) L h4).1 =
      (yOneClassifyingPair (Spec (.of S)) L h4).1 :=
    congrArg Prod.fst (hu.unique
      (y₁ := (yOneBaseMap f L h4 ≫ (yOneClassifyingPair (Spec (.of R)) L h4).1,
        pHom.total ≫ (yOneClassifyingPair (Spec (.of R)) L h4).2))
      (y₂ := yOneClassifyingPair (Spec (.of S)) L h4)
      hpair1 hspecS)
  have hbase : yOneBaseMap f L h4 ≫ yOneToUniversalTateBase (Spec (.of R)) L h4 =
      yOneToUniversalTateBase (Spec (.of S)) L h4 := by
    simp only [yOneToUniversalTateBase, ← Category.assoc, hfst]
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, y1CoordRingMap_apply]
  change ((yOneBaseMap f L h4).appTop).hom
    (((yOneToUniversalTateBase (Spec (.of R)) L h4).appTop).hom _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hbase]
  rfl

/-- `y1CoordRingMap` preserves `y1CoordA`. -/
@[simp]
theorem y1CoordRingMap_y1CoordA {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingMap φ L h4 (y1CoordA R L h4) = y1CoordA S L h4 :=
  DFunLike.congr_fun (y1CoordRingMap_comp_y1ToUniversalTateRingHom φ L h4) _

/-- `y1CoordRingMap` preserves `y1CoordB`. -/
@[simp]
theorem y1CoordRingMap_y1CoordB {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingMap φ L h4 (y1CoordB R L h4) = y1CoordB S L h4 :=
  DFunLike.congr_fun (y1CoordRingMap_comp_y1ToUniversalTateRingHom φ L h4) _

/-- `y1CoordRingMap` preserves `y1JInvariant`. -/
@[simp]
theorem y1CoordRingMap_y1JInvariant {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingMap φ L h4 (y1JInvariant R L) = y1JInvariant S L := by
  rw [y1JInvariant_eq_map_universalTate_j R L h4, y1JInvariant_eq_map_universalTate_j S L h4]
  exact DFunLike.congr_fun (y1CoordRingMap_comp_y1ToUniversalTateRingHom φ L h4) _

/-- The product map `(structureMap, yOneToUniversalTateBase)` from `(yOne B L).base` into
`B × Spec (ULift ℤ[A, B][Δ⁻¹])` is a closed immersion when `L` is invertible on `B` (`4 ≤ L`). -/
private theorem isClosedImmersion_prodLift_yOneToUniversalTateBase {B : Scheme.{u}} {L : ℕ}
    [NeZero L] (h4 : 4 ≤ L) (hL : ∀ b : B, (L : B.residueField b) ≠ 0) :
    IsClosedImmersion (prod.lift (EllObj.yOne B L).structureMap
      (yOneToUniversalTateBase B L h4)) := by
  let U := EllObj.universalTate B
  let PUT := EllObj.prodCurvePoint B UniversalTate.pointHom.{u}
  let ιM := EllipticCurveGeom.naiveExactOrderPreimageι L PUT
  have hLU : ∀ s : U.base, (L : U.base.residueField s) ≠ 0 :=
    EllObj.natCast_residueField_universalTate_ne_zero B L hL
  have hclosed_ιM : IsClosedImmersion ιM :=
    EllipticCurveGeom.isClosedImmersion_naiveExactOrderPreimageι L PUT hLU
  let M : EllObj B := U.baseChangeFunctor.obj (Over.mk ιM)
  let hM : M ⟶ U := U.baseChangeFunctorHom (Over.mk ιM)
  have hhM_base : hM.base = ιM := EllObj.baseChangeFunctorHom_base (Over.mk ιM)
  let PM := EllipticCurveGeom.pointsPullback hM.isPullback hM.zero_total PUT
  have hPM_ord : M.curve.IsOfNaiveExactOrder PM L := by
    rw [← EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff hM.isPullback
      hM.zero_total]
    refine (EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff L PUT
      (Z := Over.mk hM.base) ?_).mp ⟨𝟙 _, (Category.id_comp _).trans hhM_base.symm⟩
    rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, EllipticCurveGeom.pointsPullback_left_comp]
    rfl
  obtain ⟨α, hα⟩ := exists_hom_yOne_of_point h4 (X := M) hPM_ord
  have hspec := yOneClassifyingPair_spec B L h4
  let kUT : EllObj.yOne B L ⟶ U :=
    (EllObj.homProdCurveEquiv (EllObj.yOne B L)).symm
      ⟨(yOneToUniversalTateBase B L h4, (yOneClassifyingPair B L h4).2), hspec.1, hspec.2.1⟩
  have hkUT_base : kUT.base = prod.lift (EllObj.yOne B L).structureMap
      (yOneToUniversalTateBase B L h4) := by
    apply prod.hom_ext
    · rw [prod.lift_fst]
      exact kUT.base_structureMap
    · rw [prod.lift_snd, ← EllObj.homProdCurveEquiv_apply_fst kUT, Equiv.apply_symm_apply]
  have hkUT_P : EllipticCurveGeom.pointsPullback kUT.isPullback kUT.zero_total PUT =
      EllObj.yOnePoint (B := B) (N := L) := by
    rw [EllObj.pointsPullback_prodCurvePoint_eq_iff, Equiv.apply_symm_apply]
    exact hspec.2.2
  have hkUT_lift : ∃ m : (EllObj.yOne B L).base ⟶ M.base, m ≫ ιM = kUT.base := by
    have hpb_ord : U.curve.IsOfNaiveExactOrder
        (EllipticCurveGeom.pointsBaseChangeEquiv kUT.isPullback kUT.zero_total
          (EllObj.yOnePoint (B := B) (N := L))) L :=
      (EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff kUT.isPullback
        kUT.zero_total).mpr (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := L))
    have hleft : (EllipticCurveGeom.pointsBaseChangeEquiv kUT.isPullback kUT.zero_total
        (EllObj.yOnePoint (B := B) (N := L))).left = kUT.base ≫ PUT.left := by
      rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, ← hkUT_P,
        EllipticCurveGeom.pointsPullback_left_comp]
    exact (EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff L PUT
      (Z := Over.mk kUT.base) hleft).mpr hpb_ord
  obtain ⟨m, hm⟩ := hkUT_lift
  let β : EllObj.yOne B L ⟶ M :=
    EllObj.Hom.lift hM kUT m (by rw [hhM_base]; exact hm)
  have hβ_comp : β ≫ hM = kUT := EllObj.Hom.lift_comp _ _ _ _
  have hβ_base : β.base = m := EllObj.Hom.lift_base _ _ _ _
  have hβ_P : EllipticCurveGeom.pointsPullback β.isPullback β.zero_total PM =
      EllObj.yOnePoint (B := B) (N := L) := by
    symm
    rw [EllipticCurveGeom.eq_pointsPullback_iff]
    have h1 : PM.left ≫ hM.total = hM.base ≫ PUT.left :=
      EllipticCurveGeom.pointsPullback_left_comp hM.isPullback hM.zero_total PUT
    have h2 : (EllObj.yOnePoint (B := B) (N := L)).left ≫ kUT.total = kUT.base ≫ PUT.left := by
      have := EllipticCurveGeom.pointsPullback_left_comp kUT.isPullback kUT.zero_total PUT
      rwa [hkUT_P] at this
    have htot : β.total ≫ hM.total = kUT.total := congrArg EllObj.Hom.total hβ_comp
    have hbas : β.base ≫ hM.base = kUT.base := congrArg EllObj.Hom.base hβ_comp
    apply hM.isPullback.hom_ext
    · rw [Category.assoc, htot, h2, ← hbas, Category.assoc, ← h1, Category.assoc]
    · rw [Category.assoc, β.isPullback.w, ← Category.assoc,
        EllipticCurveGeom.left_comp_structureMap, Category.assoc,
        EllipticCurveGeom.left_comp_structureMap]
      simp
  have hβα : β ≫ α = 𝟙 (EllObj.yOne B L) := by
    refine hom_yOne_Unique h4 ?_
    have hcomp := EllipticCurveGeom.pointsPullback_comp α.isPullback α.zero_total
      β.isPullback β.zero_total (EllObj.yOnePoint (B := B) (N := L))
    rw [hα, hβ_P] at hcomp
    have h1 : EllipticCurveGeom.pointsPullback (β ≫ α).isPullback (β ≫ α).zero_total
        (EllObj.yOnePoint (B := B) (N := L)) = EllObj.yOnePoint (B := B) (N := L) := hcomp
    rw [h1, EllipticCurveGeom.eq_pointsPullback_iff]
    simp
  have hαkUT : α ≫ kUT = hM := by
    have h1 : ∀ s, PM.left s ≠ M.curve.zero s := fun s ↦ by
      simpa using pow_left_ne_zero_of_isOfNaiveExactOrder hPM_ord one_pos (by omega) s
    have h2 : ∀ s, (PM.left ≫ (M.curve.mulBy 2).left) s ≠ M.curve.zero s := fun s ↦ by
      rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy, show (2 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast]
      exact pow_left_ne_zero_of_isOfNaiveExactOrder hPM_ord (by norm_num) (by omega) s
    have h3 : ∀ s, (PM.left ≫ (M.curve.mulBy 3).left) s ≠ M.curve.zero s := fun s ↦ by
      rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy, show (3 : ℤ) = (3 : ℕ) from rfl,
        zpow_natCast]
      exact pow_left_ne_zero_of_isOfNaiveExactOrder hPM_ord (by norm_num) (by omega) s
    have hu := M.curve.existsUnique_tateNormalForm_curveGeom
      (EllipticCurveGeom.left_comp_structureMap PM) h1 h2 h3
    refine (EllObj.homProdCurveEquiv M).injective (Subtype.ext (hu.unique
      (y₁ := (EllObj.homProdCurveEquiv M (α ≫ kUT)).1)
      (y₂ := (EllObj.homProdCurveEquiv M hM).1) ?_ ?_))
    · refine ⟨(EllObj.homProdCurveEquiv M (α ≫ kUT)).2.1,
        (EllObj.homProdCurveEquiv M (α ≫ kUT)).2.2, ?_⟩
      rw [EllObj.homProdCurveEquiv_apply_fst, EllObj.homProdCurveEquiv_apply_snd]
      have hcomp := EllipticCurveGeom.pointsPullback_comp kUT.isPullback kUT.zero_total
        α.isPullback α.zero_total PUT
      rw [hkUT_P, hα] at hcomp
      have hl := EllipticCurveGeom.pointsPullback_left_comp (α ≫ kUT).isPullback
        (α ≫ kUT).zero_total PUT
      change EllipticCurveGeom.pointsPullback (α ≫ kUT).isPullback (α ≫ kUT).zero_total PUT = PM
        at hcomp
      rw [hcomp] at hl
      rw [← Category.assoc, hl, Category.assoc, EllObj.prodCurvePoint_left_prodCurveProj,
        Category.assoc]
      rfl
    · refine ⟨(EllObj.homProdCurveEquiv M hM).2.1, (EllObj.homProdCurveEquiv M hM).2.2, ?_⟩
      rw [EllObj.homProdCurveEquiv_apply_fst, EllObj.homProdCurveEquiv_apply_snd]
      have hl := EllipticCurveGeom.pointsPullback_left_comp hM.isPullback hM.zero_total PUT
      rw [← Category.assoc, hl, Category.assoc, EllObj.prodCurvePoint_left_prodCurveProj,
        Category.assoc]
      rfl
  have hαβ : α ≫ β = 𝟙 M := by
    refine EllObj.hom_ext_of_comp hM ?_ ?_
    · rw [Category.id_comp, Category.assoc, hβ_comp, hαkUT]
    · have : Mono hM.base := hhM_base.symm ▸ (inferInstance : Mono ιM)
      have hbase_eq : (α ≫ β).base ≫ hM.base = (𝟙 M : M ⟶ M).base ≫ hM.base := by
        rw [← EllObj.comp_base, Category.assoc, hβ_comp, hαkUT, EllObj.id_base, Category.id_comp]
      exact (cancel_mono hM.base).mp hbase_eq
  have : IsIso β.base :=
    ⟨⟨α.base, by rw [← EllObj.comp_base, hβα, EllObj.id_base],
      by rw [← EllObj.comp_base, hαβ, EllObj.id_base]⟩⟩
  rw [← hkUT_base, ← hm, ← hβ_base]
  exact @IsClosedImmersion.comp _ _ _ β.base ιM inferInstance hclosed_ιM

/-- Helper: given a closed immersion `iY : Y ⟶ Spec A ⨯ Spec B` with `Y` affine and a terminal
base `Spec Z`, every element of `Γ(Y, ⊤)` lies in the `A`-subalgebra generated by the pullbacks
from `B`. -/
private theorem adjoin_range_of_closedImmersion_prod {Z A B : Type u} [CommRing Z] [CommRing A]
    [CommRing B] [Algebra Z A] [Algebra Z B] (hterm : IsTerminal (Spec (.of Z)))
    {Y : Scheme.{u}} [Algebra A Γ(Y, ⊤)]
    (iY : Y ⟶ Spec (.of A) ⨯ Spec (.of B)) [IsClosedImmersion iY]
    (hstr : ∀ a : A, algebraMap A Γ(Y, ⊤) a =
      (iY.appTop).hom (((prod.fst : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of A)).appTop).hom
        ((Scheme.ΓSpecIso (.of A)).inv.hom a))) :
    Algebra.adjoin A (Set.range (fun b : B ↦
      (iY.appTop).hom (((prod.snd : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of B)).appTop).hom
        ((Scheme.ΓSpecIso (.of B)).inv.hom b)))) = ⊤ := by
  have hpb_prod : IsPullback
      (prod.fst : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of A))
      (prod.snd : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of B))
      (Spec.map (CommRingCat.ofHom (algebraMap Z A)))
      (Spec.map (CommRingCat.ofHom (algebraMap Z B))) :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk (hterm.hom_ext _ _)
      (fun s ↦ prod.lift s.fst s.snd) (fun _ ↦ prod.lift_fst _ _) (fun _ ↦ prod.lift_snd _ _)
      (fun _ _ hm1 hm2 ↦ prod.hom_ext (hm1.trans (prod.lift_fst _ _).symm)
        (hm2.trans (prod.lift_snd _ _).symm)))
  let eProd : Spec (.of A) ⨯ Spec (.of B) ≅ Spec (.of (A ⊗[Z] B)) :=
    hpb_prod.isoPullback ≪≫ pullbackSpecIso Z A B
  have : IsAffineHom (prod.fst : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of A)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance
  have : IsAffine (Spec (.of A) ⨯ Spec (.of B)) := isAffine_of_isAffineHom prod.fst
  have hsurj : Function.Surjective (iY.appTop).hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine iY).2
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, rfl⟩ := hsurj y
  let w : A ⊗[Z] B := (Scheme.ΓSpecIso (.of (A ⊗[Z] B))).hom.hom ((eProd.inv.appTop).hom z)
  let incL : A →+* A ⊗[Z] B := Algebra.TensorProduct.includeLeftRingHom
  let incR : B →+* A ⊗[Z] B :=
    (Algebra.TensorProduct.includeRight (R := Z) (A := A) (B := B)).toRingHom
  have hfst : eProd.hom ≫ Spec.map (CommRingCat.ofHom incL) = prod.fst := by
    dsimp [eProd, incL]
    rw [Category.assoc, pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]
  have hsnd : eProd.hom ≫ Spec.map (CommRingCat.ofHom incR) = prod.snd := by
    dsimp [eProd, incR]
    rw [Category.assoc, pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]
  have hnatL := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom incL)
  have hnatR := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom incR)
  have hzeq : z = (eProd.hom.appTop).hom ((Scheme.ΓSpecIso (.of (A ⊗[Z] B))).inv.hom w) := by
    have h1 := congrArg (fun g : Γ(Spec (.of (A ⊗[Z] B)), ⊤) ⟶ _ ↦ g.hom ((eProd.inv.appTop).hom z))
      (Scheme.ΓSpecIso (.of (A ⊗[Z] B))).hom_inv_id
    dsimp [w] at h1 ⊢
    rw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  rw [hzeq]
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    have hsplit : (a ⊗ₜ[Z] b : A ⊗[Z] B) = incL a * incR b := by
      simp [incL, incR, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hsplit, map_mul, map_mul, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hnat : ((Spec.map (CommRingCat.ofHom incL)).appTop).hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom a) =
          (Scheme.ΓSpecIso (.of (A ⊗[Z] B))).inv.hom (incL a) :=
        congrArg (fun g : CommRingCat.of A ⟶ _ ↦ g.hom a) hnatL.symm
      rw [← hnat, ← CommRingCat.comp_apply (Spec.map (CommRingCat.ofHom incL)).appTop
          eProd.hom.appTop, ← Scheme.Hom.comp_appTop, hfst, ← hstr a]
      exact Subalgebra.algebraMap_mem _ a
    · have hnat : ((Spec.map (CommRingCat.ofHom incR)).appTop).hom
          ((Scheme.ΓSpecIso (.of B)).inv.hom b) =
          (Scheme.ΓSpecIso (.of (A ⊗[Z] B))).inv.hom (incR b) :=
        congrArg (fun g : CommRingCat.of B ⟶ _ ↦ g.hom b) hnatR.symm
      rw [← hnat, ← CommRingCat.comp_apply (Spec.map (CommRingCat.ofHom incR)).appTop
          eProd.hom.appTop, ← Scheme.Hom.comp_appTop, hsnd]
      exact Algebra.subset_adjoin ⟨b, rfl⟩
  | add w1 w2 ih1 ih2 =>
    rw [map_add, map_add, map_add]
    exact Subalgebra.add_mem _ ih1 ih2

/-- When `L` is invertible in `R` (`4 ≤ L`), `Y1CoordRing R L` is generated as an `R`-algebra by
the image of `y1ToUniversalTateRingHom R L h4`. -/
theorem adjoin_range_y1ToUniversalTateRingHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Algebra.adjoin R (Set.range (y1ToUniversalTateRingHom R L h4)) = ⊤ := by
  let U := Spec (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))
  let iY : (EllObj.yOne (Spec (.of R)) L).base ⟶ Spec (.of R) ⨯ U :=
    prod.lift (EllObj.yOne (Spec (.of R)) L).structureMap
      (yOneToUniversalTateBase (Spec (.of R)) L h4)
  have : IsClosedImmersion iY :=
    isClosedImmersion_prodLift_yOneToUniversalTateBase h4
      (residueField_natCast_ne_zero_of_isUnit hLR)
  have : IsAffine (EllObj.yOne (Spec (.of R)) L).base := isAffine_yOne_of_isUnit R L hLR
  let eUL : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let eRing : ULift.{u} WeierstrassCurve.UniversalTate.Ring ≃+*
      WeierstrassCurve.UniversalTate.Ring := ULift.ringEquiv
  let : Algebra (ULift.{u} ℤ) R := ((Int.castRingHom R).comp eUL.toRingHom).toAlgebra
  let : Algebra (ULift.{u} ℤ) (ULift.{u} WeierstrassCurve.UniversalTate.Ring) :=
    ((eRing.symm.toRingHom.comp (Int.castRingHom _)).comp eUL.toRingHom).toAlgebra
  have hadj := adjoin_range_of_closedImmersion_prod (Z := ULift.{u} ℤ) (A := R)
    (B := ULift.{u} WeierstrassCurve.UniversalTate.Ring) specULiftZIsTerminal.{u} iY (fun a ↦ by
      have hcomp := congrArg (fun g ↦ (g.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a))
        (prod.lift_fst (EllObj.yOne (Spec (.of R)) L).structureMap
          (yOneToUniversalTateBase (Spec (.of R)) L h4))
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hcomp
      exact hcomp.symm)
  have hrange : Set.range (y1ToUniversalTateRingHom R L h4) =
      Set.range (fun b : ULift.{u} WeierstrassCurve.UniversalTate.Ring ↦
        (iY.appTop).hom (((prod.snd : Spec (.of R) ⨯ U ⟶ U).appTop).hom
          ((Scheme.ΓSpecIso (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))).inv.hom
            b))) := by
    have hpt : ∀ t : ULift.{u} WeierstrassCurve.UniversalTate.Ring,
        (iY.appTop).hom (((prod.snd : Spec (.of R) ⨯ U ⟶ U).appTop).hom
          ((Scheme.ΓSpecIso (.of _)).inv.hom t)) =
        y1ToUniversalTateRingHom R L h4 (eRing t) := by
      intro t
      have hcomp := congrArg (fun g ↦ (g.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom t))
        (prod.lift_snd (EllObj.yOne (Spec (.of R)) L).structureMap
          (yOneToUniversalTateBase (Spec (.of R)) L h4))
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hcomp
      change (iY.appTop).hom (((prod.snd : Spec (.of R) ⨯ U ⟶ U).appTop).hom _) =
        ((yOneToUniversalTateBase (Spec (.of R)) L h4).appTop).hom
          ((Scheme.ΓSpecIso (.of _)).inv.hom (eRing.symm (eRing t)))
      rw [eRing.symm_apply_apply]
      exact hcomp
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨eRing.symm t, (hpt (eRing.symm t)).trans (by simp)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨eRing t, (hpt t).symm⟩
  rw [hrange]
  exact hadj

/-- Two `R`-algebra homomorphisms out of `Y1CoordRing R L` (`4 ≤ L`, `IsUnit (L : R)`) coincide
once they agree on the Tate normal form coordinates `A` and `B`. -/
theorem y1CoordRing_algHom_ext {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) {f g : Y1CoordRing R L →ₐ[R] S}
    (hA : f (y1CoordA R L h4) = g (y1CoordA R L h4))
    (hB : f (y1CoordB R L h4) = g (y1CoordB R L h4)) : f = g := by
  have hcomp : f.toRingHom.comp (y1ToUniversalTateRingHom R L h4) =
      g.toRingHom.comp (y1ToUniversalTateRingHom R L h4) := by
    apply WeierstrassCurve.UniversalTate.Ring.ringHom_ext
    · simpa [y1CoordA, WeierstrassCurve.UniversalTate.curve,
        WeierstrassCurve.UniversalTate.polyCurve] using hA
    · simpa [y1CoordB, WeierstrassCurve.UniversalTate.curve,
        WeierstrassCurve.UniversalTate.polyCurve] using hB
  refine AlgHom.ext fun y ↦ ?_
  have hy : y ∈ Algebra.adjoin R (Set.range (y1ToUniversalTateRingHom R L h4)) := by
    rw [adjoin_range_y1ToUniversalTateRingHom R L h4 hLR]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨t, rfl⟩
    exact DFunLike.congr_fun hcomp t
  · intro r
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_add, map_add, hx₁, hx₂]
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_mul, map_mul, hx₁, hx₂]

/-- Helper: `projModelZero ≫ toEllipticCurveGeomIso.inv = toEllipticCurveGeom.zero`. -/
private theorem projModelZero_comp_toEllipticCurveGeomIso_inv {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    W.projModelZero ≫ W.toEllipticCurveGeomIso.inv = W.toEllipticCurveGeom.zero := by
  rw [← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Helper relating `P ^ n` on `toEllipticCurveGeom W` to `W.projModelMulBy n`. -/
private theorem toEllipticCurveGeom_point_pow_left {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] {x y : R} (h0 : W.toAffine.Equation x y) (n : ℕ) :
    let Pt0 : Spec (.of R) ⟶ W.projModel := W.projModelAffinePoint h0
    let P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
      Over.homMk (Pt0 ≫ (W.toEllipticCurveGeomIso).inv) (by
        simp [Pt0, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    (P ^ n).left = Pt0 ≫ W.projModelMulBy n ≫ (W.toEllipticCurveGeomIso).inv := by
  intro Pt0 P
  rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]
  change (Pt0 ≫ (W.toEllipticCurveGeomIso).inv) ≫ (W.toEllipticCurveGeom.mulBy (n : ℤ)).left = _
  rw [Category.assoc, WeierstrassCurve.projModelMulBy_eq W (n : ℤ), Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Helper: any elliptic curve `W = curveULift.map φ` pulls back `UniversalTate.curveGeom` and
`UniversalTate.pointHom` along `Spec φ`. -/
private theorem exists_tate_pullback_of_map_curveULift {R : Type u} [CommRing R]
    (φ : ULift.{u} WeierstrassCurve.UniversalTate.Ring →+* R)
    (W : WeierstrassCurve R) [W.IsElliptic]
    (hW : WeierstrassCurve.UniversalTate.curveULift.{u}.map φ = W)
    (h0 : W.toAffine.Equation 0 0) :
    ∃ g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{u}.carrier,
      IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.{u}.structureMap
        (Spec.map (CommRingCat.ofHom φ)) ∧
      W.toEllipticCurveGeom.zero ≫ g =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{u}.zero ∧
      (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) ≫ g =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.{u}.left := by
  subst hW
  let g := (WeierstrassCurve.UniversalTate.curveULift.{u}.map φ).toEllipticCurveGeomIso.hom ≫
    WeierstrassCurve.UniversalTate.curveULift.{u}.projModelBaseChange φ ≫
    WeierstrassCurve.UniversalTate.curveULift.{u}.toEllipticCurveGeomIso.inv
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (WeierstrassCurve.UniversalTate.curveULift.{u}.isPullback_projModelBaseChange φ).of_iso
      (WeierstrassCurve.UniversalTate.curveULift.{u}.map φ).toEllipticCurveGeomIso.symm
      WeierstrassCurve.UniversalTate.curveULift.{u}.toEllipticCurveGeomIso.symm
      (.refl _) (.refl _)
      (by simp [g])
      (by simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
      (by simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
      (by simp)
  · simp only [g, ← Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]
    rw [WeierstrassCurve.projModelZero_projModelBaseChange, Category.assoc,
      projModelZero_comp_toEllipticCurveGeomIso_inv]
  · simp only [g, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    have hbase := WeierstrassCurve.projModelAffinePoint_projModelBaseChange
      WeierstrassCurve.UniversalTate.curveULift.{u} φ
      WeierstrassCurve.UniversalTate.equation_curveULift_zero
    have hpt : (WeierstrassCurve.UniversalTate.curveULift.{u}.map φ).projModelAffinePoint h0 =
        (WeierstrassCurve.UniversalTate.curveULift.{u}.map φ).projModelAffinePoint
          (WeierstrassCurve.UniversalTate.equation_curveULift_zero.map φ) := by
      congr 1 <;> exact (map_zero φ).symm
    rw [hpt, hbase, Category.assoc, UniversalTate.pointHom_left,
      WeierstrassCurve.UniversalTate.point_def]

/-- Over a field `K`, `(0, 0)` on `tateNormalForm a b` has scheme-theoretic naive exact order `L`
iff its affine point has additive order `L`. -/
theorem isOfNaiveExactOrder_tateNormalForm_zero_iff {K : Type u} [Field K] [DecidableEq K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) {a b : K} (hb : b ≠ 0)
    [(WeierstrassCurve.tateNormalForm a b).IsElliptic] :
    let W := WeierstrassCurve.tateNormalForm a b
    let h0 := WeierstrassCurve.equation_tateNormalForm_zero a b
    let P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
      Over.homMk (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) (by
        simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    W.toEllipticCurveGeom.IsOfNaiveExactOrder P L ↔
      addOrderOf (TauCeti.PointedWeierstrassCurve.tateNormalForm a hb).point = L := by
  intro W h0 P
  let Pt0 : Spec (.of K) ⟶ W.projModel := W.projModelAffinePoint h0
  let pt : W.toAffine.Point := WeierstrassCurve.Affine.Point.some (W' := W.toAffine) 0 0
    (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)
  have hpt_eq : addOrderOf (TauCeti.PointedWeierstrassCurve.tateNormalForm a hb).point =
      addOrderOf pt := by
    rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_def]
  rw [hpt_eq]
  have hP_pow : ∀ n : ℕ, (P ^ n).left = Pt0 ≫ W.projModelMulBy n ≫ W.toEllipticCurveGeomIso.inv :=
    fun n ↦ toEllipticCurveGeom_point_pow_left W h0 n
  constructor
  · intro hP_ord
    have hL_zero : L • pt = 0 := by
      have h1 := congrArg
        (fun f : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap ↦
          f.left ≫ W.toEllipticCurveGeomIso.hom) hP_ord.pow_eq_one
      simp only [hP_pow L, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        EllipticCurveGeom.hom_one_left, Over.tensorUnit_hom,
        WeierstrassCurve.zero_toEllipticCurveGeomIso_hom] at h1
      have h1' : Pt0 ≫ W.projModelMulBy L = W.projModelZero := by
        change Pt0 ≫ W.projModelMulBy L = 𝟙 (Spec (.of K)) ≫ W.projModelZero at h1
        rwa [Category.id_comp] at h1
      let s0 : Spec (.of K) := IsLocalRing.closedPoint K
      have hnot : ¬ ((Pt0 ≫ W.projModelMulBy L) s0 ≠ W.projModelZero s0) :=
        fun hn ↦ hn (congrArg (fun f : Spec (.of K) ⟶ W.projModel ↦ f s0) h1')
      rw [WeierstrassCurve.projModelAffinePoint_projModelMulBy_ne_projModelZero_iff h0 L] at hnot
      push Not at hnot
      have hbot : s0.asIdeal = ⊥ := Ideal.eq_bot_of_prime s0.asIdeal
      have hψ0 : (W.ψ L).evalEval 0 0 = 0 := by rwa [hbot, Ideal.mem_bot] at hnot
      have hres := WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
        (WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero W
          (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) L hψ0)
      simpa [pt, natCast_zsmul] using hres
    have hk_ne : ∀ k : ℕ, 0 < k → k < L → k • pt ≠ 0 := by
      intro k hkpos hklt hk0
      have hk0' : (k : ℤ) • WeierstrassCurve.Affine.Point.some (W' := W.toAffine) 0 0
          (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) = 0 := by
        simpa [pt, natCast_zsmul] using hk0
      have h0k := WeierstrassCurve.projModelPoint_projModelMulBy_of_zsmul_eq_zero W
        (RingHom.id K) (h := WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) (n := (k : ℤ))
        hk0'
      have h0k' : Pt0 ≫ W.projModelMulBy k = W.projModelZero := by
        simpa [Pt0, WeierstrassCurve.projModelAffinePoint_def] using h0k
      have hcontra := pow_left_ne_zero_of_isOfNaiveExactOrder hP_ord hkpos hklt
        (IsLocalRing.closedPoint K)
      rw [hP_pow k, ← Category.assoc, h0k', projModelZero_comp_toEllipticCurveGeomIso_inv]
        at hcontra
      exact hcontra rfl
    exact (addOrderOf_eq_iff (by omega)).mpr ⟨hL_zero, fun m hm hpos ↦ hk_ne m hpos hm⟩
  · intro hord
    have hPL_zero : (L : ℤ) • pt = 0 := by
      rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
    have hPN : P ^ L = 1 := by
      ext1
      simp only [hP_pow L, EllipticCurveGeom.hom_one_left, Over.tensorUnit_hom]
      change Pt0 ≫ W.projModelMulBy L ≫ W.toEllipticCurveGeomIso.inv =
        𝟙 (Spec (.of K)) ≫ W.toEllipticCurveGeom.zero
      have h0L := WeierstrassCurve.projModelPoint_projModelMulBy_of_zsmul_eq_zero W
        (RingHom.id K) (h := WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) (n := (L : ℤ))
        hPL_zero
      have h0L' : Pt0 ≫ W.projModelMulBy L = W.projModelZero := by
        simpa [Pt0, WeierstrassCurve.projModelAffinePoint_def] using h0L
      rw [Category.id_comp, ← Category.assoc, h0L', projModelZero_comp_toEllipticCurveGeomIso_inv]
    have hPk : ∀ k : ℕ, 0 < k → k < L → ∀ s, (P ^ k).left s ≠ W.toEllipticCurveGeom.zero s := by
      intro k hkpos hklt s
      rw [hP_pow k]
      have hne : (k : ℤ) • pt ≠ 0 := by
        rw [natCast_zsmul]
        exact nsmul_ne_zero_of_lt_addOrderOf hkpos.ne' (hord.symm ▸ hklt)
      have hne_proj : (Pt0 ≫ W.projModelMulBy k) s ≠ W.projModelZero s := by
        rw [WeierstrassCurve.projModelAffinePoint_projModelMulBy_ne_projModelZero_iff h0 k s]
        intro hmem
        have hψ0 : (W.ψ k).evalEval 0 0 = 0 := by
          have : (s : PrimeSpectrum K).asIdeal.IsPrime := PrimeSpectrum.isPrime s
          have hbot : (s : PrimeSpectrum K).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
          rwa [hbot, Ideal.mem_bot] at hmem
        exact hne (WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
          (WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero W
            (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) k hψ0))
      intro heq
      apply hne_proj
      have h1 := congrArg (W.toEllipticCurveGeomIso.hom) heq
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← Scheme.Hom.comp_apply,
        WeierstrassCurve.zero_toEllipticCurveGeomIso_hom] at h1
      exact h1
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff]
    refine ⟨hPN, fun d hd hdL ↦ ?_⟩
    rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))
    have hdlt : d < L := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hd) hdL
    exact hPk d hd0 hdlt

/-- For any elliptic Tate normal form `W = tateNormalForm a b` over an `R`-algebra `A` and any
arrow `k : (Spec A, W) ⟶ EllObj.yOne (Spec R) L` (`4 ≤ L`) pulling `yOnePoint` back to `(0, 0)`,
the induced ring homomorphism `Y1CoordRing R L →+* A` sends `y1CoordA` to `a` and `y1CoordB` to
`b`. -/
theorem appTop_y1Coord_of_hom_tateNormalForm {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {a b : A} [hEll : (WeierstrassCurve.tateNormalForm a b).IsElliptic] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L)
    (k : (⟨Spec (.of A), Spec.map (CommRingCat.ofHom (algebraMap R A)),
        (WeierstrassCurve.tateNormalForm a b).toEllipticCurveGeom⟩ :
        EllObj (Spec (.of R))) ⟶ EllObj.yOne (Spec (.of R)) L)
    (hk : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := L)) =
        Over.homMk ((WeierstrassCurve.tateNormalForm a b).projModelAffinePoint
          (WeierstrassCurve.equation_tateNormalForm_zero a b) ≫
          (WeierstrassCurve.tateNormalForm a b).toEllipticCurveGeomIso.inv) (by
          simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])) :
    (Scheme.ΓSpecIso (.of A)).hom.hom ((k.base.appTop).hom (y1CoordA R L h4)) = a ∧
      (Scheme.ΓSpecIso (.of A)).hom.hom ((k.base.appTop).hom (y1CoordB R L h4)) = b := by
  let W := WeierstrassCurve.tateNormalForm a b
  have hΔ : IsUnit W.Δ := hEll.isUnit
  let h0 := WeierstrassCurve.equation_tateNormalForm_zero a b
  let P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    Over.homMk (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) (by
      simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
  have hk' : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L)) = P := hk
  have hnaive : W.toEllipticCurveGeom.IsOfNaiveExactOrder P L := by
    rw [← hk']
    exact (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of R)) (N := L)).pointsPullback
      k.isPullback k.zero_total
  let liftW : WeierstrassCurve.UniversalTate.Ring →+* A :=
    WeierstrassCurve.UniversalTate.lift hΔ
  let φUL : ULift.{u} WeierstrassCurve.UniversalTate.Ring →+* A :=
    liftW.comp ULift.ringEquiv.toRingHom
  have hW_eq : WeierstrassCurve.UniversalTate.curveULift.{u}.map φUL = W := by
    rw [WeierstrassCurve.UniversalTate.curveULift_eq, WeierstrassCurve.map_map]
    have hcomp : φUL.comp ULift.ringEquiv.symm.toRingHom = liftW :=
      RingHom.ext fun x ↦ by simp [φUL]
    rw [hcomp, WeierstrassCurve.UniversalTate.map_lift]
  have hmap_k : k.base ≫ yOneToUniversalTateBase (Spec (.of R)) L h4 =
      Spec.map (CommRingCat.ofHom φUL) := by
    obtain ⟨g2, hpb2, h02, hP2⟩ := exists_tate_pullback_of_map_curveULift φUL W hW_eq h0
    have hspecR := yOneClassifyingPair_spec (Spec (.of R)) L h4
    let g1 := k.total ≫ (yOneClassifyingPair (Spec (.of R)) L h4).2
    have hpb1 : IsPullback g1 W.toEllipticCurveGeom.structureMap
        UniversalTate.curveGeom.{u}.structureMap
        (k.base ≫ yOneToUniversalTateBase (Spec (.of R)) L h4) :=
      k.isPullback.paste_horiz hspecR.1
    have h01 : W.toEllipticCurveGeom.zero ≫ g1 =
        (k.base ≫ yOneToUniversalTateBase (Spec (.of R)) L h4) ≫
          UniversalTate.curveGeom.{u}.zero := by
      dsimp only [g1]
      rw [← Category.assoc, k.zero_total, Category.assoc, hspecR.2.1, Category.assoc]
      rfl
    have hP1 : P.left ≫ g1 =
        (k.base ≫ yOneToUniversalTateBase (Spec (.of R)) L h4) ≫
          UniversalTate.pointHom.{u}.left := by
      have hl := EllipticCurveGeom.pointsPullback_left_comp k.isPullback k.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
      rw [hk] at hl
      dsimp only [g1]
      rw [← Category.assoc, hl, Category.assoc, hspecR.2.2, Category.assoc]
      rfl
    have hu := W.toEllipticCurveGeom.existsUnique_tateNormalForm_curveGeom
      (EllipticCurveGeom.left_comp_structureMap P)
      (fun s ↦ by simpa using pow_left_ne_zero_of_isOfNaiveExactOrder hnaive one_pos (by omega) s)
      (fun s ↦ by
        rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy, show (2 : ℤ) = (2 : ℕ) from rfl,
          zpow_natCast]
        exact pow_left_ne_zero_of_isOfNaiveExactOrder hnaive (by norm_num) (by omega) s)
      (fun s ↦ by
        rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy, show (3 : ℤ) = (3 : ℕ) from rfl,
          zpow_natCast]
        exact pow_left_ne_zero_of_isOfNaiveExactOrder hnaive (by norm_num) (by omega) s)
    exact congrArg Prod.fst (hu.unique
      (y₁ := (k.base ≫ yOneToUniversalTateBase (Spec (.of R)) L h4, g1))
      (y₂ := (Spec.map (CommRingCat.ofHom φUL), g2))
      ⟨hpb1, h01, hP1⟩ ⟨hpb2, h02, hP2⟩)
  have hcomp : ((Scheme.ΓSpecIso (.of A)).hom.hom.comp (k.base.appTop).hom).comp
      (y1ToUniversalTateRingHom R L h4) = liftW := by
    refine RingHom.ext fun x ↦ ?_
    change ((Scheme.ΓSpecIso (.of A)).hom.hom)
      ((k.base.appTop).hom (((yOneToUniversalTateBase (Spec (.of R)) L h4).appTop).hom
        ((Scheme.ΓSpecIso (.of _)).inv.hom (.up x)))) = liftW x
    rw [← CommRingCat.comp_apply (yOneToUniversalTateBase (Spec (.of R)) L h4).appTop k.base.appTop,
      ← Scheme.Hom.comp_appTop, hmap_k]
    have hnat := congrArg (fun g : CommRingCat.of _ ⟶ _ ↦ g.hom (ULift.up x))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φUL))
    dsimp at hnat
    rw [← hnat]
    exact congrArg (fun g : CommRingCat.of A ⟶ _ ↦ g.hom (liftW x))
      (Scheme.ΓSpecIso (.of A)).inv_hom_id
  refine ⟨?_, ?_⟩
  · change (((Scheme.ΓSpecIso (.of A)).hom.hom.comp (k.base.appTop).hom).comp
      (y1ToUniversalTateRingHom R L h4)) WeierstrassCurve.UniversalTate.curve.a₁ = a
    rw [hcomp, ← WeierstrassCurve.map_a₁, WeierstrassCurve.UniversalTate.map_lift hΔ,
      WeierstrassCurve.tateNormalForm_a₁]
  · change (((Scheme.ΓSpecIso (.of A)).hom.hom.comp (k.base.appTop).hom).comp
      (y1ToUniversalTateRingHom R L h4)) WeierstrassCurve.UniversalTate.curve.a₃ = b
    rw [hcomp, ← WeierstrassCurve.map_a₃, WeierstrassCurve.UniversalTate.map_lift hΔ,
      WeierstrassCurve.tateNormalForm_a₃]

/-- For a field `K` with `4 ≤ L`, `K`-algebra homomorphisms `Y1CoordRing K L →ₐ[K] K` correspond
bijectively to pairs `(a, b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder K L`. -/
theorem existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder (K : Type u) [Field K]
    [DecidableEq K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    {a b : K} (hab : (a, b) ∈ TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder K L) :
    ∃! ψ : Y1CoordRing K L →ₐ[K] K,
      ψ (y1CoordA K L h4) = a ∧ ψ (y1CoordB K L h4) = b := by
  rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hab
  obtain ⟨hb, hexact⟩ := hab
  rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff] at hexact
  obtain ⟨hEll, hord⟩ := hexact
  rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_curve] at hEll
  let W : WeierstrassCurve K := WeierstrassCurve.tateNormalForm a b
  have : W.IsElliptic := hEll
  let X : EllObj (Spec (.of K)) :=
    { base := Spec (.of K)
      structureMap := Spec.map (CommRingCat.ofHom (algebraMap K K))
      curve := W.toEllipticCurveGeom }
  have h0 : W.toAffine.Equation 0 0 := WeierstrassCurve.equation_tateNormalForm_zero a b
  let P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk X.curve.structureMap :=
    Over.homMk (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) (by
      simp [X, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
  have hnaive : X.curve.IsOfNaiveExactOrder P L :=
    (isOfNaiveExactOrder_tateNormalForm_zero_iff L h4 hb).mpr hord
  obtain ⟨k, hk⟩ := exists_hom_yOne_of_point h4 (X := X) hnaive
  let ψRing : Y1CoordRing K L →+* K :=
    ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k.base.appTop).hom
  have hψ_alg : ∀ c : K, ψRing (algebraMap K (Y1CoordRing K L) c) = c := by
    intro c
    have hw : k.base ≫ (EllObj.yOne (Spec (.of K)) L).structureMap = 𝟙 (Spec (.of K)) := by
      simpa [X, show (algebraMap K K) = RingHom.id K from rfl] using k.base_structureMap
    have hid := congrArg (fun g : CommRingCat.of K ⟶ _ ↦ g.hom c)
      (Scheme.ΓSpecIso (.of K)).inv_hom_id
    change ((Scheme.ΓSpecIso (.of K)).hom.hom)
      ((k.base.appTop).hom (((EllObj.yOne (Spec (.of K)) L).structureMap.appTop).hom
        ((Scheme.ΓSpecIso (.of K)).inv.hom c))) = c
    rw [← CommRingCat.comp_apply ((EllObj.yOne (Spec (.of K)) L).structureMap.appTop) k.base.appTop,
      ← Scheme.Hom.comp_appTop, hw, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    exact hid
  let ψ : Y1CoordRing K L →ₐ[K] K := { toRingHom := ψRing, commutes' := hψ_alg }
  have hAB := appTop_y1Coord_of_hom_tateNormalForm (R := K) (A := K) (hEll := hEll) L h4 k hk
  exact ⟨ψ, ⟨hAB.1, hAB.2⟩, fun ψ' ⟨hA', hB'⟩ ↦
    y1CoordRing_algHom_ext L h4 hLK (hA'.trans hAB.1.symm) (hB'.trans hAB.2.symm)⟩

/-- Conversely, every `K`-algebra homomorphism `ψ : Y1CoordRing K L →ₐ[K] K` evaluates
`(y1CoordA K L h4, y1CoordB K L h4)` in `PointedWeierstrassCurve.tateNormalFormExactOrder K L`. -/
theorem eval_y1Coord_mem_tateNormalFormExactOrder (K : Type u) [Field K] [DecidableEq K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    (ψ : Y1CoordRing K L →ₐ[K] K) :
    (ψ (y1CoordA K L h4), ψ (y1CoordB K L h4)) ∈
      TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder K L := by
  let a : K := ψ (y1CoordA K L h4)
  let b : K := ψ (y1CoordB K L h4)
  have hb : b ≠ 0 := ((isUnit_y1CoordB K L h4).map ψ).ne_zero
  have hΔ : IsUnit (WeierstrassCurve.tateNormalForm a b).Δ := by
    have h1 : IsUnit (ψ.toRingHom
        (WeierstrassCurve.tateNormalForm (y1CoordA K L h4) (y1CoordB K L h4)).Δ) :=
      (isUnit_tateNormalForm_y1Coord_Δ K L h4).map ψ.toRingHom
    rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
  let W : WeierstrassCurve K := WeierstrassCurve.tateNormalForm a b
  have hEll : W.IsElliptic := ⟨hΔ⟩
  rw [TauCeti.PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
  refine ⟨hb, ?_⟩
  rw [TauCeti.PointedWeierstrassCurve.mem_exactOrder_iff]
  refine ⟨by rw [TauCeti.PointedWeierstrassCurve.tateNormalForm_curve]; exact hEll, ?_⟩
  have : IsAffine (EllObj.yOne (Spec (.of K)) L).base := isAffine_yOne_of_isUnit K L hLK
  let s : Spec (.of K) ⟶ (EllObj.yOne (Spec (.of K)) L).base :=
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (EllObj.yOne (Spec (.of K)) L).base.isoSpec.inv
  let φUL : ULift.{u} WeierstrassCurve.UniversalTate.Ring →+* K :=
    (ψ.toRingHom.comp (y1ToUniversalTateRingHom K L h4)).comp ULift.ringEquiv.toRingHom
  have hs_comp : s ≫ yOneToUniversalTateBase (Spec (.of K)) L h4 =
      Spec.map (CommRingCat.ofHom φUL) := by
    let Y := (EllObj.yOne (Spec (.of K)) L).base
    let U := Spec (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))
    let f1 : Spec (.of K) ⟶ U := s ≫ yOneToUniversalTateBase (Spec (.of K)) L h4
    let f2 : Spec (.of K) ⟶ U := Spec.map (CommRingCat.ofHom φUL)
    have happ : f1.appTop = f2.appTop := by
      have happ_inv : (Scheme.ΓSpecIso (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))).inv ≫
          f1.appTop =
          (Scheme.ΓSpecIso (.of (ULift.{u} WeierstrassCurve.UniversalTate.Ring))).inv ≫
            f2.appTop := by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun x ↦ ?_
        have hiso_app : ∀ y : Y1CoordRing K L,
            (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom.hom ((Y.isoSpec.inv.appTop).hom y) =
              y := by
          intro y
          have h1 : Y.isoSpec.inv ≫ Y.isoSpec.hom = 𝟙 _ := Iso.inv_hom_id _
          have h2 := congrArg (fun g ↦ (g.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom y)) h1
          have h3 : (Y.isoSpec.hom.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom y) = y := by
            change (Y.toSpecΓ.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom y) = y
            rw [Scheme.toSpecΓ_appTop]
            exact congrArg (fun g : CommRingCat.of (Y1CoordRing K L) ⟶ _ ↦ g.hom y)
              (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).inv_hom_id
          have h2' : (Y.isoSpec.inv.appTop).hom y =
              (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).inv.hom y := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h3, Scheme.Hom.id_appTop,
              CommRingCat.id_apply] at h2
            exact h2
          rw [h2']
          exact congrArg (fun g : CommRingCat.of (Y1CoordRing K L) ⟶ _ ↦ g.hom y)
            (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).inv_hom_id
        have hs_app : ∀ y : Y1CoordRing K L,
            (s.appTop).hom y = (Scheme.ΓSpecIso (.of K)).inv.hom (ψ y) := by
          intro y
          change ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop).hom
            ((Y.isoSpec.inv.appTop).hom y) = _
          have hnat := congrArg (fun g : CommRingCat.of (Y1CoordRing K L) ⟶ _ ↦
              g.hom ((Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom.hom
                ((Y.isoSpec.inv.appTop).hom y)))
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom)).symm
          have hid := congrArg (fun g : Γ(Spec (.of (Y1CoordRing K L)), ⊤) ⟶ _ ↦
              g.hom ((Y.isoSpec.inv.appTop).hom y))
            (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom_inv_id
          dsimp at hnat hid
          rw [hid, hiso_app] at hnat
          exact hnat
        have hnat2 := congrArg (fun g : CommRingCat.of _ ⟶ _ ↦ g.hom x)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φUL)).symm
        change (f1.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom x) =
          (f2.appTop).hom ((Scheme.ΓSpecIso (.of _)).inv.hom x)
        dsimp only [f1, f2]
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs_app]
        exact hnat2.symm ▸ rfl
      exact (cancel_epi (Scheme.ΓSpecIso (.of _)).inv).mp happ_inv
    have hf1 := (Scheme.Spec.map_preimage f1).symm
    have hf2 := (Scheme.Spec.map_preimage f2).symm
    have hpre_eq : (Scheme.Spec.preimage f1).unop = (Scheme.Spec.preimage f2).unop := by
      have h1 := Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.preimage f1).unop
      have h2 := Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.preimage f2).unop
      change (Scheme.Spec.preimage f1).unop ≫ (Scheme.ΓSpecIso (.of K)).inv =
          (Scheme.ΓSpecIso (.of _)).inv ≫ (Scheme.Spec.map (Scheme.Spec.preimage f1)).appTop at h1
      change (Scheme.Spec.preimage f2).unop ≫ (Scheme.ΓSpecIso (.of K)).inv =
          (Scheme.ΓSpecIso (.of _)).inv ≫ (Scheme.Spec.map (Scheme.Spec.preimage f2)).appTop at h2
      rw [Scheme.Spec.map_preimage] at h1 h2
      rw [happ] at h1
      exact (cancel_mono (Scheme.ΓSpecIso (.of K)).inv).mp (h1.trans h2.symm)
    change f1 = f2
    rw [hf1, hf2, Quiver.Hom.unop_inj hpre_eq]
  have hW_eq : WeierstrassCurve.UniversalTate.curveULift.{u}.map φUL = W := by
    rw [WeierstrassCurve.UniversalTate.map_curveULift]
    ext <;> simp [W, φUL, a, b, y1CoordA, y1CoordB, WeierstrassCurve.UniversalTate.curveULift_a₁,
      WeierstrassCurve.UniversalTate.curveULift_a₃, ULift.ringEquiv]
  have h0 : W.toAffine.Equation 0 0 := WeierstrassCurve.equation_tateNormalForm_zero a b
  let P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    Over.homMk (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) (by
      simp [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
  obtain ⟨g2, hpb2, h02, hP2⟩ := exists_tate_pullback_of_map_curveULift φUL W hW_eq h0
  have hspecK := yOneClassifyingPair_spec (Spec (.of K)) L h4
  let Y_K := EllObj.yOne (Spec (.of K)) L
  let E' : EllipticCurveGeom (Spec (.of K)) := Y_K.curve.baseChange s
  let pr' : E'.carrier ⟶ Y_K.curve.carrier :=
    (Y_K.curve.baseChangeIso s).hom ≫ pullback.fst Y_K.curve.structureMap s
  have hpb' : IsPullback pr' E'.structureMap Y_K.curve.structureMap s :=
    Y_K.curve.isPullback_baseChange s
  have h0' : E'.zero ≫ pr' = s ≫ Y_K.curve.zero := by simp [E', pr']
  let g1 : E'.carrier ⟶ UniversalTate.curveGeom.{u}.carrier :=
    pr' ≫ (yOneClassifyingPair (Spec (.of K)) L h4).2
  have hpb1 : IsPullback g1 E'.structureMap UniversalTate.curveGeom.{u}.structureMap
      (Spec.map (CommRingCat.ofHom φUL)) := by
    rw [← hs_comp]
    exact hpb'.paste_horiz hspecK.1
  let e : W.toEllipticCurveGeom.carrier ≅ E'.carrier := (hpb1.isoIsPullback _ _ hpb2).symm
  have he_g : e.hom ≫ g1 = g2 := IsPullback.isoIsPullback_inv_fst _ _ hpb1 hpb2
  have he_str : e.hom ≫ E'.structureMap = W.toEllipticCurveGeom.structureMap :=
    IsPullback.isoIsPullback_inv_snd _ _ hpb1 hpb2
  have h01 : E'.zero ≫ g1 =
      Spec.map (CommRingCat.ofHom φUL) ≫ UniversalTate.curveGeom.{u}.zero := by
    rw [← hs_comp]
    dsimp only [g1]
    rw [← Category.assoc, h0', Category.assoc, hspecK.2.1, Category.assoc]
    rfl
  have he_zero : W.toEllipticCurveGeom.zero ≫ e.hom = E'.zero := by
    apply hpb1.hom_ext
    · rw [Category.assoc, he_g, h02, ← h01]
    · rw [Category.assoc, he_str, W.toEllipticCurveGeom.zero_comp, E'.zero_comp]
  let P' := EllipticCurveGeom.pointsPullback hpb' h0'
    (EllObj.yOnePoint (B := Spec (.of K)) (N := L))
  have hP'_ord : E'.IsOfNaiveExactOrder P' L :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of K)) (N := L)).pointsPullback hpb' h0'
  have hP1 : P'.left ≫ g1 =
      Spec.map (CommRingCat.ofHom φUL) ≫ UniversalTate.pointHom.{u}.left := by
    rw [← hs_comp]
    have hl1 := EllipticCurveGeom.pointsPullback_left_comp hpb' h0'
      (EllObj.yOnePoint (B := Spec (.of K)) (N := L))
    dsimp only [g1]
    rw [← Category.assoc, hl1, Category.assoc, hspecK.2.2, Category.assoc]
    rfl
  have he_P : P.left ≫ e.hom = P'.left := by
    apply hpb1.hom_ext
    · rw [Category.assoc, he_g]
      change (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) ≫ g2 = P'.left ≫ g1
      rw [hP2, ← hP1]
    · rw [Category.assoc, he_str]
      have h1 : P.left ≫ W.toEllipticCurveGeom.structureMap = 𝟙 (Spec (.of K)) :=
        EllipticCurveGeom.left_comp_structureMap P
      have h2 : P'.left ≫ E'.structureMap = 𝟙 (Spec (.of K)) :=
        EllipticCurveGeom.left_comp_structureMap P'
      exact h1.trans h2.symm
  have hpb_e : IsPullback e.hom W.toEllipticCurveGeom.structureMap E'.structureMap
      (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨by rw [he_str, Category.comp_id]⟩
  have he_zero' : W.toEllipticCurveGeom.zero ≫ e.hom = 𝟙 (Spec (.of K)) ≫ E'.zero := by
    rw [Category.id_comp]; exact he_zero
  have he_pull : EllipticCurveGeom.pointsPullback hpb_e he_zero' P' = P := by
    symm
    rw [EllipticCurveGeom.eq_pointsPullback_iff, Category.id_comp]
    exact he_P
  have hP_ord : W.toEllipticCurveGeom.IsOfNaiveExactOrder P L := by
    rw [← he_pull]
    exact hP'_ord.pointsPullback hpb_e he_zero'
  exact (isOfNaiveExactOrder_tateNormalForm_zero_iff L h4 hb).mp hP_ord

/-- Equivalence between `K`-points `Y1CoordRing K L →ₐ[K] K` and exact-order Tate normal form
pairs `(a, b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder K L`. -/
noncomputable def y1CoordRingAlgHomEquivTateNormalForm (K : Type u) [Field K] [DecidableEq K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) :
    (Y1CoordRing K L →ₐ[K] K) ≃
      TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder K L :=
  Equiv.ofBijective
    (fun ψ ↦ ⟨(ψ (y1CoordA K L h4), ψ (y1CoordB K L h4)),
      eval_y1Coord_mem_tateNormalFormExactOrder K L h4 hLK ψ⟩)
    ⟨fun ψ₁ ψ₂ h ↦ by
        have hp := congrArg Subtype.val h
        exact y1CoordRing_algHom_ext L h4 hLK (congrArg Prod.fst hp) (congrArg Prod.snd hp),
      fun ⟨⟨a, b⟩, hab⟩ ↦ by
        obtain ⟨ψ, ⟨hA, hB⟩, -⟩ :=
          existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder K L h4 hLK hab
        exact ⟨ψ, Subtype.ext (Prod.ext hA hB)⟩⟩

end TateCoordinatesAndPoints

/-! ### 2. Characteristic-Zero Geometric Integrality -/

section CharZeroIntegrality

open UpperHalfPlane
open scoped Manifold

/-- Complex evaluation homomorphism `Y1CoordRing ℂ L →ₐ[ℂ] ℂ` attached to `z ∈ ℍ` via the
Tate normal form of `(E_z, 1 / L)` (`4 ≤ L`). -/
noncomputable def y1ComplexPoint (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (z : ℍ) :
    Y1CoordRing ℂ L →ₐ[ℂ] ℂ :=
  let : DecidableEq ℂ := Classical.decEq ℂ
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  (y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ).symm
    ⟨(z.pointedWeierstrassCurve L).tateNormalFormCoeffs,
      UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder h4 z⟩

theorem y1ComplexPoint_y1CoordA (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (z : ℍ) :
    y1ComplexPoint L h4 z (y1CoordA ℂ L h4) =
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
  classical
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h := congrArg (fun p ↦ p.1.1)
    ((y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ).apply_symm_apply
      ⟨(z.pointedWeierstrassCurve L).tateNormalFormCoeffs,
        UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder
          h4 z⟩)
  exact h

theorem y1ComplexPoint_y1CoordB (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (z : ℍ) :
    y1ComplexPoint L h4 z (y1CoordB ℂ L h4) =
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  classical
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have h := congrArg (fun p ↦ p.1.2)
    ((y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ).apply_symm_apply
      ⟨(z.pointedWeierstrassCurve L).tateNormalFormCoeffs,
        UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder
          h4 z⟩)
  exact h

/-- An element of `Y1CoordRing ℂ L` vanishing at every `z ∈ ℍ` is zero, by Hilbert's
Nullstellensatz, smoothness (reducedness), and surjectivity of complex uniformization. -/
theorem eq_zero_of_forall_y1ComplexPoint_eq_zero {L : ℕ} [NeZero L] (h4 : 4 ≤ L)
    {f : Y1CoordRing ℂ L} (hf : ∀ z : ℍ, y1ComplexPoint L h4 z f = 0) : f = 0 := by
  classical
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have : Algebra.Smooth ℂ (Y1CoordRing ℂ L) := smooth_y1CoordRing_of_isUnit ℂ L h4 hLℂ
  have : Algebra.FiniteType ℂ (Y1CoordRing ℂ L) := Algebra.FiniteType.of_finitePresentation
  have : IsReduced (Y1CoordRing ℂ L) := TauCeti.isReduced_of_smooth ℂ (Y1CoordRing ℂ L)
  have : IsJacobsonRing (Y1CoordRing ℂ L) := isJacobsonRing_of_finiteType (A := ℂ)
  have hf_jac : f ∈ (⊥ : Ideal (Y1CoordRing ℂ L)).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let : m.IsMaximal := hm
    let : Field (Y1CoordRing ℂ L ⧸ m) := Ideal.Quotient.field m
    have : Algebra.FiniteType ℂ (Y1CoordRing ℂ L ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) Ideal.Quotient.mk_surjective
    have : Module.Finite ℂ (Y1CoordRing ℂ L ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing ℂ (Y1CoordRing ℂ L ⧸ m)
    have : Algebra.IsAlgebraic ℂ (Y1CoordRing ℂ L ⧸ m) := Algebra.IsAlgebraic.of_finite ℂ _
    let emb : (Y1CoordRing ℂ L ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
    let ψ : Y1CoordRing ℂ L →ₐ[ℂ] ℂ := emb.comp (Ideal.Quotient.mkₐ ℂ m)
    let p := y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ ψ
    obtain ⟨q, hq⟩ := (TauCeti.gamma1QuotientEquivTateNormalForm L h4).surjective p
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    have hp_eq : p = ⟨(z.pointedWeierstrassCurve L).tateNormalFormCoeffs,
        UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder
          h4 z⟩ := by
      apply Subtype.ext
      rw [← hq, TauCeti.coe_gamma1QuotientEquivTateNormalForm_mk]
    have hψ_eq : ψ = y1ComplexPoint L h4 z := by
      apply (y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ).injective
      change p = _
      rw [hp_eq]
      exact ((y1CoordRingAlgHomEquivTateNormalForm ℂ L h4 hLℂ).apply_symm_apply _).symm
    have hψf : ψ f = 0 := by rw [hψ_eq]; exact hf z
    have hmk : Ideal.Quotient.mk m f = 0 :=
      emb.toRingHom.injective (by simpa [ψ] using hψf)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  rw [← Ideal.radical_eq_jacobson] at hf_jac
  obtain ⟨n, hn⟩ := hf_jac
  exact IsReduced.eq_zero f ⟨n, Ideal.mem_bot.mp hn⟩

/-- Every regular function on `Y₁(L)_ℂ` evaluates to a holomorphic function on the upper
half-plane `ℍ`. -/
theorem mdifferentiable_y1ComplexPoint {L : ℕ} [NeZero L] (h4 : 4 ≤ L)
    (f : Y1CoordRing ℂ L) : MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z f := by
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let S : Subalgebra ℂ (Y1CoordRing ℂ L) :=
    { carrier := {g | MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z g}
      mul_mem' := fun {a b} ha hb ↦ by
        have h : (fun z : ℍ ↦ y1ComplexPoint L h4 z (a * b)) =
            (fun z : ℍ ↦ y1ComplexPoint L h4 z a) * (fun z : ℍ ↦ y1ComplexPoint L h4 z b) :=
          funext fun z ↦ map_mul (y1ComplexPoint L h4 z) a b
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (a * b)
        exact h ▸ ha.mul hb
      one_mem' := by
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z 1
        simpa only [map_one] using mdifferentiable_const
      add_mem' := fun {a b} ha hb ↦ by
        have h : (fun z : ℍ ↦ y1ComplexPoint L h4 z (a + b)) =
            (fun z : ℍ ↦ y1ComplexPoint L h4 z a) + (fun z : ℍ ↦ y1ComplexPoint L h4 z b) :=
          funext fun z ↦ map_add (y1ComplexPoint L h4 z) a b
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (a + b)
        exact h ▸ ha.add hb
      zero_mem' := by
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z 0
        simpa only [map_zero] using mdifferentiable_const
      algebraMap_mem' := fun c ↦ by
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (algebraMap ℂ _ c)
        simpa only [AlgHom.commutes] using mdifferentiable_const }
  let evPoly : MvPolynomial (Fin 2) ℤ →+* Y1CoordRing ℂ L :=
    (y1ToUniversalTateRingHom ℂ L h4).comp
      (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring)
  have hpoly : ∀ p : MvPolynomial (Fin 2) ℤ, evPoly p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : evPoly (MvPolynomial.C c) = algebraMap ℂ (Y1CoordRing ℂ L) (c : ℂ) := by
        change (evPoly.comp MvPolynomial.C) c = _
        rw [eq_intCast (evPoly.comp MvPolynomial.C) c, map_intCast]
      rw [hc]
      exact S.algebraMap_mem (c : ℂ)
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine S.mul_mem hp ?_
      fin_cases i
      · have hA : evPoly (MvPolynomial.X 0) = y1CoordA ℂ L h4 := by
          simp [evPoly, y1CoordA, WeierstrassCurve.UniversalTate.curve,
            WeierstrassCurve.UniversalTate.polyCurve]
        change evPoly (MvPolynomial.X 0) ∈ S
        rw [hA]
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (y1CoordA ℂ L h4)
        simp_rw [y1ComplexPoint_y1CoordA]
        exact UpperHalfPlane.mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve
      · have hB : evPoly (MvPolynomial.X 1) = y1CoordB ℂ L h4 := by
          simp [evPoly, y1CoordB, WeierstrassCurve.UniversalTate.curve,
            WeierstrassCurve.UniversalTate.polyCurve]
        change evPoly (MvPolynomial.X 1) ∈ S
        rw [hB]
        change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (y1CoordB ℂ L h4)
        simp_rw [y1ComplexPoint_y1CoordB]
        exact UpperHalfPlane.mdifferentiable_snd_tateNormalFormCoeffs_pointedWeierstrassCurve
  have hrange : Set.range (y1ToUniversalTateRingHom ℂ L h4) ⊆ (S : Set (Y1CoordRing ℂ L)) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hx⟩ :=
      IsLocalization.surj (Submonoid.powers WeierstrassCurve.UniversalTate.polyCurve.Δ) x
    have hΔ_ne : ∀ z : ℍ,
        y1ComplexPoint L h4 z (evPoly WeierstrassCurve.UniversalTate.polyCurve.Δ) ≠ 0 := by
      intro z
      have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
          WeierstrassCurve.UniversalTate.polyCurve.Δ) :=
        IsLocalization.Away.algebraMap_isUnit WeierstrassCurve.UniversalTate.polyCurve.Δ
      exact ((hu.map (y1ToUniversalTateRingHom ℂ L h4)).map
        (y1ComplexPoint L h4 z).toRingHom).ne_zero
    have hfun : (fun z : ℍ ↦ y1ComplexPoint L h4 z (y1ToUniversalTateRingHom ℂ L h4 x)) =
        fun z : ℍ ↦ y1ComplexPoint L h4 z (evPoly p) /
          y1ComplexPoint L h4 z (evPoly WeierstrassCurve.UniversalTate.polyCurve.Δ) ^ n := by
      funext z
      refine eq_div_iff (pow_ne_zero n (hΔ_ne z)) |>.mpr ?_
      have h1 := congrArg (fun t ↦ y1ComplexPoint L h4 z (y1ToUniversalTateRingHom ℂ L h4 t)) hx
      simpa [evPoly, map_mul, map_pow] using h1
    change MDiff fun z : ℍ ↦ y1ComplexPoint L h4 z (y1ToUniversalTateRingHom ℂ L h4 x)
    rw [hfun]
    exact (hpoly p).div ((hpoly WeierstrassCurve.UniversalTate.polyCurve.Δ).pow n)
      fun z ↦ pow_ne_zero n (hΔ_ne z)
  have htop : (⊤ : Subalgebra ℂ (Y1CoordRing ℂ L)) ≤ S := by
    rw [← adjoin_range_y1ToUniversalTateRingHom ℂ L h4 hLℂ]
    exact Algebra.adjoin_le hrange
  exact htop trivial

/-- The coordinate ring `Y1CoordRing ℂ L` of `Y₁(L)_ℂ` (`4 ≤ L`) is an integral domain. -/
theorem isDomain_y1CoordRing_complex (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing ℂ L) := by
  have : Nontrivial (Y1CoordRing ℂ L) :=
    (y1ComplexPoint L h4 ⟨Complex.I, by simp⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (Y1CoordRing ℂ L) := by
    refine ⟨fun {f g} hfg ↦ ?_⟩
    let U : Set ℂ := {z : ℂ | 0 < z.im}
    let F : ℂ → ℂ := (fun z : ℍ ↦ y1ComplexPoint L h4 z f) ∘ UpperHalfPlane.ofComplex
    let G : ℂ → ℂ := (fun z : ℍ ↦ y1ComplexPoint L h4 z g) ∘ UpperHalfPlane.ofComplex
    have hF_an : AnalyticOnNhd ℂ F U :=
      (UpperHalfPlane.mdifferentiable_iff.mp (mdifferentiable_y1ComplexPoint h4 f)).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hG_an : AnalyticOnNhd ℂ G U :=
      (UpperHalfPlane.mdifferentiable_iff.mp (mdifferentiable_y1ComplexPoint h4 g)).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hFG : ∀ z ∈ U, F z * G z = 0 := by
      intro z hz
      simp only [F, G, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        ← map_mul, hfg, map_zero]
    rcases hF_an.eq_zero_or_eq_zero_of_mul_eq_zero hG_an hFG
        (convex_halfSpace_im_gt 0).isPreconnected with hF0 | hG0
    · refine Or.inl (eq_zero_of_forall_y1ComplexPoint_eq_zero h4 fun z ↦ ?_)
      have h := hF0 z z.im_pos
      simpa [F, UpperHalfPlane.ofComplex_apply] using h
    · refine Or.inr (eq_zero_of_forall_y1ComplexPoint_eq_zero h4 fun z ↦ ?_)
      have h := hG0 z z.im_pos
      simpa [G, UpperHalfPlane.ofComplex_apply] using h
  exact NoZeroDivisors.to_isDomain _

/-- For any field `K` admitting a ring embedding `φ : K →+* ℂ`, `Y1CoordRing K L` (`4 ≤ L`) is
an integral domain. -/
theorem isDomain_y1CoordRing_of_ringHom_complex {K : Type} [Field K] (φ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : IsDomain (Y1CoordRing K L) := by
  let : Algebra K ℂ := φ.toAlgebra
  have hLK : IsUnit (L : K) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := congrArg φ h0
    rw [map_natCast, map_zero] at h1
    exact Nat.cast_ne_zero.mpr (NeZero.ne L) h1
  let e := y1CoordRingBaseChangeEquiv K ℂ L h4 hLK
  let emb : Y1CoordRing K L →+* Y1CoordRing ℂ L :=
    e.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := K) (A := ℂ) (B := Y1CoordRing K L)).toRingHom
  have hemb : Function.Injective emb :=
    e.injective.comp (Algebra.TensorProduct.includeRight_injective (R := K) (A := ℂ)
      (B := Y1CoordRing K L) φ.injective)
  have : IsDomain (Y1CoordRing ℂ L) := isDomain_y1CoordRing_complex L h4
  exact hemb.isDomain emb

/-- The coordinate ring `Y1CoordRing (AlgebraicClosure ℚ) L` (`4 ≤ L`) is an integral domain. -/
theorem isDomain_y1CoordRing_algClosure (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
  isDomain_y1CoordRing_of_ringHom_complex
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom L h4

/-- The coordinate ring `Y1CoordRing ℚ L` (`4 ≤ L`) is an integral domain. -/
theorem isDomain_y1CoordRing_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing ℚ L) :=
  isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4

end CharZeroIntegrality

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover

end
