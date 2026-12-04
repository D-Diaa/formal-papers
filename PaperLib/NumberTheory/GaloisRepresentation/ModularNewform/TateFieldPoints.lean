module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveBase
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveBase
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# Universal Tate Normal Form and Field-Point Classification on `Y₁(M)` and `Y₁(M; q)`

This module establishes the field-point classifying dictionary between `k`-algebra homomorphisms
out of the coordinate rings `Y1Ring k M` and `yOneSimCoordRing k M q` into a field `K / k` and
elliptic Weierstrass curves in Tate normal form equipped with exact-order points over `K`, under
standard Lean axioms:

1. **Universal Tate normal form**: defines `yOneTateRingHom`, `yOneTateA`, `yOneTateB`,
   `yOneSimTateA`, `yOneSimTateB`, and `yOneUnivCurve`, and proves the extensionality principle
   `y1Ring_algHom_ext`.
2. **Field-point classifying bijections**: constructs `yOneEllHomOfAlgHom` and
   `yOneSimEllHomOfAlgHom`, proving `addOrderOf_tateZeroPoint_yOneCurveOfAlgHom`,
   `existsUnique_yOneAlgHom_of_tate`, `addOrderOf_yOneSimPointOfAlgHom`, and
   `existsUnique_yOneSimAlgHom_of_tate`.
3. **Functoriality and deck/diamond actions**: proves base-change functoriality
   `yOneSimPointOfAlgHom_comp`, the `(ZMod q)ˣ`-deck action `yOneSimPointOfAlgHom_comp_deck`,
   and the `(ZMod M)ˣ`-diamond actions `yOneDiamond_tate` and `yOneSimDiamond_tate` via
   `WeierstrassCurve.toTateNormalForm`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2–4.
* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  **33** (1976), 193–237.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints

/-! ### 1. Point Transport and Universal Tate Coefficients -/

/-- Transport an affine point across an equality of Weierstrass curves over the same field. -/
@[expose]
def pointCast {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h

@[simp]
theorem pointCast_refl {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
    (P : W.toAffine.Point) : pointCast (rfl : W = W) P = P := by
  rfl

@[simp]
theorem pointCast_symm {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) : (pointCast h).symm = pointCast h.symm := by
  subst h; rfl

@[simp]
theorem pointCast_trans {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ W₃ : WeierstrassCurve K}
    (h₁ : W₁ = W₂) (h₂ : W₂ = W₃) (P : W₁.toAffine.Point) :
    pointCast h₂ (pointCast h₁ P) = pointCast (h₁.trans h₂) P := by
  subst h₁; subst h₂; rfl

@[simp]
theorem pointCast_some {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) {x y : K} (hns : W₁.toAffine.Nonsingular x y) :
    pointCast h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h; rfl

theorem addOrderOf_pointCast {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) (P : W₁.toAffine.Point) :
    addOrderOf (pointCast h P) = addOrderOf P :=
  AddEquiv.addOrderOf_eq (pointCast h) P

/-- Ring homomorphism `UniversalTate.Ring →+* Y1Ring R M` classifying the universal elliptic curve
in Tate normal form over `Y₁(M)_R`. -/
noncomputable def yOneTateRingHom (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    WeierstrassCurve.UniversalTate.Ring →+* Y1Ring R M :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd).appTop).hom.comp
      ULift.ringEquiv.symm.toRingHom

/-- The universal Tate normal form `a`-coefficient in `Y1Ring R M`. -/
noncomputable def yOneTateA (R : Type) [CommRing R] (M : ℕ) [NeZero M] : Y1Ring R M :=
  yOneTateRingHom R M WeierstrassCurve.UniversalTate.curve.a₁

theorem yOneTateA_eq (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    yOneTateA R M = yOneTateRingHom R M WeierstrassCurve.UniversalTate.curve.a₁ := by
  rfl

/-- The universal Tate normal form `b`-coefficient in `Y1Ring R M`. -/
noncomputable def yOneTateB (R : Type) [CommRing R] (M : ℕ) [NeZero M] : Y1Ring R M :=
  yOneTateRingHom R M WeierstrassCurve.UniversalTate.curve.a₃

theorem yOneTateB_eq (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    yOneTateB R M = yOneTateRingHom R M WeierstrassCurve.UniversalTate.curve.a₃ := by
  rfl

/-- The universal Tate normal form `a`-coefficient in `yOneSimCoordRing R M q`. -/
noncomputable def yOneSimTateA (R : Type) [CommRing R] (M q : ℕ) [NeZero M] :
    yOneSimCoordRing R M q :=
  yOneSimForgetCoordHom R M q (yOneTateA R M)

/-- The universal Tate normal form `b`-coefficient in `yOneSimCoordRing R M q`. -/
noncomputable def yOneSimTateB (R : Type) [CommRing R] (M q : ℕ) [NeZero M] :
    yOneSimCoordRing R M q :=
  yOneSimForgetCoordHom R M q (yOneTateB R M)

/-- The universal elliptic curve in Tate normal form over `Y1Ring R M`. -/
noncomputable def yOneUnivCurve (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    WeierstrassCurve (Y1Ring R M) :=
  WeierstrassCurve.tateNormalForm (yOneTateA R M) (yOneTateB R M)

theorem yOneUnivCurve_eq_map (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    yOneUnivCurve R M = WeierstrassCurve.UniversalTate.curve.map (yOneTateRingHom R M) := by
  have ha1 : WeierstrassCurve.UniversalTate.curve.a₁ =
      algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
        (MvPolynomial.X 0) := by
    change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map
      (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring)).a₁ = _
    rw [WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
  have hb1 : WeierstrassCurve.UniversalTate.curve.a₃ =
      algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
        (MvPolynomial.X 1) := by
    change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map
      (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring)).a₃ = _
    rw [WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
  have h1 : WeierstrassCurve.UniversalTate.curve =
      WeierstrassCurve.tateNormalForm WeierstrassCurve.UniversalTate.curve.a₁
        WeierstrassCurve.UniversalTate.curve.a₃ := by
    change (WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map
      (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring) = _
    rw [WeierstrassCurve.map_tateNormalForm, ha1, hb1]
  conv_rhs => rw [h1, WeierstrassCurve.map_tateNormalForm]
  rfl

instance isElliptic_yOneUnivCurve (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    (yOneUnivCurve R M).IsElliptic where
  isUnit := by
    rw [yOneUnivCurve_eq_map, WeierstrassCurve.map_Δ]
    exact WeierstrassCurve.UniversalTate.curve.isUnit_Δ.map _

/-- Two `R`-algebra homomorphisms out of `Y1Ring R M` coincide once they agree on `yOneTateA`
and `yOneTateB` (when `IsUnit (M : R)`). -/
theorem y1Ring_algHom_ext {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : ℕ} [NeZero M] (hM : IsUnit (M : R)) {f g : Y1Ring R M →ₐ[R] S}
    (ha : f (yOneTateA R M) = g (yOneTateA R M))
    (hb : f (yOneTateB R M) = g (yOneTateB R M)) : f = g := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hM
  have : IsAffine (EllObj.yOne (Spec (.of R)) M).base := EllObj.isAffine_yOne_base _ M hM'
  have : Mono (EllObj.yOneι (Spec (.of R)) M).base := inferInstance
  let s (h : Y1Ring R M →ₐ[R] S) : Spec (.of S) ⟶ (EllObj.yOne (Spec (.of R)) M).base :=
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (EllObj.yOne (Spec (.of R)) M).base.isoSpec.inv
  have hs_fst (h : Y1Ring R M →ₐ[R] S) :
      (s h ≫ (EllObj.yOneι (Spec (.of R)) M).base) ≫ prod.fst =
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [Category.assoc, ← EllObj.yOne_structureMap (Spec (.of R)) M]
    have hstr := isoSpec_inv_comp_structure (EllObj.yOne (Spec (.of R)) M).structureMap
    change Spec.map (CommRingCat.ofHom h.toRingHom) ≫
      (EllObj.yOne (Spec (.of R)) M).base.isoSpec.inv ≫
        (EllObj.yOne (Spec (.of R)) M).structureMap = _
    rw [hstr, ← Spec.map_comp]
    congr 1; ext r; exact h.commutes r
  have hs_snd (h : Y1Ring R M →ₐ[R] S) :
      (s h ≫ (EllObj.yOneι (Spec (.of R)) M).base) ≫ prod.snd =
        Spec.map (CommRingCat.ofHom
          ((h.toRingHom.comp (yOneTateRingHom R M)).comp ULift.ringEquiv.toRingHom)) := by
    have h1 : (EllObj.yOne (Spec (.of R)) M).base.isoSpec.inv ≫
        ((EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd) =
        Spec.map ((Scheme.ΓSpecIso _).inv ≫
          ((EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd).appTop) := by
      have h4 : (EllObj.yOne (Spec (.of R)) M).base.toSpecΓ ≫
          Spec.map ((Scheme.ΓSpecIso _).inv ≫
            ((EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd).appTop) =
          (EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd := by
        rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
          Category.comp_id]
      have h3 : (EllObj.yOne (Spec (.of R)) M).base.isoSpec.hom =
          (EllObj.yOne (Spec (.of R)) M).base.toSpecΓ := rfl
      rw [Iso.inv_comp_eq, h3]
      exact h4.symm
    change (Spec.map (CommRingCat.ofHom h.toRingHom) ≫
      (EllObj.yOne (Spec (.of R)) M).base.isoSpec.inv) ≫
        (EllObj.yOneι (Spec (.of R)) M).base ≫ prod.snd = _
    rw [Category.assoc, h1, ← Spec.map_comp]
    congr 1
  have hcomp_tate : f.toRingHom.comp (yOneTateRingHom R M) =
      g.toRingHom.comp (yOneTateRingHom R M) := by
    have ha1 : WeierstrassCurve.UniversalTate.curve.a₁ =
        algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
          (MvPolynomial.X 0) := by
      change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map _).a₁ = _
      rw [WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
    have hb1 : WeierstrassCurve.UniversalTate.curve.a₃ =
        algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
          (MvPolynomial.X 1) := by
      change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map _).a₃ = _
      rw [WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
    ext
    · simpa [yOneTateA, ha1] using ha
    · simpa [yOneTateB, hb1] using hb
  have hprod : s f ≫ (EllObj.yOneι (Spec (.of R)) M).base =
      s g ≫ (EllObj.yOneι (Spec (.of R)) M).base := by
    apply prod.hom_ext
    · rw [hs_fst f, hs_fst g]
    · rw [hs_snd f, hs_snd g, hcomp_tate]
  have hs_eq : s f = s g := (cancel_mono (EllObj.yOneι (Spec (.of R)) M).base).mp hprod
  have hsp : Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) :=
    (cancel_mono (EllObj.yOne (Spec (.of R)) M).base.isoSpec.inv).mp hs_eq
  have hring := Spec.map_injective hsp
  exact AlgHom.ext fun x ↦ congrArg (fun φ : CommRingCat.of (Y1Ring R M) ⟶ CommRingCat.of S ↦
    φ.hom x) hring

/-! ### 2. Compatibility of `toEllipticCurveGeomPointsMulEquiv` with Base/Variable Changes -/

private theorem toEllipticCurveGeomIso_inv_structureMap {R : Type} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    (WeierstrassCurve.toEllipticCurveGeomIso W).inv ≫ W.toEllipticCurveGeom.structureMap =
      W.projModelOver := by
  rw [Iso.inv_comp_eq, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]

private theorem projModelZero_toEllipticCurveGeomIso_inv {R : Type} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    W.projModelZero ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv =
      W.toEllipticCurveGeom.zero := by
  rw [Iso.comp_inv_eq, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]

private theorem pointsPullback_congr_hom {S : Scheme.{0}} {X Y : EllObj S} {f g : X ⟶ Y}
    (h : f = g) (P : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap) :
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P =
      EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P := by
  subst h; rfl

private theorem projModelPointsEquiv_symm_some_val {K : Type} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.projModelPointsEquiv.symm (.some x y h)).1 = W.projModelAffinePoint h.1 := by
  have hP : W.toProjective.Nonsingular ![x, y, 1] :=
    (WeierstrassCurve.Projective.nonsingular_some _ _).mpr h
  have heq : W.toProjective.Equation ![x, y, 1] :=
    (WeierstrassCurve.Projective.equation_some _ _).mpr h.1
  have hi : IsUnit (![x, y, 1] 2) := by
    simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using isUnit_one
  have hpt : W.projModelAffinePoint h.1 =
      W.projModelPoint (RingHom.id K) (P := ![x, y, 1]) heq (i := 2) hi :=
    W.projModelAffinePoint_def h.1
  have hsymm : (W.projModelPointsEquiv.symm (.some x y h)).1 =
      W.projModelPoint (RingHom.id K) heq hi :=
    congrArg Subtype.val <| (Equiv.symm_apply_eq _).mpr <|
      ((W.projModelPointsEquiv_projModelPoint heq hi).trans
        (WeierstrassCurve.Projective.Point.toAffine_some hP)).symm
  exact hsymm.trans hpt.symm

private theorem projModelPointsEquiv_symm_zero_val {K : Type} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.projModelPointsEquiv.symm 0).1 = W.projModelZero :=
  congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr W.projModelPointsEquiv_projModelZero.symm)

/-- `toEllipticCurveGeomPointsMulEquiv` commutes with `Point.mapAlong` along any field homomorphism
`φ : F →+* K`. -/
theorem toEllipticCurveGeomPointsMulEquiv_pointsPullback_mapAlong
    {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (φ : F →+* K)
    (P : 𝟙_ (Over (Spec (.of F))) ⟶ Over.mk (WeierstrassCurve.toEllipticCurveGeom W).structureMap) :
    let hpb : IsPullback
        ((WeierstrassCurve.toEllipticCurveGeomIso (W.map φ)).hom ≫
          W.projModelBaseChange φ ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv)
        (WeierstrassCurve.toEllipticCurveGeom (W.map φ)).structureMap
        (WeierstrassCurve.toEllipticCurveGeom W).structureMap
        (Spec.map (CommRingCat.ofHom φ)) :=
      (W.isPullback_projModelBaseChange φ).of_iso
        (WeierstrassCurve.toEllipticCurveGeomIso (W.map φ)).symm
        (WeierstrassCurve.toEllipticCurveGeomIso W).symm (.refl _) (.refl _)
        (by simp) (by simp [toEllipticCurveGeomIso_inv_structureMap])
        (by simp [toEllipticCurveGeomIso_inv_structureMap]) (by simp)
    have h0 : (WeierstrassCurve.toEllipticCurveGeom (W.map φ)).zero ≫
        ((WeierstrassCurve.toEllipticCurveGeomIso (W.map φ)).hom ≫
          W.projModelBaseChange φ ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv) =
        Spec.map (CommRingCat.ofHom φ) ≫ (WeierstrassCurve.toEllipticCurveGeom W).zero := by
      rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc,
        WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
        projModelZero_toEllipticCurveGeomIso_inv]
    ((W.map φ).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback hpb h0 P)).toAdd =
      ((W.toEllipticCurveGeomPointsMulEquiv P).toAdd).mapAlong φ φ.injective := by
  intro hpb h0
  set Q : W.toAffine.Point := (W.toEllipticCurveGeomPointsMulEquiv P).toAdd
  have hP : P = W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q) :=
    (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply P).symm
  suffices hPB : EllipticCurveGeom.pointsPullback hpb h0 P =
      (W.map φ).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (Q.mapAlong φ φ.injective)) by
    rw [hPB, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
  rw [WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left, hP,
    WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
  simp only [toAdd_ofAdd, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv) ?_
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, WeierstrassCurve.Affine.Point.mapAlong_zero,
      projModelPointsEquiv_symm_zero_val, projModelPointsEquiv_symm_zero_val,
      WeierstrassCurve.projModelZero_projModelBaseChange]
  · rw [WeierstrassCurve.Affine.Point.mapAlong_some, projModelPointsEquiv_symm_some_val,
      projModelPointsEquiv_symm_some_val, WeierstrassCurve.projModelAffinePoint_projModelBaseChange]

/-- `toEllipticCurveGeomPointsMulEquiv` intertwines pullback along `projModelVariableChangeIso W C`
with `(addEquivVariableChange W C).symm`. -/
theorem toEllipticCurveGeomPointsMulEquiv_pointsPullback_variableChange
    {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K)
    (P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap) :
    let tot : (C • W).toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier :=
      (WeierstrassCurve.toEllipticCurveGeomIso (C • W)).hom ≫
        (W.projModelVariableChangeIso C).hom ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv
    have hpb : IsPullback tot (C • W).toEllipticCurveGeom.structureMap
        W.toEllipticCurveGeom.structureMap (𝟙 (Spec (.of K))) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      simp [tot, toEllipticCurveGeomIso_inv_structureMap]
    have h0 : (C • W).toEllipticCurveGeom.zero ≫ tot =
        𝟙 (Spec (.of K)) ≫ W.toEllipticCurveGeom.zero := by
      simp [tot, projModelZero_toEllipticCurveGeomIso_inv]
    ((C • W).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback hpb h0 P)).toAdd =
      (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm
        (W.toEllipticCurveGeomPointsMulEquiv P).toAdd := by
  intro tot hpb h0
  set Q : (C • W).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm
      (W.toEllipticCurveGeomPointsMulEquiv P).toAdd
  have hP : P = W.toEllipticCurveGeomPointsMulEquiv.symm
      (.ofAdd (WeierstrassCurve.Affine.Point.addEquivVariableChange W C Q)) := by
    rw [AddEquiv.apply_symm_apply]
    exact (W.toEllipticCurveGeomPointsMulEquiv.symm_apply_apply P).symm
  suffices hPB : EllipticCurveGeom.pointsPullback hpb h0 P =
      (C • W).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q) by
    rw [hPB, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
  rw [WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left, hP,
    WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
  simp only [toAdd_ofAdd, tot, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  rw [← Category.assoc]
  refine congrArg (· ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv) ?_
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,
      _root_.map_zero (WeierstrassCurve.Affine.Point.addEquivVariableChange W C),
      projModelPointsEquiv_symm_zero_val, projModelPointsEquiv_symm_zero_val,
      WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom]
  · simp only [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some]
    rw [projModelPointsEquiv_symm_some_val, projModelPointsEquiv_symm_some_val,
      WeierstrassCurve.projModelAffinePoint_projModelVariableChangeIso_hom]

/-! ### 3. Field-Point Classification for `Y₁(M)` and `Y₁(M; q)` -/

/-- Over a field `K`, `(0, 0)` on an elliptic `tateNormalForm a b` as an affine point. -/
noncomputable def tateZeroPoint {K : Type*} [Field K] {a b : K}
    [(WeierstrassCurve.tateNormalForm a b).IsElliptic] :
    (WeierstrassCurve.tateNormalForm a b).toAffine.Point :=
  .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a
    (WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ
      (WeierstrassCurve.tateNormalForm a b).isUnit_Δ).ne_zero)

theorem tateZeroPoint_eq {K : Type*} [Field K] {a b : K}
    [(WeierstrassCurve.tateNormalForm a b).IsElliptic] :
    tateZeroPoint (a := a) (b := b) =
      .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a
        (WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ
          (WeierstrassCurve.tateNormalForm a b).isUnit_Δ).ne_zero) := by
  rfl

/-- Given any `k`-algebra homomorphism `f : Y1Ring k M →ₐ[k] K` into a field `K / k`, the
elliptic Tate normal form curve over `K` classified by `f`. -/
noncomputable abbrev yOneCurveOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    {M : ℕ} [NeZero M] (f : Y1Ring k M →ₐ[k] K) : WeierstrassCurve K :=
  WeierstrassCurve.tateNormalForm (f (yOneTateA k M)) (f (yOneTateB k M))

theorem yOneCurveOfAlgHom_a₁ {k K : Type} [CommRing k] [Field K] [Algebra k K]
    {M : ℕ} [NeZero M] (f : Y1Ring k M →ₐ[k] K) :
    (yOneCurveOfAlgHom f).a₁ = f (yOneTateA k M) :=
  WeierstrassCurve.tateNormalForm_a₁ _ _

theorem yOneCurveOfAlgHom_a₃ {k K : Type} [CommRing k] [Field K] [Algebra k K]
    {M : ℕ} [NeZero M] (f : Y1Ring k M →ₐ[k] K) :
    (yOneCurveOfAlgHom f).a₃ = f (yOneTateB k M) :=
  WeierstrassCurve.tateNormalForm_a₃ _ _

theorem yOneCurveOfAlgHom_comp {k K₁ K₂ : Type} [CommRing k] [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] {M : ℕ} [NeZero M]
    (f : Y1Ring k M →ₐ[k] K₁) (g : K₁ →ₐ[k] K₂) :
    yOneCurveOfAlgHom (g.comp f) = (yOneCurveOfAlgHom f).map g.toRingHom := by
  change WeierstrassCurve.tateNormalForm (g (f (yOneTateA k M))) (g (f (yOneTateB k M))) =
    (WeierstrassCurve.tateNormalForm (f (yOneTateA k M)) (f (yOneTateB k M))).map g.toRingHom
  rw [WeierstrassCurve.map_tateNormalForm]
  rfl

instance isElliptic_yOneCurveOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    {M : ℕ} [NeZero M] (f : Y1Ring k M →ₐ[k] K) :
    (yOneCurveOfAlgHom f).IsElliptic := by
  have h : yOneCurveOfAlgHom f = (yOneUnivCurve k M).map f.toRingHom := by
    simp [yOneCurveOfAlgHom, yOneUnivCurve]
  rw [h]; infer_instance

/-- Auxiliary helper: builds the pullback square and zero/point compatibility from a specialization
`φ : ULift UniversalTate.Ring →+* K` with `UniversalTate.curveULift.map φ = W`. -/
private theorem tateUniversalDataOfMap {K : Type} [Field K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic]
    (φ : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* K)
    (hW : WeierstrassCurve.UniversalTate.curveULift.map φ = W)
    (h0eq : W.toAffine.Equation 0 0) (h0ns : W.toAffine.Nonsingular 0 0) :
    let g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
      (WeierstrassCurve.toEllipticCurveGeomIso W).hom ≫
        eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫
          WeierstrassCurve.UniversalTate.curveULift.projModelBaseChange φ ≫
            (WeierstrassCurve.toEllipticCurveGeomIso
              WeierstrassCurve.UniversalTate.curveULift).inv
    let P₀ := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some 0 0 h0ns))
    IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.{0}.structureMap
        (Spec.map (CommRingCat.ofHom φ)) ∧
      W.toEllipticCurveGeom.zero ≫ g =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero ∧
      P₀.left ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.left := by
  subst hW
  intro g P₀
  have hpb : IsPullback g
      (WeierstrassCurve.UniversalTate.curveULift.map φ).toEllipticCurveGeom.structureMap
      UniversalTate.curveGeom.{0}.structureMap (Spec.map (CommRingCat.ofHom φ)) :=
    (WeierstrassCurve.UniversalTate.curveULift.isPullback_projModelBaseChange φ).of_iso
      (WeierstrassCurve.toEllipticCurveGeomIso _).symm
      (WeierstrassCurve.toEllipticCurveGeomIso WeierstrassCurve.UniversalTate.curveULift).symm
      (.refl _) (.refl _)
      (by simp [g, eqToHom_refl]) (by simp [toEllipticCurveGeomIso_inv_structureMap])
      (by simp [UniversalTate.curveGeom, toEllipticCurveGeomIso_inv_structureMap]) (by simp)
  have hzero : (WeierstrassCurve.UniversalTate.curveULift.map φ).toEllipticCurveGeom.zero ≫ g =
      Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero := by
    simp only [g, eqToHom_refl, Category.id_comp,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc,
      WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
      projModelZero_toEllipticCurveGeomIso_inv]
  have hP : P₀.left ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.left := by
    have hP_proj : P₀.left ≫ (WeierstrassCurve.toEllipticCurveGeomIso _).hom =
        (WeierstrassCurve.UniversalTate.curveULift.map φ).projModelAffinePoint h0eq := by
      rw [WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, toAdd_ofAdd]
      exact projModelPointsEquiv_symm_some_val _ h0ns
    have hpt : (WeierstrassCurve.UniversalTate.curveULift.map φ).projModelAffinePoint h0eq ≫
        WeierstrassCurve.UniversalTate.curveULift.projModelBaseChange φ =
        Spec.map (CommRingCat.ofHom φ) ≫ WeierstrassCurve.UniversalTate.point := by
      have h0 := WeierstrassCurve.projModelAffinePoint_projModelBaseChange
        WeierstrassCurve.UniversalTate.curveULift φ
        WeierstrassCurve.UniversalTate.equation_curveULift_zero
      have heq' : (WeierstrassCurve.UniversalTate.curveULift.map φ).projModelAffinePoint h0eq =
          (WeierstrassCurve.UniversalTate.curveULift.map φ).projModelAffinePoint
            (WeierstrassCurve.UniversalTate.equation_curveULift_zero.map φ) := by
        rw [WeierstrassCurve.projModelAffinePoint_inj]; simp
      rw [heq', h0, WeierstrassCurve.UniversalTate.point_def]
    simp only [g, eqToHom_refl, Category.id_comp, reassoc_of% hP_proj, reassoc_of% hpt,
      UniversalTate.pointHom_left]
  exact ⟨hpb, hzero, hP⟩

/-- The object of `Ell/(Spec k)` attached to `f : Y1Ring k M →ₐ[k] K`. -/
noncomputable abbrev yOneEllObjOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    {M : ℕ} [NeZero M] (f : Y1Ring k M →ₐ[k] K) : EllObj (Spec (.of k)) where
  base := Spec (.of K)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap k K))
  curve := (yOneCurveOfAlgHom f).toEllipticCurveGeom

/-- The canonical arrow `yOneEllObjOfAlgHom f ⟶ EllObj.yOne (Spec k) M` classifying
`f : Y1Ring k M →ₐ[k] K`. -/
noncomputable def yOneEllHomOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M : ℕ} [NeZero M] (hMk : IsUnit (M : k)) (f : Y1Ring k M →ₐ[k] K) :
    yOneEllObjOfAlgHom f ⟶ EllObj.yOne (Spec (.of k)) M := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
  let φ : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* K :=
    (f.toRingHom.comp (yOneTateRingHom k M)).comp ULift.ringEquiv.toRingHom
  have hW : WeierstrassCurve.UniversalTate.curveULift.map φ = yOneCurveOfAlgHom f := by
    simp [φ, yOneCurveOfAlgHom, yOneTateA, yOneTateB, ULift.ringEquiv]
  have hdata := tateUniversalDataOfMap φ hW
    (WeierstrassCurve.equation_tateNormalForm_zero _ _)
    (WeierstrassCurve.nonsingular_tateNormalForm_zero _
      (WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ
        (yOneCurveOfAlgHom f).isUnit_Δ).ne_zero)
  let k₀ : yOneEllObjOfAlgHom f ⟶ EllObj.universalTate (Spec (.of k)) :=
    (EllObj.homProdCurveEquiv (yOneEllObjOfAlgHom f)).symm
      ⟨(Spec.map (CommRingCat.ofHom φ), _), hdata.1, hdata.2.1⟩
  let b : Spec (.of K) ⟶ (EllObj.yOne (Spec (.of k)) M).base :=
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv
  have hb : b ≫ (EllObj.yOneι (Spec (.of k)) M).base = k₀.base := by
    apply prod.hom_ext
    · have hk0 : (k₀.base : Spec (.of K) ⟶ _) ≫ prod.fst =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) := k₀.base_structureMap
      have hstr := isoSpec_inv_comp_structure (EllObj.yOne (Spec (.of k)) M).structureMap
      calc (b ≫ (EllObj.yOneι (Spec (.of k)) M).base) ≫ prod.fst
          = b ≫ (EllObj.yOne (Spec (.of k)) M).structureMap := by
            rw [Category.assoc, ← EllObj.yOne_structureMap (Spec (.of k)) M]
        _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (Y1Ring k M))) := by
            change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
              (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv ≫
                (EllObj.yOne (Spec (.of k)) M).structureMap = _
            rw [hstr]
        _ = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
            rw [← Spec.map_comp]; congr 1; ext r; exact f.commutes r
        _ = k₀.base ≫ prod.fst := hk0.symm
    · have hk0 : (k₀.base : Spec (.of K) ⟶ _) ≫ prod.snd = Spec.map (CommRingCat.ofHom φ) := by
        have h := EllObj.homProdCurveEquiv_apply_fst k₀
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have h1 : (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv ≫
          ((EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd) =
          Spec.map ((Scheme.ΓSpecIso _).inv ≫
            ((EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd).appTop) := by
        have h4 : (EllObj.yOne (Spec (.of k)) M).base.toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso _).inv ≫
              ((EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd).appTop) =
            (EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd := by
          rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
            Category.comp_id]
        have h3 : (EllObj.yOne (Spec (.of k)) M).base.isoSpec.hom =
            (EllObj.yOne (Spec (.of k)) M).base.toSpecΓ := rfl
        rw [Iso.inv_comp_eq, h3]
        exact h4.symm
      calc (b ≫ (EllObj.yOneι (Spec (.of k)) M).base) ≫ prod.snd
          = (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv) ≫
              (EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd := by rw [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φ) := by
            rw [Category.assoc, h1, ← Spec.map_comp]; congr 1
        _ = k₀.base ≫ prod.snd := hk0.symm
  exact EllObj.Hom.lift (EllObj.yOneι (Spec (.of k)) M) k₀ b hb

theorem yOneEllHomOfAlgHom_base {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M : ℕ} [NeZero M] (hMk : IsUnit (M : k)) (f : Y1Ring k M →ₐ[k] K)
    [IsAffine (EllObj.yOne (Spec (.of k)) M).base] :
    (yOneEllHomOfAlgHom hMk f).base =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv :=
  EllObj.Hom.lift_base _ _ _ _

theorem yOneEllHomOfAlgHom_pointsPullback_universalTate {k K : Type} [CommRing k] [Field K]
    [Algebra k K] [DecidableEq K] {M : ℕ} [NeZero M] (hMk : IsUnit (M : k))
    (f : Y1Ring k M →ₐ[k] K) :
    EllipticCurveGeom.pointsPullback
        (yOneEllHomOfAlgHom hMk f ≫ EllObj.yOneι (Spec (.of k)) M).isPullback
        (yOneEllHomOfAlgHom hMk f ≫ EllObj.yOneι (Spec (.of k)) M).zero_total
        (EllObj.universalTatePoint (Spec (.of k))) =
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd tateZeroPoint) := by
  refine (pointsPullback_congr_hom (f := yOneEllHomOfAlgHom hMk f ≫ EllObj.yOneι (Spec (.of k)) M)
    (EllObj.Hom.lift_comp _ _ _ _) _).trans ?_
  change EllipticCurveGeom.pointsPullback _ _
    (EllObj.prodCurvePoint (Spec (.of k)) UniversalTate.pointHom) = _
  rw [EllObj.pointsPullback_prodCurvePoint_eq_iff, Equiv.apply_symm_apply]
  exact (tateUniversalDataOfMap _
    (by simp [yOneTateA, yOneTateB, ULift.ringEquiv])
    (WeierstrassCurve.equation_tateNormalForm_zero _ _) _).2.2

theorem yOneEllHomOfAlgHom_pointsPullback_yOnePoint {k K : Type} [CommRing k] [Field K]
    [Algebra k K] [DecidableEq K] {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    (f : Y1Ring k M →ₐ[k] K) :
    EllipticCurveGeom.pointsPullback (yOneEllHomOfAlgHom hMk f).isPullback
        (yOneEllHomOfAlgHom hMk f).zero_total EllObj.yOnePoint =
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd tateZeroPoint) := by
  rw [yOnePoint_eq_pullback_universalTate h4, pointsPullback_comp_ellObj]
  exact yOneEllHomOfAlgHom_pointsPullback_universalTate hMk f

/-- For ANY `f : Y1Ring k M →ₐ[k] K`, the origin `(0, 0)` on `yOneCurveOfAlgHom f` has exact
additive order `M`. -/
theorem addOrderOf_tateZeroPoint_yOneCurveOfAlgHom {k K : Type} [CommRing k] [Field K]
    [Algebra k K] [DecidableEq K] {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    (f : Y1Ring k M →ₐ[k] K) :
    addOrderOf (tateZeroPoint (a := f (yOneTateA k M)) (b := f (yOneTateB k M))) = M := by
  have hnaive := EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
    (yOneEllHomOfAlgHom hMk f).isPullback (yOneEllHomOfAlgHom hMk f).zero_total
  rw [yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk f,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq] at hnaive
  have hord := orderOf_injective
    (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
    (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.injective
    (.ofAdd (tateZeroPoint (a := f (yOneTateA k M)) (b := f (yOneTateB k M))))
  rw [orderOf_ofAdd_eq_addOrderOf] at hord
  exact hord.symm.trans hnaive

/-- Given an elliptic Tate normal form `tateNormalForm a b` over `K / k` whose origin `(0, 0)` has
exact order `M ≥ 4`, there is a unique `k`-algebra homomorphism `f : Y1Ring k M →ₐ[k] K` with
`f (yOneTateA k M) = a` and `f (yOneTateB k M) = b`. -/
theorem existsUnique_yOneAlgHom_of_tate {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    {a b : K} [(WeierstrassCurve.tateNormalForm a b).IsElliptic]
    (hord : addOrderOf (tateZeroPoint (a := a) (b := b)) = M) :
    ∃! f : Y1Ring k M →ₐ[k] K, f (yOneTateA k M) = a ∧ f (yOneTateB k M) = b := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
  let W := WeierstrassCurve.tateNormalForm a b
  let X : EllObj (Spec (.of k)) :=
    ⟨Spec (.of K), Spec.map (CommRingCat.ofHom (algebraMap k K)), W.toEllipticCurveGeom⟩
  let P := W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (tateZeroPoint (a := a) (b := b)))
  have hPord : orderOf P = M := by
    have h1 := orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      W.toEllipticCurveGeomPointsMulEquiv.symm.injective
      (.ofAdd (tateZeroPoint (a := a) (b := b)))
    rw [orderOf_ofAdd_eq_addOrderOf, hord] at h1
    exact h1
  have hPnaive : X.curve.IsOfNaiveExactOrder P M :=
    EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq.mpr hPord
  obtain ⟨m, hmP, _⟩ := EllObj.existsUnique_hom_yOne h4 hPnaive
  let f : Y1Ring k M →ₐ[k] K :=
    { toRingHom := (m.base.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
      commutes' := fun r ↦ by
        have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫
            (EllObj.yOne (Spec (.of k)) M).structureMap.appTop ≫ m.base.appTop ≫
              (Scheme.ΓSpecIso (.of K)).hom).hom r = algebraMap k K r := by
          rw [← Scheme.Hom.comp_appTop_assoc, m.base_structureMap]
          simp [X]
        exact h1 }
  let φ : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* K :=
    (f.toRingHom.comp (yOneTateRingHom k M)).comp ULift.ringEquiv.toRingHom
  have hspec_m : m.base ≫ (EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom φ) := by
    have h2 : Spec.map (CommRingCat.ofHom φ) =
        Spec.map ((Scheme.ΓSpecIso _).inv ≫
          (m.base ≫ (EllObj.yOneι (Spec (.of k)) M).base ≫ prod.snd).appTop ≫
            (Scheme.ΓSpecIso (.of K)).hom) := by
      congr 1
    rw [h2, Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let φ₀ : ULift.{0} WeierstrassCurve.UniversalTate.Ring →+* K :=
    (WeierstrassCurve.UniversalTate.lift W.isUnit_Δ).comp ULift.ringEquiv.toRingHom
  have ha1_ut : WeierstrassCurve.UniversalTate.curve.a₁ =
      algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
        (MvPolynomial.X 0) := by
    change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map _).a₁ = _
    rw [WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
  have hb1_ut : WeierstrassCurve.UniversalTate.curve.a₃ =
      algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring
        (MvPolynomial.X 1) := by
    change ((WeierstrassCurve.tateNormalForm (MvPolynomial.X 0) (MvPolynomial.X 1)).map _).a₃ = _
    rw [WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
  have hW₀ : WeierstrassCurve.UniversalTate.curveULift.map φ₀ = W := by
    rw [WeierstrassCurve.UniversalTate.map_curveULift, WeierstrassCurve.UniversalTate.curveULift_a₁,
      WeierstrassCurve.UniversalTate.curveULift_a₃]
    have h0 : φ₀ (.up WeierstrassCurve.UniversalTate.curve.a₁) = a := by
      rw [ha1_ut]
      exact WeierstrassCurve.UniversalTate.lift_algebraMap_X_zero W.isUnit_Δ
    have h1 : φ₀ (.up WeierstrassCurve.UniversalTate.curve.a₃) = b := by
      rw [hb1_ut]
      exact WeierstrassCurve.UniversalTate.lift_algebraMap_X_one W.isUnit_Δ
    rw [h0, h1]
  have hdata := tateUniversalDataOfMap φ₀ hW₀
    (WeierstrassCurve.equation_tateNormalForm_zero a b)
    (WeierstrassCurve.nonsingular_tateNormalForm_zero a
      (WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ W.isUnit_Δ).ne_zero)
  have h1 : ∀ s, P.left s ≠ X.curve.zero s := fun s hs ↦ by
    have hP1 : P = 1 := (X.curve.eq_one_iff_left_apply_eq_zero P s).mpr hs
    rw [hP1, orderOf_one] at hPord; omega
  have h2 : ∀ s, (P.left ≫ (X.curve.mulBy 2).left) s ≠ X.curve.zero s := fun s hs ↦ by
    have hP2 : P ^ 2 = 1 := (X.curve.eq_one_iff_left_apply_eq_zero (P ^ 2) s).mpr (by
      rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy] at hs
      simpa only [zpow_ofNat] using hs)
    have hdvd := orderOf_dvd_of_pow_eq_one hP2
    rw [hPord] at hdvd; exact absurd (Nat.le_of_dvd two_pos hdvd) (by omega)
  have h3 : ∀ s, (P.left ≫ (X.curve.mulBy 3).left) s ≠ X.curve.zero s := fun s hs ↦ by
    have hP3 : P ^ 3 = 1 := (X.curve.eq_one_iff_left_apply_eq_zero (P ^ 3) s).mpr (by
      rw [← Over.comp_left, EllipticCurveGeom.comp_mulBy] at hs
      simpa only [zpow_ofNat] using hs)
    have hdvd := orderOf_dvd_of_pow_eq_one hP3
    rw [hPord] at hdvd; exact absurd (Nat.le_of_dvd three_pos hdvd) (by omega)
  have huniq := X.curve.existsUnique_tateNormalForm_curveGeom
    (EllipticCurveGeom.left_comp_structureMap P) h1 h2 h3
  have hpair1 := (EllObj.pointsPullback_prodCurvePoint_eq_iff (m ≫ EllObj.yOneι (Spec (.of k)) M)
    UniversalTate.pointHom P).mp hmP
  have heq_base := congrArg Prod.fst <| huniq.unique
    (y₁ := (EllObj.homProdCurveEquiv X (m ≫ EllObj.yOneι (Spec (.of k)) M)).1)
    (y₂ := (Spec.map (CommRingCat.ofHom φ₀), _))
    ⟨(EllObj.homProdCurveEquiv X _).2.1, (EllObj.homProdCurveEquiv X _).2.2, hpair1⟩
    hdata
  simp only [EllObj.homProdCurveEquiv_apply_fst, EllObj.comp_base, Category.assoc] at heq_base
  rw [hspec_m] at heq_base
  have hφ_eq : φ = φ₀ := by
    have := Spec.map_injective heq_base
    exact RingHom.ext fun x ↦ congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of K ↦ g.hom x) this
  have ha : f (yOneTateA k M) = a := by
    have h := RingHom.congr_fun hφ_eq (ULift.up WeierstrassCurve.UniversalTate.curve.a₁)
    change f (yOneTateA k M) =
      WeierstrassCurve.UniversalTate.lift W.isUnit_Δ WeierstrassCurve.UniversalTate.curve.a₁ at h
    rw [ha1_ut, WeierstrassCurve.UniversalTate.lift_algebraMap_X_zero] at h
    exact h
  have hb : f (yOneTateB k M) = b := by
    have h := RingHom.congr_fun hφ_eq (ULift.up WeierstrassCurve.UniversalTate.curve.a₃)
    change f (yOneTateB k M) =
      WeierstrassCurve.UniversalTate.lift W.isUnit_Δ WeierstrassCurve.UniversalTate.curve.a₃ at h
    rw [hb1_ut, WeierstrassCurve.UniversalTate.lift_algebraMap_X_one] at h
    exact h
  exact ⟨f, ⟨ha, hb⟩,
    fun g ⟨hga, hgb⟩ ↦ y1Ring_algHom_ext hMk (hga.trans ha.symm) (hgb.trans hb.symm)⟩

/-- The canonical arrow `yOneEllObjOfAlgHom (β.comp forget) ⟶ yOneSimObj (Spec k) M q` classifying
`β : yOneSimCoordRing k M q →ₐ[k] K`. -/
noncomputable def yOneSimEllHomOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K) :
    yOneEllObjOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) ⟶ yOneSimObj (Spec (.of k)) M q := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  let b : Spec (.of K) ⟶ (yOneSimObj (Spec (.of k)) M q).base :=
    Spec.map (CommRingCat.ofHom β.toRingHom) ≫ (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv
  have hb : b ≫ (yOneSimForget (Spec (.of k)) M q).base =
      (yOneEllHomOfAlgHom hMk (β.comp (yOneSimForgetCoordHom k M q))).base := by
    rw [yOneEllHomOfAlgHom_base]
    have hnat : (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv ≫
        (yOneSimForget (Spec (.of k)) M q).base =
        Spec.map (CommRingCat.ofHom (yOneSimForgetCoordHom k M q).toRingHom) ≫
          (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.toSpecΓ_naturality (yOneSimForget (Spec (.of k)) M q).base
    change (Spec.map (CommRingCat.ofHom β.toRingHom) ≫
      (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv) ≫
        (yOneSimForget (Spec (.of k)) M q).base = _
    rw [Category.assoc, hnat, ← Category.assoc, ← Spec.map_comp]
    rfl
  exact EllObj.Hom.lift (yOneSimForget (Spec (.of k)) M q)
    (yOneEllHomOfAlgHom hMk (β.comp (yOneSimForgetCoordHom k M q))) b hb

theorem yOneSimEllHomOfAlgHom_base {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K)
    [IsAffine (yOneSimObj (Spec (.of k)) M q).base] :
    (yOneSimEllHomOfAlgHom hMk β).base =
      Spec.map (CommRingCat.ofHom β.toRingHom) ≫
        (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv :=
  EllObj.Hom.lift_base _ _ _ _

theorem yOneSimEllHomOfAlgHom_comp_forget {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K) :
    yOneSimEllHomOfAlgHom hMk β ≫ yOneSimForget (Spec (.of k)) M q =
      yOneEllHomOfAlgHom hMk (β.comp (yOneSimForgetCoordHom k M q)) :=
  EllObj.Hom.lift_comp _ _ _ _

/-- The exact-order-`q` point on `yOneCurveOfAlgHom (β.comp forget)` classified by
`β : yOneSimCoordRing k M q →ₐ[k] K`. -/
noncomputable def yOneSimPointOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K) :
    (yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))).toAffine.Point :=
  ((yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))).toEllipticCurveGeomPointsMulEquiv
    (EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β).isPullback
      (yOneSimEllHomOfAlgHom hMk β).zero_total (yOneSimPointQ (Spec (.of k)) M q))).toAdd

/-- For `IsUnit (q : k)`, `yOneSimPointOfAlgHom hMk β` has exact additive order `q`. -/
theorem addOrderOf_yOneSimPointOfAlgHom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (hMk : IsUnit (M : k))
    (hqk : IsUnit (q : k)) (β : yOneSimCoordRing k M q →ₐ[k] K) :
    addOrderOf (yOneSimPointOfAlgHom hMk β) = q := by
  have hqK : ∀ s : Spec (.of K), (q : (Spec (.of K)).residueField s) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit (by simpa [map_natCast] using hqk.map (algebraMap k K))
  let W := yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))
  have hex : W.toEllipticCurveGeom.IsOfExactOrder
      (EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β).isPullback
        (yOneSimEllHomOfAlgHom hMk β).zero_total (yOneSimPointQ (Spec (.of k)) M q)) q :=
    (isOfExactOrder_yOneSimPointQ (Spec (.of k)) M q).pointsPullback
      (yOneSimEllHomOfAlgHom hMk β).isPullback (yOneSimEllHomOfAlgHom hMk β).zero_total
  rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hqK,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq] at hex
  have hord := orderOf_injective
    W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
    W.toEllipticCurveGeomPointsMulEquiv.injective
    (EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β).isPullback
      (yOneSimEllHomOfAlgHom hMk β).zero_total (yOneSimPointQ (Spec (.of k)) M q))
  dsimp only [yOneSimPointOfAlgHom]
  rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd]
  exact hord.trans hex

/-- **Field-point classifying theorem for `Y₁(M; q)`**: given an elliptic Tate normal form
`tateNormalForm a b` over `K / k` whose origin `(0, 0)` has exact order `M ≥ 4` and a `K`-point `Q`
of exact order `q` (with `M, q` invertible in `k`), there exists a unique `k`-algebra homomorphism
`β : yOneSimCoordRing k M q →ₐ[k] K` classifying `(tateNormalForm a b, (0, 0), Q)`. -/
theorem existsUnique_yOneSimAlgHom_of_tate {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    {a b : K} [(WeierstrassCurve.tateNormalForm a b).IsElliptic]
    (hordM : addOrderOf (tateZeroPoint (a := a) (b := b)) = M)
    {Q : (WeierstrassCurve.tateNormalForm a b).toAffine.Point} (hordQ : addOrderOf Q = q) :
    ∃! β : yOneSimCoordRing k M q →ₐ[k] K,
      ∃ hW : yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) =
          WeierstrassCurve.tateNormalForm a b,
        pointCast hW (yOneSimPointOfAlgHom hMk β) = Q := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have hqK : ∀ s : Spec (.of K), (q : (Spec (.of K)).residueField s) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit (by simpa [map_natCast] using hqk.map (algebraMap k K))
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  obtain ⟨f, ⟨hfa, hfb⟩, huniq_f⟩ := existsUnique_yOneAlgHom_of_tate h4 hMk hordM
  have hWf : yOneCurveOfAlgHom f = WeierstrassCurve.tateNormalForm a b := by
    simp [yOneCurveOfAlgHom, hfa, hfb]
  let Qf : (yOneCurveOfAlgHom f).toAffine.Point := pointCast hWf.symm Q
  have hordQf : addOrderOf Qf = q := by rw [addOrderOf_pointCast, hordQ]
  let P_sch := (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd tateZeroPoint)
  let Q_sch := (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Qf)
  have hPnaive : (yOneEllObjOfAlgHom f).curve.IsOfNaiveExactOrder P_sch M := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.injective
      (.ofAdd (tateZeroPoint (a := f (yOneTateA k M)) (b := f (yOneTateB k M))))
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f] at h1
    exact h1
  have hQex : (yOneEllObjOfAlgHom f).curve.IsOfExactOrder Q_sch q := by
    rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hqK,
      EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      (yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd Qf)
    rw [orderOf_ofAdd_eq_addOrderOf, hordQf] at h1
    exact h1
  obtain ⟨m, ⟨hmP, hmQ⟩, hm_uniq⟩ := existsUnique_hom_yOneSim h4 hPnaive hQex
  have hmf : m ≫ yOneSimForget (Spec (.of k)) M q = yOneEllHomOfAlgHom hMk f := by
    refine (EllObj.existsUnique_hom_yOne h4 hPnaive).unique ?_
      (yOneEllHomOfAlgHom_pointsPullback_universalTate hMk f)
    rw [Category.assoc, ← pointsPullback_comp_ellObj,
      ← yOneSimPointM_eq_pullback_universalTate (Spec (.of k)) M q h4, hmP]
  let β : yOneSimCoordRing k M q →ₐ[k] K :=
    { toRingHom := (m.base.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
      commutes' := fun r ↦ by
        have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫
            (yOneSimObj (Spec (.of k)) M q).structureMap.appTop ≫ m.base.appTop ≫
              (Scheme.ΓSpecIso (.of K)).hom).hom r = algebraMap k K r := by
          rw [← Scheme.Hom.comp_appTop_assoc, m.base_structureMap]
          simp
        exact h1 }
  have hβ_base : Spec.map (CommRingCat.ofHom β.toRingHom) ≫
      (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv = m.base := by
    rw [Iso.comp_inv_eq]
    have hsp : Spec.map (CommRingCat.ofHom β.toRingHom) =
        Spec.map (m.base.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) := rfl
    rw [hsp, Spec.map_comp, SpecMap_ΓSpecIso_hom]
    exact (Scheme.toSpecΓ_naturality m.base).symm
  have hβ_forget : β.comp (yOneSimForgetCoordHom k M q) = f := by
    have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
    have hb_eq : Spec.map (CommRingCat.ofHom (β.comp (yOneSimForgetCoordHom k M q)).toRingHom) =
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
      have h1 : (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv ≫
          (yOneSimForget (Spec (.of k)) M q).base =
          Spec.map (CommRingCat.ofHom (yOneSimForgetCoordHom k M q).toRingHom) ≫
            (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact Scheme.toSpecΓ_naturality (yOneSimForget (Spec (.of k)) M q).base
      have h2 := congrArg EllObj.Hom.base hmf
      rw [EllObj.comp_base, yOneEllHomOfAlgHom_base hMk f, ← hβ_base, Category.assoc, h1,
        ← Category.assoc, ← Spec.map_comp] at h2
      exact (cancel_mono (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv).mp h2
    have hring := Spec.map_injective hb_eq
    exact AlgHom.ext fun x ↦ congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of K ↦ g.hom x) hring
  have hcheck (β' : yOneSimCoordRing k M q →ₐ[k] K)
      (hbf : β'.comp (yOneSimForgetCoordHom k M q) = f) :
      ∀ hW : yOneCurveOfAlgHom (β'.comp (yOneSimForgetCoordHom k M q)) =
          WeierstrassCurve.tateNormalForm a b,
        (pointCast hW (yOneSimPointOfAlgHom hMk β') = Q) ↔
          (yOneSimEllHomOfAlgHom hMk β' =
            eqToHom (congrArg (fun g : Y1Ring k M →ₐ[k] K ↦ yOneEllObjOfAlgHom g) hbf) ≫ m) := by
    subst hbf
    intro hW
    rw [eqToHom_refl, Category.id_comp]
    have hM_eq : EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β').isPullback
        (yOneSimEllHomOfAlgHom hMk β').zero_total (yOneSimPointM (Spec (.of k)) M q) = P_sch := by
      rw [yOneSimPointM_eq_pointsPullback, pointsPullback_comp_ellObj,
        yOneSimEllHomOfAlgHom_comp_forget]
      exact yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk _
    constructor
    · intro hQ'
      refine hm_uniq (yOneSimEllHomOfAlgHom hMk β') ⟨hM_eq, ?_⟩
      apply (yOneCurveOfAlgHom _).toEllipticCurveGeomPointsMulEquiv.injective
      rw [MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      change yOneSimPointOfAlgHom hMk β' = Qf
      apply (pointCast hW).injective
      rw [hQ']
      simp [Qf]
    · intro hm_eq
      rw [yOneSimPointOfAlgHom, pointsPullback_congr_hom hm_eq, hmQ, MulEquiv.apply_symm_apply,
        toAdd_ofAdd]
      simp [Qf]
  refine ⟨β, ⟨by rw [hβ_forget]; exact hWf, ?_⟩, fun β' ⟨hW', hQ'⟩ ↦ ?_⟩
  · refine (hcheck β hβ_forget _).mpr ?_
    have hcomp : yOneSimEllHomOfAlgHom hMk β ≫ yOneSimForget (Spec (.of k)) M q =
        (eqToHom (congrArg yOneEllObjOfAlgHom hβ_forget) ≫ m) ≫
          yOneSimForget (Spec (.of k)) M q := by
      rw [yOneSimEllHomOfAlgHom_comp_forget, Category.assoc, hmf]
      have haux : ∀ (g : Y1Ring k M →ₐ[k] K) (hg : g = f),
          yOneEllHomOfAlgHom hMk g =
            eqToHom (congrArg yOneEllObjOfAlgHom hg) ≫ yOneEllHomOfAlgHom hMk f := by
        rintro _ rfl; simp
      exact haux _ hβ_forget
    refine EllObj.hom_ext_of_comp (yOneSimForget (Spec (.of k)) M q) hcomp ?_
    rw [yOneSimEllHomOfAlgHom_base hMk β, EllObj.comp_base, hβ_base]
    have haux : ∀ (g : Y1Ring k M →ₐ[k] K) (hg : g = f),
        (eqToHom (congrArg yOneEllObjOfAlgHom hg)).base = 𝟙 (Spec (.of K)) := by
      rintro _ rfl; simp
    rw [haux _ hβ_forget, Category.id_comp]
  · have hbf' : β'.comp (yOneSimForgetCoordHom k M q) = f := by
      have ha' : (β'.comp (yOneSimForgetCoordHom k M q)) (yOneTateA k M) = a := by
        simpa [yOneCurveOfAlgHom] using congrArg WeierstrassCurve.a₁ hW'
      have hb' : (β'.comp (yOneSimForgetCoordHom k M q)) (yOneTateB k M) = b := by
        simpa [yOneCurveOfAlgHom] using congrArg WeierstrassCurve.a₃ hW'
      exact huniq_f _ ⟨ha', hb'⟩
    have hm_eq := (hcheck β' hbf' hW').mp hQ'
    have hbase' : (yOneSimEllHomOfAlgHom hMk β').base = m.base := by
      rw [hm_eq, EllObj.comp_base]
      have haux : ∀ (g : Y1Ring k M →ₐ[k] K) (hg : g = f),
          (eqToHom (congrArg yOneEllObjOfAlgHom hg)).base = 𝟙 (Spec (.of K)) := by
        rintro _ rfl; simp
      rw [haux _ hbf', Category.id_comp]
    rw [yOneSimEllHomOfAlgHom_base hMk β', ← hβ_base] at hbase'
    have hsp := (cancel_mono (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv).mp hbase'
    have hring := Spec.map_injective hsp
    exact AlgHom.ext fun x ↦ congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of K ↦ g.hom x) hring

/-! ### 4. Base-Change Functoriality and Deck/Diamond Actions on Field Points -/

/-- Base-change functoriality of `yOneSimPointOfAlgHom` along any `k`-algebra map `g : K₁ →ₐ[k] K₂`.
-/
theorem yOneSimPointOfAlgHom_comp {k K₁ K₂ : Type} [CommRing k] [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] [DecidableEq K₁] [DecidableEq K₂]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K₁) (g : K₁ →ₐ[k] K₂) :
    let hW : (yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))).map g.toRingHom =
        yOneCurveOfAlgHom ((g.comp β).comp (yOneSimForgetCoordHom k M q)) := by
      simp [yOneCurveOfAlgHom]
    yOneSimPointOfAlgHom hMk (g.comp β) =
      pointCast hW ((yOneSimPointOfAlgHom hMk β).mapAlong g.toRingHom g.toRingHom.injective) := by
  intro hW
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  let f₁ := β.comp (yOneSimForgetCoordHom k M q)
  let f₂ := (g.comp β).comp (yOneSimForgetCoordHom k M q)
  let W₁ := yOneCurveOfAlgHom f₁
  let W₂ := yOneCurveOfAlgHom f₂
  let φ := g.toRingHom
  let tot : W₂.toEllipticCurveGeom.carrier ⟶ W₁.toEllipticCurveGeom.carrier :=
    (WeierstrassCurve.toEllipticCurveGeomIso W₂).hom ≫
      eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫
        W₁.projModelBaseChange φ ≫ (WeierstrassCurve.toEllipticCurveGeomIso W₁).inv
  have hpb : IsPullback tot W₂.toEllipticCurveGeom.structureMap
      W₁.toEllipticCurveGeom.structureMap (Spec.map (CommRingCat.ofHom φ)) := by
    have hp' : IsPullback (eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫
        W₁.projModelBaseChange φ) W₂.projModelOver W₁.projModelOver
        (Spec.map (CommRingCat.ofHom φ)) := by
      have haux : ∀ (V : WeierstrassCurve K₂) [V.IsElliptic] (e : W₁.map φ = V),
          IsPullback (eqToHom (congrArg WeierstrassCurve.projModel e.symm) ≫
            W₁.projModelBaseChange φ) V.projModelOver W₁.projModelOver
            (Spec.map (CommRingCat.ofHom φ)) := by
        rintro _ _ rfl; simpa using W₁.isPullback_projModelBaseChange φ
      exact haux W₂ hW
    exact hp'.of_iso (WeierstrassCurve.toEllipticCurveGeomIso W₂).symm
      (WeierstrassCurve.toEllipticCurveGeomIso W₁).symm (.refl _) (.refl _)
      (by dsimp [tot]; rw [Iso.inv_hom_id_assoc]; exact Category.assoc _ _ _)
      (by simp [toEllipticCurveGeomIso_inv_structureMap])
      (by simp [toEllipticCurveGeomIso_inv_structureMap]) (by simp)
  have hzero : W₂.toEllipticCurveGeom.zero ≫ tot =
      Spec.map (CommRingCat.ofHom φ) ≫ W₁.toEllipticCurveGeom.zero := by
    have hz : ∀ (V : WeierstrassCurve K₂) (e : W₁.map φ = V),
        V.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel e.symm) ≫
          W₁.projModelBaseChange φ = Spec.map (CommRingCat.ofHom φ) ≫ W₁.projModelZero := by
      rintro _ rfl; simp
    rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (W₂.projModelZero), hz W₂ hW, Category.assoc,
      projModelZero_toEllipticCurveGeomIso_inv]
  let mg : yOneEllObjOfAlgHom f₂ ⟶ yOneEllObjOfAlgHom f₁ :=
    { base := Spec.map (CommRingCat.ofHom φ)
      base_structureMap := by
        change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K₁)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K₂))
        rw [← Spec.map_comp]
        congr 1; ext r; exact g.commutes r
      total := tot
      isPullback := hpb
      zero_total := hzero }
  have hpull_eq : ∀ (V : WeierstrassCurve K₂) [V.IsElliptic] (e : W₁.map φ = V)
      (Q : 𝟙_ (Over (Spec (.of K₁))) ⟶ Over.mk W₁.toEllipticCurveGeom.structureMap),
      let totV : V.toEllipticCurveGeom.carrier ⟶ W₁.toEllipticCurveGeom.carrier :=
        (WeierstrassCurve.toEllipticCurveGeomIso V).hom ≫
          eqToHom (congrArg WeierstrassCurve.projModel e.symm) ≫
            W₁.projModelBaseChange φ ≫ (WeierstrassCurve.toEllipticCurveGeomIso W₁).inv
      ∀ (hpbV : IsPullback totV V.toEllipticCurveGeom.structureMap
          W₁.toEllipticCurveGeom.structureMap (Spec.map (CommRingCat.ofHom φ)))
        (h0V : V.toEllipticCurveGeom.zero ≫ totV =
          Spec.map (CommRingCat.ofHom φ) ≫ W₁.toEllipticCurveGeom.zero),
      (V.toEllipticCurveGeomPointsMulEquiv (EllipticCurveGeom.pointsPullback hpbV h0V Q)).toAdd =
        pointCast e ((W₁.toEllipticCurveGeomPointsMulEquiv Q).toAdd.mapAlong φ φ.injective) := by
    rintro _ _ rfl Q totV hpbV h0V
    simpa [totV] using toEllipticCurveGeomPointsMulEquiv_pointsPullback_mapAlong W₁ φ Q
  have hm_eq : yOneSimEllHomOfAlgHom hMk (g.comp β) = mg ≫ yOneSimEllHomOfAlgHom hMk β := by
    have hbase : (yOneSimEllHomOfAlgHom hMk (g.comp β)).base =
        (mg ≫ yOneSimEllHomOfAlgHom hMk β).base := by
      rw [yOneSimEllHomOfAlgHom_base hMk (g.comp β), EllObj.comp_base,
        yOneSimEllHomOfAlgHom_base hMk β]
      change Spec.map (CommRingCat.ofHom (g.comp β).toRingHom) ≫ _ =
        Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom β.toRingHom) ≫ _
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    have hcomp_tate :
        (yOneSimEllHomOfAlgHom hMk (g.comp β) ≫ yOneSimForget (Spec (.of k)) M q) =
          ((mg ≫ yOneSimEllHomOfAlgHom hMk β) ≫ yOneSimForget (Spec (.of k)) M q) := by
      have hP₂ : (yOneEllObjOfAlgHom f₂).curve.IsOfNaiveExactOrder
          (W₂.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd tateZeroPoint)) M := by
        rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
        have h1 := orderOf_injective W₂.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
          W₂.toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd tateZeroPoint)
        rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f₂] at h1
        exact h1
      refine (EllObj.existsUnique_hom_yOne h4 hP₂).unique ?_ ?_
      · rw [yOneSimEllHomOfAlgHom_comp_forget]
        exact yOneEllHomOfAlgHom_pointsPullback_universalTate hMk f₂
      · have hassoc : ((mg ≫ yOneSimEllHomOfAlgHom hMk β) ≫ yOneSimForget (Spec (.of k)) M q) ≫
            EllObj.yOneι (Spec (.of k)) M =
            mg ≫ (yOneEllHomOfAlgHom hMk f₁ ≫ EllObj.yOneι (Spec (.of k)) M) := by
          rw [Category.assoc, Category.assoc, ← Category.assoc (yOneSimEllHomOfAlgHom hMk β),
            yOneSimEllHomOfAlgHom_comp_forget]
        rw [pointsPullback_congr_hom hassoc, ← pointsPullback_comp_ellObj,
          yOneEllHomOfAlgHom_pointsPullback_universalTate hMk f₁]
        apply W₂.toEllipticCurveGeomPointsMulEquiv.injective
        rw [MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, hpull_eq W₂ hW _ mg.isPullback mg.zero_total, MulEquiv.apply_symm_apply,
          toAdd_ofAdd]
        simp [tateZeroPoint]
    exact EllObj.hom_ext_of_comp (yOneSimForget (Spec (.of k)) M q) hcomp_tate hbase
  rw [yOneSimPointOfAlgHom, pointsPullback_congr_hom hm_eq, ← pointsPullback_comp_ellObj]
  exact hpull_eq W₂ hW _ mg.isPullback mg.zero_total

/-- Inverse form of `yOneSimPointOfAlgHom_comp` pushing `yOneSimPointOfAlgHom` forward along
`g : K₁ →ₐ[k] K₂`. -/
theorem yOneSimPointOfAlgHom_mapAlong {k K₁ K₂ : Type} [CommRing k] [Field K₁] [Field K₂]
    [Algebra k K₁] [Algebra k K₂] [DecidableEq K₁] [DecidableEq K₂]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K₁) (g : K₁ →ₐ[k] K₂) :
    have hW : yOneCurveOfAlgHom ((g.comp β).comp (yOneSimForgetCoordHom k M q)) =
        (yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))).map g.toRingHom := by
      rw [AlgHom.comp_assoc]
      exact yOneCurveOfAlgHom_comp (β.comp (yOneSimForgetCoordHom k M q)) g
    (yOneSimPointOfAlgHom hMk β).mapAlong g.toRingHom g.toRingHom.injective =
      pointCast hW (yOneSimPointOfAlgHom hMk (g.comp β)) := by
  intro hW
  rw [yOneSimPointOfAlgHom_comp h4 hMk β g, pointCast_trans, pointCast_refl]

/-- Action of the `(ZMod q)ˣ`-deck automorphism `yOneSimDeckCoordAut c` on
`yOneSimPointOfAlgHom`: it scales the exact-order-`q` point by `c.val.val`. -/
theorem yOneSimPointOfAlgHom_comp_deck {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K) (c : (ZMod q)ˣ) :
    let hW : yOneCurveOfAlgHom ((β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom).comp
          (yOneSimForgetCoordHom k M q)) =
        yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) := by
      have hf : (β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom).comp
          (yOneSimForgetCoordHom k M q) = β.comp (yOneSimForgetCoordHom k M q) := by
        ext a; simp [yOneSimDeckCoordAut_forget]
      rw [hf]
    pointCast hW (yOneSimPointOfAlgHom hMk
        (β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom)) =
      c.val.val • yOneSimPointOfAlgHom hMk β := by
  intro hW
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have hq' := natCast_residueField_ne_zero_of_isUnit hqk
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  have hf : (β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom).comp
      (yOneSimForgetCoordHom k M q) = β.comp (yOneSimForgetCoordHom k M q) := by
    ext a; simp [yOneSimDeckCoordAut_forget]
  let β' := β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom
  have hm_eq : yOneSimEllHomOfAlgHom hMk β' =
      eqToHom (congrArg yOneEllObjOfAlgHom hf) ≫
        yOneSimEllHomOfAlgHom hMk β ≫ yOneSimDeckEllHom (Spec (.of k)) M q h4 hq' c := by
    have hcomp : yOneSimEllHomOfAlgHom hMk β' ≫ yOneSimForget (Spec (.of k)) M q =
        (eqToHom (congrArg yOneEllObjOfAlgHom hf) ≫
          yOneSimEllHomOfAlgHom hMk β ≫ yOneSimDeckEllHom (Spec (.of k)) M q h4 hq' c) ≫
            yOneSimForget (Spec (.of k)) M q := by
      rw [yOneSimEllHomOfAlgHom_comp_forget, Category.assoc, Category.assoc,
        yOneSimDeckEllHom_comp_forget, yOneSimEllHomOfAlgHom_comp_forget]
      have haux : ∀ (g₁ g₂ : Y1Ring k M →ₐ[k] K) (hg : g₁ = g₂),
          yOneEllHomOfAlgHom hMk g₁ =
            eqToHom (congrArg yOneEllObjOfAlgHom hg) ≫ yOneEllHomOfAlgHom hMk g₂ := by
        rintro _ _ rfl; simp
      exact haux _ _ hf
    refine EllObj.hom_ext_of_comp (yOneSimForget (Spec (.of k)) M q) hcomp ?_
    have hnat : (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv ≫
        (yOneSimDeckEllHom (Spec (.of k)) M q h4 hq' c).base =
        Spec.map (CommRingCat.ofHom (yOneSimDeckCoordAut k M q h4 hqk c).toRingHom) ≫
          (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.toSpecΓ_naturality (yOneSimDeckEllHom (Spec (.of k)) M q h4 hq' c).base
    have hcast_base : (eqToHom (congrArg yOneEllObjOfAlgHom hf)).base = 𝟙 (Spec (.of K)) := by
      have haux : ∀ (g₁ g₂ : Y1Ring k M →ₐ[k] K) (hg : g₁ = g₂),
          (eqToHom (congrArg yOneEllObjOfAlgHom hg)).base = 𝟙 (Spec (.of K)) := by
        rintro _ _ rfl; simp
      exact haux _ _ hf
    rw [yOneSimEllHomOfAlgHom_base hMk β', EllObj.comp_base, EllObj.comp_base, hcast_base,
      Category.id_comp, yOneSimEllHomOfAlgHom_base hMk β, Category.assoc, hnat,
      ← Category.assoc, ← Spec.map_comp]
    rfl
  change pointCast hW
      (((yOneCurveOfAlgHom (β'.comp
          (yOneSimForgetCoordHom k M q))).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β').isPullback
          (yOneSimEllHomOfAlgHom hMk β').zero_total (yOneSimPointQ (Spec (.of k)) M q))).toAdd) = _
  rw [hm_eq]
  have hclear : ∀ (g₁ g₂ : Y1Ring k M →ₐ[k] K) (hg : g₁ = g₂)
      (m : yOneEllObjOfAlgHom g₂ ⟶ yOneSimObj (Spec (.of k)) M q),
      pointCast (congrArg yOneCurveOfAlgHom hg)
        (((yOneCurveOfAlgHom g₁).toEllipticCurveGeomPointsMulEquiv
          (EllipticCurveGeom.pointsPullback
            (eqToHom (congrArg yOneEllObjOfAlgHom hg) ≫ m).isPullback
            (eqToHom (congrArg yOneEllObjOfAlgHom hg) ≫ m).zero_total
            (yOneSimPointQ (Spec (.of k)) M q))).toAdd) =
      ((yOneCurveOfAlgHom g₂).toEllipticCurveGeomPointsMulEquiv
        (EllipticCurveGeom.pointsPullback m.isPullback m.zero_total
          (yOneSimPointQ (Spec (.of k)) M q))).toAdd := by
    rintro g₁ _ rfl m; simp
  rw [hclear _ _ hf, ← pointsPullback_comp_ellObj, (yOneSimDeckEllHom_spec _ M q h4 hq' c).2,
    map_pow, map_pow, toAdd_pow]
  rfl

/-- Helper: on an elliptic curve over a field, if `2 • P ≠ 0` and `3 • P ≠ 0` for an affine point
`P = .some x y h`, then `ψ₂(x, y)` and `Ψ₃(x)` are units. -/
theorem isUnit_ψ₂_and_Ψ₃_of_two_three_smul_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y)
    (h2 : (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) ≠ 0)
    (h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) ≠ 0) :
    IsUnit (W.ψ₂.evalEval x y) ∧ IsUnit (W.Ψ₃.eval x) := by
  have hψ2 : (W.ψ 2).evalEval x y ≠ 0 :=
    WeierstrassCurve.evalEval_ψ_ne_zero_of_zsmul_ne_zero W h (n := 2)
      (by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]; exact h2)
  have hψ3 : (W.ψ 3).evalEval x y ≠ 0 :=
    WeierstrassCurve.evalEval_ψ_ne_zero_of_zsmul_ne_zero W h (n := 3)
      (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul]; exact h3)
  rw [W.ψ_two] at hψ2
  rw [W.ψ_three, Polynomial.evalEval_C] at hψ3
  exact ⟨isUnit_iff_ne_zero.mpr hψ2, isUnit_iff_ne_zero.mpr hψ3⟩

/-- Auxiliary helper: builds the `EllObj` morphism induced by `C⁻¹` between `yOneCurveOfAlgHom f`
and `yOneCurveOfAlgHom f'`, together with its pullback action on points. -/
private theorem exists_variableChange_ellObj_hom {k K : Type} [CommRing k] [Field K] [Algebra k K]
    [DecidableEq K] {M : ℕ} [NeZero M] (f f' : Y1Ring k M →ₐ[k] K)
    (C : WeierstrassCurve.VariableChange K) (hW : yOneCurveOfAlgHom f' = C • yOneCurveOfAlgHom f) :
    ∃ e : yOneEllObjOfAlgHom f ⟶ yOneEllObjOfAlgHom f',
      e.base = 𝟙 (Spec (.of K)) ∧
      ∀ R : (yOneCurveOfAlgHom f').toAffine.Point,
        ((yOneCurveOfAlgHom f).toEllipticCurveGeomPointsMulEquiv
          (EllipticCurveGeom.pointsPullback e.isPullback e.zero_total
            ((yOneCurveOfAlgHom f').toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R)))).toAdd =
          WeierstrassCurve.Affine.Point.addEquivVariableChange (yOneCurveOfAlgHom f) C
            (pointCast hW R) := by
  let W := yOneCurveOfAlgHom f
  let W' := yOneCurveOfAlgHom f'
  let tot : W.toEllipticCurveGeom.carrier ⟶ W'.toEllipticCurveGeom.carrier :=
    (WeierstrassCurve.toEllipticCurveGeomIso W).hom ≫
      (W.projModelVariableChangeIso C).inv ≫
        eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫
          (WeierstrassCurve.toEllipticCurveGeomIso W').inv
  have hpb : IsPullback tot W.toEllipticCurveGeom.structureMap
      W'.toEllipticCurveGeom.structureMap (𝟙 (Spec (.of K))) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    have h1 : ∀ (V : WeierstrassCurve K) (hV : V = C • W),
        eqToHom (congrArg WeierstrassCurve.projModel hV.symm) ≫ V.projModelOver =
          (C • W).projModelOver := by rintro _ rfl; simp
    have hinvOver : (W.projModelVariableChangeIso C).inv ≫ (C • W).projModelOver =
        W.projModelOver :=
      (Iso.inv_comp_eq _).mpr
        (WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver W C).symm
    simp only [tot, Category.assoc, toEllipticCurveGeomIso_inv_structureMap, Category.comp_id]
    rw [h1 W' hW, hinvOver, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have hzero : W.toEllipticCurveGeom.zero ≫ tot =
      𝟙 (Spec (.of K)) ≫ W'.toEllipticCurveGeom.zero := by
    have h1 : ∀ (V : WeierstrassCurve K) (hV : V = C • W),
        (C • W).projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel hV.symm) =
          V.projModelZero := by rintro _ rfl; simp
    have hinv0 : W.projModelZero ≫ (W.projModelVariableChangeIso C).inv =
        (C • W).projModelZero :=
      (Iso.comp_inv_eq _).mpr
        (WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom W C).symm
    simp only [tot, Category.id_comp, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc,
      reassoc_of% hinv0, reassoc_of% h1 W' hW, projModelZero_toEllipticCurveGeomIso_inv]
  let e : yOneEllObjOfAlgHom f ⟶ yOneEllObjOfAlgHom f' :=
    { base := 𝟙 (Spec (.of K))
      base_structureMap := Category.id_comp _
      total := tot
      isPullback := hpb
      zero_total := hzero }
  refine ⟨e, rfl, fun R ↦ ?_⟩
  apply (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm.injective
  rw [AddEquiv.symm_apply_apply,
    ← toEllipticCurveGeomPointsMulEquiv_pointsPullback_variableChange W C]
  let tot_inv : (C • W).toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier :=
    (WeierstrassCurve.toEllipticCurveGeomIso (C • W)).hom ≫
      (W.projModelVariableChangeIso C).hom ≫ (WeierstrassCurve.toEllipticCurveGeomIso W).inv
  have hpb_inv : IsPullback tot_inv (C • W).toEllipticCurveGeom.structureMap
      W.toEllipticCurveGeom.structureMap (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨by simp [tot_inv, toEllipticCurveGeomIso_inv_structureMap]⟩
  have h0_inv : (C • W).toEllipticCurveGeom.zero ≫ tot_inv =
      𝟙 (Spec (.of K)) ≫ W.toEllipticCurveGeom.zero := by
    simp [tot_inv, projModelZero_toEllipticCurveGeomIso_inv]
  have hcomp_pt : EllipticCurveGeom.pointsPullback hpb_inv h0_inv
      (EllipticCurveGeom.pointsPullback e.isPullback e.zero_total
        (W'.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R))) =
      (C • W).toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (pointCast hW R)) := by
    rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff]
    have hcomp_e := EllipticCurveGeom.pointsPullback_left_comp e.isPullback e.zero_total
      (W'.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd R))
    have htot_id : tot_inv ≫ e.total =
        (WeierstrassCurve.toEllipticCurveGeomIso (C • W)).hom ≫
          eqToHom (congrArg WeierstrassCurve.projModel hW.symm) ≫
            (WeierstrassCurve.toEllipticCurveGeomIso W').inv := by
      simp [tot_inv, e, tot, Category.assoc]
    apply (cancel_mono e.total).mp
    rw [Category.assoc, htot_id, Category.id_comp, hcomp_e]
    simp only [e, Category.id_comp,
      WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    refine congrArg (· ≫ (WeierstrassCurve.toEllipticCurveGeomIso W').inv) ?_
    have hcast : ∀ (V : WeierstrassCurve K) [V.IsElliptic] (hV : V = C • W) (S : V.toAffine.Point),
        ((C • W).projModelPointsEquiv.symm (pointCast hV S)).1 ≫
          eqToHom (congrArg WeierstrassCurve.projModel hV.symm) =
        (V.projModelPointsEquiv.symm S).1 := by
      rintro _ _ rfl S; simp
    exact hcast W' hW R
  rw [hcomp_pt, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- Action of the `(ZMod M)ˣ`-diamond automorphism on Tate models over a field `K / k`. -/
theorem yOneDiamond_tate {k K : Type} [CommRing k] [Field K] [Algebra k K] [DecidableEq K]
    {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (hMk : IsUnit (M : k))
    (f : Y1Ring k M →ₐ[k] K) (u : (ZMod M)ˣ)
    (C : WeierstrassCurve.VariableChange K) {a' b' : K}
    [(WeierstrassCurve.tateNormalForm a' b').IsElliptic]
    (hC : C • yOneCurveOfAlgHom f = WeierstrassCurve.tateNormalForm a' b')
    (hCu : (WeierstrassCurve.Affine.Point.addEquivVariableChange (yOneCurveOfAlgHom f) C).symm
        (u.val.val • tateZeroPoint) =
      pointCast hC.symm (tateZeroPoint (a := a') (b := b'))) :
    f.comp (yOneDiamondCoordAlgAut k M h4 u).toAlgHom (yOneTateA k M) = a' ∧
    f.comp (yOneDiamondCoordAlgAut k M h4 u).toAlgHom (yOneTateB k M) = b' := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
  let W := yOneCurveOfAlgHom f
  have hord0 : addOrderOf (tateZeroPoint (a := f (yOneTateA k M)) (b := f (yOneTateB k M))) = M :=
    addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f
  have hcop : Nat.Coprime u.val.val M := by
    have hu := ZMod.isUnit_iff_coprime u.val.val M
    rw [ZMod.natCast_zmod_val] at hu
    exact hu.mp u.isUnit
  have hordu : addOrderOf (u.val.val • (tateZeroPoint (a := f (yOneTateA k M))
      (b := f (yOneTateB k M)))) = M := by
    have hu0 : u.val.val ≠ 0 := by
      intro h0; rw [h0, Nat.coprime_zero_left] at hcop; omega
    rw [addOrderOf_nsmul' _ hu0, hord0, Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
  have hord' : addOrderOf (tateZeroPoint (a := a') (b := b')) = M := by
    have h1 := AddEquiv.addOrderOf_eq
      (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm
      (u.val.val • tateZeroPoint)
    rw [hCu, addOrderOf_pointCast] at h1
    exact h1.trans hordu
  obtain ⟨fu, ⟨hfua, hfub⟩, _⟩ := existsUnique_yOneAlgHom_of_tate h4 hMk hord'
  have hWfu : yOneCurveOfAlgHom fu = C • W := by
    rw [hC]; simp [yOneCurveOfAlgHom, hfua, hfub]
  obtain ⟨e, he_base, he_pt⟩ := exists_variableChange_ellObj_hom f fu C hWfu
  have hPu : (yOneEllObjOfAlgHom f).curve.IsOfNaiveExactOrder
      (W.toEllipticCurveGeomPointsMulEquiv.symm
        (.ofAdd (u.val.val • tateZeroPoint))) M := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      W.toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd (u.val.val • tateZeroPoint))
    rw [orderOf_ofAdd_eq_addOrderOf, hordu] at h1
    exact h1
  have heq_hom : e ≫ yOneEllHomOfAlgHom hMk fu =
      yOneEllHomOfAlgHom hMk f ≫ yOneDiamondEllHom (Spec (.of k)) M h4 u := by
    refine (EllObj.existsUnique_hom_yOne h4 hPu).unique ?_ ?_
    · rw [Category.assoc, ← pointsPullback_comp_ellObj,
        yOneEllHomOfAlgHom_pointsPullback_universalTate hMk fu]
      apply W.toEllipticCurveGeomPointsMulEquiv.injective
      rw [MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, he_pt]
      apply (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm.injective
      rw [AddEquiv.symm_apply_apply, hCu]
      simp [tateZeroPoint]
    · rw [Category.assoc, ← pointsPullback_comp_ellObj, yOneDiamondEllHom_pointsPullback _ M h4 u,
        map_pow, yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk f, ← map_pow, ← ofAdd_nsmul]
  have hbase : (yOneEllHomOfAlgHom hMk fu).base =
      (yOneEllHomOfAlgHom hMk f).base ≫ (yOneDiamondEllHom (Spec (.of k)) M h4 u).base := by
    have := congrArg EllObj.Hom.base heq_hom
    simpa [EllObj.comp_base, he_base] using this
  have hnat : (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv ≫
      (yOneDiamondEllHom (Spec (.of k)) M h4 u).base =
      Spec.map (CommRingCat.ofHom (yOneDiamondCoordAlgAut k M h4 u).toRingHom) ≫
        (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact Scheme.toSpecΓ_naturality (yOneDiamondEllHom (Spec (.of k)) M h4 u).base
  rw [yOneEllHomOfAlgHom_base hMk fu, yOneEllHomOfAlgHom_base hMk f, Category.assoc, hnat,
    ← Category.assoc, ← Spec.map_comp] at hbase
  have hsp := (cancel_mono (EllObj.yOne (Spec (.of k)) M).base.isoSpec.inv).mp hbase
  have hring := Spec.map_injective hsp
  have hfeq : f.comp (yOneDiamondCoordAlgAut k M h4 u).toAlgHom = fu :=
    AlgHom.ext fun x ↦ (congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of K ↦ g.hom x) hring).symm
  rw [hfeq]
  exact ⟨hfua, hfub⟩

/-- Action of the `(ZMod M)ˣ`-diamond automorphism `yOneSimDiamondCoordAut u` on `Y₁(M; q)` over a
field `K / k`. -/
theorem yOneSimDiamond_tate {k K : Type} [CommRing k] [Field K] [Algebra k K] [DecidableEq K]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    (β : yOneSimCoordRing k M q →ₐ[k] K) (u : (ZMod M)ˣ)
    (C : WeierstrassCurve.VariableChange K) {a' b' : K}
    [(WeierstrassCurve.tateNormalForm a' b').IsElliptic]
    (hC : C • yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) =
      WeierstrassCurve.tateNormalForm a' b')
    (hCu : (WeierstrassCurve.Affine.Point.addEquivVariableChange
        (yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))) C).symm
        (u.val.val • tateZeroPoint) =
      pointCast hC.symm (tateZeroPoint (a := a') (b := b'))) :
    let βu := β.comp (yOneSimDiamondCoordAut k M q h4 u).toAlgHom
    ∃ hW : yOneCurveOfAlgHom (βu.comp (yOneSimForgetCoordHom k M q)) =
        WeierstrassCurve.tateNormalForm a' b',
      pointCast hW (yOneSimPointOfAlgHom hMk βu) =
        pointCast hC ((WeierstrassCurve.Affine.Point.addEquivVariableChange
          (yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q))) C).symm
            (yOneSimPointOfAlgHom hMk β)) := by
  intro βu
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have hqK : ∀ s : Spec (.of K), (q : (Spec (.of K)).residueField s) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit (by simpa [map_natCast] using hqk.map (algebraMap k K))
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  let f := β.comp (yOneSimForgetCoordHom k M q)
  let W := yOneCurveOfAlgHom f
  have hord0 : addOrderOf (tateZeroPoint (a := f (yOneTateA k M)) (b := f (yOneTateB k M))) = M :=
    addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f
  have hcop : Nat.Coprime u.val.val M := by
    have hu := ZMod.isUnit_iff_coprime u.val.val M
    rw [ZMod.natCast_zmod_val] at hu
    exact hu.mp u.isUnit
  have hordu : addOrderOf (u.val.val • (tateZeroPoint (a := f (yOneTateA k M))
      (b := f (yOneTateB k M)))) = M := by
    have hu0 : u.val.val ≠ 0 := by
      intro h0; rw [h0, Nat.coprime_zero_left] at hcop; omega
    rw [addOrderOf_nsmul' _ hu0, hord0, Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
  have hord' : addOrderOf (tateZeroPoint (a := a') (b := b')) = M := by
    have h1 := AddEquiv.addOrderOf_eq
      (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm
      (u.val.val • tateZeroPoint)
    rw [hCu, addOrderOf_pointCast] at h1
    exact h1.trans hordu
  let Q' : (WeierstrassCurve.tateNormalForm a' b').toAffine.Point :=
    pointCast hC ((WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm
      (yOneSimPointOfAlgHom hMk β))
  have hordQ' : addOrderOf Q' = q := by
    simp only [Q', AddEquiv.addOrderOf_eq]
    exact addOrderOf_yOneSimPointOfAlgHom hMk hqk β
  obtain ⟨β', ⟨hW', hQ'⟩, _⟩ := existsUnique_yOneSimAlgHom_of_tate h4 hMk hqk hord' hordQ'
  have hWβ' : yOneCurveOfAlgHom (β'.comp (yOneSimForgetCoordHom k M q)) = C • W := hW'.trans hC.symm
  let f' := β'.comp (yOneSimForgetCoordHom k M q)
  obtain ⟨e, he_base, he_pt⟩ := exists_variableChange_ellObj_hom f f' C hWβ'
  have hPu : (yOneEllObjOfAlgHom f).curve.IsOfNaiveExactOrder
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (u.val.val • tateZeroPoint))) M := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      W.toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd (u.val.val • tateZeroPoint))
    rw [orderOf_ofAdd_eq_addOrderOf, hordu] at h1
    exact h1
  have hQex : (yOneEllObjOfAlgHom f).curve.IsOfExactOrder
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (yOneSimPointOfAlgHom hMk β))) q := by
    rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hqK,
      EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq]
    have h1 := orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.symm.toMonoidHom
      W.toEllipticCurveGeomPointsMulEquiv.symm.injective (.ofAdd (yOneSimPointOfAlgHom hMk β))
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_yOneSimPointOfAlgHom hMk hqk β] at h1
    exact h1
  have heq_hom : e ≫ yOneSimEllHomOfAlgHom hMk β' =
      yOneSimEllHomOfAlgHom hMk β ≫ yOneSimDiamondEllHom (Spec (.of k)) M q h4 u := by
    refine (existsUnique_hom_yOneSim h4 hPu hQex).unique ?_ ?_
    · constructor
      · have hcomp1 : (e ≫ yOneSimEllHomOfAlgHom hMk β') ≫ yOneSimForget (Spec (.of k)) M q =
            e ≫ yOneEllHomOfAlgHom hMk f' := by
          rw [Category.assoc, yOneSimEllHomOfAlgHom_comp_forget]
        rw [yOneSimPointM_eq_pointsPullback, pointsPullback_comp_ellObj,
          pointsPullback_congr_hom hcomp1, ← pointsPullback_comp_ellObj,
          yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk f']
        apply W.toEllipticCurveGeomPointsMulEquiv.injective
        rw [MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, he_pt]
        apply (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm.injective
        rw [AddEquiv.symm_apply_apply, hCu]
        simp [tateZeroPoint]
      · rw [← pointsPullback_comp_ellObj]
        have hpt' : EllipticCurveGeom.pointsPullback (yOneSimEllHomOfAlgHom hMk β').isPullback
            (yOneSimEllHomOfAlgHom hMk β').zero_total (yOneSimPointQ (Spec (.of k)) M q) =
            (yOneCurveOfAlgHom f').toEllipticCurveGeomPointsMulEquiv.symm
              (.ofAdd (yOneSimPointOfAlgHom hMk β')) := by
          apply (yOneCurveOfAlgHom f').toEllipticCurveGeomPointsMulEquiv.injective
          rw [MulEquiv.apply_symm_apply]; rfl
        rw [hpt']
        apply W.toEllipticCurveGeomPointsMulEquiv.injective
        rw [MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, he_pt]
        apply (WeierstrassCurve.Affine.Point.addEquivVariableChange W C).symm.injective
        rw [AddEquiv.symm_apply_apply]
        apply (pointCast hC).injective
        simpa [Q', hWβ'] using hQ'
    · constructor
      · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec _ M q h4 u).1, map_pow,
          yOneSimPointM_eq_pointsPullback, pointsPullback_comp_ellObj,
          pointsPullback_congr_hom (yOneSimEllHomOfAlgHom_comp_forget hMk β),
          yOneEllHomOfAlgHom_pointsPullback_yOnePoint h4 hMk f, ← map_pow, ← ofAdd_nsmul]
      · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec _ M q h4 u).2]
        apply W.toEllipticCurveGeomPointsMulEquiv.injective
        rw [MulEquiv.apply_symm_apply]; rfl
  have hbase : (yOneSimEllHomOfAlgHom hMk β').base =
      (yOneSimEllHomOfAlgHom hMk β).base ≫ (yOneSimDiamondEllHom (Spec (.of k)) M q h4 u).base := by
    have := congrArg EllObj.Hom.base heq_hom
    simpa [EllObj.comp_base, he_base] using this
  have hnat : (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv ≫
      (yOneSimDiamondEllHom (Spec (.of k)) M q h4 u).base =
      Spec.map (CommRingCat.ofHom (yOneSimDiamondCoordAut k M q h4 u).toRingHom) ≫
        (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact Scheme.toSpecΓ_naturality (yOneSimDiamondEllHom (Spec (.of k)) M q h4 u).base
  rw [yOneSimEllHomOfAlgHom_base hMk β', yOneSimEllHomOfAlgHom_base hMk β, Category.assoc, hnat,
    ← Category.assoc, ← Spec.map_comp] at hbase
  have hsp := (cancel_mono (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv).mp hbase
  have hring := Spec.map_injective hsp
  have hβeq : βu = β' :=
    AlgHom.ext fun x ↦ (congrArg (fun g : CommRingCat.of _ ⟶ CommRingCat.of K ↦ g.hom x) hring).symm
  rw [hβeq]
  exact ⟨hW', hQ'⟩

end PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints
