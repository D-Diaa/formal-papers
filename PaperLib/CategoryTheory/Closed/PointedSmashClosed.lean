module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import TauCeti.CategoryTheory.Category.Pointed.Closed

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Tactic.FinCases

/-!
# Pointed Smash, Tensor, Internal Hom, and Currying Interoperability Bridge

This module develops an explicit interoperability bridge between the smash-product monoidal
closed structure on `Pointed` (`TauCeti.CategoryTheory.Category.Pointed.Closed`), Mathlib's
general `MonoidalClosed` and `EnrichedOrdinaryCategory` APIs, and pointwise bilinear maps on
products collapsing the wedge.

## Main results

1. **Basepoint-collapse and zero-morphism API**:
   `pointedZeroHom` (the constant basepoint morphism), composition absorption laws, pointwise
   basepoint-collapse identities for `Pointed.tensorHomEquiv`, `ihom.ev`, `ihom.coev`,
   `MonoidalClosed.curry`, and `MonoidalClosed.uncurry`, together with the `@[simp]` evaluation
   identity `pointedTensorHomEquiv_evaluation_simp`, the dual coevaluation identity
   `pointedTensorHomEquiv_coevaluation_simp`, and whisker naturality lemmas.
2. **Product-domain bilinear pointed maps and currying symmetry**:
   `pointedSmashHomEquivProdMaps` identifying `X ⊗ Y ⟶ Z` with functions `X × Y → Z`
   vanishing on the wedge `(X × {Y.point}) ∪ ({X.point} × Y)`, and the symmetry equivalence
   `pointedCurrySymmEquiv` compatible with `Pointed.tensorHomEquiv` and `(β_ X Y)`.
3. **Enriched evaluation, coevaluation, internal identity, precomposition, and composition**:
   Explicit pointwise `@[simp]` formulas for `MonoidalClosed.id`, `MonoidalClosed.pre`,
   `MonoidalClosed.compTranspose`, `MonoidalClosed.comp`, `MonoidalClosed.curry'`, and
   `MonoidalClosed.uncurry'`, internal associativity and unitality, and exact identification
   with `eId`, `eComp`, `eHomWhiskerLeft`, `eHomWhiskerRight`, and `eHomEquiv`
   (`pointedEnriched_eId_eq`, `pointedEnriched_eComp_eq`, `pointedEnriched_eHomWhiskerLeft_eq`,
   `pointedEnriched_eHomWhiskerRight_eq`, `pointedEnriched_eHomEquiv_eq`,
   `pointedEnriched_eHomEquiv_symm_eq`, `pointedEnriched_eHomEquiv_comp`).
4. **Iterated exponential and unit exponential laws**:
   `pointedIhomExpRightIso`, `pointedIhomSwapIso`, the associative currying isomorphism
   `pointedIhomSmashAssocExponentialIso` and theorem `pointedIhom_smashAssoc_exponentialIso`
   (`[X ∧ Y, Z]_* ≅ [X, [Y, Z]_*]_*`) with naturality, compatibility with
   `MonoidalClosed.ihomCurryIso`, and associativity pentagon coherence, as well as
   `pointedUnitIhomIso` matching `MonoidalClosed.unitIsoSelf`.
5. **Private non-vacuity and sharpness checks**:
   Private finite checks on `Pointed.of false` and `Pointed.of (0 : Fin 3)` separating
   non-basepoint morphisms, witnessing non-trivial and non-commutative internal composition and
   exponential currying, together with private universe-polymorphic sharpness checks.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace PaperLib.CategoryTheory.Closed.PointedSmashClosed

open _root_.CategoryTheory MonoidalCategory

universe u

/-! ### Section 1: Basepoint-Collapse and Zero-Morphism API -/

/-- The constant basepoint morphism `X ⟶ Y` in `Pointed`. -/
def pointedZeroHom (X Y : Pointed.{u}) : X ⟶ Y :=
  ⟨fun _ ↦ Y.point, rfl⟩

/-- Definitional formula for `pointedZeroHom`. -/
theorem pointedZeroHom_def (X Y : Pointed.{u}) :
    pointedZeroHom X Y = ⟨fun _ ↦ Y.point, rfl⟩ := by
  dsimp [pointedZeroHom]

/-- Applying `pointedZeroHom X Y` to any point returns the basepoint of `Y`. -/
@[simp]
theorem pointedZeroHom_apply (X Y : Pointed.{u}) (x : X) :
    (pointedZeroHom X Y).toFun x = Y.point := by
  dsimp [pointedZeroHom]

/-- Precomposing with any morphism leaves `pointedZeroHom` unchanged. -/
@[simp]
theorem comp_pointedZeroHom {X Y Z : Pointed.{u}} (f : X ⟶ Y) :
    f ≫ pointedZeroHom Y Z = pointedZeroHom X Z :=
  Pointed.Hom.ext <| funext fun x ↦
    (pointedZeroHom_apply Y Z (f.toFun x)).trans (pointedZeroHom_apply X Z x).symm

/-- Postcomposing `pointedZeroHom` with any pointed map yields `pointedZeroHom`. -/
@[simp]
theorem pointedZeroHom_comp {X Y Z : Pointed.{u}} (g : Y ⟶ Z) :
    pointedZeroHom X Y ≫ g = pointedZeroHom X Z :=
  Pointed.Hom.ext <| funext fun x ↦
    (congrArg g.toFun (pointedZeroHom_apply X Y x)).trans g.map_point

/-- The constant basepoint morphism coincides with the basepoint of `(Pointed.ihom X).obj Y`. -/
theorem pointedZeroHom_eq_ihom_point (X Y : Pointed.{u}) :
    pointedZeroHom X Y = ((Pointed.ihom X).obj Y).point := by
  dsimp [pointedZeroHom]; rfl

/-- Evaluating the basepoint of `(Pointed.ihom X).obj Y` at any `x : X` gives `Y.point`. -/
@[simp]
theorem pointedIhom_obj_point_apply (X Y : Pointed.{u}) (x : X) :
    ((Pointed.ihom X).obj Y).point.toFun x = Y.point :=
  rfl

/-- Postcomposition action of `(Pointed.ihom X).map` evaluated pointwise. -/
@[simp]
theorem pointedIhom_map_apply_apply {X Y Y' : Pointed.{u}} (g : Y ⟶ Y')
    (f : (Pointed.ihom X).obj Y) (x : X) :
    (((Pointed.ihom X).map g).toFun f).toFun x = g.toFun (f.toFun x) :=
  rfl

private lemma pointed_isZero_punit :
    Limits.IsZero (Pointed.of (PUnit.unit : PUnit.{u + 1})) := by
  refine Limits.IsZero.of_iso ?_ (Iso.refl _)
  constructor
  · intro Y
    refine ⟨⟨⟨pointedZeroHom _ Y⟩, fun f ↦ ?_⟩⟩
    exact Pointed.Hom.ext <| funext fun u₀ ↦ by cases u₀; exact f.map_point
  · intro Y
    exact ⟨⟨⟨pointedZeroHom Y _⟩, fun _ ↦
      Pointed.Hom.ext <| funext fun _ ↦ Subsingleton.elim _ _⟩⟩

private lemma pointedZeroHom_eq_zero_of_hasZeroMorphisms (X Y : Pointed.{u}) :
    let : Limits.HasZeroObject Pointed.{u} := pointed_isZero_punit.hasZeroObject
    let : Limits.HasZeroMorphisms Pointed.{u} := pointed_isZero_punit.hasZeroMorphisms
    pointedZeroHom X Y = (0 : X ⟶ Y) := by
  let : Limits.HasZeroObject Pointed.{u} := pointed_isZero_punit.hasZeroObject
  let : Limits.HasZeroMorphisms Pointed.{u} := pointed_isZero_punit.hasZeroMorphisms
  have h0 : pointedZeroHom X Y =
      pointedZeroHom X (Pointed.of (PUnit.unit : PUnit.{u + 1})) ≫
        pointedZeroHom (Pointed.of (PUnit.unit : PUnit.{u + 1})) Y := by
    simp
  rw [h0, pointed_isZero_punit.eq_of_src
    (pointedZeroHom (Pointed.of (PUnit.unit : PUnit.{u + 1})) Y) (0 : _ ⟶ Y),
    Limits.comp_zero]

private lemma ihom_map_pointedZeroHom_aux (X Y Z : Pointed.{u}) :
    (ihom X).map (pointedZeroHom Y Z) =
      pointedZeroHom ((ihom X).obj Y) ((ihom X).obj Z) := by
  let : Limits.HasZeroObject Pointed.{u} := pointed_isZero_punit.hasZeroObject
  let : Limits.HasZeroMorphisms Pointed.{u} := pointed_isZero_punit.hasZeroMorphisms
  have : (ihom X).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint (ihom X)
  rw [pointedZeroHom_eq_zero_of_hasZeroMorphisms,
    pointedZeroHom_eq_zero_of_hasZeroMorphisms, Functor.map_zero]

/-- Applying `(Pointed.ihom X).map` to `pointedZeroHom` gives `pointedZeroHom` on internal homs. -/
@[simp]
theorem ihom_map_pointedZeroHom (X Y Z : Pointed.{u}) :
    (Pointed.ihom X).map (pointedZeroHom Y Z) =
      pointedZeroHom ((Pointed.ihom X).obj Y) ((Pointed.ihom X).obj Z) :=
  (Pointed.ihom_map_def (pointedZeroHom Y Z)).symm.trans (ihom_map_pointedZeroHom_aux X Y Z)

/-- Currying `pointedZeroHom` yields `pointedZeroHom`. -/
@[simp]
theorem tensorHomEquiv_pointedZeroHom (X Y Z : Pointed.{u}) :
    Pointed.tensorHomEquiv X Y Z (pointedZeroHom (X ⊗ Y) Z) =
      pointedZeroHom Y ((Pointed.ihom X).obj Z) :=
  Pointed.Hom.ext <| funext fun y ↦ Pointed.Hom.ext <| funext fun x ↦
    (Pointed.tensorHomEquiv_apply_apply_apply (pointedZeroHom (X ⊗ Y) Z) y x).trans rfl

/-- Uncurrying `pointedZeroHom` yields `pointedZeroHom`. -/
@[simp]
theorem tensorHomEquiv_symm_pointedZeroHom (X Y Z : Pointed.{u}) :
    (Pointed.tensorHomEquiv X Y Z).symm (pointedZeroHom Y ((Pointed.ihom X).obj Z)) =
      pointedZeroHom (X ⊗ Y) Z :=
  Pointed.tensor_ext fun x y ↦
    (Pointed.tensorHomEquiv_symm_apply_mk (pointedZeroHom Y ((Pointed.ihom X).obj Z)) x y).trans rfl

/-- Evaluating `Pointed.tensorHomEquiv X Y Z f` at the basepoint of `Y` yields the basepoint
of `(Pointed.ihom X).obj Z`. -/
@[simp]
theorem pointedTensorHomEquiv_apply_point (X Y Z : Pointed.{u}) (f : X ⊗ Y ⟶ Z) :
    (Pointed.tensorHomEquiv X Y Z f).toFun Y.point = ((Pointed.ihom X).obj Z).point :=
  (Pointed.tensorHomEquiv X Y Z f).map_point

/-- Applying `(Pointed.tensorHomEquiv X Y Z f).toFun y` at `X.point` yields `Z.point`. -/
theorem pointedTensorHomEquiv_apply_apply_point (X Y Z : Pointed.{u})
    (f : X ⊗ Y ⟶ Z) (y : Y) :
    ((Pointed.tensorHomEquiv X Y Z f).toFun y).toFun X.point = Z.point :=
  ((Pointed.tensorHomEquiv X Y Z f).toFun y).map_point

/-- Evaluating `(Pointed.tensorHomEquiv X Y Z).symm g` at `X.point ∧ y` yields `Z.point`. -/
theorem pointedTensorHomEquiv_symm_mk_point_left (X Y Z : Pointed.{u})
    (g : Y ⟶ (Pointed.ihom X).obj Z) (y : Y) :
    ((Pointed.tensorHomEquiv X Y Z).symm g).toFun (Pointed.smash.mk X.point y) = Z.point := by
  rw [Pointed.tensorHomEquiv_symm_apply_mk]
  exact (g.toFun y).map_point

/-- Evaluating `(Pointed.tensorHomEquiv X Y Z).symm g` at `x ∧ Y.point` yields `Z.point`. -/
theorem pointedTensorHomEquiv_symm_mk_point_right (X Y Z : Pointed.{u})
    (g : Y ⟶ (Pointed.ihom X).obj Z) (x : X) :
    ((Pointed.tensorHomEquiv X Y Z).symm g).toFun (Pointed.smash.mk x Y.point) = Z.point := by
  rw [Pointed.tensorHomEquiv_symm_apply_mk, g.map_point]
  exact ((Pointed.ihom X).obj Z).point.map_point

/-- Evaluating `((ihom.ev X).app Y)` at `X.point ∧ f` yields `Y.point`. -/
theorem pointedIhomEv_app_mk_point_left (X Y : Pointed.{u}) (f : (ihom X).obj Y) :
    ((ihom.ev X).app Y).toFun (Pointed.smash.mk X.point f) = Y.point := by
  rw [Pointed.ihom_ev_app_mk]
  exact f.map_point

/-- Evaluating `((ihom.ev X).app Y)` at `x ∧ ((Pointed.ihom X).obj Y).point` yields `Y.point`. -/
theorem pointedIhomEv_app_mk_point_right (X Y : Pointed.{u}) (x : X) :
    ((ihom.ev X).app Y).toFun (Pointed.smash.mk x ((Pointed.ihom X).obj Y).point) = Y.point :=
  Pointed.ihom_ev_app_mk x (((Pointed.ihom X).obj Y).point : (ihom X).obj Y)

/-- Evaluating `((ihom.coev X).app Y)` at `Y.point` yields the basepoint of
`(Pointed.ihom X).obj (X ⊗ Y)`. -/
@[simp]
theorem pointedIhomCoev_app_apply_point (X Y : Pointed.{u}) :
    ((ihom.coev X).app Y).toFun Y.point = ((Pointed.ihom X).obj (X ⊗ Y)).point :=
  ((ihom.coev X).app Y).map_point

/-- Evaluating `(((ihom.coev X).app Y).toFun y)` at `X.point` yields `(X ⊗ Y).point`. -/
theorem pointedIhomCoev_app_apply_apply_point (X Y : Pointed.{u}) (y : Y) :
    (((ihom.coev X).app Y).toFun y).toFun X.point = (X ⊗ Y).point := by
  rw [Pointed.ihom_coev_app_apply_apply, Pointed.smash.mk_point_left]
  rfl

/-- Evaluating `MonoidalClosed.curry f` at `Y.point` yields the basepoint of
`(Pointed.ihom X).obj Z`. -/
@[simp]
theorem pointedCurry_apply_point {X Y Z : Pointed.{u}} (f : X ⊗ Y ⟶ Z) :
    (MonoidalClosed.curry f).toFun Y.point = ((Pointed.ihom X).obj Z).point :=
  (MonoidalClosed.curry f).map_point

/-- Evaluating `(MonoidalClosed.curry f).toFun y` at `X.point` yields `Z.point`. -/
theorem pointedCurry_apply_apply_point {X Y Z : Pointed.{u}} (f : X ⊗ Y ⟶ Z) (y : Y) :
    ((MonoidalClosed.curry f).toFun y).toFun X.point = Z.point :=
  ((MonoidalClosed.curry f).toFun y).map_point

/-- Evaluating `MonoidalClosed.uncurry g` at `X.point ∧ y` yields `Z.point`. -/
theorem pointedUncurry_mk_point_left {X Y Z : Pointed.{u}}
    (g : Y ⟶ (Pointed.ihom X).obj Z) (y : Y) :
    (MonoidalClosed.uncurry g).toFun (Pointed.smash.mk X.point y) = Z.point := by
  rw [Pointed.uncurry_mk g X.point y]
  exact (g.toFun y).map_point

/-- Evaluating `MonoidalClosed.uncurry g` at `x ∧ Y.point` yields `Z.point`. -/
theorem pointedUncurry_mk_point_right {X Y Z : Pointed.{u}}
    (g : Y ⟶ (Pointed.ihom X).obj Z) (x : X) :
    (MonoidalClosed.uncurry g).toFun (Pointed.smash.mk x Y.point) = Z.point := by
  rw [Pointed.uncurry_mk g x Y.point, g.map_point]
  exact ((Pointed.ihom X).obj Z).point.map_point

private lemma tensorHomEquiv_eq_curry {X Y Z : Pointed.{u}} (f : X ⊗ Y ⟶ Z) :
    Pointed.tensorHomEquiv X Y Z f = MonoidalClosed.curry f :=
  Pointed.Hom.ext <| funext fun y ↦ Pointed.Hom.ext <| funext fun x ↦
    (Pointed.tensorHomEquiv_apply_apply_apply f y x).trans
      (Pointed.curry_apply_apply f y x).symm

private lemma tensorHomEquiv_symm_eq_uncurry {X Y Z : Pointed.{u}}
    (g : Y ⟶ (Pointed.ihom X).obj Z) :
    (Pointed.tensorHomEquiv X Y Z).symm g = MonoidalClosed.uncurry g :=
  Pointed.tensor_ext fun x y ↦
    (Pointed.tensorHomEquiv_symm_apply_mk g x y).trans (Pointed.uncurry_mk g x y).symm

/-- `MonoidalClosed.curry` sends `pointedZeroHom` to `pointedZeroHom`. -/
@[simp]
theorem pointedCurry_pointedZeroHom (X Y Z : Pointed.{u}) :
    MonoidalClosed.curry (pointedZeroHom (X ⊗ Y) Z) =
      pointedZeroHom Y ((Pointed.ihom X).obj Z) :=
  (tensorHomEquiv_eq_curry (pointedZeroHom (X ⊗ Y) Z)).symm.trans
    (tensorHomEquiv_pointedZeroHom X Y Z)

/-- `MonoidalClosed.uncurry` sends `pointedZeroHom` to `pointedZeroHom`. -/
@[simp]
theorem pointedUncurry_pointedZeroHom (X Y Z : Pointed.{u}) :
    MonoidalClosed.uncurry (pointedZeroHom Y ((Pointed.ihom X).obj Z)) =
      pointedZeroHom (X ⊗ Y) Z :=
  (tensorHomEquiv_symm_eq_uncurry (pointedZeroHom Y ((Pointed.ihom X).obj Z))).symm.trans
    (tensorHomEquiv_symm_pointedZeroHom X Y Z)

/-- Evaluation counit identity for `Pointed.tensorHomEquiv`:
`(X ◁ Pointed.tensorHomEquiv X Y Z f) ≫ (ihom.ev X).app Z = f`. -/
@[simp]
theorem pointedTensorHomEquiv_evaluation_simp {X Y Z : Pointed.{u}} (f : X ⊗ Y ⟶ Z) :
    (X ◁ Pointed.tensorHomEquiv X Y Z f) ≫ (ihom.ev X).app Z = f := by
  rw [tensorHomEquiv_eq_curry]
  exact MonoidalClosed.whiskerLeft_curry_ihom_ev_app X Z f

/-- Coevaluation unit identity for `Pointed.tensorHomEquiv`:
`((ihom.coev X).app Y ≫ (Pointed.ihom X).map f) = Pointed.tensorHomEquiv X Y Z f`. -/
@[simp]
theorem pointedTensorHomEquiv_coevaluation_simp {X Y Z : Pointed.{u}} (f : X ⊗ Y ⟶ Z) :
    (ihom.coev X).app Y ≫ (Pointed.ihom X).map f = Pointed.tensorHomEquiv X Y Z f := by
  rw [tensorHomEquiv_eq_curry, ← Pointed.ihom_map_def]
  exact (MonoidalClosed.curry_eq f).symm

/-- Currying naturality with respect to left whiskering on the second tensor factor. -/
theorem tensorHomEquiv_whiskerLeft {X Y Y' Z : Pointed.{u}} (g : Y' ⟶ Y) (f : X ⊗ Y ⟶ Z) :
    Pointed.tensorHomEquiv X Y' Z (X ◁ g ≫ f) = g ≫ Pointed.tensorHomEquiv X Y Z f := by
  rw [tensorHomEquiv_eq_curry, tensorHomEquiv_eq_curry]
  exact MonoidalClosed.curry_natural_left g f

/-- Currying naturality with respect to right whiskering on the first tensor factor. -/
theorem tensorHomEquiv_whiskerRight {X X' Y Z : Pointed.{u}} (f : X' ⟶ X) (h : X ⊗ Y ⟶ Z) :
    Pointed.tensorHomEquiv X' Y Z (f ▷ Y ≫ h) =
      Pointed.tensorHomEquiv X Y Z h ≫ (MonoidalClosed.pre f).app Z := by
  rw [tensorHomEquiv_eq_curry, tensorHomEquiv_eq_curry]
  exact (MonoidalClosed.curry_pre_app f h).symm

/-- Uncurrying naturality with respect to precomposition on the first tensor factor. -/
theorem tensorHomEquiv_symm_whiskerRight {X X' Y Z : Pointed.{u}}
    (f : X' ⟶ X) (g : Y ⟶ (Pointed.ihom X).obj Z) :
    (Pointed.tensorHomEquiv X' Y Z).symm (g ≫ (MonoidalClosed.pre f).app Z) =
      f ▷ Y ≫ (Pointed.tensorHomEquiv X Y Z).symm g := by
  rw [tensorHomEquiv_symm_eq_uncurry, tensorHomEquiv_symm_eq_uncurry]
  exact MonoidalClosed.uncurry_pre_app Z g f

/-- Uncurrying naturality with respect to postcomposition via `(Pointed.ihom X).map`. -/
theorem tensorHomEquiv_symm_ihom_map {X Y Z Z' : Pointed.{u}}
    (g : Y ⟶ (Pointed.ihom X).obj Z) (h : Z ⟶ Z') :
    (Pointed.tensorHomEquiv X Y Z').symm (g ≫ (Pointed.ihom X).map h) =
      (Pointed.tensorHomEquiv X Y Z).symm g ≫ h := by
  rw [tensorHomEquiv_symm_eq_uncurry, tensorHomEquiv_symm_eq_uncurry, ← Pointed.ihom_map_def]
  exact MonoidalClosed.uncurry_natural_right g h

/-! ### Section 2: Product-Domain Bilinear Pointed Maps and Currying Symmetry -/

/-- Equivalence between pointed morphisms `X ⊗ Y ⟶ Z` and product-domain functions `X × Y → Z`
vanishing on the wedge `(X × {Y.point}) ∪ ({X.point} × Y)`. -/
def pointedSmashHomEquivProdMaps (X Y Z : Pointed.{u}) :
    (X ⊗ Y ⟶ Z) ≃
      { F : X × Y → Z // (∀ y, F (X.point, y) = Z.point) ∧ (∀ x, F (x, Y.point) = Z.point) }
    where
  toFun f :=
    ⟨fun p ↦ f.toFun (Pointed.smash.mk p.1 p.2),
      ⟨fun y ↦ by dsimp only; rw [Pointed.smash.mk_point_left]; exact f.map_point,
       fun x ↦ by dsimp only; rw [Pointed.smash.mk_point_right]; exact f.map_point⟩⟩
  invFun F := Pointed.smash.lift (fun x y ↦ F.1 (x, y)) F.2.1 F.2.2
  left_inv f := Pointed.tensor_ext fun x y ↦ Pointed.smash.lift_mk ..
  right_inv F := Subtype.ext <| funext fun p ↦ by
    rcases Prod.mk.eta (p := p) with _
    exact Pointed.smash.lift_mk ..

/-- Definitional characterization of `pointedSmashHomEquivProdMaps`. -/
theorem pointedSmashHomEquivProdMaps_def (X Y Z : Pointed.{u}) (f : X ⊗ Y ⟶ Z) :
    (pointedSmashHomEquivProdMaps X Y Z f).1 = fun p ↦ f.toFun (Pointed.smash.mk p.1 p.2) := by
  dsimp [pointedSmashHomEquivProdMaps]

/-- Applying the bilinear map associated to `f : X ⊗ Y ⟶ Z` to `(x, y)` evaluates `f` on
`Pointed.smash.mk x y`. -/
@[simp]
theorem pointedSmashHomEquivProdMaps_apply_coe (X Y Z : Pointed.{u})
    (f : X ⊗ Y ⟶ Z) (p : X × Y) :
    (pointedSmashHomEquivProdMaps X Y Z f).1 p = f.toFun (Pointed.smash.mk p.1 p.2) := by
  dsimp [pointedSmashHomEquivProdMaps]

/-- Applying the smash map associated to a wedge-vanishing function `F` to `Pointed.smash.mk x y`
returns `F (x, y)`. -/
@[simp]
theorem pointedSmashHomEquivProdMaps_symm_mk (X Y Z : Pointed.{u})
    (F : { F : X × Y → Z //
      (∀ y, F (X.point, y) = Z.point) ∧ (∀ x, F (x, Y.point) = Z.point) })
    (x : X) (y : Y) :
    ((pointedSmashHomEquivProdMaps X Y Z).symm F).toFun (Pointed.smash.mk x y) = F.1 (x, y) := by
  dsimp [pointedSmashHomEquivProdMaps]
  exact Pointed.smash.lift_mk ..

/-- Compatibility between `pointedSmashHomEquivProdMaps` and `Pointed.tensorHomEquiv`. -/
theorem pointedSmashHomEquivProdMaps_tensorHomEquiv (X Y Z : Pointed.{u})
    (f : X ⊗ Y ⟶ Z) (x : X) (y : Y) :
    (pointedSmashHomEquivProdMaps X Y Z f).1 (x, y) =
      ((Pointed.tensorHomEquiv X Y Z f).toFun y).toFun x := by
  dsimp [pointedSmashHomEquivProdMaps]
  exact (Pointed.tensorHomEquiv_apply_apply_apply f y x).symm

/-- Under `pointedSmashHomEquivProdMaps`, `pointedZeroHom` corresponds to the constant function to
`Z.point`. -/
@[simp]
theorem pointedSmashHomEquivProdMaps_pointedZeroHom (X Y Z : Pointed.{u}) :
    (pointedSmashHomEquivProdMaps X Y Z (pointedZeroHom (X ⊗ Y) Z)).1 = fun _ ↦ Z.point := by
  dsimp [pointedSmashHomEquivProdMaps]
  rfl

/-- Swapping factors on wedge-vanishing product-domain maps via `Equiv.prodComm`. -/
def pointedProdBilinearSwapEquiv (X Y Z : Pointed.{u}) :
    { F : X × Y → Z // (∀ y, F (X.point, y) = Z.point) ∧ (∀ x, F (x, Y.point) = Z.point) } ≃
      { G : Y × X → Z // (∀ x, G (Y.point, x) = Z.point) ∧ (∀ y, G (y, X.point) = Z.point) }
    where
  toFun F :=
    ⟨F.1 ∘ Equiv.prodComm Y X,
      ⟨fun x ↦ by simpa [Equiv.prodComm_apply] using F.2.2 x,
       fun y ↦ by simpa [Equiv.prodComm_apply] using F.2.1 y⟩⟩
  invFun G :=
    ⟨G.1 ∘ Equiv.prodComm X Y,
      ⟨fun y ↦ by simpa [Equiv.prodComm_apply] using G.2.2 y,
       fun x ↦ by simpa [Equiv.prodComm_apply] using G.2.1 x⟩⟩
  left_inv F := Subtype.ext <| funext fun p ↦ by
    simp [Function.comp_apply, Prod.swap_swap]
  right_inv G := Subtype.ext <| funext fun p ↦ by
    simp [Function.comp_apply, Prod.swap_swap]

/-- Pointwise action of `pointedProdBilinearSwapEquiv`. -/
@[simp]
theorem pointedProdBilinearSwapEquiv_apply_coe (X Y Z : Pointed.{u})
    (F : { F : X × Y → Z // (∀ y, F (X.point, y) = Z.point) ∧ (∀ x, F (x, Y.point) = Z.point) })
    (p : Y × X) :
    (pointedProdBilinearSwapEquiv X Y Z F).1 p = F.1 (p.2, p.1) := by
  dsimp [pointedProdBilinearSwapEquiv]; rfl

/-- Three-way currying symmetry equivalence
`(Y ⟶ (Pointed.ihom X).obj Z) ≃ (X ⟶ (Pointed.ihom Y).obj Z)` induced by the smash braiding
`(β_ Y X)` and `Pointed.tensorHomEquiv`. -/
def pointedCurrySymmEquiv (X Y Z : Pointed.{u}) :
    (Y ⟶ (Pointed.ihom X).obj Z) ≃ (X ⟶ (Pointed.ihom Y).obj Z) where
  toFun g := Pointed.tensorHomEquiv Y X Z ((β_ Y X).hom ≫ (Pointed.tensorHomEquiv X Y Z).symm g)
  invFun h := Pointed.tensorHomEquiv X Y Z ((β_ X Y).hom ≫ (Pointed.tensorHomEquiv Y X Z).symm h)
  left_inv g := by
    apply (Pointed.tensorHomEquiv X Y Z).symm.injective
    simp only [Equiv.symm_apply_apply, ← Category.assoc]
    rw [SymmetricCategory.symmetry, Category.id_comp]
  right_inv h := by
    apply (Pointed.tensorHomEquiv Y X Z).symm.injective
    simp only [Equiv.symm_apply_apply, ← Category.assoc]
    rw [SymmetricCategory.symmetry, Category.id_comp]

/-- Pointwise evaluation of `pointedCurrySymmEquiv` swaps arguments. -/
@[simp]
theorem pointedCurrySymmEquiv_apply_apply (X Y Z : Pointed.{u})
    (g : Y ⟶ (Pointed.ihom X).obj Z) (x : X) (y : Y) :
    ((pointedCurrySymmEquiv X Y Z g).toFun x).toFun y = (g.toFun y).toFun x := by
  dsimp [pointedCurrySymmEquiv]
  rw [Pointed.tensorHomEquiv_apply_apply_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.braiding_hom_mk, Pointed.tensorHomEquiv_symm_apply_mk]

/-- Symmetry involution: `(pointedCurrySymmEquiv X Y Z).symm = pointedCurrySymmEquiv Y X Z`. -/
theorem pointedCurrySymmEquiv_symm (X Y Z : Pointed.{u}) :
    (pointedCurrySymmEquiv X Y Z).symm = pointedCurrySymmEquiv Y X Z :=
  Equiv.ext fun _ ↦ Pointed.Hom.ext <| funext fun _ ↦ Pointed.Hom.ext <| funext fun _ ↦ by
    dsimp [pointedCurrySymmEquiv]

/-- Compatibility of `pointedCurrySymmEquiv` with `Pointed.tensorHomEquiv` and `(β_ Y X)`. -/
theorem pointedCurrySymmEquiv_tensorHomEquiv (X Y Z : Pointed.{u}) (f : X ⊗ Y ⟶ Z) :
    pointedCurrySymmEquiv X Y Z (Pointed.tensorHomEquiv X Y Z f) =
      Pointed.tensorHomEquiv Y X Z ((β_ Y X).hom ≫ f) :=
  Pointed.Hom.ext <| funext fun x ↦ Pointed.Hom.ext <| funext fun y ↦ by
    rw [pointedCurrySymmEquiv_apply_apply, Pointed.tensorHomEquiv_apply_apply_apply,
      Pointed.tensorHomEquiv_apply_apply_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
      Pointed.braiding_hom_mk]

/-- Inverse compatibility of `pointedCurrySymmEquiv` with `(Pointed.tensorHomEquiv Y X Z).symm` and
`(β_ Y X)`. -/
theorem tensorHomEquiv_symm_pointedCurrySymmEquiv (X Y Z : Pointed.{u})
    (g : Y ⟶ (Pointed.ihom X).obj Z) :
    (Pointed.tensorHomEquiv Y X Z).symm (pointedCurrySymmEquiv X Y Z g) =
      (β_ Y X).hom ≫ (Pointed.tensorHomEquiv X Y Z).symm g :=
  Pointed.tensor_ext fun y x ↦ by
    rw [Pointed.tensorHomEquiv_symm_apply_mk, pointedCurrySymmEquiv_apply_apply,
      Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk,
      Pointed.tensorHomEquiv_symm_apply_mk]

/-- Compatibility of `pointedCurrySymmEquiv` with `pointedSmashHomEquivProdMaps` and
`pointedProdBilinearSwapEquiv`. -/
theorem pointedCurrySymmEquiv_eq_prodBilinear (X Y Z : Pointed.{u})
    (g : Y ⟶ (Pointed.ihom X).obj Z) :
    pointedSmashHomEquivProdMaps Y X Z
        ((Pointed.tensorHomEquiv Y X Z).symm (pointedCurrySymmEquiv X Y Z g)) =
      pointedProdBilinearSwapEquiv X Y Z
        (pointedSmashHomEquivProdMaps X Y Z ((Pointed.tensorHomEquiv X Y Z).symm g)) :=
  Subtype.ext <| funext fun ⟨y, x⟩ ↦ by
    rw [pointedSmashHomEquivProdMaps_apply_coe, pointedProdBilinearSwapEquiv_apply_coe,
      pointedSmashHomEquivProdMaps_apply_coe, Pointed.tensorHomEquiv_symm_apply_mk,
      pointedCurrySymmEquiv_apply_apply, Pointed.tensorHomEquiv_symm_apply_mk]

/-! ### Section 3: Enriched Evaluation, Coevaluation, Identity, Precomposition, and Composition -/

/-- Evaluating `MonoidalClosed.id X` at the basepoint `none` of `𝟙_ Pointed.{u}` returns the
basepoint of `(Pointed.ihom X).obj X`. -/
@[simp]
theorem pointedIhomId_apply_none (X : Pointed.{u}) :
    (MonoidalClosed.id X).toFun (none : Option PUnit.{u + 1}) =
      ((Pointed.ihom X).obj X).point :=
  (MonoidalClosed.id X).map_point

/-- Evaluating `MonoidalClosed.id X` at `some u₀` in `𝟙_ Pointed.{u}` yields `𝟙 X`. -/
@[simp]
theorem pointedIhomId_apply_some (X : Pointed.{u}) (u₀ : PUnit.{u + 1}) :
    (MonoidalClosed.id X).toFun (some u₀) = 𝟙 X := by
  ext x
  rw [MonoidalClosed.id_eq, Pointed.curry_apply_apply, Pointed.rightUnitor_hom_mk]
  rfl

/-- Pointwise evaluation of `(MonoidalClosed.id X).toFun (some u₀)` at `x : X`. -/
theorem pointedIhomId_apply_some_apply (X : Pointed.{u}) (u₀ : PUnit.{u + 1}) (x : X) :
    ((MonoidalClosed.id X).toFun (some u₀)).toFun x = x := by
  rw [pointedIhomId_apply_some]
  rfl

/-- Pointwise evaluation of `(MonoidalClosed.id X).toFun none` at `x : X`. -/
theorem pointedIhomId_apply_none_apply (X : Pointed.{u}) (x : X) :
    ((MonoidalClosed.id X).toFun (none : Option PUnit.{u + 1})).toFun x = X.point := by
  rw [pointedIhomId_apply_none]
  rfl

/-- Pointwise evaluation of `(MonoidalClosed.pre f).app Z` on `g : (ihom Y).obj Z`. -/
@[simp]
theorem pointedIhomPre_app_apply_apply {X Y : Pointed.{u}} (f : X ⟶ Y) (Z : Pointed.{u})
    (g : (ihom Y).obj Z) (x : X) :
    (((MonoidalClosed.pre f).app Z).toFun g).toFun x = g.toFun (f.toFun x) := by
  have h1 := Pointed.uncurry_mk ((MonoidalClosed.pre f).app Z) x g
  rw [← h1, MonoidalClosed.uncurry_pre, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.whiskerRight_mk, Pointed.ihom_ev_app_mk]

/-- `MonoidalClosed.pre f` acts on pointed maps by precomposition with `f`. -/
theorem pointedIhomPre_app_apply {X Y : Pointed.{u}} (f : X ⟶ Y) (Z : Pointed.{u})
    (g : (ihom Y).obj Z) :
    ((MonoidalClosed.pre f).app Z).toFun g = f ≫ g := by
  ext x
  exact pointedIhomPre_app_apply_apply f Z g x

/-- `(MonoidalClosed.pre f).app Z` preserves the internal-hom basepoint. -/
@[simp]
theorem pointedIhomPre_app_point {X Y : Pointed.{u}} (f : X ⟶ Y) (Z : Pointed.{u}) :
    ((MonoidalClosed.pre f).app Z).toFun ((Pointed.ihom Y).obj Z).point =
      ((Pointed.ihom X).obj Z).point :=
  ((MonoidalClosed.pre f).app Z).map_point

/-- Precomposing by `pointedZeroHom` yields `pointedZeroHom` on internal homs. -/
theorem pointedIhomPre_pointedZeroHom (X Y Z : Pointed.{u}) :
    (MonoidalClosed.pre (pointedZeroHom X Y)).app Z =
      pointedZeroHom ((Pointed.ihom Y).obj Z) ((Pointed.ihom X).obj Z) := by
  refine Pointed.Hom.ext <| funext fun g ↦ Pointed.Hom.ext <| funext fun x ↦ ?_
  have h1 := pointedIhomPre_app_apply_apply (pointedZeroHom X Y) Z g x
  have h2 : g.toFun ((pointedZeroHom X Y).toFun x) = Z.point := by
    rw [pointedZeroHom_apply]
    exact g.map_point
  exact h1.trans h2

/-- Pointwise evaluation of `MonoidalClosed.compTranspose X Y Z`. -/
@[simp]
theorem pointedIhomCompTranspose_mk (X Y Z : Pointed.{u}) (x : X)
    (f : (ihom X).obj Y) (g : (ihom Y).obj Z) :
    (MonoidalClosed.compTranspose X Y Z).toFun (Pointed.smash.mk x (Pointed.smash.mk f g)) =
      g.toFun (f.toFun x) := by
  rw [MonoidalClosed.compTranspose_eq, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.associator_inv_mk, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.whiskerRight_mk, Pointed.ihom_ev_app_mk, Pointed.ihom_ev_app_mk]

/-- Pointwise evaluation of `MonoidalClosed.comp X Y Z` on a smash pair `f ∧ g`. -/
@[simp]
theorem pointedIhomComp_mk_apply (X Y Z : Pointed.{u})
    (f : (ihom X).obj Y) (g : (ihom Y).obj Z) (x : X) :
    ((MonoidalClosed.comp X Y Z).toFun (Pointed.smash.mk f g)).toFun x =
      g.toFun (f.toFun x) := by
  rw [MonoidalClosed.comp_eq, Pointed.curry_apply_apply, pointedIhomCompTranspose_mk]

/-- `MonoidalClosed.comp X Y Z` sends `Pointed.smash.mk f g` to `f ≫ g`. -/
theorem pointedIhomComp_mk (X Y Z : Pointed.{u})
    (f : (ihom X).obj Y) (g : (ihom Y).obj Z) :
    (MonoidalClosed.comp X Y Z).toFun (Pointed.smash.mk f g) =
      CategoryStruct.comp (X := X) (Y := Y) (Z := Z) f g :=
  Pointed.Hom.ext <| funext fun x ↦ pointedIhomComp_mk_apply X Y Z f g x

/-- Left basepoint collapse for `MonoidalClosed.comp X Y Z`. -/
theorem pointedIhomComp_mk_point_left (X Y Z : Pointed.{u}) (g : (ihom Y).obj Z) :
    (MonoidalClosed.comp X Y Z).toFun
        (Pointed.smash.mk ((Pointed.ihom X).obj Y).point g) =
      ((Pointed.ihom X).obj Z).point := by
  ext x
  have h1 := pointedIhomComp_mk_apply X Y Z (((Pointed.ihom X).obj Y).point : (ihom X).obj Y) g x
  rw [h1]
  exact g.map_point

/-- Right basepoint collapse for `MonoidalClosed.comp X Y Z`. -/
theorem pointedIhomComp_mk_point_right (X Y Z : Pointed.{u}) (f : (ihom X).obj Y) :
    (MonoidalClosed.comp X Y Z).toFun
        (Pointed.smash.mk f ((Pointed.ihom Y).obj Z).point) =
      ((Pointed.ihom X).obj Z).point := by
  ext x
  have h1 := pointedIhomComp_mk_apply X Y Z f (((Pointed.ihom Y).obj Z).point : (ihom Y).obj Z) x
  rw [h1]
  rfl

/-- Basepoint evaluation of `(MonoidalClosed.comp X Y Z).toFun (Pointed.smash.mk f g)`. -/
theorem pointedIhomComp_mk_apply_point (X Y Z : Pointed.{u})
    (f : (ihom X).obj Y) (g : (ihom Y).obj Z) :
    ((MonoidalClosed.comp X Y Z).toFun (Pointed.smash.mk f g)).toFun X.point = Z.point := by
  rw [pointedIhomComp_mk_apply, f.map_point, g.map_point]

/-- Evaluating `MonoidalClosed.curry' f` at `none` gives the basepoint of
`(Pointed.ihom X).obj Y`. -/
@[simp]
theorem pointedCurry'_apply_none {X Y : Pointed.{u}} (f : X ⟶ Y) :
    (MonoidalClosed.curry' f).toFun (none : Option PUnit.{u + 1}) =
      ((Pointed.ihom X).obj Y).point :=
  (MonoidalClosed.curry' f).map_point

/-- Evaluating `MonoidalClosed.curry' f` at `some u₀` recovers `f`. -/
@[simp]
theorem pointedCurry'_apply_some {X Y : Pointed.{u}} (f : X ⟶ Y) (u₀ : PUnit.{u + 1}) :
    (MonoidalClosed.curry' f).toFun (some u₀) = f := by
  ext x
  change ((MonoidalClosed.curry ((ρ_ X).hom ≫ f)).toFun (some u₀)).toFun x = f.toFun x
  rw [Pointed.curry_apply_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.rightUnitor_hom_mk]
  rfl

/-- Pointwise evaluation of `MonoidalClosed.uncurry' g` at `x : X`. -/
@[simp]
theorem pointedUncurry'_apply {X Y : Pointed.{u}}
    (g : 𝟙_ Pointed.{u} ⟶ (ihom X).obj Y) (x : X) :
    (MonoidalClosed.uncurry' g).toFun x = (g.toFun (some PUnit.unit)).toFun x := by
  change ((ρ_ X).inv ≫ MonoidalClosed.uncurry g).toFun x = _
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.rightUnitor_inv_apply]
  exact Pointed.uncurry_mk g x (some PUnit.unit)

/-- `MonoidalClosed.uncurry' g` equals `g.toFun (some PUnit.unit)`. -/
theorem pointedUncurry'_eq {X Y : Pointed.{u}}
    (g : 𝟙_ Pointed.{u} ⟶ (ihom X).obj Y) :
    MonoidalClosed.uncurry' g = g.toFun (some PUnit.unit) :=
  Pointed.Hom.ext <| funext fun x ↦ pointedUncurry'_apply g x

/-- `MonoidalClosed.curry'` sends `pointedZeroHom` to `pointedZeroHom`. -/
@[simp]
theorem pointedCurry'_pointedZeroHom (X Y : Pointed.{u}) :
    MonoidalClosed.curry' (pointedZeroHom X Y) =
      pointedZeroHom (𝟙_ Pointed.{u}) ((Pointed.ihom X).obj Y) := by
  refine Pointed.Hom.ext <| funext fun o ↦ ?_
  cases o with
  | none => exact pointedCurry'_apply_none (pointedZeroHom X Y)
  | some u₀ => exact pointedCurry'_apply_some (pointedZeroHom X Y) u₀

/-- `MonoidalClosed.uncurry'` sends `pointedZeroHom` to `pointedZeroHom`. -/
@[simp]
theorem pointedUncurry'_pointedZeroHom (X Y : Pointed.{u}) :
    MonoidalClosed.uncurry' (pointedZeroHom (𝟙_ Pointed.{u}) ((Pointed.ihom X).obj Y)) =
      pointedZeroHom X Y := by
  ext x
  have h1 := pointedUncurry'_apply (pointedZeroHom (𝟙_ Pointed.{u}) ((ihom X).obj Y)) x
  exact h1.trans (by
    rw [pointedZeroHom_apply]
    exact (pointedIhom_obj_point_apply X Y x).trans (pointedZeroHom_apply X Y x).symm)

/-- Categorical associativity of internal composition `MonoidalClosed.comp` in `Pointed`. -/
theorem pointedIhomComp_assoc (W X Y Z : Pointed.{u}) :
    (α_ ((Pointed.ihom W).obj X) ((Pointed.ihom X).obj Y) ((Pointed.ihom Y).obj Z)).inv ≫
        MonoidalClosed.comp W X Y ▷ ((Pointed.ihom Y).obj Z) ≫
          MonoidalClosed.comp W Y Z =
      ((Pointed.ihom W).obj X) ◁ MonoidalClosed.comp X Y Z ≫
        MonoidalClosed.comp W X Z :=
  MonoidalClosed.assoc W X Y Z

/-- Pointwise associativity of `MonoidalClosed.comp` on smash triples. -/
theorem pointedIhomComp_assoc_mk (W X Y Z : Pointed.{u})
    (f : (ihom W).obj X) (g : (ihom X).obj Y) (h : (ihom Y).obj Z) :
    (MonoidalClosed.comp W Y Z).toFun
        (Pointed.smash.mk ((MonoidalClosed.comp W X Y).toFun (Pointed.smash.mk f g)) h) =
      (MonoidalClosed.comp W X Z).toFun
        (Pointed.smash.mk f ((MonoidalClosed.comp X Y Z).toFun (Pointed.smash.mk g h))) := by
  ext w
  rw [pointedIhomComp_mk_apply, pointedIhomComp_mk_apply, pointedIhomComp_mk_apply,
    pointedIhomComp_mk_apply]

/-- Categorical left unit law for `MonoidalClosed.id` and `MonoidalClosed.comp` in `Pointed`. -/
theorem pointedIhomComp_id_left (X Y : Pointed.{u}) :
    (λ_ ((Pointed.ihom X).obj Y)).inv ≫
        MonoidalClosed.id X ▷ ((Pointed.ihom X).obj Y) ≫
          MonoidalClosed.comp X X Y =
      𝟙 ((Pointed.ihom X).obj Y) :=
  MonoidalClosed.id_comp X Y

/-- Categorical right unit law for `MonoidalClosed.id` and `MonoidalClosed.comp` in `Pointed`. -/
theorem pointedIhomComp_id_right (X Y : Pointed.{u}) :
    (ρ_ ((Pointed.ihom X).obj Y)).inv ≫
        ((Pointed.ihom X).obj Y) ◁ MonoidalClosed.id Y ≫
          MonoidalClosed.comp X Y Y =
      𝟙 ((Pointed.ihom X).obj Y) :=
  MonoidalClosed.comp_id X Y

/-- Pointwise left unit law for `MonoidalClosed.comp` with `MonoidalClosed.id`. -/
theorem pointedIhomComp_id_left_mk (X Y : Pointed.{u}) (f : (ihom X).obj Y) :
    (MonoidalClosed.comp X X Y).toFun
        (Pointed.smash.mk ((MonoidalClosed.id X).toFun (some PUnit.unit)) f) = f := by
  ext x
  rw [pointedIhomComp_mk_apply, pointedIhomId_apply_some, Pointed.Hom.id_toFun', id_eq]

/-- Pointwise right unit law for `MonoidalClosed.comp` with `MonoidalClosed.id`. -/
theorem pointedIhomComp_id_right_mk (X Y : Pointed.{u}) (f : (ihom X).obj Y) :
    (MonoidalClosed.comp X Y Y).toFun
        (Pointed.smash.mk f ((MonoidalClosed.id Y).toFun (some PUnit.unit))) = f := by
  ext x
  rw [pointedIhomComp_mk_apply, pointedIhomId_apply_some, Pointed.Hom.id_toFun', id_eq]

section EnrichedCompat

open scoped MonoidalClosed

/-- The enriched identity `eId Pointed.{u} X` coincides with `MonoidalClosed.id X`. -/
theorem pointedEnriched_eId_eq (X : Pointed.{u}) :
    eId Pointed.{u} X = MonoidalClosed.id X :=
  MonoidalClosed.enrichedCategorySelf_id X

/-- The enriched composition `eComp Pointed.{u} X Y Z` coincides with
`MonoidalClosed.comp X Y Z`. -/
theorem pointedEnriched_eComp_eq (X Y Z : Pointed.{u}) :
    eComp Pointed.{u} X Y Z = MonoidalClosed.comp X Y Z :=
  MonoidalClosed.enrichedCategorySelf_comp X Y Z

/-- Pointwise formula for enriched composition `eComp` on `Pointed`. -/
theorem pointedEnriched_eComp_mk_apply (X Y Z : Pointed.{u})
    (f : (ihom X).obj Y) (g : (ihom Y).obj Z) (x : X) :
    ((eComp Pointed.{u} X Y Z).toFun (Pointed.smash.mk f g)).toFun x = g.toFun (f.toFun x) := by
  rw [pointedEnriched_eComp_eq]
  exact pointedIhomComp_mk_apply X Y Z f g x

/-- Left enriched hom whiskering coincides with `(Pointed.ihom X).map`. -/
theorem pointedEnriched_eHomWhiskerLeft_eq (X : Pointed.{u}) {Y₁ Y₂ : Pointed.{u}}
    (g : Y₁ ⟶ Y₂) :
    eHomWhiskerLeft Pointed.{u} X g = (Pointed.ihom X).map g :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft Pointed.{u} X g).trans
    (Pointed.ihom_map_def g)

/-- Right enriched hom whiskering coincides with `(MonoidalClosed.pre f).app Y`. -/
theorem pointedEnriched_eHomWhiskerRight_eq {X₁ X₂ : Pointed.{u}} (f : X₁ ⟶ X₂)
    (Y : Pointed.{u}) :
    eHomWhiskerRight Pointed.{u} f Y = (MonoidalClosed.pre f).app Y :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight Pointed.{u} f Y

/-- `eHomEquiv Pointed.{u}` coincides with `MonoidalClosed.curry'`. -/
theorem pointedEnriched_eHomEquiv_eq {X Y : Pointed.{u}} (f : X ⟶ Y) :
    eHomEquiv Pointed.{u} f = MonoidalClosed.curry' f :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv Pointed.{u} f

/-- `(eHomEquiv Pointed.{u}).symm` coincides with `MonoidalClosed.uncurry'`. -/
theorem pointedEnriched_eHomEquiv_symm_eq {X Y : Pointed.{u}}
    (g : 𝟙_ Pointed.{u} ⟶ (Pointed.ihom X).obj Y) :
    (eHomEquiv Pointed.{u}).symm g = MonoidalClosed.uncurry' g :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv_symm Pointed.{u} g

/-- Compatibility of `eHomEquiv` with composition via `MonoidalClosed.comp` and
`MonoidalClosed.curry'`. -/
theorem pointedEnriched_eHomEquiv_comp {X Y Z : Pointed.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (λ_ (𝟙_ Pointed.{u})).inv ≫
        (MonoidalClosed.curry' f ⊗ₘ MonoidalClosed.curry' g) ≫
          MonoidalClosed.comp X Y Z =
      eHomEquiv Pointed.{u} (f ≫ g) := by
  rw [pointedEnriched_eHomEquiv_eq, ← MonoidalClosed.curry'_comp]

end EnrichedCompat

/-! ### Section 4: Iterated Exponential and Unit Exponential Laws -/

/-- Right-outer exponential isomorphism
`(Pointed.ihom (X ⊗ Y)).obj Z ≅ (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z)`
agreeing with `MonoidalClosed.ihomCurryIso X Y Z`. -/
def pointedIhomExpRightIso (X Y Z : Pointed.{u}) :
    (Pointed.ihom (X ⊗ Y)).obj Z ≅ (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z) where
  hom :=
    { toFun f := Pointed.tensorHomEquiv X Y Z f
      map_point := tensorHomEquiv_pointedZeroHom X Y Z }
  inv :=
    { toFun g := (Pointed.tensorHomEquiv X Y Z).symm g
      map_point := tensorHomEquiv_symm_pointedZeroHom X Y Z }
  hom_inv_id := Pointed.Hom.ext <| funext fun f ↦ Pointed.tensor_ext fun x y ↦ by
    rw [Pointed.Hom.comp_toFun', Function.comp_apply]
    exact (Pointed.tensorHomEquiv_symm_apply_mk (Pointed.tensorHomEquiv X Y Z f) x y).trans
      (Pointed.tensorHomEquiv_apply_apply_apply f y x)
  inv_hom_id := Pointed.Hom.ext <| funext fun g ↦ Pointed.Hom.ext <| funext fun y ↦
    Pointed.Hom.ext <| funext fun x ↦ by
      rw [Pointed.Hom.comp_toFun', Function.comp_apply]
      exact (Pointed.tensorHomEquiv_apply_apply_apply
        ((Pointed.tensorHomEquiv X Y Z).symm g) y x).trans
        (Pointed.tensorHomEquiv_symm_apply_mk g x y)

/-- Pointwise evaluation of `(pointedIhomExpRightIso X Y Z).hom`. -/
@[simp]
theorem pointedIhomExpRightIso_hom_apply_apply_apply (X Y Z : Pointed.{u})
    (f : (Pointed.ihom (X ⊗ Y)).obj Z) (y : Y) (x : X) :
    (((pointedIhomExpRightIso X Y Z).hom.toFun f).toFun y).toFun x =
      f.toFun (Pointed.smash.mk x y) := by
  dsimp [pointedIhomExpRightIso]
  exact Pointed.tensorHomEquiv_apply_apply_apply f y x

/-- Pointwise evaluation of `(pointedIhomExpRightIso X Y Z).inv` on a smash pair. -/
@[simp]
theorem pointedIhomExpRightIso_inv_apply_mk (X Y Z : Pointed.{u})
    (g : (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z)) (x : X) (y : Y) :
    ((pointedIhomExpRightIso X Y Z).inv.toFun g).toFun (Pointed.smash.mk x y) =
      (g.toFun y).toFun x := by
  dsimp [pointedIhomExpRightIso]
  exact Pointed.tensorHomEquiv_symm_apply_mk g x y

/-- `pointedIhomExpRightIso` coincides with `MonoidalClosed.ihomCurryIso`. -/
theorem pointedIhomExpRightIso_eq_ihomCurryIso (X Y Z : Pointed.{u}) :
    pointedIhomExpRightIso X Y Z = MonoidalClosed.ihomCurryIso X Y Z := by
  refine Iso.ext <| Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun y ↦
    Pointed.Hom.ext <| funext fun x ↦ ?_
  let f' : (ihom (X ⊗ Y)).obj Z := f
  have h1 : (((MonoidalClosed.ihomCurryIso X Y Z).hom.toFun f').toFun y).toFun x =
      (MonoidalClosed.uncurry (MonoidalClosed.uncurry (MonoidalClosed.ihomCurry X Y Z))).toFun
        (Pointed.smash.mk x (Pointed.smash.mk y f')) := by
    have hu₁ := congrFun (congrArg Pointed.Hom.toFun
      (Pointed.uncurry_mk (MonoidalClosed.ihomCurry X Y Z) y f')) x
    have hu₂ := Pointed.uncurry_mk (MonoidalClosed.uncurry (MonoidalClosed.ihomCurry X Y Z)) x
      (Pointed.smash.mk y f')
    exact hu₁.symm.trans hu₂.symm
  have h2 : (MonoidalClosed.uncurry (MonoidalClosed.uncurry (MonoidalClosed.ihomCurry X Y Z))).toFun
      (Pointed.smash.mk x (Pointed.smash.mk y f')) = f'.toFun (Pointed.smash.mk x y) := by
    rw [MonoidalClosed.uncurry_uncurry_ihomCurry, Pointed.Hom.comp_toFun',
      Function.comp_apply, Pointed.associator_inv_mk, Pointed.ihom_ev_app_mk]
  exact (pointedIhomExpRightIso_hom_apply_apply_apply X Y Z f y x).trans (h1.trans h2).symm

/-- Naturality of `pointedIhomExpRightIso` in `Z`. -/
theorem pointedIhomExpRightIso_hom_natural_right (X Y : Pointed.{u})
    {Z Z' : Pointed.{u}} (h : Z ⟶ Z') :
    (Pointed.ihom (X ⊗ Y)).map h ≫ (pointedIhomExpRightIso X Y Z').hom =
      (pointedIhomExpRightIso X Y Z).hom ≫
        (Pointed.ihom Y).map ((Pointed.ihom X).map h) :=
  Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun y ↦
    Pointed.Hom.ext <| funext fun x ↦ by simp

/-- Argument-swap isomorphism on iterated internal homs:
`(Pointed.ihom X).obj ((Pointed.ihom Y).obj Z) ≅ (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z)`.
-/
def pointedIhomSwapIso (X Y Z : Pointed.{u}) :
    (Pointed.ihom X).obj ((Pointed.ihom Y).obj Z) ≅
      (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z) where
  hom :=
    { toFun g := pointedCurrySymmEquiv Y X Z g
      map_point := Pointed.Hom.ext <| funext fun y ↦ Pointed.Hom.ext <| funext fun x ↦
        (pointedCurrySymmEquiv_apply_apply Y X Z ((Pointed.ihom X).obj
          ((Pointed.ihom Y).obj Z)).point y x).trans rfl }
  inv :=
    { toFun h := pointedCurrySymmEquiv X Y Z h
      map_point := Pointed.Hom.ext <| funext fun x ↦ Pointed.Hom.ext <| funext fun y ↦
        (pointedCurrySymmEquiv_apply_apply X Y Z ((Pointed.ihom Y).obj
          ((Pointed.ihom X).obj Z)).point x y).trans rfl }
  hom_inv_id := Pointed.Hom.ext <| funext fun g ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y ↦ by
      rw [Pointed.Hom.comp_toFun', Function.comp_apply]
      exact (pointedCurrySymmEquiv_apply_apply X Y Z (pointedCurrySymmEquiv Y X Z g) x y).trans
        (pointedCurrySymmEquiv_apply_apply Y X Z g y x)
  inv_hom_id := Pointed.Hom.ext <| funext fun h ↦ Pointed.Hom.ext <| funext fun y ↦
    Pointed.Hom.ext <| funext fun x ↦ by
      rw [Pointed.Hom.comp_toFun', Function.comp_apply]
      exact (pointedCurrySymmEquiv_apply_apply Y X Z (pointedCurrySymmEquiv X Y Z h) y x).trans
        (pointedCurrySymmEquiv_apply_apply X Y Z h x y)

/-- Pointwise evaluation of `(pointedIhomSwapIso X Y Z).hom`. -/
@[simp]
theorem pointedIhomSwapIso_hom_apply_apply_apply (X Y Z : Pointed.{u})
    (g : (Pointed.ihom X).obj ((Pointed.ihom Y).obj Z)) (y : Y) (x : X) :
    (((pointedIhomSwapIso X Y Z).hom.toFun g).toFun y).toFun x = (g.toFun x).toFun y := by
  dsimp [pointedIhomSwapIso]
  exact pointedCurrySymmEquiv_apply_apply Y X Z g y x

/-- Pointwise evaluation of `(pointedIhomSwapIso X Y Z).inv`. -/
@[simp]
theorem pointedIhomSwapIso_inv_apply_apply_apply (X Y Z : Pointed.{u})
    (h : (Pointed.ihom Y).obj ((Pointed.ihom X).obj Z)) (x : X) (y : Y) :
    (((pointedIhomSwapIso X Y Z).inv.toFun h).toFun x).toFun y = (h.toFun y).toFun x := by
  dsimp [pointedIhomSwapIso]
  exact pointedCurrySymmEquiv_apply_apply X Y Z h x y

/-- Symmetry of `pointedIhomSwapIso`: `(pointedIhomSwapIso X Y Z).symm = pointedIhomSwapIso Y X Z`.
-/
theorem pointedIhomSwapIso_symm (X Y Z : Pointed.{u}) :
    (pointedIhomSwapIso X Y Z).symm = pointedIhomSwapIso Y X Z := by
  dsimp [pointedIhomSwapIso, Iso.symm]

/-- `pointedIhomSwapIso` is involutive under isomorphism composition. -/
theorem pointedIhomSwapIso_trans_self (X Y Z : Pointed.{u}) :
    pointedIhomSwapIso X Y Z ≪≫ pointedIhomSwapIso Y X Z = Iso.refl _ :=
  Iso.self_symm_id (pointedIhomSwapIso X Y Z)

/-- Naturality of `pointedIhomSwapIso` in `Z`. -/
theorem pointedIhomSwapIso_hom_natural_right (X Y : Pointed.{u})
    {Z Z' : Pointed.{u}} (h : Z ⟶ Z') :
    (Pointed.ihom X).map ((Pointed.ihom Y).map h) ≫ (pointedIhomSwapIso X Y Z').hom =
      (pointedIhomSwapIso X Y Z).hom ≫ (Pointed.ihom Y).map ((Pointed.ihom X).map h) :=
  Pointed.Hom.ext <| funext fun g ↦ Pointed.Hom.ext <| funext fun y ↦
    Pointed.Hom.ext <| funext fun x ↦ by simp

/-- Associative internal-hom currying isomorphism
`(Pointed.ihom (X ⊗ Y)).obj Z ≅ (Pointed.ihom X).obj ((Pointed.ihom Y).obj Z)`
keeping `X` on the outside and `Y` on the inside. -/
def pointedIhomSmashAssocExponentialIso (X Y Z : Pointed.{u}) :
    (Pointed.ihom (X ⊗ Y)).obj Z ≅ (Pointed.ihom X).obj ((Pointed.ihom Y).obj Z) where
  hom := (pointedIhomExpRightIso X Y Z).hom ≫ (pointedIhomSwapIso Y X Z).hom
  inv := (pointedIhomSwapIso Y X Z).inv ≫ (pointedIhomExpRightIso X Y Z).inv
  hom_inv_id := Pointed.Hom.ext <| funext fun f ↦ Pointed.tensor_ext fun x y ↦ by
    change ((pointedIhomExpRightIso X Y Z).inv.toFun
      ((pointedIhomSwapIso Y X Z).inv.toFun
        ((pointedIhomSwapIso Y X Z).hom.toFun
          ((pointedIhomExpRightIso X Y Z).hom.toFun f)))).toFun (Pointed.smash.mk x y) =
      f.toFun (Pointed.smash.mk x y)
    simp
  inv_hom_id := Pointed.Hom.ext <| funext fun g ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y ↦ by
      change (((pointedIhomSwapIso Y X Z).hom.toFun
        ((pointedIhomExpRightIso X Y Z).hom.toFun
          ((pointedIhomExpRightIso X Y Z).inv.toFun
            ((pointedIhomSwapIso Y X Z).inv.toFun g)))).toFun x).toFun y =
        (g.toFun x).toFun y
      simp

/-- Pointwise `.hom` evaluation for `pointedIhomSmashAssocExponentialIso`. -/
@[simp]
theorem pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply (X Y Z : Pointed.{u})
    (f : (Pointed.ihom (X ⊗ Y)).obj Z) (x : X) (y : Y) :
    (((pointedIhomSmashAssocExponentialIso X Y Z).hom.toFun f).toFun x).toFun y =
      f.toFun (Pointed.smash.mk x y) := by
  dsimp [pointedIhomSmashAssocExponentialIso]
  exact (pointedIhomSwapIso_hom_apply_apply_apply Y X Z
    ((pointedIhomExpRightIso X Y Z).hom.toFun f) x y).trans
    (pointedIhomExpRightIso_hom_apply_apply_apply X Y Z f y x)

/-- Pointwise `.inv` evaluation for `pointedIhomSmashAssocExponentialIso` on a smash pair. -/
@[simp]
theorem pointedIhom_smashAssoc_exponentialIso_inv_apply_mk (X Y Z : Pointed.{u})
    (g : (Pointed.ihom X).obj ((Pointed.ihom Y).obj Z)) (x : X) (y : Y) :
    ((pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun g).toFun (Pointed.smash.mk x y) =
      (g.toFun x).toFun y := by
  dsimp [pointedIhomSmashAssocExponentialIso]
  exact (pointedIhomExpRightIso_inv_apply_mk X Y Z
    ((pointedIhomSwapIso Y X Z).inv.toFun g) x y).trans
    (pointedIhomSwapIso_inv_apply_apply_apply Y X Z g y x)

/-- Basepoint preservation for `(pointedIhomSmashAssocExponentialIso X Y Z).hom`. -/
theorem pointedIhom_smashAssoc_exponentialIso_hom_point (X Y Z : Pointed.{u}) :
    (pointedIhomSmashAssocExponentialIso X Y Z).hom.toFun
        ((Pointed.ihom (X ⊗ Y)).obj Z).point =
      ((Pointed.ihom X).obj ((Pointed.ihom Y).obj Z)).point :=
  (pointedIhomSmashAssocExponentialIso X Y Z).hom.map_point

/-- Basepoint preservation for `(pointedIhomSmashAssocExponentialIso X Y Z).inv`. -/
theorem pointedIhom_smashAssoc_exponentialIso_inv_point (X Y Z : Pointed.{u}) :
    (pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun
        ((Pointed.ihom X).obj ((Pointed.ihom Y).obj Z)).point =
      ((Pointed.ihom (X ⊗ Y)).obj Z).point :=
  (pointedIhomSmashAssocExponentialIso X Y Z).inv.map_point

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `Z` (forward direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_natural_right (X Y : Pointed.{u})
    {Z Z' : Pointed.{u}} (h : Z ⟶ Z') :
    (Pointed.ihom (X ⊗ Y)).map h ≫ (pointedIhomSmashAssocExponentialIso X Y Z').hom =
      (pointedIhomSmashAssocExponentialIso X Y Z).hom ≫
        (Pointed.ihom X).map ((Pointed.ihom Y).map h) :=
  Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y ↦ by simp

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `Z` (inverse direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_inv_natural_right (X Y : Pointed.{u})
    {Z Z' : Pointed.{u}} (h : Z ⟶ Z') :
    (Pointed.ihom X).map ((Pointed.ihom Y).map h) ≫
        (pointedIhomSmashAssocExponentialIso X Y Z').inv =
      (pointedIhomSmashAssocExponentialIso X Y Z).inv ≫ (Pointed.ihom (X ⊗ Y)).map h :=
  Pointed.Hom.ext <| funext fun g ↦ Pointed.tensor_ext fun x y ↦ by simp

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `X` (forward direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_natural_left {X' X : Pointed.{u}}
    (f : X' ⟶ X) (Y Z : Pointed.{u}) :
    (MonoidalClosed.pre (f ▷ Y)).app Z ≫ (pointedIhomSmashAssocExponentialIso X' Y Z).hom =
      (pointedIhomSmashAssocExponentialIso X Y Z).hom ≫
        (MonoidalClosed.pre f).app ((Pointed.ihom Y).obj Z) := by
  refine Pointed.Hom.ext <| funext fun φ ↦ Pointed.Hom.ext <| funext fun x' ↦
    Pointed.Hom.ext <| funext fun y ↦ ?_
  have hL := (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X' Y Z
    (((MonoidalClosed.pre (f ▷ Y)).app Z).toFun φ) x' y).trans
    ((pointedIhomPre_app_apply_apply (f ▷ Y) Z φ (Pointed.smash.mk x' y)).trans
      (congrArg φ.toFun (Pointed.whiskerRight_mk f x' y)))
  have hR := (congrFun (congrArg Pointed.Hom.toFun (pointedIhomPre_app_apply_apply f
    ((Pointed.ihom Y).obj Z) ((pointedIhomSmashAssocExponentialIso X Y Z).hom.toFun φ) x'))
    y).trans (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X Y Z φ
      (f.toFun x') y)
  exact hL.trans hR.symm

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `X` (inverse direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_inv_natural_left {X' X : Pointed.{u}}
    (f : X' ⟶ X) (Y Z : Pointed.{u}) :
    (MonoidalClosed.pre f).app ((Pointed.ihom Y).obj Z) ≫
        (pointedIhomSmashAssocExponentialIso X' Y Z).inv =
      (pointedIhomSmashAssocExponentialIso X Y Z).inv ≫
        (MonoidalClosed.pre (f ▷ Y)).app Z := by
  refine Pointed.Hom.ext <| funext fun ψ ↦ Pointed.tensor_ext fun x' y ↦ ?_
  have hL := (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X' Y Z
    (((MonoidalClosed.pre f).app ((Pointed.ihom Y).obj Z)).toFun ψ) x' y).trans
    (congrFun (congrArg Pointed.Hom.toFun (pointedIhomPre_app_apply_apply f
      ((Pointed.ihom Y).obj Z) ψ x')) y)
  have hR := (pointedIhomPre_app_apply_apply (f ▷ Y) Z
    ((pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun ψ) (Pointed.smash.mk x' y)).trans
    ((congrArg ((pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun ψ).toFun
      (Pointed.whiskerRight_mk f x' y)).trans
      (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X Y Z ψ (f.toFun x') y))
  exact hL.trans hR.symm

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `Y` (forward direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_natural_middle (X : Pointed.{u})
    {Y' Y : Pointed.{u}} (g : Y' ⟶ Y) (Z : Pointed.{u}) :
    (MonoidalClosed.pre (X ◁ g)).app Z ≫ (pointedIhomSmashAssocExponentialIso X Y' Z).hom =
      (pointedIhomSmashAssocExponentialIso X Y Z).hom ≫
        (Pointed.ihom X).map ((MonoidalClosed.pre g).app Z) := by
  refine Pointed.Hom.ext <| funext fun φ ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y' ↦ ?_
  have hL := (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X Y' Z
    (((MonoidalClosed.pre (X ◁ g)).app Z).toFun φ) x y').trans
    ((pointedIhomPre_app_apply_apply (X ◁ g) Z φ (Pointed.smash.mk x y')).trans
      (congrArg φ.toFun (Pointed.whiskerLeft_mk g x y')))
  have hR := (pointedIhomPre_app_apply_apply g Z
    (((pointedIhomSmashAssocExponentialIso X Y Z).hom.toFun φ).toFun x) y').trans
    (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X Y Z φ x (g.toFun y'))
  exact hL.trans hR.symm

/-- Naturality of `pointedIhomSmashAssocExponentialIso` in `Y` (inverse direction). -/
theorem pointedIhom_smashAssoc_exponentialIso_inv_natural_middle (X : Pointed.{u})
    {Y' Y : Pointed.{u}} (g : Y' ⟶ Y) (Z : Pointed.{u}) :
    (Pointed.ihom X).map ((MonoidalClosed.pre g).app Z) ≫
        (pointedIhomSmashAssocExponentialIso X Y' Z).inv =
      (pointedIhomSmashAssocExponentialIso X Y Z).inv ≫
        (MonoidalClosed.pre (X ◁ g)).app Z := by
  refine Pointed.Hom.ext <| funext fun ψ ↦ Pointed.tensor_ext fun x y' ↦ ?_
  have hL := (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X Y' Z
    (((Pointed.ihom X).map ((MonoidalClosed.pre g).app Z)).toFun ψ) x y').trans
    (pointedIhomPre_app_apply_apply g Z (ψ.toFun x) y')
  have hR := (pointedIhomPre_app_apply_apply (X ◁ g) Z
    ((pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun ψ) (Pointed.smash.mk x y')).trans
    ((congrArg ((pointedIhomSmashAssocExponentialIso X Y Z).inv.toFun ψ).toFun
      (Pointed.whiskerLeft_mk g x y')).trans
      (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X Y Z ψ x (g.toFun y')))
  exact hL.trans hR.symm

/-- Compatibility of `pointedIhomSmashAssocExponentialIso` with `MonoidalClosed.ihomCurryIso`
via `pointedIhomSwapIso`. -/
theorem pointedIhom_smashAssoc_exponentialIso_eq_ihomCurryIso_trans_swapIso
    (X Y Z : Pointed.{u}) :
    pointedIhomSmashAssocExponentialIso X Y Z =
      MonoidalClosed.ihomCurryIso X Y Z ≪≫ pointedIhomSwapIso Y X Z := by
  have heq : (pointedIhomExpRightIso X Y Z).hom = (MonoidalClosed.ihomCurryIso X Y Z).hom :=
    congrArg Iso.hom (pointedIhomExpRightIso_eq_ihomCurryIso X Y Z)
  apply Iso.ext
  dsimp [pointedIhomSmashAssocExponentialIso]
  rw [heq]
  rfl

/-- Compatibility of `pointedIhomSmashAssocExponentialIso` with `MonoidalClosed.ihomCurryIso`
and the smash braiding `(β_ Y X)`. -/
theorem pointedIhom_smashAssoc_exponentialIso_hom_eq_pre_braiding_ihomCurryIso
    (X Y Z : Pointed.{u}) :
    (pointedIhomSmashAssocExponentialIso X Y Z).hom =
      (MonoidalClosed.pre (β_ Y X).hom).app Z ≫ (MonoidalClosed.ihomCurryIso Y X Z).hom := by
  have heq : (pointedIhomExpRightIso Y X Z).hom = (MonoidalClosed.ihomCurryIso Y X Z).hom :=
    congrArg Iso.hom (pointedIhomExpRightIso_eq_ihomCurryIso Y X Z)
  refine Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y ↦ ?_
  have hL := pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X Y Z f x y
  have h0 : ((MonoidalClosed.pre (β_ Y X).hom).app Z ≫
      (MonoidalClosed.ihomCurryIso Y X Z).hom).toFun f =
      (pointedIhomExpRightIso Y X Z).hom.toFun
        (((MonoidalClosed.pre (β_ Y X).hom).app Z).toFun f) :=
    congrFun (congrArg Pointed.Hom.toFun heq.symm)
      (((MonoidalClosed.pre (β_ Y X).hom).app Z).toFun f)
  have h1 := congrFun (congrArg Pointed.Hom.toFun (congrFun (congrArg Pointed.Hom.toFun h0) x)) y
  have h2 := pointedIhomExpRightIso_hom_apply_apply_apply Y X Z
    (((MonoidalClosed.pre (β_ Y X).hom).app Z).toFun f) x y
  have h3 := pointedIhomPre_app_apply_apply (β_ Y X).hom Z f (Pointed.smash.mk y x)
  have h4 := congrArg f.toFun (Pointed.braiding_hom_mk y x)
  exact hL.trans (h1.trans (h2.trans (h3.trans h4))).symm

/-- Associative exponential law `[X ∧ Y, Z]_* ≅ [X, [Y, Z]_*]_*` realized by
`pointedIhomSmashAssocExponentialIso`: compatibility with `MonoidalClosed.ihomCurryIso`,
`pointedIhomSwapIso`, and the smash braiding `(β_ Y X)`. -/
theorem pointedIhom_smashAssoc_exponentialIso (X Y Z : Pointed.{u}) :
    pointedIhomSmashAssocExponentialIso X Y Z =
        MonoidalClosed.ihomCurryIso X Y Z ≪≫ pointedIhomSwapIso Y X Z ∧
      (pointedIhomSmashAssocExponentialIso X Y Z).hom =
        (MonoidalClosed.pre (β_ Y X).hom).app Z ≫ (MonoidalClosed.ihomCurryIso Y X Z).hom :=
  ⟨pointedIhom_smashAssoc_exponentialIso_eq_ihomCurryIso_trans_swapIso X Y Z,
    pointedIhom_smashAssoc_exponentialIso_hom_eq_pre_braiding_ihomCurryIso X Y Z⟩

/-- Associativity coherence for `pointedIhomSmashAssocExponentialIso` comparing `(X ⊗ Y) ⊗ Z`
with `X ⊗ (Y ⊗ Z)` (forward morphisms). -/
theorem pointedIhom_smashAssoc_pentagon_hom (X Y Z W : Pointed.{u}) :
    (pointedIhomSmashAssocExponentialIso (X ⊗ Y) Z W).hom ≫
        (pointedIhomSmashAssocExponentialIso X Y ((Pointed.ihom Z).obj W)).hom =
      (MonoidalClosed.pre (α_ X Y Z).inv).app W ≫
        (pointedIhomSmashAssocExponentialIso X (Y ⊗ Z) W).hom ≫
          (Pointed.ihom X).map (pointedIhomSmashAssocExponentialIso Y Z W).hom := by
  refine Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun x ↦
    Pointed.Hom.ext <| funext fun y ↦ Pointed.Hom.ext <| funext fun z ↦ ?_
  have hL0 := congrFun (congrArg Pointed.Hom.toFun
    (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X Y ((Pointed.ihom Z).obj W)
      ((pointedIhomSmashAssocExponentialIso (X ⊗ Y) Z W).hom.toFun f) x y)) z
  have hL := hL0.trans (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply (X ⊗ Y) Z W f
    (Pointed.smash.mk x y) z)
  have hR := (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply Y Z W
    (((pointedIhomSmashAssocExponentialIso X (Y ⊗ Z) W).hom.toFun
      (((MonoidalClosed.pre (α_ X Y Z).inv).app W).toFun f)).toFun x) y z).trans
    ((pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply X (Y ⊗ Z) W
      (((MonoidalClosed.pre (α_ X Y Z).inv).app W).toFun f) x (Pointed.smash.mk y z)).trans
      ((pointedIhomPre_app_apply_apply (α_ X Y Z).inv W f
        (Pointed.smash.mk x (Pointed.smash.mk y z))).trans
        (congrArg f.toFun (Pointed.associator_inv_mk x y z))))
  exact hL.trans hR.symm

/-- Associativity coherence for `pointedIhomSmashAssocExponentialIso` comparing `(X ⊗ Y) ⊗ Z`
with `X ⊗ (Y ⊗ Z)` (inverse morphisms). -/
theorem pointedIhom_smashAssoc_pentagon_inv (X Y Z W : Pointed.{u}) :
    (pointedIhomSmashAssocExponentialIso X Y ((Pointed.ihom Z).obj W)).inv ≫
        (pointedIhomSmashAssocExponentialIso (X ⊗ Y) Z W).inv =
      (Pointed.ihom X).map (pointedIhomSmashAssocExponentialIso Y Z W).inv ≫
        (pointedIhomSmashAssocExponentialIso X (Y ⊗ Z) W).inv ≫
          (MonoidalClosed.pre (α_ X Y Z).hom).app W := by
  refine Pointed.Hom.ext <| funext fun g ↦ Pointed.tensor_ext₃' fun x y z ↦ ?_
  have hL1 := congrFun (congrArg Pointed.Hom.toFun
    (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X Y ((Pointed.ihom Z).obj W) g x y)) z
  have hL := (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk (X ⊗ Y) Z W
    ((pointedIhomSmashAssocExponentialIso X Y ((Pointed.ihom Z).obj W)).inv.toFun g)
    (Pointed.smash.mk x y) z).trans hL1
  have hR := (pointedIhomPre_app_apply_apply (α_ X Y Z).hom W
    ((pointedIhomSmashAssocExponentialIso X (Y ⊗ Z) W).inv.toFun
      (((Pointed.ihom X).map (pointedIhomSmashAssocExponentialIso Y Z W).inv).toFun g))
    (Pointed.smash.mk (Pointed.smash.mk x y) z)).trans
    ((congrArg ((pointedIhomSmashAssocExponentialIso X (Y ⊗ Z) W).inv.toFun
      (((Pointed.ihom X).map (pointedIhomSmashAssocExponentialIso Y Z W).inv).toFun g)).toFun
      (Pointed.associator_hom_mk x y z)).trans
      ((pointedIhom_smashAssoc_exponentialIso_inv_apply_mk X (Y ⊗ Z) W
        (((Pointed.ihom X).map (pointedIhomSmashAssocExponentialIso Y Z W).inv).toFun g)
        x (Pointed.smash.mk y z)).trans
        (pointedIhom_smashAssoc_exponentialIso_inv_apply_mk Y Z W (g.toFun x) y z)))
  exact hL.trans hR.symm

/-- Unit exponential isomorphism `(Pointed.ihom (𝟙_ Pointed.{u})).obj X ≅ X` sending a pointed
map out of `S⁰` to its value at `some PUnit.unit`. -/
def pointedUnitIhomIso (X : Pointed.{u}) :
    (Pointed.ihom (𝟙_ Pointed.{u})).obj X ≅ X where
  hom :=
    { toFun f := f.toFun (some PUnit.unit)
      map_point := rfl }
  inv :=
    { toFun x := ⟨fun o ↦ o.elim X.point fun _ ↦ x, Option.elim_none _ _⟩
      map_point := Pointed.Hom.ext <| funext fun o ↦ by cases o <;> rfl }
  hom_inv_id := Pointed.Hom.ext <| funext fun f ↦ Pointed.Hom.ext <| funext fun o ↦ by
    cases o with
    | none => exact f.map_point.symm
    | some u₀ =>
      cases u₀
      rfl
  inv_hom_id := Pointed.Hom.ext <| funext fun _ ↦ rfl

/-- Pointwise `.hom` evaluation for `pointedUnitIhomIso`. -/
@[simp]
theorem pointedUnitIhomIso_hom_apply (X : Pointed.{u})
    (f : (Pointed.ihom (𝟙_ Pointed.{u})).obj X) :
    (pointedUnitIhomIso X).hom.toFun f = f.toFun (some PUnit.unit) := by
  dsimp [pointedUnitIhomIso]

/-- Pointwise `.inv` evaluation for `pointedUnitIhomIso` at `none`. -/
@[simp]
theorem pointedUnitIhomIso_inv_apply_none (X : Pointed.{u}) (x : X) :
    ((pointedUnitIhomIso X).inv.toFun x).toFun (none : Option PUnit.{u + 1}) = X.point := by
  dsimp [pointedUnitIhomIso]

/-- Pointwise `.inv` evaluation for `pointedUnitIhomIso` at `some u₀`. -/
@[simp]
theorem pointedUnitIhomIso_inv_apply_some (X : Pointed.{u}) (x : X) (u₀ : PUnit.{u + 1}) :
    ((pointedUnitIhomIso X).inv.toFun x).toFun (some u₀) = x := by
  dsimp [pointedUnitIhomIso]

/-- `pointedUnitIhomIso X` coincides with `MonoidalClosed.unitIsoSelf`. -/
theorem pointedUnitIhomIso_eq_unitIsoSelf (X : Pointed.{u}) :
    pointedUnitIhomIso X = MonoidalClosed.unitIsoSelf (C := Pointed.{u}) (X := X) := by
  have hinv : (pointedUnitIhomIso X).inv =
      (MonoidalClosed.unitIsoSelf (C := Pointed.{u}) (X := X)).inv := by
    refine Pointed.Hom.ext <| funext fun x ↦ Pointed.Hom.ext <| funext fun o ↦ ?_
    have hL : ((pointedUnitIhomIso X).inv.toFun x).toFun o = Option.elim o X.point fun _ ↦ x := by
      cases o with
      | none => exact pointedUnitIhomIso_inv_apply_none X x
      | some u₀ => exact pointedUnitIhomIso_inv_apply_some X x u₀
    have hnat : ((MonoidalClosed.unitNatIso (C := Pointed.{u})).hom.app X) =
        MonoidalClosed.curry (λ_ X).hom := by
      change ((conjugateIsoEquiv (Adjunction.id (C := Pointed.{u}))
        (ihom.adjunction (𝟙_ Pointed.{u})) (leftUnitorNatIso Pointed.{u})).hom).app X = _
      rfl
    have hR : (((MonoidalClosed.unitIsoSelf (C := Pointed.{u}) (X := X)).inv.toFun x).toFun o) =
        Option.elim o X.point fun _ ↦ x := by
      change (((MonoidalClosed.unitNatIso (C := Pointed.{u})).hom.app X).toFun x).toFun o = _
      rw [hnat, Pointed.curry_apply_apply, Pointed.leftUnitor_hom_mk]
    exact hL.trans hR.symm
  exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)

/-- Naturality of `pointedUnitIhomIso` in `X`. -/
theorem pointedUnitIhomIso_natural {X Y : Pointed.{u}} (f : X ⟶ Y) :
    (Pointed.ihom (𝟙_ Pointed.{u})).map f ≫ (pointedUnitIhomIso Y).hom =
      (pointedUnitIhomIso X).hom ≫ f :=
  Pointed.Hom.ext <| funext fun _ ↦ rfl

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

private def fin3MapOfPair (a b : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b

private def boolToFin3 (a : Fin 3) : Pointed.of false ⟶ Pointed.of (0 : Fin 3) where
  toFun b := cond b a 0
  map_point := rfl

private def fin3Endo (a b : Fin 3) : Pointed.of (0 : Fin 3) ⟶ Pointed.of (0 : Fin 3) where
  toFun := fin3MapOfPair a b
  map_point := rfl

private def boolSmashToFin3 :
    Pointed.of false ⊗ Pointed.of false ⟶ Pointed.of (0 : Fin 3) :=
  Pointed.smash.lift (fun b₁ b₂ ↦ cond (b₁ && b₂) 1 0)
    (fun b₂ ↦ by cases b₂ <;> rfl)
    (fun b₁ ↦ by cases b₁ <;> rfl)

private lemma pointed_ulift_ihom_separation :
    let B := Pointed.of (ULift.up.{u} false)
    let T := Pointed.of (ULift.up.{u} (0 : Fin 3))
    ∃ f : B ⟶ T, f ≠ pointedZeroHom B T := by
  intro B T
  refine ⟨⟨fun b ↦ ULift.up (cond b.down 1 0), rfl⟩, fun h ↦ ?_⟩
  have hval := ULift.up_injective (congrFun (congrArg Pointed.Hom.toFun h) (ULift.up true))
  exact absurd (congrArg Fin.val hval) (by decide)

/-- Non-vacuity and sharpness witness on `Pointed.of false` and `Pointed.of (0 : Fin 3)`:
separates non-basepoint morphisms from `pointedZeroHom`, exhibits non-trivial and non-commutative
internal composition via `MonoidalClosed.comp`, and witnesses non-trivial exponential currying via
`pointedIhomSmashAssocExponentialIso`. -/
private theorem pointedBool_ihom_witness :
    let B := Pointed.of false
    let T := Pointed.of (0 : Fin 3)
    (𝟙 B ≠ pointedZeroHom B B) ∧
      (∃ (f₁ f₂ : B ⟶ T) (g₁ g₂ : T ⟶ T),
        f₁ ≠ pointedZeroHom B T ∧ f₂ ≠ pointedZeroHom B T ∧ f₁ ≠ f₂ ∧
        (MonoidalClosed.comp B T T).toFun (Pointed.smash.mk f₁ g₁) = f₂ ∧
        (MonoidalClosed.comp B T T).toFun (Pointed.smash.mk f₁ g₁) ≠
          ((Pointed.ihom B).obj T).point ∧
        (MonoidalClosed.comp T T T).toFun (Pointed.smash.mk g₁ g₂) ≠
          (MonoidalClosed.comp T T T).toFun (Pointed.smash.mk g₂ g₁)) ∧
      (∃ m : B ⊗ B ⟶ T,
        m ≠ pointedZeroHom (B ⊗ B) T ∧
        ((pointedIhomSmashAssocExponentialIso B B T).hom.toFun m).toFun true ≠
          ((Pointed.ihom B).obj T).point ∧
        (((pointedIhomSmashAssocExponentialIso B B T).hom.toFun m).toFun true).toFun true =
          (1 : Fin 3) ∧
        (((pointedIhomSmashAssocExponentialIso B B T).hom.toFun m).toFun false).toFun true =
          (0 : Fin 3) ∧
        (((pointedIhomSmashAssocExponentialIso B B T).hom.toFun m).toFun true).toFun false =
          (0 : Fin 3) ∧
        (pointedIhomSmashAssocExponentialIso B B T).inv.toFun
          ((pointedIhomSmashAssocExponentialIso B B T).hom.toFun m) = m) := by
  intro B T
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun (congrArg Pointed.Hom.toFun h) true).symm, ?_, ?_⟩
  · refine ⟨boolToFin3 1, boolToFin3 2, fin3Endo 2 1, fin3Endo 2 0,
      fun h ↦ absurd (congrArg Fin.val (congrFun (congrArg Pointed.Hom.toFun h) true)) (by decide),
      fun h ↦ absurd (congrArg Fin.val (congrFun (congrArg Pointed.Hom.toFun h) true)) (by decide),
      fun h ↦ absurd (congrArg Fin.val (congrFun (congrArg Pointed.Hom.toFun h) true)) (by decide),
      Pointed.Hom.ext <| funext fun b ↦ by
        rcases Bool.dichotomy b with rfl | rfl <;>
          exact (pointedIhomComp_mk_apply B T T (boolToFin3 1) (fin3Endo 2 1) _).trans rfl,
      fun h ↦ by
        have h20 : (2 : Fin 3) = 0 :=
          (pointedIhomComp_mk_apply B T T (boolToFin3 1) (fin3Endo 2 1) true).symm.trans
            (congrFun (congrArg Pointed.Hom.toFun h) true)
        exact absurd (congrArg Fin.val h20) (by decide),
      fun h ↦ by
        have h1 := congrFun (congrArg Pointed.Hom.toFun h) 1
        rw [pointedIhomComp_mk_apply T T T (fin3Endo 2 1) (fin3Endo 2 0) 1,
          pointedIhomComp_mk_apply T T T (fin3Endo 2 0) (fin3Endo 2 1) 1] at h1
        exact absurd (congrArg Fin.val h1) (by decide)⟩
  · refine ⟨boolSmashToFin3,
      fun h ↦ absurd (congrArg Fin.val ((Pointed.smash.lift_mk (X := B) (Y := B) (Z := T)
        _ _ _ true true).symm.trans (congrFun (congrArg Pointed.Hom.toFun h) _))) (by decide),
      fun h ↦ by
        have h10 : (1 : Fin 3) = 0 := (Pointed.smash.lift_mk (X := B) (Y := B) (Z := T)
          _ _ _ true true).symm.trans
          ((pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply B B T
            boolSmashToFin3 true true).symm.trans (congrFun (congrArg Pointed.Hom.toFun h) true))
        exact absurd (congrArg Fin.val h10) (by decide),
      (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply B B T
        boolSmashToFin3 true true).trans (Pointed.smash.lift_mk ..),
      (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply B B T
        boolSmashToFin3 false true).trans (Pointed.smash.lift_mk ..),
      (pointedIhom_smashAssoc_exponentialIso_hom_apply_apply_apply B B T
        boolSmashToFin3 true false).trans (Pointed.smash.lift_mk ..),
      congrFun (congrArg Pointed.Hom.toFun
        (pointedIhomSmashAssocExponentialIso B B T).hom_inv_id) boolSmashToFin3⟩

/-- Sharpness witness showing `Pointed.smash` is genuinely a quotient rather than a Cartesian
product (`Pointed.smash.mk` collapses `(false, true)` and `(true, false)` on `Pointed.of false`)
and verifying the unit isomorphism separation on `Fin 3`. -/
private theorem pointedSmash_sharpness_witness :
    let B := Pointed.of false
    let T := Pointed.of (0 : Fin 3)
    ¬ Function.Injective (fun p : B × B ↦ Pointed.smash.mk p.1 p.2) ∧
      (∀ (x : T), ∃ f : (Pointed.ihom (𝟙_ Pointed.{0})).obj T,
        (pointedUnitIhomIso T).hom.toFun f = x) ∧
      (∃ (f : B ⟶ T) (g : T ⟶ T), f.toFun true ≠ f.toFun false ∧
        ∀ i : Fin 3, g.toFun (g.toFun i) = i) := by
  intro B T
  refine ⟨fun hinj ↦ ?_, fun x ↦ ⟨(pointedUnitIhomIso T).inv.toFun x, by simp⟩,
    ⟨boolToFin3 1, fin3Endo 2 1, ?_, fun i ↦ ?_⟩⟩
  · have hmk : Pointed.smash.mk (X := B) (Y := B) false true =
        Pointed.smash.mk (X := B) (Y := B) true false := by
      rw [Pointed.smash.mk_point_left, Pointed.smash.mk_point_right]
    have hp := hinj (a₁ := (false, true)) (a₂ := (true, false)) hmk
    exact Bool.false_ne_true (congrArg (_root_.Prod.fst : Bool × Bool → Bool) hp)
  · intro h
    have h10 : (1 : Fin 3) = 0 := h
    exact absurd (congrArg Fin.val h10) (by decide)
  · fin_cases i <;> rfl

/-- Universe-polymorphic non-triviality and basepoint-separation witness for internal homs
and unit exponential isomorphisms across arbitrary universes. -/
private theorem pointedIhom_universe_sharpness_witness :
    let B := Pointed.of (ULift.up.{u} false)
    let T := Pointed.of (ULift.up.{u} (0 : Fin 3))
    (𝟙 B ≠ pointedZeroHom B B) ∧
      (∃ f : B ⟶ T, f ≠ pointedZeroHom B T) ∧
      ((pointedUnitIhomIso T).hom.toFun ((pointedUnitIhomIso T).inv.toFun (ULift.up 1)) =
        ULift.up 1) := by
  intro B T
  refine ⟨fun h ↦ ?_, pointed_ulift_ihom_separation, by simp⟩
  exact Bool.false_ne_true (ULift.up_injective (congrFun (congrArg Pointed.Hom.toFun h)
    (ULift.up true))).symm

end PaperLib.CategoryTheory.Closed.PointedSmashClosed
