module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Equivalence.Transport
public import TauCeti.CategoryTheory.Products.Preadditive

import PaperLib.CategoryTheory.Equivalence.OuterAut

/-!
# Categorical Centers, Equivalence Invariance, and Autoequivalence Actions

For any category `C`, Mathlib defines the categorical center `CatCenter C = End (𝟭 C)` of natural
endomorphisms of the identity functor, equipped with its commutative monoid structure (and its
commutative ring structure when `C` is preadditive). This module establishes equivalence transport
of `CatCenter`, the induced monoid- and ring-automorphism actions of `TauCeti.AutoequivalenceClass`,
canonical center descriptions for opposite, one-object (`SingleObj`), and Cartesian product
categories, and concrete nontrivial action and sharpness witnesses.

## Main declarations

* `CategoryTheory.CatCenter.ext_of_essSurj`,
  `CategoryTheory.CatCenter.eq_iff_app_functor_of_essSurj`: determination of `CatCenter D` on the
  object image of an essentially surjective functor `F : C ⥤ D`.
* `CategoryTheory.Equivalence.catCenterMulEquiv`: canonical monoid isomorphism
  `CatCenter C ≃* CatCenter D` induced by `e : C ≌ D`, with `_def`, component formulas, uniqueness
  characterization (`catCenterMulEquiv_apply_eq_iff`, `existsUnique_app_functor_eq`), coherence,
  and central scalar intertwining (`map_catCenter_smul`, `mapIso_catCenter_units_smul`).
* `CategoryTheory.Equivalence.catCenterMulEquiv_eq_of_iso`,
  `CategoryTheory.CatCenter.autoequivalenceAction`: natural-isomorphism invariance of
  `catCenterMulEquiv` and the canonical
  group homomorphism `TauCeti.AutoequivalenceClass C →* MulAut (CatCenter C)` with transport
  equivariance along `Equivalence.autoequivalenceClassCongr`.
* `CategoryTheory.Equivalence.catCenterRingEquiv`,
  `CategoryTheory.Equivalence.catCenterRingEquiv_toCatCenter`,
  `CategoryTheory.Equivalence.functor_additive_of_hasBinaryProducts`,
  `CategoryTheory.Equivalence.inverse_additive_of_hasBinaryProducts`,
  `CategoryTheory.CatCenter.autoequivalenceRingAction`: additive and `R`-linear center ring
  isomorphisms, automatic additivity of equivalences out of preadditive categories with binary
  products, and the induced action `TauCeti.AutoequivalenceClass C →* RingAut (CatCenter C)`.
* `CategoryTheory.CatCenter.opMulEquiv`, `CategoryTheory.CatCenter.opRingEquiv`,
  `CategoryTheory.CatCenter.singleObjMulEquiv`, `CategoryTheory.CatCenter.prodMonoidHom`,
  `CategoryTheory.CatCenter.prodMulEquiv`, `CategoryTheory.CatCenter.prodRingEquiv`,
  `CategoryTheory.CatCenter.not_surjective_prodMonoidHom_discrete_bool_singleObj_nat`,
  `CategoryTheory.CatCenter.autoequivalenceRingAction_braiding_ne_one_moduleCat_rat`: centers of
  opposite, one-object, and product categories, sharpness without zero morphisms, and nontrivial
  swap action on `CatCenter (ModuleCat ℚ × ModuleCat ℚ)`.
-/

public section

open TauCeti

namespace CategoryTheory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Section 1: Determination of `CatCenter` on an Essentially Surjective Image -/

namespace CatCenter

section EssSurj

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Two elements of the categorical center `CatCenter D` are equal whenever their components agree
on `F.obj X` for every object `X : C` along an essentially surjective functor `F : C ⥤ D`. -/
theorem ext_of_essSurj (F : C ⥤ D) [F.EssSurj] {w₁ w₂ : CatCenter D}
    (h : ∀ X : C, w₁.app (F.obj X) = w₂.app (F.obj X)) : w₁ = w₂ := by
  ext Y
  let φ : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
  calc
    w₁.app Y = φ.inv ≫ (φ.hom ≫ w₁.app Y) := by simp
    _ = φ.inv ≫ w₁.app (F.obj (F.objPreimage Y)) ≫ φ.hom := by rw [w₁.naturality φ.hom]
    _ = φ.inv ≫ w₂.app (F.obj (F.objPreimage Y)) ≫ φ.hom := by rw [h (F.objPreimage Y)]
    _ = φ.inv ≫ (φ.hom ≫ w₂.app Y) := by rw [← w₂.naturality φ.hom]
    _ = w₂.app Y := by simp

/-- Along an essentially surjective functor `F : C ⥤ D`, equality in `CatCenter D` is equivalent to
componentwise equality on `F.obj X` for all `X : C`. -/
theorem eq_iff_app_functor_of_essSurj (F : C ⥤ D) [F.EssSurj] {w₁ w₂ : CatCenter D} :
    w₁ = w₂ ↔ ∀ X : C, w₁.app (F.obj X) = w₂.app (F.obj X) :=
  ⟨fun h X ↦ congrArg (fun w ↦ w.app (F.obj X)) h, ext_of_essSurj F⟩

end EssSurj

end CatCenter

/-! ### Section 2: Multiplicative Center Isomorphism Along an Equivalence -/

namespace Equivalence

section MulEquiv

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

private def catCenterHom (e : C ≌ D) : CatCenter C →* CatCenter D where
  toFun z := End.of
    { app := fun Y ↦
        e.counitIso.inv.app Y ≫ e.functor.map (z.app (e.inverse.obj Y)) ≫ e.counitIso.hom.app Y
      naturality := fun {Y₁ Y₂} g ↦ by
        have h1 : g ≫ e.counitIso.inv.app Y₂ =
            e.counitIso.inv.app Y₁ ≫ e.functor.map (e.inverse.map g) :=
          e.counitIso.inv.naturality g
        have h2 : e.functor.map (e.inverse.map g) ≫ e.counitIso.hom.app Y₂ =
            e.counitIso.hom.app Y₁ ≫ g :=
          e.counitIso.hom.naturality g
        have hz : e.inverse.map g ≫ z.app (e.inverse.obj Y₂) =
            z.app (e.inverse.obj Y₁) ≫ e.inverse.map g :=
          z.naturality (e.inverse.map g)
        dsimp
        rw [reassoc_of% h1, ← e.functor.map_comp_assoc, hz, e.functor.map_comp_assoc, h2,
          Category.assoc, Category.assoc] }
  map_one' := by ext Y; simp [CatCenter.app]
  map_mul' z₁ z₂ := by
    refine CatCenter.ext _ _ fun Y ↦ ?_
    change e.counitIso.inv.app Y ≫ e.functor.map ((z₁ * z₂).app (e.inverse.obj Y)) ≫
        e.counitIso.hom.app Y =
      (e.counitIso.inv.app Y ≫ e.functor.map (z₂.app (e.inverse.obj Y)) ≫ e.counitIso.hom.app Y) ≫
        e.counitIso.inv.app Y ≫ e.functor.map (z₁.app (e.inverse.obj Y)) ≫ e.counitIso.hom.app Y
    rw [CatCenter.mul_app', e.functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

private lemma catCenterHom_app_functor (e : C ≌ D) (z : CatCenter C) (X : C) :
    (catCenterHom e z).app (e.functor.obj X) = e.functor.map (z.app X) := by
  have hz : e.unit.app X ≫ z.app (e.inverse.obj (e.functor.obj X)) = z.app X ≫ e.unit.app X :=
    z.naturality (e.unit.app X)
  change e.counitInv.app (e.functor.obj X) ≫
      e.functor.map (z.app (e.inverse.obj (e.functor.obj X))) ≫
      e.counit.app (e.functor.obj X) = e.functor.map (z.app X)
  rw [e.counitInv_app_functor, e.counit_app_functor, ← e.functor.map_comp, ← e.functor.map_comp]
  congr 1
  rw [reassoc_of% hz, e.unitIso_hom_inv_id_app, Category.comp_id]

private lemma catCenterHom_symm_comp (e : C ≌ D) (z : CatCenter C) :
    catCenterHom e.symm (catCenterHom e z) = z := by
  refine CatCenter.ext _ _ fun X ↦ ?_
  have hX := catCenterHom_app_functor e z X
  have hu : e.unit.app X ≫ e.inverse.map (e.functor.map (z.app X)) = z.app X ≫ e.unit.app X :=
    e.unit_naturality (z.app X)
  change e.unit.app X ≫ e.inverse.map ((catCenterHom e z).app (e.functor.obj X)) ≫
      e.unitInv.app X = z.app X
  rw [hX, reassoc_of% hu, e.unitIso_hom_inv_id_app, Category.comp_id]

/-- An equivalence of categories `e : C ≌ D` induces a canonical monoid isomorphism
`CatCenter C ≃* CatCenter D` transporting central natural endomorphisms via conjugation by
`e.counitIso`. -/
def catCenterMulEquiv (e : C ≌ D) : CatCenter C ≃* CatCenter D where
  toFun := catCenterHom e
  invFun := catCenterHom e.symm
  left_inv := catCenterHom_symm_comp e
  right_inv := catCenterHom_symm_comp e.symm
  map_mul' := (catCenterHom e).map_mul

/-- Explicit natural-transformation component of `e.catCenterMulEquiv z`. -/
theorem catCenterMulEquiv_def (e : C ≌ D) (z : CatCenter C) (Y : D) :
    (e.catCenterMulEquiv z).asHom.app Y =
      e.counitIso.inv.app Y ≫ e.functor.map (z.app (e.inverse.obj Y)) ≫
        e.counitIso.hom.app Y := by rfl

/-- Componentwise evaluation of `e.catCenterMulEquiv z` at `Y : D`. -/
@[simp, grind =]
theorem catCenterMulEquiv_apply_app (e : C ≌ D) (z : CatCenter C) (Y : D) :
    (e.catCenterMulEquiv z).app Y =
      e.counitIso.inv.app Y ≫ e.functor.map (z.app (e.inverse.obj Y)) ≫
        e.counitIso.hom.app Y := by rfl

/-- Componentwise evaluation of `e.catCenterMulEquiv.symm w` at `X : C`. -/
@[simp, grind =]
theorem catCenterMulEquiv_symm_apply_app (e : C ≌ D) (w : CatCenter D) (X : C) :
    (e.catCenterMulEquiv.symm w).app X =
      e.unitIso.hom.app X ≫ e.inverse.map (w.app (e.functor.obj X)) ≫
        e.unitIso.inv.app X := by rfl

/-- On an object `e.functor.obj X`, `e.catCenterMulEquiv z` acts as `e.functor.map (z.app X)`. -/
@[simp high, grind =]
theorem catCenterMulEquiv_apply_app_functor (e : C ≌ D) (z : CatCenter C) (X : C) :
    (e.catCenterMulEquiv z).app (e.functor.obj X) = e.functor.map (z.app X) :=
  catCenterHom_app_functor e z X

/-- On `e.inverse.obj Y`, `e.catCenterMulEquiv.symm w` acts as `e.inverse.map (w.app Y)`. -/
@[simp high, grind =]
theorem catCenterMulEquiv_symm_apply_app_inverse (e : C ≌ D) (w : CatCenter D) (Y : D) :
    (e.catCenterMulEquiv.symm w).app (e.inverse.obj Y) = e.inverse.map (w.app Y) :=
  catCenterHom_app_functor e.symm w Y

/-- `e.catCenterMulEquiv z` is uniquely characterized as the central element `w : CatCenter D`
whose component at `e.functor.obj X` equals `e.functor.map (z.app X)` for every `X : C`. -/
theorem catCenterMulEquiv_apply_eq_iff (e : C ≌ D) (z : CatCenter C) (w : CatCenter D) :
    e.catCenterMulEquiv z = w ↔ ∀ X : C, w.app (e.functor.obj X) = e.functor.map (z.app X) := by
  rw [CatCenter.eq_iff_app_functor_of_essSurj e.functor]
  simp only [catCenterMulEquiv_apply_app_functor]
  exact ⟨fun h X ↦ (h X).symm, fun h X ↦ (h X).symm⟩

/-- For every `z : CatCenter C`, there exists a unique `w : CatCenter D` satisfying
`w.app (e.functor.obj X) = e.functor.map (z.app X)` for all `X : C`. -/
theorem existsUnique_app_functor_eq (e : C ≌ D) (z : CatCenter C) :
    ∃! w : CatCenter D, ∀ X : C, w.app (e.functor.obj X) = e.functor.map (z.app X) :=
  ⟨e.catCenterMulEquiv z, fun X ↦ e.catCenterMulEquiv_apply_app_functor z X,
    fun _ hw ↦ ((e.catCenterMulEquiv_apply_eq_iff z _).2 hw).symm⟩

/-- The identity equivalence induces the identity monoid automorphism of `CatCenter C`. -/
@[simp, grind =]
theorem catCenterMulEquiv_refl :
    (Equivalence.refl (C := C)).catCenterMulEquiv = MulEquiv.refl (CatCenter C) := by
  ext z X; simp

/-- Passing to the symmetric equivalence `e.symm` inverts `e.catCenterMulEquiv`. -/
@[simp, grind =]
theorem catCenterMulEquiv_symm (e : C ≌ D) :
    e.symm.catCenterMulEquiv = e.catCenterMulEquiv.symm := by rfl

/-- Composing equivalences `e : C ≌ D` and `f : D ≌ E` composes their induced center monoid
isomorphisms in diagrammatic order. -/
theorem catCenterMulEquiv_trans (e : C ≌ D) (f : D ≌ E) :
    (e.trans f).catCenterMulEquiv = e.catCenterMulEquiv.trans f.catCenterMulEquiv := by
  ext z : 1
  apply CatCenter.ext_of_essSurj (e.trans f).functor
  intro X
  rw [catCenterMulEquiv_apply_app_functor]
  dsimp
  rw [catCenterMulEquiv_apply_app_functor, catCenterMulEquiv_apply_app_functor]

/-- Elementwise composition formula for `(e.trans f).catCenterMulEquiv`. -/
@[simp, grind =]
theorem catCenterMulEquiv_trans_apply (e : C ≌ D) (f : D ≌ E) (z : CatCenter C) :
    (e.trans f).catCenterMulEquiv z = f.catCenterMulEquiv (e.catCenterMulEquiv z) := by
  rw [catCenterMulEquiv_trans, MulEquiv.trans_apply]

/-- The forward functor of `e : C ≌ D` intertwines the scalar action of `CatCenter C` on morphisms
with the scalar action of `CatCenter D` via `e.catCenterMulEquiv`. -/
theorem map_catCenter_smul (e : C ≌ D) (z : CatCenter C) {X₁ X₂ : C} (u : X₁ ⟶ X₂) :
    e.functor.map (z • u) = e.catCenterMulEquiv z • e.functor.map u := by
  rw [CatCenter.smul_eq, e.functor.map_comp, CatCenter.smul_eq, catCenterMulEquiv_apply_app_functor]

/-- The forward functor of `e : C ≌ D` intertwines the action of `(CatCenter C)ˣ` on object
isomorphisms with the action of `(CatCenter D)ˣ` via `Units.mapEquiv e.catCenterMulEquiv`. -/
theorem mapIso_catCenter_units_smul (e : C ≌ D) (z : (CatCenter C)ˣ) {X₁ X₂ : C} (u : X₁ ≅ X₂) :
    e.functor.mapIso (z • u) = Units.mapEquiv e.catCenterMulEquiv z • e.functor.mapIso u := by
  ext; exact e.map_catCenter_smul z.val u.hom

end MulEquiv

/-! ### Section 3: Natural-Isomorphism Invariance and `AutoequivalenceClass` Action -/

section IsoInvariance

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Equivalences `e₁, e₂ : C ≌ D` with naturally isomorphic forward functors induce the exact same
monoid isomorphism `CatCenter C ≃* CatCenter D`. -/
theorem catCenterMulEquiv_eq_of_iso {e₁ e₂ : C ≌ D} (σ : e₁.functor ≅ e₂.functor) :
    e₁.catCenterMulEquiv = e₂.catCenterMulEquiv := by
  ext z : 1
  apply CatCenter.ext_of_essSurj e₁.functor
  intro X
  rw [catCenterMulEquiv_apply_app_functor]
  have hnat := (e₂.catCenterMulEquiv z).naturality (σ.hom.app X)
  rw [catCenterMulEquiv_apply_app_functor] at hnat
  calc
    e₁.functor.map (z.app X)
      = (e₁.functor.map (z.app X) ≫ σ.hom.app X) ≫ σ.inv.app X := by simp
    _ = (σ.hom.app X ≫ e₂.functor.map (z.app X)) ≫ σ.inv.app X := by rw [σ.hom.naturality]
    _ = ((e₂.catCenterMulEquiv z).app (e₁.functor.obj X) ≫ σ.hom.app X) ≫ σ.inv.app X := by
      rw [hnat]
    _ = (e₂.catCenterMulEquiv z).app (e₁.functor.obj X) := by simp

/-- Equivalences `e₁, e₂ : C ≌ D` whose forward functors are naturally isomorphic induce the same
center isomorphism. -/
theorem catCenterMulEquiv_eq_of_nonempty_iso {e₁ e₂ : C ≌ D}
    (h : Nonempty (e₁.functor ≅ e₂.functor)) :
    e₁.catCenterMulEquiv = e₂.catCenterMulEquiv :=
  let ⟨σ⟩ := h; catCenterMulEquiv_eq_of_iso σ

end IsoInvariance


end Equivalence

namespace CatCenter

noncomputable section AutoequivalenceAction

private def autoequivalenceRep {C : Type u} [Category.{v} C]
    (x : AutoequivalenceClass C) : C ≌ C :=
  (Equivalence.exists_toAutoequivalenceClass_eq x).choose

private lemma autoequivalenceRep_spec {C : Type u} [Category.{v} C]
    (x : AutoequivalenceClass C) :
    (autoequivalenceRep x).toAutoequivalenceClass = x :=
  (Equivalence.exists_toAutoequivalenceClass_eq x).choose_spec

private lemma autoequivalenceRep_catCenterMulEquiv_eq {C : Type u} [Category.{v} C]
    (x : AutoequivalenceClass C) (e : C ≌ C) (he : e.toAutoequivalenceClass = x) :
    (autoequivalenceRep x).catCenterMulEquiv = e.catCenterMulEquiv :=
  Equivalence.catCenterMulEquiv_eq_of_nonempty_iso
    ((Equivalence.toAutoequivalenceClass_eq_iff _ _).1 ((autoequivalenceRep_spec x).trans he.symm))

/-- The canonical group homomorphism from `AutoequivalenceClass C` to `MulAut (CatCenter C)`,
sending `[e]` to `e.catCenterMulEquiv` (with functional composition order on both groups). -/
def autoequivalenceAction (C : Type u) [Category.{v} C] :
    AutoequivalenceClass C →* MulAut (CatCenter C) where
  toFun x := (autoequivalenceRep x).catCenterMulEquiv
  map_one' := by
    rw [autoequivalenceRep_catCenterMulEquiv_eq 1 (Equivalence.refl (C := C))
      Equivalence.toAutoequivalenceClass_refl]
    exact Equivalence.catCenterMulEquiv_refl
  map_mul' x y := by
    let ex := autoequivalenceRep x
    let ey := autoequivalenceRep y
    have hxy : (ey.trans ex).toAutoequivalenceClass = x * y := by
      rw [Equivalence.toAutoequivalenceClass_trans, autoequivalenceRep_spec,
        autoequivalenceRep_spec]
    rw [autoequivalenceRep_catCenterMulEquiv_eq (x * y) (ey.trans ex) hxy,
      Equivalence.catCenterMulEquiv_trans]
    rfl

/-- Representative witness characterizing `CatCenter.autoequivalenceAction C x`. -/
theorem autoequivalenceAction_def (C : Type u) [Category.{v} C] (x : AutoequivalenceClass C) :
    ∃ e : C ≌ C, e.toAutoequivalenceClass = x ∧
      autoequivalenceAction C x = e.catCenterMulEquiv :=
  ⟨autoequivalenceRep x, autoequivalenceRep_spec x, rfl⟩

/-- Evaluating `CatCenter.autoequivalenceAction C` on `e.toAutoequivalenceClass` recovers
`e.catCenterMulEquiv`. -/
@[simp, grind =]
theorem autoequivalenceAction_toAutoequivalenceClass {C : Type u} [Category.{v} C] (e : C ≌ C) :
    autoequivalenceAction C e.toAutoequivalenceClass = e.catCenterMulEquiv :=
  autoequivalenceRep_catCenterMulEquiv_eq e.toAutoequivalenceClass e rfl

/-- Transport equivariance of `CatCenter.autoequivalenceAction` along an equivalence `f : C ≌ D`. -/
theorem autoequivalenceAction_autoequivalenceClassCongr_apply
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (f : C ≌ D) (x : AutoequivalenceClass C) (z : CatCenter C) :
    autoequivalenceAction D (f.autoequivalenceClassCongr x) (f.catCenterMulEquiv z) =
      f.catCenterMulEquiv (autoequivalenceAction C x z) := by
  obtain ⟨e, rfl⟩ := Equivalence.exists_toAutoequivalenceClass_eq x
  simp [Equivalence.catCenterMulEquiv_trans]

/-- Bundled conjugation form of transport equivariance for `CatCenter.autoequivalenceAction`. -/
theorem autoequivalenceAction_autoequivalenceClassCongr
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (f : C ≌ D) (x : AutoequivalenceClass C) :
    autoequivalenceAction D (f.autoequivalenceClassCongr x) =
      f.catCenterMulEquiv.symm.trans ((autoequivalenceAction C x).trans f.catCenterMulEquiv) := by
  ext w : 1
  obtain ⟨z, rfl⟩ := f.catCenterMulEquiv.surjective w
  simpa using autoequivalenceAction_autoequivalenceClassCongr_apply f x z

end AutoequivalenceAction

end CatCenter

/-! ### Section 4: Preadditive and `R`-Linear Centers, Automatic Additivity, and `RingAut` -/

namespace Equivalence

section PreadditiveAndLinear

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- The forward functor of the identity equivalence on a preadditive category is additive. -/
instance instAdditiveReflFunctor : (Equivalence.refl (C := C)).functor.Additive :=
  inferInstanceAs (𝟭 C).Additive

/-- When `e.functor` is additive, the forward functor of `e.symm` is additive. -/
instance instAdditiveSymmFunctor (e : C ≌ D) [e.functor.Additive] : e.symm.functor.Additive :=
  inferInstanceAs e.inverse.Additive

/-- Composing equivalences with additive forward functors preserves additivity. -/
instance instAdditiveTransFunctor (e : C ≌ D) (f : D ≌ E)
    [e.functor.Additive] [f.functor.Additive] : (e.trans f).functor.Additive :=
  inferInstanceAs (e.functor ⋙ f.functor).Additive

/-- When `e : C ≌ D` is an equivalence between preadditive categories whose forward functor is
additive, `e.catCenterMulEquiv` upgrades to a canonical ring isomorphism
`CatCenter C ≃+* CatCenter D`. -/
def catCenterRingEquiv (e : C ≌ D) [e.functor.Additive] : CatCenter C ≃+* CatCenter D where
  __ := e.catCenterMulEquiv
  map_add' _ _ := by ext Y; simp

/-- `e.catCenterRingEquiv` agrees pointwise with `e.catCenterMulEquiv`. -/
theorem catCenterRingEquiv_def (e : C ≌ D) [e.functor.Additive] (z : CatCenter C) :
    e.catCenterRingEquiv z = e.catCenterMulEquiv z := by rfl

/-- Underlying `MulEquiv` of `e.catCenterRingEquiv`. -/
@[simp, grind =]
theorem catCenterRingEquiv_toMulEquiv (e : C ≌ D) [e.functor.Additive] :
    (e.catCenterRingEquiv : CatCenter C ≃* CatCenter D) = e.catCenterMulEquiv := by rfl

/-- Componentwise evaluation of `e.catCenterRingEquiv z` at `Y : D`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_app (e : C ≌ D) [e.functor.Additive] (z : CatCenter C) (Y : D) :
    (e.catCenterRingEquiv z).app Y =
      e.counitIso.inv.app Y ≫ e.functor.map (z.app (e.inverse.obj Y)) ≫
        e.counitIso.hom.app Y := by rfl

/-- Componentwise evaluation of `e.catCenterRingEquiv.symm w` at `X : C`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm_apply_app (e : C ≌ D) [e.functor.Additive]
    (w : CatCenter D) (X : C) :
    (e.catCenterRingEquiv.symm w).app X =
      e.unitIso.hom.app X ≫ e.inverse.map (w.app (e.functor.obj X)) ≫
        e.unitIso.inv.app X := by rfl

/-- On `e.functor.obj X`, `e.catCenterRingEquiv z` acts as `e.functor.map (z.app X)`. -/
@[simp high, grind =]
theorem catCenterRingEquiv_apply_app_functor (e : C ≌ D) [e.functor.Additive]
    (z : CatCenter C) (X : C) :
    (e.catCenterRingEquiv z).app (e.functor.obj X) = e.functor.map (z.app X) :=
  e.catCenterMulEquiv_apply_app_functor z X

/-- On `e.inverse.obj Y`, `e.catCenterRingEquiv.symm w` acts as `e.inverse.map (w.app Y)`. -/
@[simp high, grind =]
theorem catCenterRingEquiv_symm_apply_app_inverse (e : C ≌ D) [e.functor.Additive]
    (w : CatCenter D) (Y : D) :
    (e.catCenterRingEquiv.symm w).app (e.inverse.obj Y) = e.inverse.map (w.app Y) :=
  e.catCenterMulEquiv_symm_apply_app_inverse w Y

/-- The identity equivalence induces the identity ring automorphism of `CatCenter C`. -/
@[simp, grind =]
theorem catCenterRingEquiv_refl :
    (Equivalence.refl (C := C)).catCenterRingEquiv = RingEquiv.refl (CatCenter C) := by
  ext z X; simp

/-- Passing to `e.symm` inverts `e.catCenterRingEquiv`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm (e : C ≌ D) [e.functor.Additive] :
    e.symm.catCenterRingEquiv = e.catCenterRingEquiv.symm := by rfl

/-- Composing equivalences with additive forward functors composes their induced center ring
isomorphisms in diagrammatic order. -/
theorem catCenterRingEquiv_trans (e : C ≌ D) (f : D ≌ E)
    [e.functor.Additive] [f.functor.Additive] :
    (e.trans f).catCenterRingEquiv = e.catCenterRingEquiv.trans f.catCenterRingEquiv := by
  ext z : 1; exact DFunLike.congr_fun (e.catCenterMulEquiv_trans f) z

/-- Elementwise composition formula for `(e.trans f).catCenterRingEquiv`. -/
@[simp, grind =]
theorem catCenterRingEquiv_trans_apply (e : C ≌ D) (f : D ≌ E)
    [e.functor.Additive] [f.functor.Additive] (z : CatCenter C) :
    (e.trans f).catCenterRingEquiv z = f.catCenterRingEquiv (e.catCenterRingEquiv z) := by
  rw [catCenterRingEquiv_trans, RingEquiv.trans_apply]

/-- Naturally isomorphic additive equivalences `e₁, e₂ : C ≌ D` induce the exact same ring
isomorphism `CatCenter C ≃+* CatCenter D`. -/
theorem catCenterRingEquiv_eq_of_iso {e₁ e₂ : C ≌ D}
    [e₁.functor.Additive] [e₂.functor.Additive] (σ : e₁.functor ≅ e₂.functor) :
    e₁.catCenterRingEquiv = e₂.catCenterRingEquiv := by
  ext z : 1; exact DFunLike.congr_fun (catCenterMulEquiv_eq_of_iso σ) z

section Linear

variable {R : Type w} [Ring R] [Linear R C] [Linear R D]

/-- When `e : C ≌ D` has an `R`-linear forward functor between `R`-linear preadditive categories,
`e.catCenterRingEquiv` sends `Linear.toCatCenter R C r` to `Linear.toCatCenter R D r`. -/
@[simp, grind =]
theorem catCenterRingEquiv_toCatCenter (e : C ≌ D) [e.functor.Additive] [e.functor.Linear R]
    (r : R) :
    e.catCenterRingEquiv (Linear.toCatCenter R C r) = Linear.toCatCenter R D r := by
  apply CatCenter.ext_of_essSurj e.functor
  intro X
  simp [CatCenter.app]

/-- Bundled ring homomorphism compatibility of `e.catCenterRingEquiv` with `Linear.toCatCenter`. -/
@[simp, grind =]
theorem catCenterRingEquiv_comp_toCatCenter (e : C ≌ D) [e.functor.Additive] [e.functor.Linear R] :
    (e.catCenterRingEquiv : CatCenter C →+* CatCenter D).comp (Linear.toCatCenter R C) =
      Linear.toCatCenter R D := by
  ext r : 1; exact e.catCenterRingEquiv_toCatCenter r

end Linear

/-- Every equivalence `e : C ≌ D` between preadditive categories is automatically additive on its
forward functor whenever `C` has binary products. -/
theorem functor_additive_of_hasBinaryProducts [Limits.HasBinaryProducts C] (e : C ≌ D) :
    e.functor.Additive :=
  Functor.additive_of_preserves_binary_products e.functor

/-- Every equivalence `e : C ≌ D` between preadditive categories is automatically additive on its
inverse functor whenever `C` has binary products. -/
theorem inverse_additive_of_hasBinaryProducts [Limits.HasBinaryProducts C] (e : C ≌ D) :
    e.inverse.Additive := by
  have : e.functor.Additive := e.functor_additive_of_hasBinaryProducts
  infer_instance

end PreadditiveAndLinear

end Equivalence

namespace CatCenter

noncomputable section AutoequivalenceRingAction

/-- On any preadditive category `C` with binary products, every self-equivalence is automatically
additive, lifting `CatCenter.autoequivalenceAction C` to a canonical group homomorphism
`AutoequivalenceClass C →* RingAut (CatCenter C)`. -/
def autoequivalenceRingAction (C : Type u) [Category.{v} C]
    [Preadditive C] [Limits.HasBinaryProducts C] :
    AutoequivalenceClass C →* RingAut (CatCenter C) where
  toFun x :=
    have : (autoequivalenceRep x).functor.Additive :=
      (autoequivalenceRep x).functor_additive_of_hasBinaryProducts
    (autoequivalenceRep x).catCenterRingEquiv
  map_one' := by ext z : 1; exact DFunLike.congr_fun (autoequivalenceAction C).map_one z
  map_mul' x y := by ext z : 1; exact DFunLike.congr_fun ((autoequivalenceAction C).map_mul x y) z

section API

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasBinaryProducts C]

/-- Representative witness characterizing `CatCenter.autoequivalenceRingAction C x`. -/
theorem autoequivalenceRingAction_def (x : AutoequivalenceClass C) :
    ∃ (e : C ≌ C) (_ : e.functor.Additive),
      e.toAutoequivalenceClass = x ∧ autoequivalenceRingAction C x = e.catCenterRingEquiv :=
  ⟨autoequivalenceRep x, (autoequivalenceRep x).functor_additive_of_hasBinaryProducts,
    autoequivalenceRep_spec x, rfl⟩

/-- Underlying `MulEquiv` of `CatCenter.autoequivalenceRingAction C x`. -/
@[simp, grind =]
theorem autoequivalenceRingAction_toMulEquiv (x : AutoequivalenceClass C) :
    (autoequivalenceRingAction C x : CatCenter C ≃* CatCenter C) = autoequivalenceAction C x := by
  rfl

/-- Applying `CatCenter.autoequivalenceRingAction C x` agrees with `autoequivalenceAction C x`. -/
@[simp, grind =]
theorem autoequivalenceRingAction_apply (x : AutoequivalenceClass C) (z : CatCenter C) :
    autoequivalenceRingAction C x z = autoequivalenceAction C x z := by rfl

/-- Evaluating `autoequivalenceRingAction C` at the class of an additive self-equivalence `e`
recovers `e.catCenterRingEquiv`. -/
@[simp, grind =]
theorem autoequivalenceRingAction_toAutoequivalenceClass (e : C ≌ C) [e.functor.Additive] :
    autoequivalenceRingAction C e.toAutoequivalenceClass = e.catCenterRingEquiv := by
  ext z : 1; exact DFunLike.congr_fun (autoequivalenceAction_toAutoequivalenceClass e) z

/-- Transport equivariance of `CatCenter.autoequivalenceRingAction` along an equivalence
`f : C ≌ D` between preadditive categories with binary products. -/
theorem autoequivalenceRingAction_autoequivalenceClassCongr_apply
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Limits.HasBinaryProducts D]
    (f : C ≌ D) [f.functor.Additive] (x : AutoequivalenceClass C) (z : CatCenter C) :
    autoequivalenceRingAction D (f.autoequivalenceClassCongr x) (f.catCenterRingEquiv z) =
      f.catCenterRingEquiv (autoequivalenceRingAction C x z) :=
  autoequivalenceAction_autoequivalenceClassCongr_apply f x z

end API

end AutoequivalenceRingAction

/-! ### Section 5: Opposite, One-Object (`SingleObj`), and Product Category Centers -/

section Opposite

/-- The categorical center of `C` is canonically isomorphic as a monoid to the categorical center
of `Cᵒᵖ`, sending `z` to `X ↦ (z.app X.unop).op`. -/
def opMulEquiv (C : Type u) [Category.{v} C] : CatCenter C ≃* CatCenter Cᵒᵖ where
  toFun z := End.of
    { app := fun X ↦ (z.app X.unop).op
      naturality := fun {_ _} f ↦ Quiver.Hom.unop_inj (z.naturality f.unop).symm }
  invFun w := End.of
    { app := fun X ↦ (w.app (Opposite.op X)).unop
      naturality := fun {_ _} f ↦ Quiver.Hom.op_inj (w.naturality f.op).symm }
  left_inv _ := CatCenter.ext _ _ fun _ ↦ rfl
  right_inv _ := CatCenter.ext _ _ fun _ ↦ rfl
  map_mul' z₁ z₂ := by
    refine CatCenter.ext _ _ fun X ↦ ?_
    change ((z₁ * z₂).app X.unop).op = (z₂.app X.unop).op ≫ (z₁.app X.unop).op
    rw [CatCenter.mul_app, op_comp]

/-- Explicit natural-transformation component of `CatCenter.opMulEquiv C z`. -/
theorem opMulEquiv_def (C : Type u) [Category.{v} C] (z : CatCenter C) (X : Cᵒᵖ) :
    (opMulEquiv C z).asHom.app X = (z.app X.unop).op := by rfl

/-- Componentwise evaluation of `CatCenter.opMulEquiv C z` at `X : Cᵒᵖ`. -/
@[simp, grind =]
theorem opMulEquiv_apply_app {C : Type u} [Category.{v} C] (z : CatCenter C) (X : Cᵒᵖ) :
    (opMulEquiv C z).app X = (z.app X.unop).op := by rfl

/-- Componentwise evaluation of `(CatCenter.opMulEquiv C).symm w` at `X : C`. -/
@[simp, grind =]
theorem opMulEquiv_symm_apply_app {C : Type u} [Category.{v} C] (w : CatCenter Cᵒᵖ) (X : C) :
    ((opMulEquiv C).symm w).app X = (w.app (Opposite.op X)).unop := by rfl

/-- When `C` is preadditive, `CatCenter.opMulEquiv C` upgrades to a canonical ring isomorphism
`CatCenter C ≃+* CatCenter Cᵒᵖ`. -/
def opRingEquiv (C : Type u) [Category.{v} C] [Preadditive C] : CatCenter C ≃+* CatCenter Cᵒᵖ where
  __ := opMulEquiv C
  map_add' z₁ z₂ := by
    refine CatCenter.ext _ _ fun X ↦ ?_
    change ((z₁ + z₂).app X.unop).op = (z₁.app X.unop).op + (z₂.app X.unop).op
    simp

/-- `CatCenter.opRingEquiv C` agrees pointwise with `CatCenter.opMulEquiv C`. -/
theorem opRingEquiv_def (C : Type u) [Category.{v} C] [Preadditive C] (z : CatCenter C) :
    opRingEquiv C z = opMulEquiv C z := by rfl

/-- Underlying `MulEquiv` of `CatCenter.opRingEquiv C`. -/
@[simp, grind =]
theorem opRingEquiv_toMulEquiv (C : Type u) [Category.{v} C] [Preadditive C] :
    (opRingEquiv C : CatCenter C ≃* CatCenter Cᵒᵖ) = opMulEquiv C := by rfl

/-- Componentwise evaluation of `CatCenter.opRingEquiv C z` at `X : Cᵒᵖ`. -/
@[simp, grind =]
theorem opRingEquiv_apply_app {C : Type u} [Category.{v} C] [Preadditive C]
    (z : CatCenter C) (X : Cᵒᵖ) :
    (opRingEquiv C z).app X = (z.app X.unop).op := by rfl

/-- Componentwise evaluation of `(CatCenter.opRingEquiv C).symm w` at `X : C`. -/
@[simp, grind =]
theorem opRingEquiv_symm_apply_app {C : Type u} [Category.{v} C] [Preadditive C]
    (w : CatCenter Cᵒᵖ) (X : C) :
    ((opRingEquiv C).symm w).app X = (w.app (Opposite.op X)).unop := by rfl

end Opposite

section SingleObj

/-- For any monoid `M`, `CatCenter (SingleObj M)` is canonically isomorphic as a monoid to the
monoid center `Submonoid.center M`. -/
def singleObjMulEquiv (M : Type u) [Monoid M] :
    CatCenter (SingleObj M) ≃* Submonoid.center M where
  toFun z :=
    ⟨z.app (SingleObj.star M), Submonoid.mem_center_iff.2 fun x ↦
      (z.naturality (X := SingleObj.star M) (Y := SingleObj.star M) x).symm⟩
  invFun m := End.of
    { app := fun _ ↦ m.val
      naturality := fun {_ _} x ↦ (Submonoid.mem_center_iff.1 m.property x).symm }
  left_inv _ := by ext ⟨⟩; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl

/-- Explicit definition of `CatCenter.singleObjMulEquiv M z`. -/
theorem singleObjMulEquiv_def (M : Type u) [Monoid M] (z : CatCenter (SingleObj M)) :
    singleObjMulEquiv M z =
      ⟨z.app (SingleObj.star M), Submonoid.mem_center_iff.2 fun x ↦
        (z.naturality (X := SingleObj.star M) (Y := SingleObj.star M) x).symm⟩ := by rfl

/-- Underlying element in `M` of `CatCenter.singleObjMulEquiv M z`. -/
@[simp, grind =]
theorem singleObjMulEquiv_apply_coe {M : Type u} [Monoid M] (z : CatCenter (SingleObj M)) :
    (singleObjMulEquiv M z : M) = z.app (SingleObj.star M) := by rfl

/-- Componentwise evaluation of `(CatCenter.singleObjMulEquiv M).symm m` at `X : SingleObj M`. -/
@[simp, grind =]
theorem singleObjMulEquiv_symm_apply_app {M : Type u} [Monoid M]
    (m : Submonoid.center M) (X : SingleObj M) :
    ((singleObjMulEquiv M).symm m).app X = (m : M) := by rfl

end SingleObj

section Products

/-- For arbitrary categories `C` and `D`, componentwise action `(z, w) ↦ ((X, Y) ↦ (z_X, w_Y))`
defines a canonical monoid homomorphism `CatCenter C × CatCenter D →* CatCenter (C × D)`. -/
def prodMonoidHom (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    CatCenter C × CatCenter D →* CatCenter (C × D) where
  toFun p := End.of
    { app := fun X ↦ (p.1.app X.1, p.2.app X.2)
      naturality := fun {_ _} f ↦ Prod.hom_ext (p.1.naturality f.1) (p.2.naturality f.2) }
  map_one' := by ext X <;> rfl
  map_mul' _ _ := by ext X <;> rfl

/-- Explicit natural-transformation component of `CatCenter.prodMonoidHom C D p`. -/
theorem prodMonoidHom_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (p : CatCenter C × CatCenter D) (X : C × D) :
    (prodMonoidHom C D p).asHom.app X = (p.1.app X.1, p.2.app X.2) := by rfl

/-- Componentwise evaluation of `CatCenter.prodMonoidHom C D p` at `X : C × D`. -/
@[simp, grind =]
theorem prodMonoidHom_apply_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (p : CatCenter C × CatCenter D) (X : C × D) :
    (prodMonoidHom C D p).app X = (p.1.app X.1, p.2.app X.2) := by rfl

/-- Whenever both factor categories `C` and `D` are nonempty, `CatCenter.prodMonoidHom C D` is
injective (even without zero morphisms). -/
theorem injective_prodMonoidHom (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [Nonempty C] [Nonempty D] :
    Function.Injective (prodMonoidHom C D) := by
  obtain ⟨X₀⟩ := ‹Nonempty C›
  obtain ⟨Y₀⟩ := ‹Nonempty D›
  intro p q hpq
  ext X
  · exact congrArg _root_.Prod.fst (congrArg (fun u ↦ u.app (X, Y₀)) hpq)
  · exact congrArg _root_.Prod.snd (congrArg (fun u ↦ u.app (X₀, X)) hpq)

/-- Under `Prod.braiding C C`, `(Prod.braiding C C).catCenterMulEquiv` interchanges the two
coordinates of `CatCenter.prodMonoidHom C C (z, w)`. -/
theorem braiding_catCenterMulEquiv_prodMonoidHom {C : Type u} [Category.{v} C]
    (z w : CatCenter C) :
    (Prod.braiding C C).catCenterMulEquiv (prodMonoidHom C C (z, w)) =
      prodMonoidHom C C (w, z) := by
  apply ext_of_essSurj (Prod.braiding C C).functor
  rintro ⟨X₁, X₂⟩
  rw [Equivalence.catCenterMulEquiv_apply_app_functor]
  rfl

section ZeroMorphisms

private lemma fst_app_eq_of_hasZeroMorphisms {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Limits.HasZeroMorphisms D]
    (u : CatCenter (C × D)) (X : C) (Y₁ Y₂ : D) :
    (u.app (X, Y₁)).1 = (u.app (X, Y₂)).1 := by
  have h := congrArg _root_.Prod.fst (u.naturality ((𝟙 X, (0 : Y₁ ⟶ Y₂)) : (X, Y₁) ⟶ (X, Y₂)))
  dsimp at h; simpa using h.symm

private lemma snd_app_eq_of_hasZeroMorphisms {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Limits.HasZeroMorphisms C]
    (u : CatCenter (C × D)) (X₁ X₂ : C) (Y : D) :
    (u.app (X₁, Y)).2 = (u.app (X₂, Y)).2 := by
  have h := congrArg _root_.Prod.snd (u.naturality (((0 : X₁ ⟶ X₂), 𝟙 Y) : (X₁, Y) ⟶ (X₂, Y)))
  dsimp at h; simpa using h.symm

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
  [Nonempty C] [Nonempty D] [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]

private noncomputable def prodInvFst (u : CatCenter (C × D)) : CatCenter C :=
  let Y₀ : D := Classical.arbitrary D
  End.of
    { app := fun X ↦ (u.app (X, Y₀)).1
      naturality := fun {X₁ X₂} f ↦ by
        simpa using congrArg _root_.Prod.fst (u.naturality ((f, 𝟙 Y₀) : (X₁, Y₀) ⟶ (X₂, Y₀))) }

private noncomputable def prodInvSnd (u : CatCenter (C × D)) : CatCenter D :=
  let X₀ : C := Classical.arbitrary C
  End.of
    { app := fun Y ↦ (u.app (X₀, Y)).2
      naturality := fun {Y₁ Y₂} g ↦ by
        simpa using congrArg _root_.Prod.snd (u.naturality ((𝟙 X₀, g) : (X₀, Y₁) ⟶ (X₀, Y₂))) }

/-- Whenever `C` and `D` are nonempty categories equipped with zero morphisms, componentwise action
upgrades `CatCenter.prodMonoidHom C D` to a canonical monoid isomorphism
`CatCenter C × CatCenter D ≃* CatCenter (C × D)`. -/
noncomputable def prodMulEquiv : CatCenter C × CatCenter D ≃* CatCenter (C × D) where
  toFun := prodMonoidHom C D
  invFun u := (prodInvFst C D u, prodInvSnd C D u)
  left_inv _ := by ext X <;> rfl
  right_inv u := by
    ext ⟨X, Y⟩
    · exact fst_app_eq_of_hasZeroMorphisms u X (Classical.arbitrary D) Y
    · exact snd_app_eq_of_hasZeroMorphisms u (Classical.arbitrary C) X Y
  map_mul' := (prodMonoidHom C D).map_mul

/-- `CatCenter.prodMulEquiv C D` agrees on elements with `CatCenter.prodMonoidHom C D`. -/
theorem prodMulEquiv_def (p : CatCenter C × CatCenter D) :
    prodMulEquiv C D p = prodMonoidHom C D p := by rfl

/-- Underlying `MonoidHom` of `CatCenter.prodMulEquiv C D`. -/
@[simp, grind =]
theorem prodMulEquiv_toMonoidHom :
    (prodMulEquiv C D : CatCenter C × CatCenter D →* CatCenter (C × D)) = prodMonoidHom C D := by
  rfl

/-- Componentwise evaluation of `CatCenter.prodMulEquiv C D p` at `X : C × D`. -/
@[simp, grind =]
theorem prodMulEquiv_apply_app (p : CatCenter C × CatCenter D) (X : C × D) :
    (prodMulEquiv C D p).app X = (p.1.app X.1, p.2.app X.2) := by rfl

/-- First factor of `(CatCenter.prodMulEquiv C D).symm u` evaluated at `X : C` and any `Y : D`. -/
theorem prodMulEquiv_symm_apply_fst_app (u : CatCenter (C × D)) (X : C) (Y : D) :
    ((prodMulEquiv C D).symm u).1.app X = (u.app (X, Y)).1 :=
  fst_app_eq_of_hasZeroMorphisms u X (Classical.arbitrary D) Y

/-- Second factor of `(CatCenter.prodMulEquiv C D).symm u` evaluated at any `X : C` and `Y : D`. -/
theorem prodMulEquiv_symm_apply_snd_app (u : CatCenter (C × D)) (X : C) (Y : D) :
    ((prodMulEquiv C D).symm u).2.app Y = (u.app (X, Y)).2 :=
  snd_app_eq_of_hasZeroMorphisms u (Classical.arbitrary C) X Y

end ZeroMorphisms

section PreadditiveProducts

/-- The forward functor of `Prod.braiding C D` between preadditive categories is additive. -/
instance instAdditiveBraidingFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive C] [Preadditive D] :
    (Prod.braiding C D).functor.Additive where
  map_add := rfl

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
  [Nonempty C] [Nonempty D] [Preadditive C] [Preadditive D]

/-- Whenever `C` and `D` are nonempty preadditive categories, `CatCenter.prodMulEquiv C D` upgrades
to a canonical ring isomorphism `CatCenter C × CatCenter D ≃+* CatCenter (C × D)`. -/
noncomputable def prodRingEquiv : CatCenter C × CatCenter D ≃+* CatCenter (C × D) where
  __ := prodMulEquiv C D
  map_add' _ _ := by ext X <;> rfl

/-- `CatCenter.prodRingEquiv C D` agrees on elements with `CatCenter.prodMulEquiv C D`. -/
theorem prodRingEquiv_def (p : CatCenter C × CatCenter D) :
    prodRingEquiv C D p = prodMulEquiv C D p := by rfl

/-- Underlying `MulEquiv` of `CatCenter.prodRingEquiv C D`. -/
@[simp, grind =]
theorem prodRingEquiv_toMulEquiv :
    (prodRingEquiv C D : CatCenter C × CatCenter D ≃* CatCenter (C × D)) = prodMulEquiv C D := by
  rfl

/-- Componentwise evaluation of `CatCenter.prodRingEquiv C D p` at `X : C × D`. -/
@[simp, grind =]
theorem prodRingEquiv_apply_app (p : CatCenter C × CatCenter D) (X : C × D) :
    (prodRingEquiv C D p).app X = (p.1.app X.1, p.2.app X.2) := by rfl

/-- First factor of `(CatCenter.prodRingEquiv C D).symm u` evaluated at `X : C` and any `Y : D`. -/
theorem prodRingEquiv_symm_apply_fst_app (u : CatCenter (C × D)) (X : C) (Y : D) :
    ((prodRingEquiv C D).symm u).1.app X = (u.app (X, Y)).1 :=
  prodMulEquiv_symm_apply_fst_app C D u X Y

/-- Second factor of `(CatCenter.prodRingEquiv C D).symm u` evaluated at any `X : C` and `Y : D`. -/
theorem prodRingEquiv_symm_apply_snd_app (u : CatCenter (C × D)) (X : C) (Y : D) :
    ((prodRingEquiv C D).symm u).2.app Y = (u.app (X, Y)).2 :=
  prodMulEquiv_symm_apply_snd_app C D u X Y

end PreadditiveProducts

/-- On a nonempty preadditive category `C`, `(Prod.braiding C C).catCenterRingEquiv` interchanges
the two factors of `CatCenter.prodRingEquiv C C (z, w)`. -/
theorem braiding_catCenterRingEquiv_prodRingEquiv
    {C : Type u} [Category.{v} C] [Nonempty C] [Preadditive C] (z w : CatCenter C) :
    (Prod.braiding C C).catCenterRingEquiv (prodRingEquiv C C (z, w)) =
      prodRingEquiv C C (w, z) :=
  braiding_catCenterMulEquiv_prodMonoidHom z w

/-- In any nonempty preadditive category `C`, `prodRingEquiv C C (1, 0)` and
`prodRingEquiv C C (0, 1)` are orthogonal central idempotents summing to `1`. -/
theorem isIdempotentElem_and_mul_eq_zero_prodRingEquiv
    {C : Type u} [Category.{v} C] [Nonempty C] [Preadditive C] :
    IsIdempotentElem (prodRingEquiv C C (1, 0)) ∧
      IsIdempotentElem (prodRingEquiv C C (0, 1)) ∧
      prodRingEquiv C C (1, 0) * prodRingEquiv C C (0, 1) = 0 ∧
      prodRingEquiv C C (0, 1) * prodRingEquiv C C (1, 0) = 0 ∧
      prodRingEquiv C C (1, 0) + prodRingEquiv C C (0, 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change prodRingEquiv C C (1, 0) * prodRingEquiv C C (1, 0) = prodRingEquiv C C (1, 0)
    rw [← map_mul]; simp
  · change prodRingEquiv C C (0, 1) * prodRingEquiv C C (0, 1) = prodRingEquiv C C (0, 1)
    rw [← map_mul]; simp
  · rw [← map_mul]; simp
  · rw [← map_mul]; simp
  · rw [← map_add]; simp

/-- Without zero morphisms, `CatCenter.prodMonoidHom (Discrete Bool) (SingleObj ℕ)` fails to be
surjective even though both factor categories are nonempty. -/
theorem not_surjective_prodMonoidHom_discrete_bool_singleObj_nat :
    ¬ Function.Surjective (prodMonoidHom (Discrete Bool) (SingleObj ℕ)) := by
  intro hsurj
  let u : CatCenter (Discrete Bool × SingleObj ℕ) := End.of
    { app := fun X ↦ (𝟙 X.1, if X.1.as = false then (1 : ℕ) else (2 : ℕ))
      naturality := fun {X Y} f ↦ by
        rcases X with ⟨⟨b₁⟩, ⟨⟩⟩
        rcases Y with ⟨⟨b₂⟩, ⟨⟩⟩
        have hb : b₁ = b₂ := Discrete.eq_of_hom f.1
        subst hb
        apply Prod.hom_ext
        · simp
        · let m : ℕ := f.2
          let c : ℕ := if b₁ = false then 1 else 2
          change c * m = m * c
          exact Nat.mul_comm c m }
  obtain ⟨p, hp⟩ := hsurj u
  have hfalse : p.2.app (SingleObj.star ℕ) = (1 : ℕ) :=
    congrArg _root_.Prod.snd (congrArg (fun w ↦ w.app (Discrete.mk false, SingleObj.star ℕ)) hp)
  have htrue : p.2.app (SingleObj.star ℕ) = (2 : ℕ) :=
    congrArg _root_.Prod.snd (congrArg (fun w ↦ w.app (Discrete.mk true, SingleObj.star ℕ)) hp)
  have h12 : (1 : ℕ) = 2 := hfalse.symm.trans htrue
  omega

end Products

/-! ### Section 6: Nontrivial Autoequivalence Ring-Action Witness on `ModuleCat ℚ × ModuleCat ℚ` -/

noncomputable section ModuleCatWitness

/-- Over any nontrivial ring `R`, the identity `1` and zero `0` of
`CatCenter (ModuleCat.{max u v} R)` are distinct, witnessed on `ULift.{v, u} R` at `1 : R`. -/
private lemma one_ne_zero_moduleCat (R : Type u) [Ring R] [Nontrivial R] :
    (1 : CatCenter (ModuleCat.{max u v} R)) ≠ 0 := by
  intro h
  have h1 : (1 : R) = 0 := congrArg
    (fun z : CatCenter (ModuleCat.{max u v} R) ↦
      ((z.app (ModuleCat.of R (ULift.{v, u} R))).hom (ULift.up (1 : R))).down) h
  exact one_ne_zero h1

/-- In `CatCenter (ModuleCat ℚ × ModuleCat ℚ)`, the two orthogonal central idempotents
`prodRingEquiv _ _ (1, 0)` and `prodRingEquiv _ _ (0, 1)` are distinct. -/
theorem prodRingEquiv_one_zero_ne_zero_one_moduleCat_rat :
    prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (1, 0) ≠
      prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (0, 1) := by
  intro h
  have hpair := (prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ)).injective h
  exact one_ne_zero_moduleCat.{v, 0} ℚ (congrArg _root_.Prod.fst hpair)

/-- The autoequivalence ring action of `(Prod.braiding _ _).toAutoequivalenceClass` on
`CatCenter (ModuleCat ℚ × ModuleCat ℚ)` sends `(1, 0)` to `(0, 1)`. -/
theorem autoequivalenceRingAction_braiding_one_zero_moduleCat_rat :
    autoequivalenceRingAction (ModuleCat.{v} ℚ × ModuleCat.{v} ℚ)
        (Prod.braiding (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ)).toAutoequivalenceClass
        (prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (1, 0)) =
      prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (0, 1) := by
  rw [autoequivalenceRingAction_toAutoequivalenceClass]
  exact braiding_catCenterRingEquiv_prodRingEquiv 1 0

/-- The autoequivalence ring action of `(Prod.braiding _ _).toAutoequivalenceClass` on
`CatCenter (ModuleCat ℚ × ModuleCat ℚ)` sends `(0, 1)` to `(1, 0)`. -/
theorem autoequivalenceRingAction_braiding_zero_one_moduleCat_rat :
    autoequivalenceRingAction (ModuleCat.{v} ℚ × ModuleCat.{v} ℚ)
        (Prod.braiding (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ)).toAutoequivalenceClass
        (prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (0, 1)) =
      prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (1, 0) := by
  rw [autoequivalenceRingAction_toAutoequivalenceClass]
  exact braiding_catCenterRingEquiv_prodRingEquiv 0 1

/-- On `ModuleCat ℚ × ModuleCat ℚ`, `CatCenter.autoequivalenceRingAction` evaluated at the swap
autoequivalence class `(Prod.braiding (ModuleCat ℚ) (ModuleCat ℚ)).toAutoequivalenceClass` is
nontrivial (`≠ 1`). -/
theorem autoequivalenceRingAction_braiding_ne_one_moduleCat_rat :
    autoequivalenceRingAction (ModuleCat.{v} ℚ × ModuleCat.{v} ℚ)
        (Prod.braiding (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ)).toAutoequivalenceClass ≠ 1 := by
  intro h
  have heval :
      autoequivalenceRingAction (ModuleCat.{v} ℚ × ModuleCat.{v} ℚ)
          (Prod.braiding (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ)).toAutoequivalenceClass
          (prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (1, 0)) =
        prodRingEquiv (ModuleCat.{v} ℚ) (ModuleCat.{v} ℚ) (1, 0) := by
    rw [h]; rfl
  rw [autoequivalenceRingAction_braiding_one_zero_moduleCat_rat] at heval
  exact prodRingEquiv_one_zero_ne_zero_one_moduleCat_rat heval.symm

end ModuleCatWitness

end CatCenter

end CategoryTheory
