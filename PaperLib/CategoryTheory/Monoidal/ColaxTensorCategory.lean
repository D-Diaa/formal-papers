/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic

/-!
# Colax Tensor Categories

This module develops the categorical theory of **colax tensor categories** over a base symmetric
monoidal category `S`, together with colax tensor functors, colax tensor natural transformations,
the induced right `S`-action and equivariance morphisms, and the functorial construction of colax
tensor functors from cocommutative comonoids.

All results are proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.ColaxTensorCategory`, `CategoryTheory.ColaxTensorCategory.id`,
  `CategoryTheory.ColaxTensorCategory.ofBraided`, `CategoryTheory.ColaxTensorCategory.IsStrong`,
  `CategoryTheory.ColaxTensorCategory.baseMonoidalOfIsStrong`.
* `CategoryTheory.ColaxTensorFunctor`, `CategoryTheory.ColaxTensorFunctor.id`,
  `CategoryTheory.ColaxTensorFunctor.comp`.
* `CategoryTheory.ColaxTensorNatTrans`, `CategoryTheory.ColaxTensorNatTrans.instCategory`,
  `CategoryTheory.ColaxTensorNatTrans.isoMk`, `CategoryTheory.ColaxTensorNatTrans.whiskerLeft`,
  `CategoryTheory.ColaxTensorNatTrans.whiskerRight`.
* `CategoryTheory.ColaxTensorCategory.coactObj`, `CategoryTheory.ColaxTensorCategory.coactMap`,
  `CategoryTheory.ColaxTensorFunctor.equivariance`.
* `CategoryTheory.ColaxTensorCategory.ofCommComonFunctor`,
  `CategoryTheory.ColaxTensorCategory.ofCommComon`,
  `CategoryTheory.ColaxTensorCategory.ofCommComonMap`.

## Main results

* `CategoryTheory.ColaxTensorCategory.isStrong_id`,
  `CategoryTheory.ColaxTensorCategory.isStrong_ofBraided`: strength of the identity and braided
  colax tensor categories.
* `CategoryTheory.ColaxTensorFunctor.equivariance_natural`,
  `CategoryTheory.ColaxTensorFunctor.equivariance_natural_left`,
  `CategoryTheory.ColaxTensorFunctor.equivariance_natural_right`,
  `CategoryTheory.ColaxTensorFunctor.equivariance_id`,
  `CategoryTheory.ColaxTensorFunctor.equivariance_comp`,
  `CategoryTheory.ColaxTensorFunctor.equivariance_natTrans`: naturality and functoriality of
  right `S`-equivariance.
* Sharpness witnesses on `Type u`: `CategoryTheory.ColaxTensorCategory.isStrong_id_type`,
  `CategoryTheory.ColaxTensorCategory.not_isStrong_bool`, and
  `CategoryTheory.ColaxTensorNatTrans.not_exists_lift_boolSwap`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998,
  doi:10.1007/978-1-4612-9839-7.
* G. Janelidze and G. M. Kelly, *A Note on Actions of a Monoidal Category*, Theory and
  Applications of Categories 9 (2001), 61–91, doi:10.70930/tac/raeo06rq.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, AMS, 2010,
  doi:10.1090/crmm/029.
-/

public section

universe u u₁ u₂ u₃ u₄ v v₁ v₂ v₃ v₄

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal CategoryTheory.ComonObj

namespace CategoryTheory

/-! ### 1. Colax tensor categories -/

section ColaxTensorCategory

/-- A **colax tensor category** over a symmetric monoidal category `S` consists of a symmetric
monoidal category `obj` together with an oplax braided monoidal base functor `base : S ⥤ obj`. -/
structure ColaxTensorCategory.{uObj, vObj, uBase, vBase} (S : Type uBase) [Category.{vBase} S]
    [MonoidalCategory S] [SymmetricCategory S] where
  /-- The underlying category. -/
  obj : Type uObj
  /-- The category instance on `obj`. -/
  [instCategory : Category.{vObj} obj]
  /-- The monoidal category instance on `obj`. -/
  [instMonoidal : MonoidalCategory obj]
  /-- The symmetric monoidal instance on `obj`. -/
  [instSymmetric : SymmetricCategory obj]
  /-- The oplax braided monoidal base functor from `S`. -/
  base : S ⥤ obj
  /-- The oplax monoidal structure on `base`. -/
  [instOplaxMonoidal : base.OplaxMonoidal]
  /-- The oplax braided property of `base`. -/
  [instOplaxBraided : base.OplaxBraided]

attribute [instance] ColaxTensorCategory.instCategory ColaxTensorCategory.instMonoidal
  ColaxTensorCategory.instSymmetric ColaxTensorCategory.instOplaxMonoidal
  ColaxTensorCategory.instOplaxBraided

namespace ColaxTensorCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

/-- A colax tensor category `t` over `S` is **strong** if the oplax monoidal structure morphisms
`η t.base` and `δ t.base x y` of its base functor are all isomorphisms. -/
@[expose]
def IsStrong (t : ColaxTensorCategory.{u₂, v₂} S) : Prop :=
  IsIso (OplaxMonoidal.η t.base) ∧ ∀ x y : S, IsIso (OplaxMonoidal.δ t.base x y)

@[simp, grind =]
lemma isStrong_iff (t : ColaxTensorCategory.{u₂, v₂} S) :
    t.IsStrong ↔ IsIso (OplaxMonoidal.η t.base) ∧ ∀ x y : S, IsIso (OplaxMonoidal.δ t.base x y) :=
  Iff.rfl

/-- A strong colax tensor category upgrades its base functor to a strong monoidal functor. -/
@[expose, instance_reducible] noncomputable def baseMonoidalOfIsStrong
    (t : ColaxTensorCategory.{u₂, v₂} S) (h : t.IsStrong) : t.base.Monoidal :=
  have : IsIso (OplaxMonoidal.η t.base) := h.1
  have : ∀ x y : S, IsIso (OplaxMonoidal.δ t.base x y) := h.2
  Functor.Monoidal.ofOplaxMonoidal t.base

lemma baseMonoidalOfIsStrong_def
    (t : ColaxTensorCategory.{u₂, v₂} S) (h : t.IsStrong) :
    t.baseMonoidalOfIsStrong h =
      (have : IsIso (OplaxMonoidal.η t.base) := h.1
      have : ∀ x y : S, IsIso (OplaxMonoidal.δ t.base x y) := h.2
      Functor.Monoidal.ofOplaxMonoidal t.base) :=
  rfl

@[simp]
lemma baseMonoidalOfIsStrong_η
    (t : ColaxTensorCategory.{u₂, v₂} S) (h : t.IsStrong) :
    @OplaxMonoidal.η S _ _ t.obj _ _ t.base (t.baseMonoidalOfIsStrong h).toOplaxMonoidal =
      OplaxMonoidal.η t.base :=
  rfl

@[simp]
lemma baseMonoidalOfIsStrong_δ
    (t : ColaxTensorCategory.{u₂, v₂} S) (h : t.IsStrong) (x y : S) :
    @OplaxMonoidal.δ S _ _ t.obj _ _ t.base (t.baseMonoidalOfIsStrong h).toOplaxMonoidal x y =
      OplaxMonoidal.δ t.base x y :=
  rfl

variable (S)

/-- The identity colax tensor category on `S`, with base functor `𝟭 S`. -/
abbrev id : ColaxTensorCategory.{u₁, v₁} S where
  obj := S
  base := 𝟭 S

lemma id_obj : (ColaxTensorCategory.id S).obj = S := rfl

lemma id_base : (ColaxTensorCategory.id S).base = 𝟭 S := rfl

/-- The identity colax tensor category on `S` is strong. -/
theorem isStrong_id : (ColaxTensorCategory.id S).IsStrong :=
  ⟨inferInstance, fun _ _ ↦ inferInstance⟩

/-- Construct a colax tensor category over `S` from a symmetric monoidal category `C` and a
braided strong monoidal functor `F : S ⥤ C`. -/
abbrev ofBraided (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : S ⥤ C) [F.Braided] : ColaxTensorCategory.{u₂, v₂} S where
  obj := C
  base := F

lemma ofBraided_obj (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : S ⥤ C) [F.Braided] :
    (ColaxTensorCategory.ofBraided S C F).obj = C := rfl

lemma ofBraided_base (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : S ⥤ C) [F.Braided] :
    (ColaxTensorCategory.ofBraided S C F).base = F := rfl

/-- Any colax tensor category constructed from a braided strong monoidal functor is strong. -/
theorem isStrong_ofBraided (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : S ⥤ C) [F.Braided] :
    (ColaxTensorCategory.ofBraided S C F).IsStrong :=
  ⟨inferInstance, fun _ _ ↦ inferInstance⟩

end ColaxTensorCategory

end ColaxTensorCategory

/-! ### 2. Colax tensor functors -/

section ColaxTensorFunctor

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

/-- A **colax tensor functor** from `t'` to `t` over `S` is an oplax braided monoidal functor
`functor : t'.obj ⥤ t.obj` equipped with an oplax monoidal compatibility natural transformation
`compat : t'.base ⋙ functor ⟶ t.base`. -/
structure ColaxTensorFunctor (t' : ColaxTensorCategory.{u₂, v₂} S)
    (t : ColaxTensorCategory.{u₃, v₃} S) where
  /-- The underlying functor between the symmetric monoidal categories. -/
  functor : t'.obj ⥤ t.obj
  /-- The oplax monoidal structure on `functor`. -/
  [instOplaxMonoidal : functor.OplaxMonoidal]
  /-- The oplax braided property of `functor`. -/
  [instOplaxBraided : functor.OplaxBraided]
  /-- The oplax monoidal compatibility transformation `t'.base ⋙ functor ⟶ t.base`. -/
  compat : t'.base ⋙ functor ⟶ t.base
  /-- `compat` is oplax monoidal. -/
  [instIsOplaxMonoidal : NatTrans.IsOplaxMonoidal compat]

attribute [instance] ColaxTensorFunctor.instOplaxMonoidal ColaxTensorFunctor.instOplaxBraided
  ColaxTensorFunctor.instIsOplaxMonoidal

namespace ColaxTensorFunctor

/-- The identity colax tensor functor on a colax tensor category `t`. -/
@[expose] def id (t : ColaxTensorCategory.{u₂, v₂} S) : ColaxTensorFunctor t t where
  functor := 𝟭 t.obj
  compat := t.base.rightUnitor.hom

@[simp] lemma id_functor (t : ColaxTensorCategory.{u₂, v₂} S) :
    (ColaxTensorFunctor.id t).functor = 𝟭 t.obj := rfl

@[simp] lemma id_compat (t : ColaxTensorCategory.{u₂, v₂} S) :
    (ColaxTensorFunctor.id t).compat = t.base.rightUnitor.hom := rfl

@[simp] lemma id_compat_app (t : ColaxTensorCategory.{u₂, v₂} S) (z : S) :
    (ColaxTensorFunctor.id t).compat.app z = 𝟙 (t.base.obj z) := rfl

variable {t'' : ColaxTensorCategory.{u₂, v₂} S} {t' : ColaxTensorCategory.{u₃, v₃} S}
  {t : ColaxTensorCategory.{u₄, v₄} S}

/-- Composition of colax tensor functors. -/
@[expose] def comp (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t) :
    ColaxTensorFunctor t'' t where
  functor := f'.functor ⋙ f.functor
  compat := (Functor.associator t''.base f'.functor f.functor).inv ≫
    Functor.whiskerRight f'.compat f.functor ≫ f.compat

@[simp] lemma comp_functor (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t) :
    (f'.comp f).functor = f'.functor ⋙ f.functor := rfl

@[simp] lemma comp_compat (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t) :
    (f'.comp f).compat = (Functor.associator t''.base f'.functor f.functor).inv ≫
      Functor.whiskerRight f'.compat f.functor ≫ f.compat := rfl

lemma comp_compat_app (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t)
    (z : S) :
    (f'.comp f).compat.app z = f.functor.map (f'.compat.app z) ≫ f.compat.app z := by
  simp

end ColaxTensorFunctor

end ColaxTensorFunctor

/-! ### 3. Colax tensor natural transformations and 2-categorical operations -/

section ColaxTensorNatTrans

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

/-- A **colax tensor natural transformation** between colax tensor functors `f, g : t' ⟶ t` is an
oplax monoidal natural transformation `hom : f.functor ⟶ g.functor` compatible with the base
functor comparison transformations. -/
structure ColaxTensorNatTrans {t' : ColaxTensorCategory.{u₂, v₂} S}
    {t : ColaxTensorCategory.{u₃, v₃} S} (f g : ColaxTensorFunctor t' t) where
  /-- The underlying natural transformation. -/
  hom : f.functor ⟶ g.functor
  /-- `hom` is oplax monoidal. -/
  [instIsOplaxMonoidal : NatTrans.IsOplaxMonoidal hom]
  /-- Compatibility with `f.compat` and `g.compat`. -/
  compat_eq : Functor.whiskerLeft t'.base hom ≫ g.compat = f.compat := by cat_disch

attribute [instance] ColaxTensorNatTrans.instIsOplaxMonoidal
attribute [reassoc (attr := simp)] ColaxTensorNatTrans.compat_eq

namespace ColaxTensorNatTrans

variable {t'' : ColaxTensorCategory.{u₂, v₂} S} {t' : ColaxTensorCategory.{u₃, v₃} S}
  {t : ColaxTensorCategory.{u₄, v₄} S}

@[reassoc (attr := simp)]
lemma compat_eq_app {f g : ColaxTensorFunctor t' t} (α : ColaxTensorNatTrans f g) (z : S) :
    α.hom.app (t'.base.obj z) ≫ g.compat.app z = f.compat.app z := by
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using
    congrArg (fun τ ↦ τ.app z) α.compat_eq

@[ext]
lemma ext {f g : ColaxTensorFunctor t' t} {α β : ColaxTensorNatTrans f g}
    (h : α.hom = β.hom) : α = β := by
  cases α; cases β; cases h; rfl

/-- Category structure on `ColaxTensorFunctor t' t` with morphisms `ColaxTensorNatTrans`. -/
instance instCategory : Category (ColaxTensorFunctor t' t) where
  Hom f g := ColaxTensorNatTrans f g
  id f := { hom := 𝟙 f.functor, compat_eq := by simp }
  comp α β :=
    { hom := α.hom ≫ β.hom
      compat_eq := by rw [Functor.whiskerLeft_comp, Category.assoc, β.compat_eq, α.compat_eq] }
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[ext]
lemma hom_ext {f g : ColaxTensorFunctor t' t} {α β : f ⟶ g} (h : α.hom = β.hom) : α = β :=
  ext h

@[simp] lemma id_hom (f : ColaxTensorFunctor t' t) : (𝟙 f : f ⟶ f).hom = 𝟙 f.functor := rfl

@[simp] lemma comp_hom {f g h : ColaxTensorFunctor t' t} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Construct an isomorphism of colax tensor functors from an oplax monoidal natural isomorphism
between their underlying functors that respects `compat`. -/
@[expose] def isoMk {f g : ColaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsOplaxMonoidal e.hom]
    (h : Functor.whiskerLeft t'.base e.hom ≫ g.compat = f.compat) : f ≅ g where
  hom := { hom := e.hom, compat_eq := h }
  inv :=
    { hom := e.inv
      compat_eq := by
        rw [← h, ← Functor.whiskerLeft_comp_assoc, Iso.inv_hom_id, Functor.whiskerLeft_id',
          Category.id_comp] }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp] lemma isoMk_hom_hom {f g : ColaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsOplaxMonoidal e.hom]
    (h : Functor.whiskerLeft t'.base e.hom ≫ g.compat = f.compat) :
    (isoMk e h).hom.hom = e.hom := rfl

@[simp] lemma isoMk_inv_hom {f g : ColaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsOplaxMonoidal e.hom]
    (h : Functor.whiskerLeft t'.base e.hom ≫ g.compat = f.compat) :
    (isoMk e h).inv.hom = e.inv := rfl

/-- Left whiskering of a colax tensor natural transformation by a colax tensor functor. -/
@[expose] def whiskerLeft (f' : ColaxTensorFunctor t'' t') {f g : ColaxTensorFunctor t' t}
    (α : f ⟶ g) : f'.comp f ⟶ f'.comp g where
  hom := Functor.whiskerLeft f'.functor α.hom
  instIsOplaxMonoidal := NatTrans.IsOplaxMonoidal.whiskerLeft (F₁ := f'.functor) α.hom
  compat_eq := by
    ext z
    dsimp only [ColaxTensorFunctor.comp]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp]
    have hnat := α.hom.naturality (f'.compat.app z)
    dsimp only [Functor.comp_obj] at hnat ⊢
    rw [← Category.assoc, ← hnat, Category.assoc, α.compat_eq_app]

@[simp] lemma whiskerLeft_hom (f' : ColaxTensorFunctor t'' t') {f g : ColaxTensorFunctor t' t}
    (α : f ⟶ g) : (whiskerLeft f' α).hom = Functor.whiskerLeft f'.functor α.hom := rfl

@[simp] lemma whiskerLeft_id (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t) :
    whiskerLeft f' (𝟙 f) = 𝟙 (f'.comp f) := by
  apply hom_ext; ext x; simp

@[simp] lemma whiskerLeft_comp (f' : ColaxTensorFunctor t'' t')
    {f g h : ColaxTensorFunctor t' t} (α : f ⟶ g) (β : g ⟶ h) :
    whiskerLeft f' (α ≫ β) = whiskerLeft f' α ≫ whiskerLeft f' β := by
  apply hom_ext; ext x; simp

/-- Right whiskering of a colax tensor natural transformation by a colax tensor functor. -/
@[expose] def whiskerRight {f' g' : ColaxTensorFunctor t'' t'} (α : f' ⟶ g')
    (f : ColaxTensorFunctor t' t) : f'.comp f ⟶ g'.comp f where
  hom := Functor.whiskerRight α.hom f.functor
  instIsOplaxMonoidal := NatTrans.IsOplaxMonoidal.whiskerRight (G₁ := f.functor) α.hom
  compat_eq := by
    ext z
    dsimp only [ColaxTensorFunctor.comp]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp, Functor.comp_obj]
    rw [← f.functor.map_comp_assoc, α.compat_eq_app]

@[simp] lemma whiskerRight_hom {f' g' : ColaxTensorFunctor t'' t'} (α : f' ⟶ g')
    (f : ColaxTensorFunctor t' t) :
    (whiskerRight α f).hom = Functor.whiskerRight α.hom f.functor := rfl

@[simp] lemma whiskerRight_id (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t) :
    whiskerRight (𝟙 f') f = 𝟙 (f'.comp f) := by
  apply hom_ext; ext x; simp

@[simp] lemma whiskerRight_comp {f' g' h' : ColaxTensorFunctor t'' t'} (α : f' ⟶ g')
    (β : g' ⟶ h') (f : ColaxTensorFunctor t' t) :
    whiskerRight (α ≫ β) f = whiskerRight α f ≫ whiskerRight β f := by
  apply hom_ext; ext x; simp

end ColaxTensorNatTrans

end ColaxTensorNatTrans

/-! ### 4. Induced right `S`-action and `S`-equivariance -/

section Equivariance

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

namespace ColaxTensorCategory

/-- The object part of the right `S`-action on a colax tensor category `t`, sending `(X, z)` to
`X ⊗ t.base.obj z`. -/
@[expose] def coactObj (t : ColaxTensorCategory.{u₂, v₂} S) (X : t.obj) (z : S) : t.obj :=
  X ⊗ t.base.obj z

lemma coactObj_def (t : ColaxTensorCategory.{u₂, v₂} S) :
    t.coactObj = fun X z ↦ X ⊗ t.base.obj z := rfl

@[simp] lemma coactObj_eq (t : ColaxTensorCategory.{u₂, v₂} S) (X : t.obj) (z : S) :
    t.coactObj X z = X ⊗ t.base.obj z := rfl

/-- The morphism part of the right `S`-action on a colax tensor category `t`. -/
@[expose] def coactMap (t : ColaxTensorCategory.{u₂, v₂} S) {X₁ X₂ : t.obj} (α : X₁ ⟶ X₂)
    {z₁ z₂ : S} (β : z₁ ⟶ z₂) : t.coactObj X₁ z₁ ⟶ t.coactObj X₂ z₂ :=
  α ⊗ₘ t.base.map β

lemma coactMap_def (t : ColaxTensorCategory.{u₂, v₂} S) {X₁ X₂ : t.obj} (α : X₁ ⟶ X₂)
    {z₁ z₂ : S} (β : z₁ ⟶ z₂) :
    t.coactMap α β = α ⊗ₘ t.base.map β := rfl

@[simp] lemma coactMap_id (t : ColaxTensorCategory.{u₂, v₂} S) (X : t.obj) (z : S) :
    t.coactMap (𝟙 X) (𝟙 z) = 𝟙 (t.coactObj X z) := by
  simp [coactMap]

@[simp] lemma coactMap_comp (t : ColaxTensorCategory.{u₂, v₂} S)
    {X₁ X₂ X₃ : t.obj} (α₁ : X₁ ⟶ X₂) (α₂ : X₂ ⟶ X₃)
    {z₁ z₂ z₃ : S} (β₁ : z₁ ⟶ z₂) (β₂ : z₂ ⟶ z₃) :
    t.coactMap (α₁ ≫ α₂) (β₁ ≫ β₂) = t.coactMap α₁ β₁ ≫ t.coactMap α₂ β₂ := by
  simp [coactMap, tensorHom_comp_tensorHom]

end ColaxTensorCategory

namespace ColaxTensorFunctor

variable {t'' : ColaxTensorCategory.{u₂, v₂} S} {t' : ColaxTensorCategory.{u₃, v₃} S}
  {t : ColaxTensorCategory.{u₄, v₄} S}

/-- The canonical right `S`-equivariance morphism `f(X' ⊗ t'.base(z)) ⟶ f(X') ⊗ t.base(z)`
associated to a colax tensor functor `f : t' ⟶ t`. -/
@[expose] def equivariance (f : ColaxTensorFunctor t' t) (X' : t'.obj) (z : S) :
    f.functor.obj (t'.coactObj X' z) ⟶ t.coactObj (f.functor.obj X') z :=
  OplaxMonoidal.δ f.functor X' (t'.base.obj z) ≫ (f.functor.obj X' ◁ f.compat.app z)

lemma equivariance_def (f : ColaxTensorFunctor t' t) :
    f.equivariance = fun X' z ↦
      OplaxMonoidal.δ f.functor X' (t'.base.obj z) ≫ (f.functor.obj X' ◁ f.compat.app z) := rfl

/-- Joint naturality of `equivariance` in both arguments `X' : t'.obj` and `z : S`. -/
@[reassoc]
theorem equivariance_natural (f : ColaxTensorFunctor t' t)
    {X₁' X₂' : t'.obj} (α : X₁' ⟶ X₂') {z₁ z₂ : S} (β : z₁ ⟶ z₂) :
    f.functor.map (t'.coactMap α β) ≫ f.equivariance X₂' z₂ =
      f.equivariance X₁' z₁ ≫ t.coactMap (f.functor.map α) β := by
  dsimp only [equivariance, ColaxTensorCategory.coactMap, ColaxTensorCategory.coactObj]
  rw [← OplaxMonoidal.δ_natural_assoc]
  have hnat := f.compat.naturality β
  dsimp only [Functor.comp_map] at hnat
  rw [Category.assoc, tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hnat,
    MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← tensorHom_def]

/-- Naturality of `equivariance` in its first argument `X' : t'.obj`. -/
@[reassoc]
theorem equivariance_natural_left (f : ColaxTensorFunctor t' t)
    {X₁' X₂' : t'.obj} (α : X₁' ⟶ X₂') (z : S) :
    f.functor.map (α ▷ t'.base.obj z) ≫ f.equivariance X₂' z =
      f.equivariance X₁' z ≫ (f.functor.map α ▷ t.base.obj z) := by
  simpa [ColaxTensorCategory.coactMap] using f.equivariance_natural α (𝟙 z)

/-- Naturality of `equivariance` in its second argument `z : S`. -/
@[reassoc]
theorem equivariance_natural_right (f : ColaxTensorFunctor t' t)
    (X' : t'.obj) {z₁ z₂ : S} (β : z₁ ⟶ z₂) :
    f.functor.map (X' ◁ t'.base.map β) ≫ f.equivariance X' z₂ =
      f.equivariance X' z₁ ≫ (f.functor.obj X' ◁ t.base.map β) := by
  simpa [ColaxTensorCategory.coactMap] using f.equivariance_natural (𝟙 X') β

/-- The equivariance morphism of the identity colax tensor functor is the identity. -/
@[simp]
theorem equivariance_id (t : ColaxTensorCategory.{u₂, v₂} S) (X : t.obj) (z : S) :
    (ColaxTensorFunctor.id t).equivariance X z = 𝟙 (t.coactObj X z) := by
  dsimp only [equivariance, ColaxTensorFunctor.id, ColaxTensorCategory.coactObj]
  simp [OplaxMonoidal.id_δ]

/-- The equivariance morphism of a composite colax tensor functor factors as the composite of the
constituent equivariance morphisms. -/
@[reassoc]
theorem equivariance_comp (f' : ColaxTensorFunctor t'' t') (f : ColaxTensorFunctor t' t)
    (X'' : t''.obj) (z : S) :
    (f'.comp f).equivariance X'' z =
      f.functor.map (f'.equivariance X'' z) ≫ f.equivariance (f'.functor.obj X'') z := by
  dsimp only [equivariance, ColaxTensorFunctor.comp, ColaxTensorCategory.coactObj]
  simp only [OplaxMonoidal.comp_δ, Functor.map_comp, Category.assoc, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp, Functor.comp_obj]
  rw [← OplaxMonoidal.δ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp]

/-- Every colax tensor natural transformation intertwines the equivariance morphisms of its
source and target functors. -/
@[reassoc]
theorem equivariance_natTrans {f g : ColaxTensorFunctor t' t} (α : f ⟶ g)
    (X' : t'.obj) (z : S) :
    α.hom.app (t'.coactObj X' z) ≫ g.equivariance X' z =
      f.equivariance X' z ≫ (α.hom.app X' ▷ t.base.obj z) := by
  dsimp only [equivariance, ColaxTensorCategory.coactObj]
  rw [NatTrans.IsOplaxMonoidal.comul_assoc, tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, α.compat_eq_app, ← whisker_exchange, Category.assoc]

end ColaxTensorFunctor

end Equivariance

/-! ### 5. Colax tensor functors induced by cocommutative comonoids -/

section CommComon

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [SymmetricCategory S]

private lemma tensorμ_braid_swap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A B X Y : C) :
    tensorμ A B X Y ≫ (β_ (A ⊗ X) (B ⊗ Y)).hom =
      ((β_ A B).hom ⊗ₘ (β_ X Y).hom) ≫ tensorμ B A Y X := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding X B, tensorHom_def]

@[reassoc]
private lemma tensorμ_comp_whiskerRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {A₁ A₂ X₁ X₂ : C} (B Y : C) (f : A₁ ⟶ A₂) (g : X₁ ⟶ X₂) :
    tensorμ A₁ B X₁ Y ≫ ((f ⊗ₘ g) ▷ (B ⊗ Y)) =
      ((f ▷ B) ⊗ₘ (g ▷ Y)) ≫ tensorμ A₂ B X₂ Y := by
  simpa [tensorHom_id] using (tensorμ_natural f (𝟙 B) g (𝟙 Y)).symm

@[reassoc]
private lemma tensorμ_comp_whiskerLeft {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {B₁ B₂ Y₁ Y₂ : C} (A X : C) (f : B₁ ⟶ B₂) (g : Y₁ ⟶ Y₂) :
    tensorμ A B₁ X Y₁ ≫ ((A ⊗ X) ◁ (f ⊗ₘ g)) =
      ((A ◁ f) ⊗ₘ (X ◁ g)) ≫ tensorμ A B₂ X Y₂ := by
  simpa [id_tensorHom] using (tensorμ_natural (𝟙 A) f (𝟙 X) g).symm

namespace ColaxTensorCategory

variable (t : ColaxTensorCategory.{u₂, v₂} S)

/-- The underlying functor `S ⥤ t.obj` induced by a cocommutative comonoid `C : CommComon t.obj`,
sending `z ↦ C.X ⊗ t.base.obj z`. -/
@[expose] def ofCommComonFunctor (C : CommComon t.obj) : S ⥤ t.obj :=
  t.base ⋙ MonoidalCategory.tensorLeft C.X

lemma ofCommComonFunctor_def (C : CommComon t.obj) :
    t.ofCommComonFunctor C = t.base ⋙ MonoidalCategory.tensorLeft C.X := rfl

@[simp] lemma ofCommComonFunctor_obj (C : CommComon t.obj) (z : S) :
    (t.ofCommComonFunctor C).obj z = C.X ⊗ t.base.obj z := rfl

@[simp] lemma ofCommComonFunctor_map (C : CommComon t.obj) {z₁ z₂ : S} (g : z₁ ⟶ z₂) :
    (t.ofCommComonFunctor C).map g = C.X ◁ t.base.map g := rfl

private lemma ofCommComon_η_eq (C : CommComon t.obj) :
    (ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base =
      (ε[C.X] ⊗ₘ OplaxMonoidal.η t.base) ≫ (λ_ (𝟙_ t.obj)).hom := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality]

/-- The oplax monoidal structure on `t.ofCommComonFunctor C` induced by the comonoid structure of
`C` and the oplax monoidal structure of `t.base`. -/
instance instOplaxMonoidalOfCommComonFunctor (C : CommComon t.obj) :
    (t.ofCommComonFunctor C).OplaxMonoidal where
  η := (ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base
  δ x y := (Δ[C.X] ⊗ₘ OplaxMonoidal.δ t.base x y) ≫
    tensorμ C.X C.X (t.base.obj x) (t.base.obj y)
  δ_natural_left {x y} g z := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map]
    rw [Category.assoc, ← id_tensorHom C.X (t.base.map g), tensorμ_comp_whiskerRight,
      id_whiskerRight, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      OplaxMonoidal.δ_natural_left, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  δ_natural_right {x y} z g := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map]
    rw [Category.assoc, ← id_tensorHom C.X (t.base.map g), tensorμ_comp_whiskerLeft,
      MonoidalCategory.whiskerLeft_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      OplaxMonoidal.δ_natural_right, ← id_tensorHom C.X (t.base.map (z ◁ g)),
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  oplax_associativity x y z := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map]
    simp only [Category.assoc, comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [tensorμ_comp_whiskerRight_assoc, associator_monoidal, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc Δ[C.X],
      Category.assoc (OplaxMonoidal.δ t.base (x ⊗ y) z), ← ComonObj.comul_assoc,
      OplaxMonoidal.oplax_associativity, tensorμ_comp_whiskerLeft_assoc,
      tensorHom_comp_tensorHom_assoc, ← id_tensorHom C.X (t.base.map (α_ x y z).hom),
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  oplax_left_unitality x := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map]
    rw [eq_comm, ← Iso.comp_hom_eq_id]
    simp only [Category.assoc]
    rw [t.ofCommComon_η_eq C, comp_whiskerRight_assoc, tensorμ_comp_whiskerRight_assoc,
      ← leftUnitor_monoidal, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
      ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.assoc,
      ← OplaxMonoidal.left_unitality_assoc, Iso.inv_hom_id, id_tensorHom_id]
  oplax_right_unitality x := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map]
    rw [eq_comm, ← Iso.comp_hom_eq_id]
    simp only [Category.assoc]
    rw [t.ofCommComon_η_eq C, MonoidalCategory.whiskerLeft_comp_assoc,
      tensorμ_comp_whiskerLeft_assoc, ← rightUnitor_monoidal, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.assoc,
      ← OplaxMonoidal.right_unitality_assoc, Iso.inv_hom_id, id_tensorHom_id]

@[simp] lemma ofCommComonFunctor_η (C : CommComon t.obj) :
    OplaxMonoidal.η (t.ofCommComonFunctor C) =
      (ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base := rfl

@[simp] lemma ofCommComonFunctor_δ (C : CommComon t.obj) (x y : S) :
    OplaxMonoidal.δ (t.ofCommComonFunctor C) x y =
      (Δ[C.X] ⊗ₘ OplaxMonoidal.δ t.base x y) ≫ tensorμ C.X C.X (t.base.obj x) (t.base.obj y) := rfl

/-- Because `C` is cocommutative and `t.base` is oplax braided, `t.ofCommComonFunctor C` is oplax
braided. -/
instance instOplaxBraidedOfCommComonFunctor (C : CommComon t.obj) :
    (t.ofCommComonFunctor C).OplaxBraided where
  braided x y := by
    dsimp only [ofCommComonFunctor_obj, ofCommComonFunctor_map, ofCommComonFunctor_δ]
    rw [Category.assoc, tensorμ_braid_swap, tensorHom_comp_tensorHom_assoc,
      IsCommComonObj.comul_comm, ← Functor.OplaxBraided.braided, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The compatibility natural transformation `(id S).base ⋙ t.ofCommComonFunctor C ⟶ t.base`,
given at `z` by `(ε[C.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom`. -/
@[expose] def ofCommComonCompat (C : CommComon t.obj) :
    (ColaxTensorCategory.id S).base ⋙ t.ofCommComonFunctor C ⟶ t.base where
  app z := (ε[C.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom
  naturality _ _ g := by
    dsimp only [Functor.comp_obj, Functor.comp_map, id_base, Functor.id_obj, Functor.id_map,
      ofCommComonFunctor_obj, ofCommComonFunctor_map]
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

@[simp] lemma ofCommComonCompat_app (C : CommComon t.obj) (z : S) :
    (t.ofCommComonCompat C).app z = (ε[C.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom := rfl

instance instIsOplaxMonoidalOfCommComonCompat (C : CommComon t.obj) :
    NatTrans.IsOplaxMonoidal (t.ofCommComonCompat C) where
  counit := by
    change ((ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom) ≫ OplaxMonoidal.η t.base =
      (C.X ◁ t.base.map (𝟙 (𝟙_ S))) ≫
        (ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base
    simp
  comul x y := by
    change ((ε[C.X] ▷ t.base.obj (x ⊗ y)) ≫ (λ_ (t.base.obj (x ⊗ y))).hom) ≫
        OplaxMonoidal.δ t.base x y =
      ((C.X ◁ t.base.map (𝟙 (x ⊗ y))) ≫
        (Δ[C.X] ⊗ₘ OplaxMonoidal.δ t.base x y) ≫ tensorμ C.X C.X (t.base.obj x) (t.base.obj y)) ≫
        (((ε[C.X] ▷ t.base.obj x) ≫ (λ_ (t.base.obj x)).hom) ⊗ₘ
          ((ε[C.X] ▷ t.base.obj y) ≫ (λ_ (t.base.obj y)).hom))
    simp only [t.base.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    rw [← tensorHom_comp_tensorHom, ← tensorμ_natural_left_assoc]
    have hlu :
        tensorμ (𝟙_ t.obj) (𝟙_ t.obj) (t.base.obj x) (t.base.obj y) ≫
          ((λ_ (t.base.obj x)).hom ⊗ₘ (λ_ (t.base.obj y)).hom) =
        ((λ_ (𝟙_ t.obj)).hom ▷ (t.base.obj x ⊗ t.base.obj y)) ≫
          (λ_ (t.base.obj x ⊗ t.base.obj y)).hom := by
      rw [← cancel_epi ((λ_ (𝟙_ t.obj)).inv ▷ (t.base.obj x ⊗ t.base.obj y)),
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
        ← tensor_left_unitality]
    have hε : Δ[C.X] ≫ (ε[C.X] ⊗ₘ ε[C.X]) ≫ (λ_ (𝟙_ t.obj)).hom = ε[C.X] := by
      rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ComonObj.counit_comul_assoc,
        Iso.inv_hom_id_assoc]
    rw [hlu, ← comp_whiskerRight_assoc,
      ← tensorHom_id ((ε[C.X] ⊗ₘ ε[C.X]) ≫ (λ_ (𝟙_ t.obj)).hom),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, hε, tensorHom_def, Category.assoc,
      leftUnitor_naturality]

/-- The colax tensor functor `(id S) ⟶ t` induced by a cocommutative comonoid
`C : CommComon t.obj`. -/
@[expose] def ofCommComon (C : CommComon t.obj) :
    ColaxTensorFunctor (ColaxTensorCategory.id S) t where
  functor := t.ofCommComonFunctor C
  compat := t.ofCommComonCompat C

@[simp] lemma ofCommComon_functor (C : CommComon t.obj) :
    (t.ofCommComon C).functor = t.ofCommComonFunctor C := rfl

@[simp] lemma ofCommComon_compat (C : CommComon t.obj) :
    (t.ofCommComon C).compat = t.ofCommComonCompat C := rfl

@[simp] lemma ofCommComon_compat_app (C : CommComon t.obj) (z : S) :
    (t.ofCommComon C).compat.app z = (ε[C.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom := rfl

/-- The underlying natural transformation induced by a morphism `φ : C' ⟶ C`
in `CommComon t.obj`. -/
@[expose] def ofCommComonMapHom {C' C : CommComon t.obj} (φ : C' ⟶ C) :
    t.ofCommComonFunctor C' ⟶ t.ofCommComonFunctor C where
  app z := φ.hom.hom ▷ t.base.obj z
  naturality _ _ g := whisker_exchange φ.hom.hom (t.base.map g)

@[simp] lemma ofCommComonMapHom_app {C' C : CommComon t.obj} (φ : C' ⟶ C) (z : S) :
    (t.ofCommComonMapHom φ).app z = φ.hom.hom ▷ t.base.obj z := rfl

instance instIsOplaxMonoidalOfCommComonMapHom {C' C : CommComon t.obj} (φ : C' ⟶ C) :
    NatTrans.IsOplaxMonoidal (t.ofCommComonMapHom φ) where
  counit := by
    let f : C'.X ⟶ C.X := φ.hom.hom
    have hε : f ≫ ε[C.X] = ε[C'.X] := IsComonHom.hom_counit (f := φ.hom.hom)
    change (f ▷ t.base.obj (𝟙_ S)) ≫
        (ε[C.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base =
      (ε[C'.X] ▷ t.base.obj (𝟙_ S)) ≫ (λ_ (t.base.obj (𝟙_ S))).hom ≫ OplaxMonoidal.η t.base
    rw [← comp_whiskerRight_assoc, hε]
  comul x y := by
    let f : C'.X ⟶ C.X := φ.hom.hom
    have hΔ : f ≫ Δ[C.X] = Δ[C'.X] ≫ (f ⊗ₘ f) := IsComonHom.hom_comul (f := φ.hom.hom)
    change (f ▷ t.base.obj (x ⊗ y)) ≫
        (Δ[C.X] ⊗ₘ OplaxMonoidal.δ t.base x y) ≫ tensorμ C.X C.X (t.base.obj x) (t.base.obj y) =
      ((Δ[C'.X] ⊗ₘ OplaxMonoidal.δ t.base x y) ≫
          tensorμ C'.X C'.X (t.base.obj x) (t.base.obj y)) ≫
        (f ▷ t.base.obj x ⊗ₘ f ▷ t.base.obj y)
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hΔ,
      ← Category.comp_id (OplaxMonoidal.δ t.base x y), ← tensorHom_comp_tensorHom_assoc,
      tensorHom_id, tensorμ_natural_left, Category.assoc, Category.comp_id]

/-- The colax tensor natural transformation `t.ofCommComon C' ⟶ t.ofCommComon C` induced by a
morphism `φ : C' ⟶ C` of cocommutative comonoids in `t.obj`. -/
@[expose] def ofCommComonMap {C' C : CommComon t.obj} (φ : C' ⟶ C) :
    t.ofCommComon C' ⟶ t.ofCommComon C where
  hom := t.ofCommComonMapHom φ
  instIsOplaxMonoidal := t.instIsOplaxMonoidalOfCommComonMapHom φ
  compat_eq := by
    ext z
    let f : C'.X ⟶ C.X := φ.hom.hom
    have hε : f ≫ ε[C.X] = ε[C'.X] := IsComonHom.hom_counit (f := φ.hom.hom)
    change (f ▷ t.base.obj z) ≫ (ε[C.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom =
      (ε[C'.X] ▷ t.base.obj z) ≫ (λ_ (t.base.obj z)).hom
    rw [← comp_whiskerRight_assoc, hε]

@[simp] lemma ofCommComonMap_hom {C' C : CommComon t.obj} (φ : C' ⟶ C) :
    (t.ofCommComonMap φ).hom = t.ofCommComonMapHom φ := rfl

@[simp] lemma ofCommComonMap_hom_app {C' C : CommComon t.obj} (φ : C' ⟶ C) (z : S) :
    (t.ofCommComonMap φ).hom.app z = φ.hom.hom ▷ t.base.obj z := rfl

@[simp] lemma ofCommComonMap_id (C : CommComon t.obj) :
    t.ofCommComonMap (𝟙 C) = 𝟙 (t.ofCommComon C) := by
  apply ColaxTensorNatTrans.hom_ext; ext z
  change (𝟙 C.X ▷ t.base.obj z) = 𝟙 (C.X ⊗ t.base.obj z)
  simp

@[simp] lemma ofCommComonMap_comp {C'' C' C : CommComon t.obj} (φ : C'' ⟶ C') (ψ : C' ⟶ C) :
    t.ofCommComonMap (φ ≫ ψ) = t.ofCommComonMap φ ≫ t.ofCommComonMap ψ := by
  apply ColaxTensorNatTrans.hom_ext; ext z
  change (((φ.hom.hom : C''.X ⟶ C'.X) ≫ (ψ.hom.hom : C'.X ⟶ C.X)) ▷ t.base.obj z) =
    ((φ.hom.hom : C''.X ⟶ C'.X) ▷ t.base.obj z) ≫ ((ψ.hom.hom : C'.X ⟶ C.X) ▷ t.base.obj z)
  simp [comp_whiskerRight]

end ColaxTensorCategory

end CommComon

/-! ### 6. Positive and negative sharpness witnesses -/

section Witnesses

namespace ColaxTensorCategory

/-- The cocommutative comonoid on `ULift.{u} Bool` in `Type u` equipped with the diagonal
comultiplication and unique counit. -/
@[expose] def boolCommComon : CommComon (Type u) :=
  let inst : ComonObj (ULift.{u} Bool) :=
    { counit := TypeCat.ofHom fun _ ↦ PUnit.unit
      comul := TypeCat.ofHom fun b ↦ (b, b)
      counit_comul := rfl, comul_counit := rfl, comul_assoc := rfl }
  { X := ULift.{u} Bool, comon := inst
    comm := @IsCommComonObj.mk (Type u) _ _ _ (ULift.{u} Bool) inst rfl }

@[simp] lemma boolCommComon_X : (boolCommComon.{u}).X = ULift.{u} Bool := rfl

/-- Positive witness: `ColaxTensorCategory.id (Type u)` is strong. -/
theorem isStrong_id_type : (ColaxTensorCategory.id (Type u)).IsStrong :=
  ColaxTensorCategory.isStrong_id (Type u)

/-- Positive witness: `ofCommComon` applied to `boolCommComon` yields a colax tensor functor
whose underlying object action is `X ↦ ULift.{u} Bool × X`. -/
@[expose] def boolOfCommComon :
    ColaxTensorFunctor (ColaxTensorCategory.id (Type u)) (ColaxTensorCategory.id (Type u)) :=
  (ColaxTensorCategory.id (Type u)).ofCommComon boolCommComon.{u}

@[simp] lemma boolOfCommComon_obj (X : Type u) :
    (boolOfCommComon.{u}).functor.obj X = (ULift.{u} Bool × X) := rfl

/-- A non-strong colax tensor category over `Type u`, whose base functor is
`X ↦ ULift.{u} Bool × X`. -/
@[expose] def boolColaxTensorCategory : ColaxTensorCategory.{u + 1, u} (Type u) where
  obj := Type u
  base := (ColaxTensorCategory.id (Type u)).ofCommComonFunctor boolCommComon.{u}
  instOplaxMonoidal :=
    (ColaxTensorCategory.id (Type u)).instOplaxMonoidalOfCommComonFunctor boolCommComon.{u}
  instOplaxBraided :=
    (ColaxTensorCategory.id (Type u)).instOplaxBraidedOfCommComonFunctor boolCommComon.{u}

@[simp] lemma boolColaxTensorCategory_obj : (boolColaxTensorCategory.{u}).obj = Type u := rfl

@[simp] lemma boolColaxTensorCategory_base :
    (boolColaxTensorCategory.{u}).base =
      (ColaxTensorCategory.id (Type u)).ofCommComonFunctor boolCommComon.{u} := rfl

/-- Negative sharpness witness: `boolColaxTensorCategory` is not strong because `η` collapses
`ULift.{u} Bool × PUnit` onto `PUnit` and therefore fails to be an isomorphism. -/
theorem not_isStrong_bool : ¬ (boolColaxTensorCategory.{u}).IsStrong := by
  intro h
  let f : (ULift.{u} Bool × PUnit.{u + 1}) ⟶ PUnit.{u + 1} :=
    OplaxMonoidal.η (boolColaxTensorCategory.{u}).base
  have hf : IsIso f := h.1
  have h1 : f (ULift.up.{u} true, PUnit.unit) = f (ULift.up.{u} false, PUnit.unit) := rfl
  have h2 : (ULift.up.{u} true, PUnit.unit) = (ULift.up.{u} false, PUnit.unit) :=
    calc (ULift.up.{u} true, PUnit.unit)
      _ = (f ≫ inv f) (ULift.up.{u} true, PUnit.unit) := by rw [IsIso.hom_inv_id]; rfl
      _ = (inv f) (f (ULift.up.{u} false, PUnit.unit)) := congrArg (inv f) h1
      _ = (f ≫ inv f) (ULift.up.{u} false, PUnit.unit) := rfl
      _ = (ULift.up.{u} false, PUnit.unit) := by rw [IsIso.hom_inv_id]; rfl
  exact Bool.noConfusion (congrArg (fun p : ULift.{u} Bool × PUnit.{u + 1} ↦ p.1.down) h2)

end ColaxTensorCategory

namespace ColaxTensorNatTrans

/-- The colax tensor functor `(id (Type u)) ⟶ boolColaxTensorCategory` whose underlying functor is
`boolColaxTensorCategory.base` and whose `compat` is the left unitor isomorphism. -/
@[expose] def boolBaseFunctor :
    ColaxTensorFunctor (ColaxTensorCategory.id (Type u))
      ColaxTensorCategory.boolColaxTensorCategory.{u} where
  functor := ColaxTensorCategory.boolColaxTensorCategory.{u}.base
  instOplaxMonoidal := ColaxTensorCategory.boolColaxTensorCategory.{u}.instOplaxMonoidal
  instOplaxBraided := ColaxTensorCategory.boolColaxTensorCategory.{u}.instOplaxBraided
  compat := ColaxTensorCategory.boolColaxTensorCategory.{u}.base.leftUnitor.hom
  instIsOplaxMonoidal := by
    let _ := ColaxTensorCategory.boolColaxTensorCategory.{u}.instOplaxMonoidal
    exact NatTrans.IsOplaxMonoidal.instLeftUnitorHom
      ColaxTensorCategory.boolColaxTensorCategory.{u}.base

/-- The natural automorphism of `boolBaseFunctor.functor` swapping the `ULift Bool` factor. -/
@[expose] def boolSwapNatTrans :
    boolBaseFunctor.{u}.functor ⟶ boolBaseFunctor.{u}.functor where
  app X := TypeCat.ofHom fun p : ULift.{u} Bool × X ↦ (ULift.up.{u} (!p.1.down), p.2)
  naturality _ _ _ := rfl

@[simp] lemma boolSwapNatTrans_app (X : Type u) :
    (boolSwapNatTrans.{u}).app X =
      TypeCat.ofHom fun p : ULift.{u} Bool × X ↦ (ULift.up.{u} (!p.1.down), p.2) := rfl

/-- The oplax monoidal structure on `boolBaseFunctor.functor`. -/
instance instOplaxMonoidalBoolBaseFunctor :
    boolBaseFunctor.{u}.functor.OplaxMonoidal :=
  boolBaseFunctor.{u}.instOplaxMonoidal

/-- `boolSwapNatTrans` is an oplax monoidal natural transformation. -/
instance instIsOplaxMonoidalBoolSwapNatTrans :
    NatTrans.IsOplaxMonoidal boolSwapNatTrans.{u} where
  counit := rfl
  comul _ _ := rfl

/-- Negative sharpness witness: `boolSwapNatTrans` is an oplax monoidal natural transformation
that fails `compat_eq` and therefore does not lift to a `ColaxTensorNatTrans`. -/
theorem not_exists_lift_boolSwap :
    ¬ ∃ α : boolBaseFunctor.{u} ⟶ boolBaseFunctor.{u}, α.hom = boolSwapNatTrans.{u} := by
  rintro ⟨α, hα⟩
  have hcompat := α.compat_eq_app PUnit.{u + 1}
  rw [hα] at hcompat
  have heval := congrArg
    (fun g : (ULift.{u} Bool × PUnit.{u + 1}) ⟶ (ULift.{u} Bool × PUnit.{u + 1}) ↦
      (g (ULift.up.{u} true, PUnit.unit)).1.down) hcompat
  exact Bool.noConfusion heval

end ColaxTensorNatTrans

end Witnesses

end CategoryTheory
