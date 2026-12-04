/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Lax Tensor Categories over a Symmetric Monoidal Base

This file develops the basic theory of symmetric monoidal categories equipped with a lax braided
base functor from a fixed symmetric monoidal category `K`, together with their lax tensor functors,
lax tensor natural transformations, induced left `K`-actions and equivariance morphisms, and the
functorial construction of lax tensor functors from internal commutative monoid objects.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CategoryTheory.LaxTensorCategory`: a symmetric monoidal category `obj` equipped with a lax
  braided base functor `base : K ⥤ obj`.
* `CategoryTheory.LaxTensorCategory.id`, `CategoryTheory.LaxTensorCategory.ofBraided`: identity
  and strong-braided constructors for lax tensor categories.
* `CategoryTheory.LaxTensorCategory.IsStrong`: the predicate that the base functor is strong
  monoidal (its unit and tensorator are isomorphisms).
* `CategoryTheory.LaxTensorCategory.actObj`, `CategoryTheory.LaxTensorCategory.actMap`: the
  induced left `K`-action on objects and morphisms of `t.obj`.
* `CategoryTheory.LaxTensorFunctor`: a lax braided functor `functor : t'.obj ⥤ t.obj` equipped
  with a monoidal natural transformation `compat : t.base ⟶ t'.base ⋙ functor`.
* `CategoryTheory.LaxTensorFunctor.equivariance`: the induced `K`-equivariance comparison
  morphism `t.actObj z (f.functor.obj X') ⟶ f.functor.obj (t'.actObj z X')`.
* `CategoryTheory.LaxTensorNatTrans`: a monoidal natural transformation
  `hom : f.functor ⟶ g.functor` compatible with the base transformations.
* `CategoryTheory.LaxTensorCategory.ofCommMonFunctor`,
  `CategoryTheory.LaxTensorCategory.ofCommMon`, `CategoryTheory.LaxTensorCategory.ofCommMonMap`,
  `CategoryTheory.LaxTensorCategory.ofCommMonHomFunctor`: the lax tensor functors and natural
  transformations induced by internal commutative monoid objects in `t.obj`.

## Main results

* `CategoryTheory.LaxTensorCategory.isStrong_ofBraided`,
  `CategoryTheory.LaxTensorCategory.isStrong_of_braided`,
  `CategoryTheory.LaxTensorCategory.isStrong_id`: strength of braided and identity lax tensor
  categories.
* `CategoryTheory.LaxTensorFunctor.equivariance_natural_left`,
  `CategoryTheory.LaxTensorFunctor.equivariance_natural_right`,
  `CategoryTheory.LaxTensorFunctor.equivariance_natural`,
  `CategoryTheory.LaxTensorFunctor.equivariance_id`,
  `CategoryTheory.LaxTensorFunctor.equivariance_comp`,
  `CategoryTheory.LaxTensorNatTrans.equivariance_compat`: naturality, functoriality, and natural
  transformation compatibility of the induced `K`-equivariance morphisms.
* `CategoryTheory.LaxTensorCategory.isStrong_id_type`,
  `CategoryTheory.LaxTensorCategory.ofCommMon_trivial_type_compat`,
  `CategoryTheory.LaxTensorNatTrans.exists_monoidal_not_lifting`: positive instances and sharpness
  witness showing that base compatibility is strictly stronger than monoidality.

## References

* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series
  **29**, American Mathematical Society, 2010, `doi:10.1090/crmm/029`.
* G. Janelidze and G. M. Kelly, *A Note on Actions of a Monoidal Category*, Theory and Applications
  of Categories **9** (2001), 61–91, `doi:10.70930/tac/raeo06rq`.
* T. Leinster, *Higher Operads, Higher Categories*, London Mathematical Society Lecture Note Series
  **298**, Cambridge University Press, 2004, `doi:10.1017/cbo9780511525896`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer, 1971, `doi:10.1007/978-1-4612-9839-7`.

## Tags

lax tensor category, lax braided functor, monoidal action, commutative monoid
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

/-! ### 1. Lax tensor categories and left actions -/

section LaxTensorCategory

/-- A lax tensor category over a symmetric monoidal base category `K` consists of a symmetric
monoidal category `obj` equipped with a lax braided base functor `base : K ⥤ obj`. -/
structure LaxTensorCategory (K : Type u₁) [Category.{v₁} K] [MonoidalCategory K]
    [SymmetricCategory K] where
  /-- The underlying category. -/
  obj : Type u₂
  /-- The category structure on `obj`. -/
  [instCategory : Category.{v₂} obj]
  /-- The monoidal structure on `obj`. -/
  [instMonoidal : MonoidalCategory obj]
  /-- The symmetric braiding on `obj`. -/
  [instSymmetric : SymmetricCategory obj]
  /-- The lax braided base functor from `K` to `obj`. -/
  base : K ⥤ obj
  /-- The lax braided structure on `base`. -/
  [instLaxBraided : base.LaxBraided]

attribute [instance] LaxTensorCategory.instCategory LaxTensorCategory.instMonoidal
  LaxTensorCategory.instSymmetric LaxTensorCategory.instLaxBraided

namespace LaxTensorCategory

section Identity

variable (K : Type u₁) [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

/-- The identity lax tensor category over `K`, with underlying category `K` and base functor
`𝟭 K`. -/
abbrev id : LaxTensorCategory.{u₁, v₁, u₁, v₁} K where
  obj := K
  base := 𝟭 K

theorem id_def : LaxTensorCategory.id K = { obj := K, base := 𝟭 K } := rfl

theorem id_obj : (LaxTensorCategory.id K).obj = K := rfl

theorem id_base : (LaxTensorCategory.id K).base = 𝟭 K := rfl

end Identity

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

/-- Construct a lax tensor category from a strong braided functor into a symmetric monoidal
category. -/
@[expose]
def ofBraided {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : K ⥤ C) [F.Braided] : LaxTensorCategory.{u₁, v₁, u₂, v₂} K where
  obj := C
  base := F

theorem ofBraided_def {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : K ⥤ C) [F.Braided] : ofBraided F = { obj := C, base := F } := rfl

@[simp]
theorem ofBraided_obj {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : K ⥤ C) [F.Braided] : (ofBraided F).obj = C := rfl

@[simp]
theorem ofBraided_base {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
    (F : K ⥤ C) [F.Braided] : (ofBraided F).base = F := rfl

/-- A lax tensor category over `K` is strong if its base functor has invertible unit and
tensorator morphisms. -/
@[expose]
def IsStrong (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K) : Prop :=
  IsIso (ε t.base) ∧ ∀ x y : K, IsIso (μ t.base x y)

theorem isStrong_def (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K) :
    t.IsStrong = (IsIso (ε t.base) ∧ ∀ x y : K, IsIso (μ t.base x y)) := rfl

theorem isStrong_iff (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K) :
    t.IsStrong ↔ IsIso (ε t.base) ∧ ∀ x y : K, IsIso (μ t.base x y) := Iff.rfl

/-- Any lax tensor category built from a strong braided functor is strong. -/
@[simp]
theorem isStrong_ofBraided {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    [SymmetricCategory C] (F : K ⥤ C) [F.Braided] : (ofBraided F).IsStrong := by
  dsimp only [IsStrong, ofBraided]
  exact ⟨(Functor.Monoidal.εIso F).isIso_hom, fun x y ↦ (Functor.Monoidal.μIso F x y).isIso_hom⟩

/-- Any lax tensor category whose lax braided base structure extends to a strong braided structure
is strong. -/
theorem isStrong_of_braided (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K) [h : t.base.Braided]
    (hcompat : h.toLaxBraided = t.instLaxBraided) : t.IsStrong := by
  have hε : @ε _ _ _ _ _ _ t.base h.toLaxMonoidal = ε t.base := by rw [← hcompat]
  have hμ : ∀ x y : K, @μ _ _ _ _ _ _ t.base h.toLaxMonoidal x y = μ t.base x y := by
    intro x y
    rw [← hcompat]
  exact ⟨hε ▸ inferInstance, fun x y ↦ hμ x y ▸ inferInstance⟩

/-- The identity lax tensor category over `K` is strong. -/
@[simp]
theorem isStrong_id : (LaxTensorCategory.id K).IsStrong := by
  refine ⟨?_, fun _ _ ↦ ?_⟩
  · change IsIso (𝟙 (𝟙_ K))
    infer_instance
  · change IsIso (𝟙 _)
    infer_instance

section Action

variable (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K)

/-- The left `K`-action on objects of `t.obj` induced by the base functor `t.base`. -/
@[expose]
def actObj (z : K) (X : t.obj) : t.obj := t.base.obj z ⊗ X

theorem actObj_def (z : K) (X : t.obj) : t.actObj z X = t.base.obj z ⊗ X := rfl

/-- The left `K`-action on morphisms of `t.obj` induced by the base functor `t.base`. -/
@[expose]
def actMap {z₁ z₂ : K} (α : z₁ ⟶ z₂) {X₁ X₂ : t.obj} (β : X₁ ⟶ X₂) :
    t.actObj z₁ X₁ ⟶ t.actObj z₂ X₂ :=
  t.base.map α ⊗ₘ β

theorem actMap_def {z₁ z₂ : K} (α : z₁ ⟶ z₂) {X₁ X₂ : t.obj} (β : X₁ ⟶ X₂) :
    t.actMap α β = t.base.map α ⊗ₘ β := rfl

@[simp]
theorem actMap_id (z : K) (X : t.obj) : t.actMap (𝟙 z) (𝟙 X) = 𝟙 (t.actObj z X) := by
  simp [actMap_def, actObj_def]

@[simp, reassoc]
theorem actMap_comp {z₁ z₂ z₃ : K} (α₁ : z₁ ⟶ z₂) (α₂ : z₂ ⟶ z₃)
    {X₁ X₂ X₃ : t.obj} (β₁ : X₁ ⟶ X₂) (β₂ : X₂ ⟶ X₃) :
    t.actMap (α₁ ≫ α₂) (β₁ ≫ β₂) = t.actMap α₁ β₁ ≫ t.actMap α₂ β₂ := by
  dsimp only [actMap, actObj]
  rw [t.base.map_comp, tensorHom_comp_tensorHom]

end Action

end LaxTensorCategory

end LaxTensorCategory

/-! ### 2. Lax tensor functors and equivariance -/

section LaxTensorFunctor

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

/-- A lax tensor functor between lax tensor categories over `K` consists of a lax braided functor
`functor : t'.obj ⥤ t.obj` together with a monoidal natural transformation
`compat : t.base ⟶ t'.base ⋙ functor`. -/
structure LaxTensorFunctor (t' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K)
    (t : LaxTensorCategory.{u₁, v₁, u₃, v₃} K) where
  /-- The underlying functor between symmetric monoidal categories. -/
  functor : t'.obj ⥤ t.obj
  /-- The lax braided structure on `functor`. -/
  [instLaxBraided : functor.LaxBraided]
  /-- The monoidal comparison transformation intertwining the base functors. -/
  compat : t.base ⟶ t'.base ⋙ functor
  /-- Monoidality of `compat`. -/
  [instIsMonoidal : NatTrans.IsMonoidal compat]

attribute [instance] LaxTensorFunctor.instLaxBraided LaxTensorFunctor.instIsMonoidal

namespace LaxTensorFunctor

section Id

variable (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K)

/-- The identity lax tensor functor on a lax tensor category `t`. -/
@[expose]
def id : LaxTensorFunctor t t where
  functor := 𝟭 t.obj
  compat := t.base.rightUnitor.inv

theorem id_def : LaxTensorFunctor.id t = { functor := 𝟭 t.obj, compat := t.base.rightUnitor.inv } :=
  rfl

@[simp]
theorem id_functor : (LaxTensorFunctor.id t).functor = 𝟭 t.obj := rfl

@[simp]
theorem id_compat : (LaxTensorFunctor.id t).compat = t.base.rightUnitor.inv := rfl

theorem id_compat_app (z : K) : (LaxTensorFunctor.id t).compat.app z = 𝟙 (t.base.obj z) :=
  rfl

end Id

section Comp

variable {t'' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
  {t' : LaxTensorCategory.{u₁, v₁, u₃, v₃} K}
  {t : LaxTensorCategory.{u₁, v₁, u₄, v₄} K}

/-- Composition of lax tensor functors in diagrammatic order. -/
@[expose]
def comp (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) : LaxTensorFunctor t'' t where
  functor := f'.functor ⋙ f.functor
  compat :=
    f.compat ≫ Functor.whiskerRight f'.compat f.functor ≫
      (Functor.associator t''.base f'.functor f.functor).hom

theorem comp_def (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) :
    f'.comp f =
      { functor := f'.functor ⋙ f.functor
        compat := f.compat ≫ Functor.whiskerRight f'.compat f.functor ≫
          (Functor.associator t''.base f'.functor f.functor).hom } := rfl

@[simp]
theorem comp_functor (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) :
    (f'.comp f).functor = f'.functor ⋙ f.functor := rfl

@[simp]
theorem comp_compat (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) :
    (f'.comp f).compat =
      f.compat ≫ Functor.whiskerRight f'.compat f.functor ≫
        (Functor.associator t''.base f'.functor f.functor).hom := rfl

theorem comp_compat_app (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) (z : K) :
    (f'.comp f).compat.app z = f.compat.app z ≫ f.functor.map (f'.compat.app z) := by
  simp [comp_compat]

end Comp

section Equivariance

variable {t' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
  {t : LaxTensorCategory.{u₁, v₁, u₃, v₃} K}

/-- The induced `K`-equivariance morphism for a lax tensor functor `f : LaxTensorFunctor t' t`,
comparing the left `K`-action on `t.obj` with the image under `f.functor` of the left `K`-action
on `t'.obj`. -/
@[expose]
def equivariance (f : LaxTensorFunctor t' t) (z : K) (X' : t'.obj) :
    t.actObj z (f.functor.obj X') ⟶ f.functor.obj (t'.actObj z X') :=
  (f.compat.app z ▷ f.functor.obj X') ≫ μ f.functor (t'.base.obj z) X'

theorem equivariance_def (f : LaxTensorFunctor t' t) (z : K) (X' : t'.obj) :
    f.equivariance z X' =
      (f.compat.app z ▷ f.functor.obj X') ≫ μ f.functor (t'.base.obj z) X' := rfl

/-- Naturality of `equivariance` in the base object `z : K`. -/
@[reassoc]
theorem equivariance_natural_left (f : LaxTensorFunctor t' t) {z₁ z₂ : K} (α : z₁ ⟶ z₂)
    (X' : t'.obj) :
    t.actMap α (𝟙 (f.functor.obj X')) ≫ f.equivariance z₂ X' =
      f.equivariance z₁ X' ≫ f.functor.map (t'.actMap α (𝟙 X')) := by
  dsimp only [LaxTensorCategory.actObj, LaxTensorCategory.actMap, equivariance]
  rw [tensorHom_id, tensorHom_id, ← comp_whiskerRight_assoc, f.compat.naturality α]
  simp only [Functor.comp_map, comp_whiskerRight_assoc, Category.assoc, μ_natural_left]

/-- Naturality of `equivariance` in the acted-upon object `X' : t'.obj`. -/
@[reassoc]
theorem equivariance_natural_right (f : LaxTensorFunctor t' t) (z : K) {X₁' X₂' : t'.obj}
    (β : X₁' ⟶ X₂') :
    t.actMap (𝟙 z) (f.functor.map β) ≫ f.equivariance z X₂' =
      f.equivariance z X₁' ≫ f.functor.map (t'.actMap (𝟙 z) β) := by
  dsimp only [LaxTensorCategory.actObj, LaxTensorCategory.actMap, equivariance]
  rw [t.base.map_id, t'.base.map_id, id_tensorHom, id_tensorHom, Category.assoc,
    whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  rw [μ_natural_right]

/-- Joint naturality of `equivariance` in both `z : K` and `X' : t'.obj`. -/
@[reassoc]
theorem equivariance_natural (f : LaxTensorFunctor t' t) {z₁ z₂ : K} (α : z₁ ⟶ z₂)
    {X₁' X₂' : t'.obj} (β : X₁' ⟶ X₂') :
    t.actMap α (f.functor.map β) ≫ f.equivariance z₂ X₂' =
      f.equivariance z₁ X₁' ≫ f.functor.map (t'.actMap α β) := by
  have h₁ : t.actMap α (f.functor.map β) =
      t.actMap α (𝟙 (f.functor.obj X₁')) ≫ t.actMap (𝟙 z₂) (f.functor.map β) := by
    rw [← LaxTensorCategory.actMap_comp, Category.comp_id, Category.id_comp]
  have h₂ : t'.actMap α β = t'.actMap α (𝟙 X₁') ≫ t'.actMap (𝟙 z₂) β := by
    rw [← LaxTensorCategory.actMap_comp, Category.comp_id, Category.id_comp]
  rw [h₁, Category.assoc, equivariance_natural_right, equivariance_natural_left_assoc,
    ← f.functor.map_comp, ← h₂]

/-- The equivariance morphism of the identity lax tensor functor is the identity. -/
@[simp]
theorem equivariance_id (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K) (z : K) (X : t.obj) :
    (LaxTensorFunctor.id t).equivariance z X = 𝟙 (t.actObj z X) := by
  dsimp only [equivariance, LaxTensorFunctor.id, LaxTensorCategory.actObj]
  change (𝟙 (t.base.obj z) ▷ X) ≫ 𝟙 (t.base.obj z ⊗ X) = 𝟙 (t.base.obj z ⊗ X)
  simp

/-- The equivariance morphism of a composite lax tensor functor factors through the constituent
equivariance morphisms. -/
@[simp, reassoc]
theorem equivariance_comp {t'' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
    {t' : LaxTensorCategory.{u₁, v₁, u₃, v₃} K}
    {t : LaxTensorCategory.{u₁, v₁, u₄, v₄} K}
    (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) (z : K) (X'' : t''.obj) :
    (f'.comp f).equivariance z X'' =
      f.equivariance z (f'.functor.obj X'') ≫ f.functor.map (f'.equivariance z X'') := by
  dsimp only [equivariance, comp, LaxTensorCategory.actObj]
  have hμ : μ (f'.functor ⋙ f.functor) (t''.base.obj z) X'' =
      μ f.functor (f'.functor.obj (t''.base.obj z)) (f'.functor.obj X'') ≫
        f.functor.map (μ f'.functor (t''.base.obj z) X'') := rfl
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id, comp_whiskerRight_assoc,
    hμ, f.functor.map_comp, Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [μ_natural_left_assoc]

end Equivariance

end LaxTensorFunctor

end LaxTensorFunctor

/-! ### 3. Lax tensor natural transformations and whiskering -/

section LaxTensorNatTrans

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

/-- A lax tensor natural transformation between lax tensor functors `f` and `g` is a monoidal
natural transformation `hom : f.functor ⟶ g.functor` intertwining the base comparisons. -/
structure LaxTensorNatTrans {t' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
    {t : LaxTensorCategory.{u₁, v₁, u₃, v₃} K} (f g : LaxTensorFunctor t' t) where
  /-- The underlying natural transformation between the underlying functors. -/
  hom : f.functor ⟶ g.functor
  /-- Monoidality of `hom`. -/
  [instIsMonoidal : NatTrans.IsMonoidal hom]
  /-- Compatibility with the base comparison transformations. -/
  compat_eq : f.compat ≫ Functor.whiskerLeft t'.base hom = g.compat := by cat_disch

attribute [instance] LaxTensorNatTrans.instIsMonoidal
attribute [reassoc (attr := simp)] LaxTensorNatTrans.compat_eq

namespace LaxTensorNatTrans

variable {t'' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
  {t' : LaxTensorCategory.{u₁, v₁, u₃, v₃} K}
  {t : LaxTensorCategory.{u₁, v₁, u₄, v₄} K}

@[ext]
theorem ext {f g : LaxTensorFunctor t' t} {α β : LaxTensorNatTrans f g} (h : α.hom = β.hom) :
    α = β := by
  cases α
  cases β
  cases h
  rfl

/-- Componentwise compatibility of a lax tensor natural transformation with the base comparison. -/
@[reassoc (attr := simp)]
theorem compat_eq_app {f g : LaxTensorFunctor t' t} (α : LaxTensorNatTrans f g) (z : K) :
    f.compat.app z ≫ α.hom.app (t'.base.obj z) = g.compat.app z := by
  have h := congrArg (fun τ : t.base ⟶ t'.base ⋙ g.functor ↦ τ.app z) α.compat_eq
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using h

/-- The identity lax tensor natural transformation. -/
@[expose]
def id (f : LaxTensorFunctor t' t) : LaxTensorNatTrans f f where
  hom := 𝟙 f.functor

theorem id_def (f : LaxTensorFunctor t' t) : LaxTensorNatTrans.id f = { hom := 𝟙 f.functor } := rfl

@[simp]
theorem id_hom (f : LaxTensorFunctor t' t) : (LaxTensorNatTrans.id f).hom = 𝟙 f.functor := rfl

/-- Vertical composition of lax tensor natural transformations. -/
@[expose]
def comp {f g h : LaxTensorFunctor t' t} (α : LaxTensorNatTrans f g)
    (β : LaxTensorNatTrans g h) : LaxTensorNatTrans f h where
  hom := α.hom ≫ β.hom
  compat_eq := by rw [Functor.whiskerLeft_comp, ← Category.assoc, α.compat_eq, β.compat_eq]

theorem comp_def {f g h : LaxTensorFunctor t' t} (α : LaxTensorNatTrans f g)
    (β : LaxTensorNatTrans g h) :
    α.comp β = { hom := α.hom ≫ β.hom, compat_eq := (α.comp β).compat_eq } := rfl

@[simp]
theorem comp_hom {f g h : LaxTensorFunctor t' t} (α : LaxTensorNatTrans f g)
    (β : LaxTensorNatTrans g h) : (α.comp β).hom = α.hom ≫ β.hom := rfl

/-- Lax tensor natural transformations commute with the induced `K`-equivariance morphisms. -/
@[reassoc]
theorem equivariance_compat {f g : LaxTensorFunctor t' t} (α : LaxTensorNatTrans f g)
    (z : K) (X' : t'.obj) :
    (t.base.obj z ◁ α.hom.app X') ≫ g.equivariance z X' =
      f.equivariance z X' ≫ α.hom.app (t'.actObj z X') := by
  dsimp only [LaxTensorFunctor.equivariance, LaxTensorCategory.actObj]
  rw [Category.assoc, NatTrans.IsMonoidal.tensor, tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, α.compat_eq_app z]
  dsimp only [Functor.comp_obj]
  rw [← whisker_exchange_assoc]

/-- Left whiskering of a lax tensor natural transformation along a lax tensor functor. -/
@[expose]
def whiskerLeft (f' : LaxTensorFunctor t'' t') {f g : LaxTensorFunctor t' t}
    (α : LaxTensorNatTrans f g) : LaxTensorNatTrans (f'.comp f) (f'.comp g) where
  hom := Functor.whiskerLeft f'.functor α.hom
  instIsMonoidal := NatTrans.IsMonoidal.whiskerLeft α.hom
  compat_eq := by
    ext z
    dsimp only [LaxTensorFunctor.comp]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.comp_id, Category.id_comp, Category.assoc]
    have hnat := α.hom.naturality (f'.compat.app z)
    dsimp only [Functor.comp_obj] at hnat
    rw [hnat, α.compat_eq_app_assoc z]

@[simp]
theorem whiskerLeft_hom (f' : LaxTensorFunctor t'' t') {f g : LaxTensorFunctor t' t}
    (α : LaxTensorNatTrans f g) :
    (whiskerLeft f' α).hom = Functor.whiskerLeft f'.functor α.hom := rfl

theorem whiskerLeft_hom_app (f' : LaxTensorFunctor t'' t') {f g : LaxTensorFunctor t' t}
    (α : LaxTensorNatTrans f g) (X'' : t''.obj) :
    (whiskerLeft f' α).hom.app X'' = α.hom.app (f'.functor.obj X'') := rfl

@[simp]
theorem whiskerLeft_id (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) :
    whiskerLeft f' (LaxTensorNatTrans.id f) = LaxTensorNatTrans.id (f'.comp f) := by ext; simp

@[simp]
theorem whiskerLeft_comp (f' : LaxTensorFunctor t'' t') {f g h : LaxTensorFunctor t' t}
    (α : LaxTensorNatTrans f g) (β : LaxTensorNatTrans g h) :
    whiskerLeft f' (α.comp β) = (whiskerLeft f' α).comp (whiskerLeft f' β) := by ext; simp

/-- Right whiskering of a lax tensor natural transformation along a lax tensor functor. -/
@[expose]
def whiskerRight {f' g' : LaxTensorFunctor t'' t'} (α' : LaxTensorNatTrans f' g')
    (f : LaxTensorFunctor t' t) : LaxTensorNatTrans (f'.comp f) (g'.comp f) where
  hom := Functor.whiskerRight α'.hom f.functor
  instIsMonoidal := NatTrans.IsMonoidal.whiskerRight α'.hom
  compat_eq := by
    ext z
    dsimp only [LaxTensorFunctor.comp]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.comp_id, Category.id_comp, Category.assoc,
      ← f.functor.map_comp, α'.compat_eq_app z]

@[simp]
theorem whiskerRight_hom {f' g' : LaxTensorFunctor t'' t'} (α' : LaxTensorNatTrans f' g')
    (f : LaxTensorFunctor t' t) :
    (whiskerRight α' f).hom = Functor.whiskerRight α'.hom f.functor := rfl

theorem whiskerRight_hom_app {f' g' : LaxTensorFunctor t'' t'} (α' : LaxTensorNatTrans f' g')
    (f : LaxTensorFunctor t' t) (X'' : t''.obj) :
    (whiskerRight α' f).hom.app X'' = f.functor.map (α'.hom.app X'') := rfl

@[simp]
theorem whiskerRight_id (f' : LaxTensorFunctor t'' t') (f : LaxTensorFunctor t' t) :
    whiskerRight (LaxTensorNatTrans.id f') f = LaxTensorNatTrans.id (f'.comp f) := by ext; simp

@[simp]
theorem whiskerRight_comp {f' g' h' : LaxTensorFunctor t'' t'}
    (α' : LaxTensorNatTrans f' g') (β' : LaxTensorNatTrans g' h')
    (f : LaxTensorFunctor t' t) :
    whiskerRight (α'.comp β') f = (whiskerRight α' f).comp (whiskerRight β' f) := by ext; simp

end LaxTensorNatTrans

namespace LaxTensorFunctor

variable {t' : LaxTensorCategory.{u₁, v₁, u₂, v₂} K}
  {t : LaxTensorCategory.{u₁, v₁, u₃, v₃} K}

/-- The category structure on lax tensor functors `t' → t`, with morphisms given by lax tensor
natural transformations. -/
instance instCategory : Category (LaxTensorFunctor t' t) where
  Hom := LaxTensorNatTrans
  id := LaxTensorNatTrans.id
  comp := LaxTensorNatTrans.comp
  id_comp α := by ext; simp
  comp_id α := by ext; simp
  assoc α β γ := by ext; simp

@[simp]
theorem hom_id_hom (f : LaxTensorFunctor t' t) : (𝟙 f : f ⟶ f).hom = 𝟙 f.functor := rfl

@[simp, reassoc]
theorem hom_comp_hom {f g h : LaxTensorFunctor t' t} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

@[ext]
theorem hom_ext {f g : LaxTensorFunctor t' t} {α β : f ⟶ g} (h : α.hom = β.hom) : α = β :=
  LaxTensorNatTrans.ext h

/-- Construct an isomorphism in `LaxTensorFunctor t' t` from a monoidal natural isomorphism
between the underlying functors satisfying the base compatibility condition. -/
@[expose]
def isoMk {f g : LaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsMonoidal e.hom]
    (hcompat : f.compat ≫ Functor.whiskerLeft t'.base e.hom = g.compat := by cat_disch) :
    f ≅ g where
  hom := { hom := e.hom, compat_eq := hcompat }
  inv :=
    { hom := e.inv
      compat_eq := by
        rw [← hcompat, Category.assoc, ← Functor.whiskerLeft_comp, e.hom_inv_id,
          Functor.whiskerLeft_id', Category.comp_id] }
  hom_inv_id := LaxTensorNatTrans.ext e.hom_inv_id
  inv_hom_id := LaxTensorNatTrans.ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {f g : LaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsMonoidal e.hom]
    (hcompat : f.compat ≫ Functor.whiskerLeft t'.base e.hom = g.compat) :
    (isoMk e hcompat).hom.hom = e.hom := rfl

@[simp]
theorem isoMk_inv_hom {f g : LaxTensorFunctor t' t} (e : f.functor ≅ g.functor)
    [NatTrans.IsMonoidal e.hom]
    (hcompat : f.compat ≫ Functor.whiskerLeft t'.base e.hom = g.compat) :
    (isoMk e hcompat).inv.hom = e.inv := rfl

end LaxTensorFunctor

end LaxTensorNatTrans

/-! ### 4. Lax tensor functors from internal commutative monoids -/

section OfCommMon

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [SymmetricCategory K]

@[reassoc]
private theorem tensorμ_comp_braiding_tensorHom {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory C] [SymmetricCategory C] (X₁ Y₁ X₂ Y₂ : C) :
    tensorμ X₁ Y₁ X₂ Y₂ ≫ ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) =
      (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom ≫ tensorμ X₂ Y₂ X₁ Y₁ := by
  dsimp only [tensorμ]
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ Y₁ X₂).hom ▷ Y₂ ⊗≫
        ((β_ X₁ X₂).hom ▷ (Y₁ ⊗ Y₂) ≫ (X₂ ⊗ X₁) ◁ (β_ Y₁ Y₂).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ Y₁ X₂).hom ▷ Y₂ ⊗≫
        X₁ ◁ X₂ ◁ (β_ Y₁ Y₂).hom ⊗≫ (β_ X₁ X₂).hom ▷ Y₂ ▷ Y₁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ Y₁ X₂).hom ▷ Y₂ ⊗≫
        X₁ ◁ X₂ ◁ (β_ Y₁ Y₂).hom ⊗≫ (β_ X₁ X₂).hom ▷ Y₂ ▷ Y₁ ⊗≫
        X₂ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ Y₁ ⊗≫ 𝟙 _ := by
      rw [SymmetricCategory.symmetry X₁ Y₂, id_whiskerRight, whiskerLeft_id]; monoidal
    _ = _ := by monoidal

namespace LaxTensorCategory

variable (t : LaxTensorCategory.{u₁, v₁, u₂, v₂} K)

/-- The underlying functor `K ⥤ t.obj` induced by a commutative monoid object `B : CommMon t.obj`,
sending `z : K` to `t.base.obj z ⊗ B.X`. -/
@[expose]
def ofCommMonFunctor (B : CommMon t.obj) : K ⥤ t.obj :=
  t.base ⋙ MonoidalCategory.tensorRight B.X

theorem ofCommMonFunctor_def (B : CommMon t.obj) :
    t.ofCommMonFunctor B = t.base ⋙ MonoidalCategory.tensorRight B.X := rfl

@[simp]
theorem ofCommMonFunctor_obj (B : CommMon t.obj) (z : K) :
    (t.ofCommMonFunctor B).obj z = t.base.obj z ⊗ B.X := rfl

@[simp]
theorem ofCommMonFunctor_map (B : CommMon t.obj) {z₁ z₂ : K} (α : z₁ ⟶ z₂) :
    (t.ofCommMonFunctor B).map α = t.base.map α ▷ B.X := rfl

private theorem ofCommMon_ε_eq (B : CommMon t.obj) :
    ε t.base ≫ (ρ_ (t.base.obj (𝟙_ K))).inv ≫ (t.base.obj (𝟙_ K) ◁ MonObj.one (X := B.X)) =
      (λ_ (𝟙_ t.obj)).inv ≫ (ε t.base ⊗ₘ MonObj.one (X := B.X)) := by
  rw [tensorHom_def, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

/-- The lax monoidal structure on `t.ofCommMonFunctor B` induced by the commutative monoid
structure on `B`. -/
instance instLaxMonoidalOfCommMonFunctor (B : CommMon t.obj) :
    (t.ofCommMonFunctor B).LaxMonoidal where
  ε := ε t.base ≫ (ρ_ (t.base.obj (𝟙_ K))).inv ≫ (t.base.obj (𝟙_ K) ◁ MonObj.one (X := B.X))
  μ x y := tensorμ (t.base.obj x) B.X (t.base.obj y) B.X ≫
    (μ t.base x y ⊗ₘ MonObj.mul (X := B.X))
  μ_natural_left f y := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    rw [← tensorHom_id (t.base.map f), tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
      μ_natural_left, id_whiskerRight, Category.id_comp, Category.assoc,
      ← tensorHom_id (t.base.map (f ▷ y)), tensorHom_comp_tensorHom, Category.comp_id]
  μ_natural_right x f := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    rw [← tensorHom_id (t.base.map f), tensorμ_natural_right_assoc, tensorHom_comp_tensorHom,
      μ_natural_right, whiskerLeft_id, Category.id_comp, Category.assoc,
      ← tensorHom_id (t.base.map (x ◁ f)), tensorHom_comp_tensorHom, Category.comp_id]
  associativity x y z := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    rw [comp_whiskerRight_assoc, Category.assoc, tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom_assoc, ← tensorHom_id (t.base.map (α_ x y z).hom),
      tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
      Functor.LaxMonoidal.associativity, MonObj.mul_assoc, ← tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom, tensor_associativity_assoc]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]
  left_unitality x := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    rw [ofCommMon_ε_eq, comp_whiskerRight_assoc, Category.assoc, tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom_assoc, ← tensorHom_id (t.base.map (λ_ x).hom),
      tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
      ← Functor.LaxMonoidal.left_unitality, MonObj.one_mul, ← tensor_left_unitality]
  right_unitality x := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    rw [ofCommMon_ε_eq, MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      tensorμ_natural_right_assoc, tensorHom_comp_tensorHom_assoc,
      ← tensorHom_id (t.base.map (ρ_ x).hom), tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc, ← Functor.LaxMonoidal.right_unitality, MonObj.mul_one,
      ← tensor_right_unitality]

@[simp]
theorem ofCommMonFunctor_ε (B : CommMon t.obj) :
    ε (t.ofCommMonFunctor B) =
      ε t.base ≫ (ρ_ (t.base.obj (𝟙_ K))).inv ≫ (t.base.obj (𝟙_ K) ◁ MonObj.one (X := B.X)) := rfl

@[simp]
theorem ofCommMonFunctor_μ (B : CommMon t.obj) (x y : K) :
    μ (t.ofCommMonFunctor B) x y =
      tensorμ (t.base.obj x) B.X (t.base.obj y) B.X ≫
        (μ t.base x y ⊗ₘ MonObj.mul (X := B.X)) := rfl

/-- The lax braided structure on `t.ofCommMonFunctor B`. -/
instance instLaxBraidedOfCommMonFunctor (B : CommMon t.obj) :
    (t.ofCommMonFunctor B).LaxBraided where
  braided x y := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map, ofCommMonFunctor_μ]
    rw [Category.assoc, ← tensorHom_id (t.base.map (β_ x y).hom), tensorHom_comp_tensorHom,
      Category.comp_id, Functor.LaxBraided.braided]
    conv_lhs => rw [← IsCommMonObj.mul_comm (X := B.X)]
    rw [← tensorHom_comp_tensorHom, tensorμ_comp_braiding_tensorHom_assoc]

/-- The base comparison natural transformation `t.base ⟶ 𝟭 K ⋙ t.ofCommMonFunctor B` induced by
the unit `MonObj.one (X := B.X)` of `B`. -/
@[expose]
def ofCommMonCompat (B : CommMon t.obj) :
    t.base ⟶ (LaxTensorCategory.id K).base ⋙ t.ofCommMonFunctor B where
  app z := (ρ_ (t.base.obj z)).inv ≫ (t.base.obj z ◁ MonObj.one (X := B.X))
  naturality _ _ α := by
    change t.base.map α ≫ (ρ_ (t.base.obj _)).inv ≫ (t.base.obj _ ◁ MonObj.one (X := B.X)) =
      ((ρ_ (t.base.obj _)).inv ≫ (t.base.obj _ ◁ MonObj.one (X := B.X))) ≫
        (t.base.map α ▷ B.X)
    rw [rightUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

@[simp]
theorem ofCommMonCompat_app (B : CommMon t.obj) (z : K) :
    (t.ofCommMonCompat B).app z =
      (ρ_ (t.base.obj z)).inv ≫ (t.base.obj z ◁ MonObj.one (X := B.X)) := rfl

/-- Monoidality of the base comparison `t.ofCommMonCompat B`. -/
instance instIsMonoidalOfCommMonCompat (B : CommMon t.obj) :
    NatTrans.IsMonoidal (t.ofCommMonCompat B) where
  unit := by
    dsimp only [LaxTensorCategory.id]
    simp [ofCommMonCompat_app, ofCommMonFunctor_ε]
  tensor x y := by
    change μ t.base x y ≫ (ρ_ (t.base.obj (x ⊗ y))).inv ≫
        (t.base.obj (x ⊗ y) ◁ MonObj.one (X := B.X)) =
      (((ρ_ (t.base.obj x)).inv ≫ (t.base.obj x ◁ MonObj.one (X := B.X))) ⊗ₘ
        ((ρ_ (t.base.obj y)).inv ≫ (t.base.obj y ◁ MonObj.one (X := B.X)))) ≫
        (tensorμ (t.base.obj x) B.X (t.base.obj y) B.X ≫
          (μ t.base x y ⊗ₘ MonObj.mul (X := B.X))) ≫
        (t.base.map (𝟙 (x ⊗ y)) ▷ B.X)
    rw [Functor.map_id, id_whiskerRight, Category.comp_id, ← tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom (t.base.obj x), ← id_tensorHom (t.base.obj y), tensorμ_natural_assoc]
    have hρ : ((ρ_ (t.base.obj x)).inv ⊗ₘ (ρ_ (t.base.obj y)).inv) ≫
        tensorμ (t.base.obj x) (𝟙_ t.obj) (t.base.obj y) (𝟙_ t.obj) =
        (ρ_ (t.base.obj x ⊗ t.base.obj y)).inv ≫
          ((t.base.obj x ⊗ t.base.obj y) ◁ (λ_ (𝟙_ t.obj)).inv) := by
      rw [← cancel_epi ((ρ_ (t.base.obj x)).hom ⊗ₘ (ρ_ (t.base.obj y)).hom),
        tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp, rightUnitor_monoidal_assoc,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        whiskerLeft_id, Category.comp_id]
    have hη : (λ_ (𝟙_ t.obj)).inv ≫
        (MonObj.one (X := B.X) ⊗ₘ MonObj.one (X := B.X)) ≫ MonObj.mul (X := B.X) =
        MonObj.one (X := B.X) := by simp [tensorHom_def']
    conv_rhs => rw [← Category.assoc, hρ]
    rw [Category.assoc, id_tensorHom_id, ← id_tensorHom (t.base.obj x ⊗ t.base.obj y),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp,
      ← Category.assoc, hη, tensorHom_def, Category.assoc, rightUnitor_inv_naturality_assoc]

/-- The lax tensor functor `LaxTensorCategory.id K → t` induced by a commutative monoid object
`B : CommMon t.obj`. -/
@[expose]
def ofCommMon (B : CommMon t.obj) : LaxTensorFunctor (LaxTensorCategory.id K) t where
  functor := t.ofCommMonFunctor B
  compat := t.ofCommMonCompat B

theorem ofCommMon_def (B : CommMon t.obj) :
    t.ofCommMon B = { functor := t.ofCommMonFunctor B, compat := t.ofCommMonCompat B } := rfl

@[simp]
theorem ofCommMon_functor (B : CommMon t.obj) :
    (t.ofCommMon B).functor = t.ofCommMonFunctor B := rfl

@[simp]
theorem ofCommMon_compat (B : CommMon t.obj) :
    (t.ofCommMon B).compat = t.ofCommMonCompat B := rfl

theorem ofCommMon_compat_app (B : CommMon t.obj) (z : K) :
    (t.ofCommMon B).compat.app z =
      (ρ_ (t.base.obj z)).inv ≫ (t.base.obj z ◁ MonObj.one (X := B.X)) := rfl

/-- The natural transformation `t.ofCommMonFunctor B ⟶ t.ofCommMonFunctor B'` induced by a
morphism `φ : B ⟶ B'` of commutative monoid objects. -/
@[expose]
def ofCommMonMapHom {B B' : CommMon t.obj} (φ : B ⟶ B') :
    t.ofCommMonFunctor B ⟶ t.ofCommMonFunctor B' where
  app z := t.base.obj z ◁ (φ.hom.hom : B.X ⟶ B'.X)
  naturality _ _ α := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_map]
    change (t.base.map α ▷ B.toMon.X) ≫ (t.base.obj _ ◁ φ.hom.hom) =
      (t.base.obj _ ◁ φ.hom.hom) ≫ (t.base.map α ▷ B'.toMon.X)
    rw [whisker_exchange]

@[simp]
theorem ofCommMonMapHom_app {B B' : CommMon t.obj} (φ : B ⟶ B') (z : K) :
    (t.ofCommMonMapHom φ).app z = t.base.obj z ◁ φ.hom.hom := rfl

/-- Monoidality of the natural transformation `t.ofCommMonMapHom φ`. -/
instance instIsMonoidalOfCommMonMapHom {B B' : CommMon t.obj} (φ : B ⟶ B') :
    NatTrans.IsMonoidal (t.ofCommMonMapHom φ) where
  unit := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_ε, ofCommMonMapHom_app]
    change (ε t.base ≫ (ρ_ (t.base.obj (𝟙_ K))).inv ≫
        (t.base.obj (𝟙_ K) ◁ MonObj.one (X := B.toMon.X))) ≫
        (t.base.obj (𝟙_ K) ◁ φ.hom.hom) =
      ε t.base ≫ (ρ_ (t.base.obj (𝟙_ K))).inv ≫
        (t.base.obj (𝟙_ K) ◁ MonObj.one (X := B'.toMon.X))
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, IsMonHom.one_hom]
  tensor x y := by
    dsimp only [ofCommMonFunctor_obj, ofCommMonFunctor_μ, ofCommMonMapHom_app]
    change (tensorμ (t.base.obj x) B.toMon.X (t.base.obj y) B.toMon.X ≫
        (μ t.base x y ⊗ₘ MonObj.mul (X := B.toMon.X))) ≫
        (t.base.obj (x ⊗ y) ◁ φ.hom.hom) =
      (t.base.obj x ◁ φ.hom.hom ⊗ₘ t.base.obj y ◁ φ.hom.hom) ≫
        tensorμ (t.base.obj x) B'.toMon.X (t.base.obj y) B'.toMon.X ≫
        (μ t.base x y ⊗ₘ MonObj.mul (X := B'.toMon.X))
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      IsMonHom.mul_hom, ← Category.id_comp (μ t.base x y), ← tensorHom_comp_tensorHom,
      ← id_tensorHom, ← id_tensorHom, tensorμ_natural_assoc]
    simp only [id_tensorHom_id, Category.id_comp]

/-- The lax tensor natural transformation `t.ofCommMon B → t.ofCommMon B'` induced by a morphism
`φ : B ⟶ B'` in `CommMon t.obj`. -/
@[expose]
def ofCommMonMap {B B' : CommMon t.obj} (φ : B ⟶ B') :
    LaxTensorNatTrans (t.ofCommMon B) (t.ofCommMon B') where
  hom := t.ofCommMonMapHom φ
  instIsMonoidal := t.instIsMonoidalOfCommMonMapHom φ
  compat_eq := by
    ext z
    dsimp only [LaxTensorCategory.id, ofCommMon]
    change ((ρ_ (t.base.obj z)).inv ≫ (t.base.obj z ◁ MonObj.one (X := B.toMon.X))) ≫
        (t.base.obj z ◁ φ.hom.hom) =
      (ρ_ (t.base.obj z)).inv ≫ (t.base.obj z ◁ MonObj.one (X := B'.toMon.X))
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, IsMonHom.one_hom]

@[simp]
theorem ofCommMonMap_hom {B B' : CommMon t.obj} (φ : B ⟶ B') :
    (t.ofCommMonMap φ).hom = t.ofCommMonMapHom φ := rfl

theorem ofCommMonMap_hom_app {B B' : CommMon t.obj} (φ : B ⟶ B') (z : K) :
    (t.ofCommMonMap φ).hom.app z = t.base.obj z ◁ φ.hom.hom := rfl

@[simp]
theorem ofCommMonMap_id (B : CommMon t.obj) :
    t.ofCommMonMap (𝟙 B) = LaxTensorNatTrans.id (t.ofCommMon B) := by
  ext z
  change t.base.obj z ◁ 𝟙 B.X = 𝟙 (t.base.obj z ⊗ B.X)
  simp

@[simp]
theorem ofCommMonMap_comp {B₁ B₂ B₃ : CommMon t.obj} (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) :
    t.ofCommMonMap (φ ≫ ψ) = (t.ofCommMonMap φ).comp (t.ofCommMonMap ψ) := by
  ext z
  change t.base.obj z ◁ (φ.hom.hom ≫ ψ.hom.hom) =
    (t.base.obj z ◁ φ.hom.hom) ≫ (t.base.obj z ◁ ψ.hom.hom)
  rw [MonoidalCategory.whiskerLeft_comp]

/-- The functor sending commutative monoid objects in `t.obj` to lax tensor functors from
`LaxTensorCategory.id K` to `t`. -/
@[expose]
def ofCommMonHomFunctor : CommMon t.obj ⥤ LaxTensorFunctor (LaxTensorCategory.id K) t where
  obj := t.ofCommMon
  map := t.ofCommMonMap
  map_id := t.ofCommMonMap_id
  map_comp := t.ofCommMonMap_comp

theorem ofCommMonHomFunctor_def :
    t.ofCommMonHomFunctor =
      { obj := t.ofCommMon, map := t.ofCommMonMap,
        map_id := t.ofCommMonMap_id, map_comp := t.ofCommMonMap_comp } := rfl

@[simp]
theorem ofCommMonHomFunctor_obj (B : CommMon t.obj) :
    t.ofCommMonHomFunctor.obj B = t.ofCommMon B := rfl

@[simp]
theorem ofCommMonHomFunctor_map {B B' : CommMon t.obj} (φ : B ⟶ B') :
    t.ofCommMonHomFunctor.map φ = t.ofCommMonMap φ := rfl

end LaxTensorCategory

end OfCommMon

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: the identity lax tensor category over `Type u` is strong. -/
theorem LaxTensorCategory.isStrong_id_type : (LaxTensorCategory.id (Type u)).IsStrong :=
  LaxTensorCategory.isStrong_id

/-- Positive witness: `ofCommMon` applied to the trivial commutative monoid in `Type u` yields a
lax tensor functor whose base comparison sends `x` to `(x, PUnit.unit)`. -/
theorem LaxTensorCategory.ofCommMon_trivial_type_compat (X : Type u) (x : X) :
    (((LaxTensorCategory.id (Type u)).ofCommMon (CommMon.trivial (Type u))).compat.app X).hom'.toFun
      x = ((x, PUnit.unit.{u + 1}) : X × PUnit.{u + 1}) := rfl

/-- Negative sharpness witness: the base compatibility condition `compat_eq` in
`LaxTensorNatTrans` is strictly stronger than monoidality of the underlying natural transformation.
There exist a lax tensor category `t` over `Type u`, lax tensor functors `f, g : t → t` with the
same underlying functor `𝟭 t.obj`, and a monoidal natural transformation `τ : f.functor ⟶ g.functor`
that does not lift to any `LaxTensorNatTrans f g`. -/
theorem LaxTensorNatTrans.exists_monoidal_not_lifting :
    ∃ (t : LaxTensorCategory.{u + 1, u, u + 1, u} (Type u)) (f g : LaxTensorFunctor t t)
      (τ : f.functor ⟶ g.functor),
      NatTrans.IsMonoidal τ ∧ ¬ ∃ α : LaxTensorNatTrans f g, α.hom = τ := by
  let instMon : MonObj (ULift.{u} (Bool × Bool)) :=
    { one := TypeCat.ofHom fun (_ : PUnit.{u + 1}) ↦ ULift.up (true, true)
      mul := TypeCat.ofHom fun (p : ULift.{u} (Bool × Bool) × ULift.{u} (Bool × Bool)) ↦
        ULift.up (p.1.down.1 && p.2.down.1, p.1.down.2 && p.2.down.2)
      one_mul := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, ⟨a, b⟩⟩ ↦ by
        change ULift.up (true && a, true && b) = ULift.up (a, b)
        simp
      mul_one := ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, ⟨⟩⟩ ↦ by
        change ULift.up (a && true, b && true) = ULift.up (a, b)
        simp
      mul_assoc := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨a₃, b₃⟩⟩ ↦ by
        change ULift.up ((a₁ && a₂) && a₃, (b₁ && b₂) && b₃) =
          ULift.up (a₁ && (a₂ && a₃), b₁ && (b₂ && b₃))
        simp [Bool.and_assoc] }
  let instComm : @IsCommMonObj (Type u) _ _ _ (ULift.{u} (Bool × Bool)) instMon :=
    @IsCommMonObj.mk (Type u) _ _ _ (ULift.{u} (Bool × Bool)) instMon <|
      ConcreteCategory.hom_ext _ _ fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ by
        change ULift.up (a₂ && a₁, b₂ && b₁) = ULift.up (a₁ && a₂, b₁ && b₂)
        simp [Bool.and_comm]
  let B : CommMon (Type u) :=
    { X := ULift.{u} (Bool × Bool), mon := instMon, comm := instComm }
  let swapEndo : B ⟶ B :=
    CommMon.homMk <|
      Mon.Hom.mk' (TypeCat.ofHom fun (p : ULift.{u} (Bool × Bool)) ↦ ULift.up (p.down.2, p.down.1))
        (ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ rfl)
        (ConcreteCategory.hom_ext _ _ fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ rfl)
  let t : LaxTensorCategory.{u + 1, u, u + 1, u} (Type u) :=
    { obj := Type u, instCategory := inferInstance, instMonoidal := inferInstance,
      instSymmetric := inferInstance,
      base := (LaxTensorCategory.id (Type u)).ofCommMonFunctor B,
      instLaxBraided := (LaxTensorCategory.id (Type u)).instLaxBraidedOfCommMonFunctor B }
  let f : LaxTensorFunctor t t := LaxTensorFunctor.id t
  let σNat : t.base ⟶ t.base := (LaxTensorCategory.id (Type u)).ofCommMonMapHom swapEndo
  have hσ := (LaxTensorCategory.id (Type u)).instIsMonoidalOfCommMonMapHom swapEndo
  let g : LaxTensorFunctor t t :=
    { functor := 𝟭 (Type u)
      compat := σNat ≫ t.base.rightUnitor.inv
      instIsMonoidal :=
        @NatTrans.IsMonoidal.mk _ _ _ _ _ _ t.base (t.base ⋙ 𝟭 (Type u))
          (σNat ≫ t.base.rightUnitor.inv) t.instLaxBraided.toLaxMonoidal
          (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ t.base (𝟭 (Type u))
            t.instLaxBraided.toLaxMonoidal Functor.LaxMonoidal.id)
          (by
            rw [NatTrans.comp_app, Functor.rightUnitor_inv_app, Category.comp_id]
            change _ = 𝟙 _ ≫ _
            rw [Category.id_comp]
            exact hσ.unit)
          (fun x y ↦ by
            rw [NatTrans.comp_app, Functor.rightUnitor_inv_app, Category.comp_id]
            change _ = _ ≫ 𝟙 _ ≫ _
            rw [Category.id_comp]
            exact hσ.tensor x y) }
  refine ⟨t, f, g, 𝟙 (𝟭 (Type u)), NatTrans.IsMonoidal.id (F₁ := 𝟭 (Type u)), ?_⟩
  rintro ⟨α, hα⟩
  have hcompat := α.compat_eq_app PUnit.{u + 1}
  rw [hα] at hcompat
  have hval := congrArg (fun (φ : (PUnit.{u + 1} × ULift.{u} (Bool × Bool)) ⟶
      (PUnit.{u + 1} × ULift.{u} (Bool × Bool))) ↦
        (φ.hom'.toFun (PUnit.unit, ULift.up (true, false))).2.down.1) hcompat
  have hfalse : true = false := hval
  exact Bool.noConfusion hfalse

end Witnesses

end CategoryTheory
