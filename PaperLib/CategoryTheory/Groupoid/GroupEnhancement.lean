/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic

/-!
# Semidirect Enhancement of Groupoids by Group Actions

Given a group `Γ` acting strictly on a groupoid `C` by endofunctors (`GroupoidAction Γ C`), the
*enhanced groupoid* `EnhancedGroupoid A` has the same underlying objects as `C`, while a morphism
`X ⟶ Y` consists of an element `γ : Γ` together with a morphism `X.obj ⟶ (A.act γ⁻¹).obj Y.obj`
in `C`. Composition is given by the semidirect (Grothendieck) law
`(γ₂, F₂) ∘ (γ₁, F₁) = (γ₂ * γ₁, F₁ ≫ A_{γ₁⁻¹}(F₂))`.

When `C` is pairwise connected (`∀ X Y : C, Nonempty (X ⟶ Y)`) and thin (`Quiver.IsThin C`), any
`MulAction Γ C` on objects canonically induces a `GroupoidAction Γ C`
(`GroupoidAction.ofThinMulAction`), and for every object `X : EnhancedGroupoid A` the canonical map
sending `γ : Γ` to `(γ, uniqueHom X (act γ⁻¹ X))` induces group isomorphisms `Γ ≃* End X`
(`EnhancedGroupoid.endMulEquiv`) and `Γ ≃* Aut X` (`EnhancedGroupoid.autMulEquiv`). Conversely,
when `C` fails to be thin at `X`, the group projection `Aut X →* Γ` has a nontrivial kernel. We
also establish functoriality and equivalences of enhanced groupoids under equivariant functors. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `CategoryTheory.GroupoidAction`: strict left action of a group `Γ` on a groupoid `C` by
  endofunctors, with `GroupoidAction.comap`, `GroupoidAction.restrictSubgroup`,
  `GroupoidAction.trivial`, and `GroupoidAction.ofThinMulAction`.
- `CategoryTheory.EnhancedGroupoid`, `CategoryTheory.EnhancedGroupoid.Hom`,
  `CategoryTheory.EnhancedGroupoid.instCategory`, `CategoryTheory.EnhancedGroupoid.instGroupoid`:
  objects, semidirect morphisms, and `Groupoid` structure on `EnhancedGroupoid A`.
- `CategoryTheory.EnhancedGroupoid.inl`, `CategoryTheory.EnhancedGroupoid.projEnd`,
  `CategoryTheory.EnhancedGroupoid.projAut`, `CategoryTheory.EnhancedGroupoid.endOfThin`,
  `CategoryTheory.EnhancedGroupoid.endMulEquiv`, `CategoryTheory.EnhancedGroupoid.autMulEquiv`:
  faithful base inclusion, projections to `Γ`, and canonical endomorphism and automorphism group
  isomorphisms for pairwise connected thin groupoids.
- `CategoryTheory.EnhancedGroupoid.mapEquivariant`,
  `CategoryTheory.EnhancedGroupoid.equivOfEquivariantThinEquiv`: equivariant functor lifting and
  equivalence of enhanced thin groupoids.
- `CategoryTheory.EnhancedGroupoid.IndiscreteObj`,
  `CategoryTheory.EnhancedGroupoid.zmodTwoAutMulEquiv`: indiscrete thin groupoid wrapper and
  concrete automorphism group isomorphism for `ZMod 2`.

## Main results

- `CategoryTheory.EnhancedGroupoid.instFaithfulInl`: faithfulness of the base inclusion
  `C ⥤ EnhancedGroupoid A`.
- `CategoryTheory.EnhancedGroupoid.projAut_autMulEquiv`,
  `CategoryTheory.EnhancedGroupoid.autMonoidHom_injective`: section property and injectivity of
  the canonical homomorphism `Γ →* Aut X` on pairwise connected thin groupoids.
- `CategoryTheory.EnhancedGroupoid.not_injective_projAut_singleObjZModTwo`: sharpness example
  showing `projAut` fails to be injective when `Quiver.IsThin` is dropped.

## References

- Ronald Brown, *Topology and Groupoids*, BookSurge, 2006.
- Philip J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold, 1971.
- Ronald Brown, *From Groups to Groupoids: a Brief Survey*, Bulletin of the London Mathematical
  Society 19 (1987), 113–134, `doi:10.1112/blms/19.2.113`.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory

/-! ### 1. Strict Group Actions on Groupoids -/

/-- A strict left action of a group `Γ` on a groupoid `C` via endofunctors `act γ : C ⥤ C`, with
objectwise identity and multiplication laws accompanied by `eqToHom`-coherent morphism laws. -/
structure GroupoidAction (Γ : Type w₁) [Group Γ] (C : Type u₁) [Groupoid.{v₁} C] where
  /-- The endofunctor of `C` associated to each group element `γ : Γ`. -/
  act : Γ → (C ⥤ C)
  /-- The identity element `1 : Γ` fixes every object of `C`. -/
  act_one_obj : ∀ X : C, (act 1).obj X = X
  /-- Multiplication in `Γ` composes left-to-right on objects of `C`. -/
  act_mul_obj : ∀ (γ₂ γ₁ : Γ) (X : C), (act (γ₂ * γ₁)).obj X = (act γ₂).obj ((act γ₁).obj X)
  /-- The identity endofunctor `act 1` acts as the identity on morphisms modulo `eqToHom`. -/
  act_one_map : ∀ {X Y : C} (f : X ⟶ Y),
    (act 1).map f = eqToHom (act_one_obj X) ≫ f ≫ eqToHom (act_one_obj Y).symm
  /-- Multiplication in `Γ` composes on morphisms modulo `eqToHom`. -/
  act_mul_map : ∀ (γ₂ γ₁ : Γ) {X Y : C} (f : X ⟶ Y),
    (act (γ₂ * γ₁)).map f =
      eqToHom (act_mul_obj γ₂ γ₁ X) ≫ (act γ₂).map ((act γ₁).map f) ≫
        eqToHom (act_mul_obj γ₂ γ₁ Y).symm

namespace GroupoidAction

section Basic

variable {Γ : Type w₁} [Group Γ] {C : Type u₁} [Groupoid.{v₁} C]

/-- Transport `(A.act γ₁).map` along an equality `γ₁ = γ₂` in `Γ`. -/
theorem act_congr_map (A : GroupoidAction Γ C) {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) {X Y : C} (f : X ⟶ Y) :
    (A.act γ₁).map f =
      eqToHom (congrArg (fun γ ↦ (A.act γ).obj X) h) ≫
        (A.act γ₂).map f ≫
        eqToHom (congrArg (fun γ ↦ (A.act γ).obj Y) h.symm) := by
  subst h; simp

/-- Rewrite iterated functor action `(A.act γ₂).map ((A.act γ₁).map f)` via `A.act (γ₂ * γ₁)`. -/
private theorem act_map_act_map (A : GroupoidAction Γ C) (γ₂ γ₁ : Γ) {X Y : C} (f : X ⟶ Y) :
    (A.act γ₂).map ((A.act γ₁).map f) =
      eqToHom (A.act_mul_obj γ₂ γ₁ X).symm ≫
        (A.act (γ₂ * γ₁)).map f ≫
        eqToHom (A.act_mul_obj γ₂ γ₁ Y) := by
  rw [A.act_mul_map γ₂ γ₁ f]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp]

/-- Pull back a `GroupoidAction Γ C` along a group homomorphism `φ : Λ →* Γ`. -/
@[expose] def comap {Λ : Type w₂} [Group Λ] (φ : Λ →* Γ) (A : GroupoidAction Γ C) :
    GroupoidAction Λ C where
  act δ := A.act (φ δ)
  act_one_obj X := (congrArg (fun γ ↦ (A.act γ).obj X) (map_one φ)).trans (A.act_one_obj X)
  act_mul_obj δ₂ δ₁ X :=
    (congrArg (fun γ ↦ (A.act γ).obj X) (map_mul φ δ₂ δ₁)).trans (A.act_mul_obj (φ δ₂) (φ δ₁) X)
  act_one_map {_ _} f := by
    rw [A.act_congr_map (map_one φ) f, A.act_one_map f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  act_mul_map δ₂ δ₁ {_ _} f := by
    rw [A.act_congr_map (map_mul φ δ₂ δ₁) f, A.act_mul_map (φ δ₂) (φ δ₁) f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Definitional unfolding of `GroupoidAction.comap` on endofunctors. -/
@[simp, grind =]
theorem comap_act {Λ : Type w₂} [Group Λ] (φ : Λ →* Γ) (A : GroupoidAction Γ C) (δ : Λ) :
    (A.comap φ).act δ = A.act (φ δ) := rfl

/-- Restrict a `GroupoidAction Γ C` to a subgroup `H : Subgroup Γ`. -/
@[expose] def restrictSubgroup (H : Subgroup Γ) (A : GroupoidAction Γ C) : GroupoidAction H C :=
  A.comap H.subtype

/-- Definitional unfolding of `GroupoidAction.restrictSubgroup` on endofunctors. -/
@[simp, grind =]
theorem restrictSubgroup_act (H : Subgroup Γ) (A : GroupoidAction Γ C) (h : H) :
    (A.restrictSubgroup H).act h = A.act h.1 := rfl

end Basic

/-- The trivial action of `Γ` on `C` by the identity functor `𝟭 C`. -/
@[expose] def trivial (Γ : Type w₁) [Group Γ] (C : Type u₁) [Groupoid.{v₁} C] :
    GroupoidAction Γ C where
  act _ := 𝟭 C
  act_one_obj _ := rfl
  act_mul_obj _ _ _ := rfl
  act_one_map {_ _} f := by simp
  act_mul_map _ _ {_ _} f := by simp

@[simp, grind =]
theorem trivial_act {Γ : Type w₁} [Group Γ] {C : Type u₁} [Groupoid.{v₁} C] (γ : Γ) :
    (trivial Γ C).act γ = 𝟭 C := rfl

/-- In a pairwise connected groupoid `C`, choose a morphism `X ⟶ Y`. -/
@[expose] noncomputable def thinUniqueHom {C : Type u₁} [Groupoid.{v₁} C]
    (hconn : ∀ X Y : C, Nonempty (X ⟶ Y)) (X Y : C) : X ⟶ Y :=
  Classical.choice (hconn X Y)

@[simp, grind =]
theorem thinUniqueHom_self {C : Type u₁} [Groupoid.{v₁} C]
    (hconn : ∀ X Y : C, Nonempty (X ⟶ Y)) [Quiver.IsThin C] (X : C) :
    thinUniqueHom hconn X X = 𝟙 X :=
  Subsingleton.elim _ _

/-- In a pairwise connected thin groupoid, composing chosen morphisms gives the chosen morphism. -/
theorem thinUniqueHom_comp {C : Type u₁} [Groupoid.{v₁} C]
    (hconn : ∀ X Y : C, Nonempty (X ⟶ Y)) [Quiver.IsThin C] (X Y Z : C) :
    thinUniqueHom hconn X Y ≫ thinUniqueHom hconn Y Z = thinUniqueHom hconn X Z :=
  Subsingleton.elim _ _

/-- Any left `MulAction Γ C` on the object type of a pairwise connected thin groupoid `C` extends
uniquely to a `GroupoidAction Γ C` sending `(f : X ⟶ Y)` to the unique morphism
`γ • X ⟶ γ • Y`. -/
@[expose] noncomputable def ofThinMulAction (Γ : Type w₁) [Group Γ] (C : Type u₁) [Groupoid.{v₁} C]
    (hconn : ∀ X Y : C, Nonempty (X ⟶ Y)) [Quiver.IsThin C] [MulAction Γ C] :
    GroupoidAction Γ C where
  act γ :=
    { obj := fun X ↦ γ • X
      map := fun {X Y} _ ↦ thinUniqueHom hconn (γ • X) (γ • Y)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  act_one_obj X := one_smul Γ X
  act_mul_obj γ₂ γ₁ X := mul_smul γ₂ γ₁ X
  act_one_map {_ _} _ := Subsingleton.elim _ _
  act_mul_map _ _ {_ _} _ := Subsingleton.elim _ _

@[simp, grind =]
theorem ofThinMulAction_act_obj {Γ : Type w₁} [Group Γ] {C : Type u₁} [Groupoid.{v₁} C]
    (hconn : ∀ X Y : C, Nonempty (X ⟶ Y)) [Quiver.IsThin C]
    [MulAction Γ C] (γ : Γ) (X : C) :
    ((ofThinMulAction Γ C hconn).act γ).obj X = γ • X := rfl

end GroupoidAction

/-! ### 2. Semidirect Enhanced Groupoid Construction -/

/-- The semidirect enhancement `EnhancedGroupoid A` of a groupoid `C` by a `GroupoidAction Γ C`,
carrying the same underlying objects as `C`. -/
@[ext]
structure EnhancedGroupoid {Γ : Type w₁} [Group Γ] {C : Type u₁} [Groupoid.{v₁} C]
    (A : GroupoidAction Γ C) : Type u₁ where
  /-- Wrap an object of `C` as an object of `EnhancedGroupoid A`. -/
  ofObj ::
  /-- Underlying object in `C`. -/
  obj : C

namespace EnhancedGroupoid

section GroupoidStructure

variable {Γ : Type w₁} [Group Γ] {C : Type u₁} [Groupoid.{v₁} C] (A : GroupoidAction Γ C)

@[simp, grind =]
theorem ofObj_obj (X : EnhancedGroupoid A) : ofObj X.obj = X := rfl

instance instNonempty [Nonempty C] : Nonempty (EnhancedGroupoid A) :=
  Nonempty.map ofObj inferInstance

/-- A morphism `X ⟶ Y` in `EnhancedGroupoid A` is a formal semidirect pair `(γ, mor)` consisting
of `γ : Γ` and a morphism `mor : X.obj ⟶ (A.act γ⁻¹).obj Y.obj` in `C`, representing `A_γ ∘ mor`. -/
structure Hom (X Y : EnhancedGroupoid A) : Type (max w₁ v₁) where
  /-- The group element component in `Γ`. -/
  γ : Γ
  /-- The underlying morphism `X.obj ⟶ (A.act γ⁻¹).obj Y.obj` in `C`. -/
  mor : X.obj ⟶ (A.act γ⁻¹).obj Y.obj

/-- Constructor equality criterion for `EnhancedGroupoid.Hom` via `eqToHom`. -/
theorem Hom.mk_eq_mk {X Y : EnhancedGroupoid A} {γ₁ γ₂ : Γ}
    {m₁ : X.obj ⟶ (A.act γ₁⁻¹).obj Y.obj} {m₂ : X.obj ⟶ (A.act γ₂⁻¹).obj Y.obj}
    (hγ : γ₁ = γ₂)
    (hmor : m₁ ≫ eqToHom (congrArg (fun γ ↦ (A.act γ⁻¹).obj Y.obj) hγ) = m₂) :
    (⟨γ₁, m₁⟩ : Hom A X Y) = ⟨γ₂, m₂⟩ := by
  subst hγ
  simp only [eqToHom_refl, Category.comp_id] at hmor
  subst hmor
  rfl

/-- Extensionality for `EnhancedGroupoid.Hom` via `eqToHom`, avoiding heterogeneous equality. -/
theorem Hom.ext_hom {X Y : EnhancedGroupoid A} {f g : Hom A X Y} (hγ : f.γ = g.γ)
    (hmor : f.mor ≫ eqToHom (congrArg (fun γ ↦ (A.act γ⁻¹).obj Y.obj) hγ) = g.mor) :
    f = g :=
  Hom.mk_eq_mk A hγ hmor

/-- Extensionality for `EnhancedGroupoid.Hom` when `C` is thin (`Quiver.IsThin C`). -/
theorem Hom.ext_of_isThin [Quiver.IsThin C] {X Y : EnhancedGroupoid A} {f g : Hom A X Y}
    (hγ : f.γ = g.γ) : f = g :=
  Hom.ext_hom A hγ (Subsingleton.elim _ _)

/-- Object identity `X.obj = (A.act 1⁻¹).obj X.obj` used in `Hom.id`. -/
theorem id_obj_eq (X : EnhancedGroupoid A) :
    X.obj = (A.act (1 : Γ)⁻¹).obj X.obj :=
  ((congrArg (fun γ ↦ (A.act γ).obj X.obj) (inv_one (G := Γ))).trans (A.act_one_obj X.obj)).symm

/-- Object identity `(A.act γ₁⁻¹).obj ((A.act γ₂⁻¹).obj Z) = (A.act (γ₂ * γ₁)⁻¹).obj Z`. -/
theorem comp_obj_eq (γ₁ γ₂ : Γ) (Z : C) :
    (A.act γ₁⁻¹).obj ((A.act γ₂⁻¹).obj Z) = (A.act (γ₂ * γ₁)⁻¹).obj Z :=
  (A.act_mul_obj γ₁⁻¹ γ₂⁻¹ Z).symm.trans
    (congrArg (fun γ ↦ (A.act γ).obj Z) (mul_inv_rev γ₂ γ₁).symm)

/-- Left object identity `Y = (A.act γ).obj ((A.act γ⁻¹).obj Y)` used in `Hom.inv`. -/
theorem inv_obj_eq_left (γ : Γ) (Y : C) :
    Y = (A.act γ).obj ((A.act γ⁻¹).obj Y) :=
  (A.act_one_obj Y).symm.trans
    ((congrArg (fun δ ↦ (A.act δ).obj Y) (mul_inv_cancel γ).symm).trans
      (A.act_mul_obj γ γ⁻¹ Y))

/-- Right object identity `(A.act γ).obj X = (A.act γ⁻¹⁻¹).obj X` used in `Hom.inv`. -/
theorem inv_obj_eq_right (γ : Γ) (X : C) :
    (A.act γ).obj X = (A.act γ⁻¹⁻¹).obj X :=
  congrArg (fun δ ↦ (A.act δ).obj X) (inv_inv γ).symm

/-- Identity morphism `(1, eqToHom ...)` on `X : EnhancedGroupoid A`. -/
@[expose] def Hom.id (X : EnhancedGroupoid A) : Hom A X X where
  γ := 1
  mor := eqToHom (id_obj_eq A X)

/-- Semidirect composition `(f ≫ g) = (g.γ * f.γ, f.mor ≫ (A.act f.γ⁻¹).map g.mor ≫ eqToHom ...)`
matching `(A_{γ₂} F₂) ∘ (A_{γ₁} F₁) = A_{γ₂ γ₁} (A_{γ₁⁻¹}(F₂) ∘ F₁)`. -/
@[expose] def Hom.comp {X Y Z : EnhancedGroupoid A} (f : Hom A X Y) (g : Hom A Y Z) :
    Hom A X Z where
  γ := g.γ * f.γ
  mor := f.mor ≫ (A.act f.γ⁻¹).map g.mor ≫ eqToHom (comp_obj_eq A f.γ g.γ Z.obj)

/-- Semidirect inverse `(f.γ⁻¹, eqToHom ... ≫ (A.act f.γ).map (Groupoid.inv f.mor) ≫ eqToHom ...)`
in `EnhancedGroupoid A`. -/
@[expose] def Hom.inv {X Y : EnhancedGroupoid A} (f : Hom A X Y) : Hom A Y X where
  γ := f.γ⁻¹
  mor :=
    eqToHom (inv_obj_eq_left A f.γ Y.obj) ≫
      (A.act f.γ).map (Groupoid.inv f.mor) ≫
      eqToHom (inv_obj_eq_right A f.γ X.obj)

/-- Category structure on `EnhancedGroupoid A`. -/
instance instCategory : Category.{max w₁ v₁} (EnhancedGroupoid A) where
  Hom X Y := Hom A X Y
  id X := Hom.id A X
  comp f g := Hom.comp A f g
  id_comp {X Y} f := by
    dsimp only [Hom.comp, Hom.id]
    refine Hom.mk_eq_mk A (mul_one f.γ) ?_
    rw [A.act_congr_map inv_one f.mor, A.act_one_map f.mor]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  comp_id {X Y} f := by
    dsimp only [Hom.comp, Hom.id]
    refine Hom.mk_eq_mk A (one_mul f.γ) ?_
    rw [eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  assoc {W X Y Z} f g h := by
    dsimp only [Hom.comp]
    refine Hom.mk_eq_mk A (mul_assoc h.γ g.γ f.γ).symm ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map,
      A.act_congr_map (mul_inv_rev g.γ f.γ) h.mor, A.act_map_act_map f.γ⁻¹ g.γ⁻¹ h.mor]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

@[simp, grind =]
theorem id_γ (X : EnhancedGroupoid A) : Hom.γ (𝟙 X : X ⟶ X) = 1 := rfl

@[simp, grind =]
theorem id_mor (X : EnhancedGroupoid A) :
    Hom.mor (𝟙 X : X ⟶ X) = (Hom.id A X).mor := rfl

@[simp, grind =]
theorem comp_γ {X Y Z : EnhancedGroupoid A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.γ (f ≫ g) = Hom.γ g * Hom.γ f := rfl

@[simp, grind =]
theorem comp_mor {X Y Z : EnhancedGroupoid A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.mor (f ≫ g) = (Hom.comp A f g).mor := rfl

/-- Groupoid structure on `EnhancedGroupoid A`. -/
instance instGroupoid : Groupoid.{max w₁ v₁} (EnhancedGroupoid A) where
  inv f := Hom.inv A f
  inv_comp {X Y} f := by
    change Hom.comp A (Hom.inv A f) f = Hom.id A Y
    dsimp only [Hom.comp, Hom.inv, Hom.id]
    refine Hom.mk_eq_mk A (mul_inv_cancel f.γ) ?_
    rw [A.act_congr_map (inv_inv f.γ) f.mor]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc ((A.act f.γ).map (Groupoid.inv f.mor)), ← Functor.map_comp,
      Groupoid.inv_comp, Functor.map_id, Category.id_comp, eqToHom_trans]
  comp_inv {X Y} f := by
    change Hom.comp A f (Hom.inv A f) = Hom.id A X
    dsimp only [Hom.comp, Hom.inv, Hom.id]
    refine Hom.mk_eq_mk A (inv_mul_cancel f.γ) ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
      A.act_map_act_map f.γ⁻¹ f.γ (Groupoid.inv f.mor),
      A.act_congr_map (inv_mul_cancel f.γ) (Groupoid.inv f.mor), A.act_one_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]

@[simp, grind =]
theorem inv_γ {X Y : EnhancedGroupoid A} (f : X ⟶ Y) :
    Hom.γ (Groupoid.inv f) = (Hom.γ f)⁻¹ := rfl

/-- Faithful canonical inclusion functor `C ⥤ EnhancedGroupoid A` placing `C` at `γ = 1`. -/
@[expose] def inl : C ⥤ EnhancedGroupoid A where
  obj X := ofObj X
  map {X Y} f :=
    { γ := 1
      mor := f ≫ eqToHom (id_obj_eq A (ofObj Y)) }
  map_id X := by
    change (⟨1, 𝟙 X ≫ eqToHom (id_obj_eq A (ofObj X))⟩ : Hom A (ofObj X) (ofObj X)) =
      Hom.id A (ofObj X)
    dsimp only [Hom.id]
    refine Hom.mk_eq_mk A rfl ?_
    simp only [Category.id_comp, eqToHom_refl, Category.comp_id]
  map_comp {X Y Z} f g := by
    change (⟨1, (f ≫ g) ≫ eqToHom (id_obj_eq A (ofObj Z))⟩ : Hom A (ofObj X) (ofObj Z)) =
      Hom.comp A ⟨1, f ≫ eqToHom (id_obj_eq A (ofObj Y))⟩
        ⟨1, g ≫ eqToHom (id_obj_eq A (ofObj Z))⟩
    dsimp only [Hom.comp]
    refine Hom.mk_eq_mk A (one_mul 1).symm ?_
    rw [Functor.map_comp, eqToHom_map, A.act_congr_map inv_one g, A.act_one_map g]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

@[simp, grind =]
theorem inl_obj (X : C) : (inl A).obj X = ofObj X := rfl

@[simp, grind =]
theorem inl_map_γ {X Y : C} (f : X ⟶ Y) : Hom.γ ((inl A).map f) = 1 := rfl

instance instFaithfulInl : (inl A).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    change ({ γ := 1, mor := f₁ ≫ eqToHom (id_obj_eq A (ofObj Y)) } :
        Hom A (ofObj X) (ofObj Y)) =
      { γ := 1, mor := f₂ ≫ eqToHom (id_obj_eq A (ofObj Y)) } at h
    injection h with _ hm
    exact (cancel_mono (eqToHom (id_obj_eq A (ofObj Y)))).mp hm

/-! ### 3. Fundamental / Automorphism Group Projections and Thin Isomorphism -/

/-- Canonical group homomorphism `End X →* Γ` projecting an endomorphism in the groupoid
`EnhancedGroupoid A` to its `Γ`-component (`(f * g : End X).asHom = g.asHom ≫ f.asHom`). -/
@[expose] def projEnd (X : EnhancedGroupoid A) : End X →* Γ where
  toFun e := Hom.γ e.asHom
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem projEnd_apply (X : EnhancedGroupoid A) (e : End X) :
    projEnd A X e = Hom.γ e.asHom := rfl

/-- Canonical group homomorphism `Aut X →* Γ` projecting an automorphism of `X` in
`EnhancedGroupoid A` to its `Γ`-component via `Aut.toEnd`. -/
@[expose] def projAut (X : EnhancedGroupoid A) : Aut X →* Γ :=
  (projEnd A X).comp Aut.toEnd

@[simp, grind =]
theorem projAut_apply (X : EnhancedGroupoid A) (e : Aut X) :
    projAut A X e = Hom.γ (Aut.toEnd e).asHom := rfl

/-- In any groupoid, `Aut.toEnd : Aut X →* End X` is a group isomorphism. -/
@[expose] def autEquivEnd (X : EnhancedGroupoid A) : Aut X ≃* End X where
  toFun := Aut.toEnd
  invFun e := Aut.isoEquiv.symm (Groupoid.isoEquivHom X X |>.symm e.asHom)
  left_inv e := by
    apply Aut.ext
    ext : 1
    rfl
  right_inv e := by
    ext : 1
    rfl
  map_mul' := map_mul Aut.toEnd

/-- When `C` is pairwise connected, every `γ : Γ` determines a canonical endomorphism
`(γ, thinUniqueHom hconn X.obj ((A.act γ⁻¹).obj X.obj))` of `X : EnhancedGroupoid A`. -/
@[expose] noncomputable def endOfThin (hconn : ∀ U V : C, Nonempty (U ⟶ V))
    (X : EnhancedGroupoid A) (γ : Γ) : End X :=
  End.of
    { γ := γ
      mor := GroupoidAction.thinUniqueHom hconn X.obj ((A.act γ⁻¹).obj X.obj) }

@[simp, grind =]
theorem endOfThin_γ (hconn : ∀ U V : C, Nonempty (U ⟶ V))
    (X : EnhancedGroupoid A) (γ : Γ) :
    Hom.γ (endOfThin A hconn X γ).asHom = γ := rfl

/-- When `C` is pairwise connected and thin, `γ ↦ endOfThin A hconn X γ` is a canonical group
isomorphism `Γ ≃* End X`. -/
@[expose] noncomputable def endMulEquiv (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) : Γ ≃* End X where
  toFun := endOfThin A hconn X
  invFun := projEnd A X
  left_inv _ := rfl
  right_inv e := by
    ext : 1
    exact Hom.ext_of_isThin A rfl
  map_mul' _ _ := by
    ext : 1
    exact Hom.ext_of_isThin A rfl

@[simp, grind =]
theorem endMulEquiv_apply (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) (γ : Γ) :
    endMulEquiv A hconn X γ = endOfThin A hconn X γ := rfl

@[simp, grind =]
theorem endMulEquiv_symm_apply (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) (e : End X) :
    (endMulEquiv A hconn X).symm e = projEnd A X e := rfl

/-- When `C` is pairwise connected and thin, `Γ ≃* Aut X` identifies `Γ` with the automorphism
(fundamental) group of `EnhancedGroupoid A` at any base object `X`. -/
@[expose] noncomputable def autMulEquiv (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) : Γ ≃* Aut X :=
  (endMulEquiv A hconn X).trans (autEquivEnd A X).symm

/-- Projecting `autMulEquiv A hconn X γ` back to `Γ` via `projAut` recovers `γ`. -/
@[grind =]
theorem projAut_autMulEquiv (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) (γ : Γ) :
    projAut A X (autMulEquiv A hconn X γ) = γ := by
  change projEnd A X (autEquivEnd A X ((autEquivEnd A X).symm (endMulEquiv A hconn X γ))) = γ
  rw [(autEquivEnd A X).apply_symm_apply]
  rfl

@[simp, grind =]
theorem autMulEquiv_asIso_hom_γ (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) (γ : Γ) :
    Hom.γ (autMulEquiv A hconn X γ).asIso.hom = γ :=
  projAut_autMulEquiv A hconn X γ

/-- For any pairwise connected thin groupoid `C` and any object `X : EnhancedGroupoid A`, the
canonical homomorphism `Γ →* Aut X` is injective. -/
theorem autMonoidHom_injective (hconn : ∀ U V : C, Nonempty (U ⟶ V)) [Quiver.IsThin C]
    (X : EnhancedGroupoid A) :
    Function.Injective (autMulEquiv A hconn X : Γ →* Aut X) :=
  (autMulEquiv A hconn X).injective

/-! ### 4. Equivariant Functors and Equivalences of Enhanced Groupoids -/

/-- Action of `mapEquivariant` on morphisms of `EnhancedGroupoid A`. -/
@[expose] def mapEquivariantHom {Γ₂ : Type w₂} [Group Γ₂] {C₂ : Type u₂} [Groupoid.{v₂} C₂]
    (A₂ : GroupoidAction Γ₂ C₂) (φ : Γ →* Γ₂) (F : C ⥤ C₂)
    (hobj : ∀ (γ : Γ) (X : C), F.obj ((A.act γ).obj X) = (A₂.act (φ γ)).obj (F.obj X))
    {X Y : EnhancedGroupoid A} (f : Hom A X Y) :
    Hom A₂ (ofObj (F.obj X.obj)) (ofObj (F.obj Y.obj)) where
  γ := φ f.γ
  mor :=
    F.map f.mor ≫
      eqToHom ((hobj f.γ⁻¹ Y.obj).trans
        (congrArg (fun δ ↦ (A₂.act δ).obj (F.obj Y.obj)) (map_inv φ f.γ)))

/-- Lift a functor `F : C ⥤ C₂` that is strictly equivariant with respect to a group homomorphism
`φ : Γ →* Γ₂` to a functor `EnhancedGroupoid A ⥤ EnhancedGroupoid A₂`. -/
@[expose] def mapEquivariant {Γ₂ : Type w₂} [Group Γ₂] {C₂ : Type u₂} [Groupoid.{v₂} C₂]
    (A₂ : GroupoidAction Γ₂ C₂) (φ : Γ →* Γ₂) (F : C ⥤ C₂)
    (hobj : ∀ (γ : Γ) (X : C), F.obj ((A.act γ).obj X) = (A₂.act (φ γ)).obj (F.obj X))
    (hmap : ∀ (γ : Γ) {X Y : C} (u : X ⟶ Y),
      F.map ((A.act γ).map u) =
        eqToHom (hobj γ X) ≫ (A₂.act (φ γ)).map (F.map u) ≫ eqToHom (hobj γ Y).symm) :
    EnhancedGroupoid A ⥤ EnhancedGroupoid A₂ where
  obj X := ofObj (F.obj X.obj)
  map {X Y} f := mapEquivariantHom A A₂ φ F hobj f
  map_id X := by
    rw [show (𝟙 X : X ⟶ X) = Hom.id A X from rfl,
      show (𝟙 (ofObj (F.obj X.obj)) : ofObj (F.obj X.obj) ⟶ ofObj (F.obj X.obj)) =
        Hom.id A₂ (ofObj (F.obj X.obj)) from rfl]
    dsimp only [mapEquivariantHom, Hom.id]
    refine Hom.mk_eq_mk A₂ (map_one φ) ?_
    dsimp only
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
  map_comp {X Y Z} f g := by
    rw [show (f ≫ g : X ⟶ Z) = Hom.comp A f g from rfl]
    change mapEquivariantHom A A₂ φ F hobj (Hom.comp A f g) =
      Hom.comp A₂ (mapEquivariantHom A A₂ φ F hobj f) (mapEquivariantHom A A₂ φ F hobj g)
    dsimp only [mapEquivariantHom, Hom.comp]
    refine Hom.mk_eq_mk A₂ (map_mul φ g.γ f.γ) ?_
    dsimp only
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
      hmap f.γ⁻¹ g.mor, A₂.act_congr_map (map_inv φ f.γ) (F.map g.mor)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

@[simp, grind =]
theorem mapEquivariant_obj {Γ₂ : Type w₂} [Group Γ₂] {C₂ : Type u₂} [Groupoid.{v₂} C₂]
    (A₂ : GroupoidAction Γ₂ C₂) (φ : Γ →* Γ₂) (F : C ⥤ C₂) (hobj) (hmap)
    (X : EnhancedGroupoid A) :
    (mapEquivariant A A₂ φ F hobj hmap).obj X = ofObj (F.obj X.obj) := rfl

@[simp, grind =]
theorem mapEquivariant_map_γ {Γ₂ : Type w₂} [Group Γ₂] {C₂ : Type u₂} [Groupoid.{v₂} C₂]
    (A₂ : GroupoidAction Γ₂ C₂) (φ : Γ →* Γ₂) (F : C ⥤ C₂) (hobj) (hmap)
    {X Y : EnhancedGroupoid A} (f : X ⟶ Y) :
    Hom.γ ((mapEquivariant A A₂ φ F hobj hmap).map f) = φ (Hom.γ f) := rfl

end GroupoidStructure

/-- Given two pairwise connected thin groupoids `C₁` and `C₂` with `MulAction`s of `Γ₁` and `Γ₂`,
a group isomorphism `φ : Γ₁ ≃* Γ₂` and a bijection `e : C₁ ≃ C₂` intertwining the actions
(`∀ γ X, e (γ • X) = φ γ • e X`) induce a canonical categorical equivalence between the enhanced
groupoids. -/
@[expose] noncomputable def equivOfEquivariantThinEquiv
    {Γ₁ : Type w₁} [Group Γ₁] {C₁ : Type u₁} [Groupoid.{v₁} C₁]
    (hconn₁ : ∀ U V : C₁, Nonempty (U ⟶ V)) [Quiver.IsThin C₁] [MulAction Γ₁ C₁]
    {Γ₂ : Type w₂} [Group Γ₂] {C₂ : Type u₂} [Groupoid.{v₂} C₂]
    (hconn₂ : ∀ U V : C₂, Nonempty (U ⟶ V)) [Quiver.IsThin C₂] [MulAction Γ₂ C₂]
    (φ : Γ₁ ≃* Γ₂) (e : C₁ ≃ C₂)
    (heq : ∀ (γ : Γ₁) (X : C₁), e (γ • X) = φ γ • e X) :
    EnhancedGroupoid (GroupoidAction.ofThinMulAction Γ₁ C₁ hconn₁) ≌
      EnhancedGroupoid (GroupoidAction.ofThinMulAction Γ₂ C₂ hconn₂) := by
  let A₁ := GroupoidAction.ofThinMulAction Γ₁ C₁ hconn₁
  let A₂ := GroupoidAction.ofThinMulAction Γ₂ C₂ hconn₂
  let F : C₁ ⥤ C₂ :=
    { obj := e
      map := fun {X Y} _ ↦ GroupoidAction.thinUniqueHom hconn₂ (e X) (e Y)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let G : C₂ ⥤ C₁ :=
    { obj := e.symm
      map := fun {X Y} _ ↦ GroupoidAction.thinUniqueHom hconn₁ (e.symm X) (e.symm Y)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hsymm : ∀ (δ : Γ₂) (Y : C₂), e.symm (δ • Y) = φ.symm δ • e.symm Y := by
    intro δ Y
    apply e.injective
    rw [e.apply_symm_apply, heq, φ.apply_symm_apply, e.apply_symm_apply]
  let E₁ := mapEquivariant A₁ A₂ φ.toMonoidHom F heq (fun _ {_ _} _ ↦ Subsingleton.elim _ _)
  let E₂ := mapEquivariant A₂ A₁ φ.symm.toMonoidHom G hsymm (fun _ {_ _} _ ↦ Subsingleton.elim _ _)
  refine Equivalence.mk E₁ E₂ ?_ ?_
  · refine NatIso.ofComponents
      (fun X ↦
        { hom := { γ := 1, mor := GroupoidAction.thinUniqueHom hconn₁ _ _ }
          inv := { γ := 1, mor := GroupoidAction.thinUniqueHom hconn₁ _ _ }
          hom_inv_id := Hom.ext_of_isThin A₁ (mul_one 1)
          inv_hom_id := Hom.ext_of_isThin A₁ (mul_one 1) })
      fun {X Y} f ↦ Hom.ext_of_isThin A₁ (by
        simp only [E₁, E₂, A₁, A₂, Functor.id_obj, Functor.comp_obj, Functor.id_map,
          GroupoidAction.ofThinMulAction_act_obj, comp_γ, one_mul, Functor.comp_map, mul_one]
        exact (φ.symm_apply_apply f.γ).symm)
  · refine NatIso.ofComponents
      (fun Y ↦
        { hom := { γ := 1, mor := GroupoidAction.thinUniqueHom hconn₂ _ _ }
          inv := { γ := 1, mor := GroupoidAction.thinUniqueHom hconn₂ _ _ }
          hom_inv_id := Hom.ext_of_isThin A₂ (mul_one 1)
          inv_hom_id := Hom.ext_of_isThin A₂ (mul_one 1) })
      fun {X Y} f ↦ Hom.ext_of_isThin A₂ (by
        simp only [E₁, E₂, A₁, A₂, Functor.comp_obj, Functor.id_obj, Functor.comp_map,
          GroupoidAction.ofThinMulAction_act_obj, comp_γ, one_mul, Functor.id_map, mul_one]
        exact φ.apply_symm_apply f.γ)

/-! ### 5. Positive and Sharpness Witnesses -/

section Witnesses

/-- Wrap a type `α` with its indiscrete (connected thin) groupoid structure in which every pair of
objects has a unique morphism `PUnit`. -/
structure IndiscreteObj (α : Type u₁) : Type u₁ where
  /-- Construct an object of `IndiscreteObj α`. -/
  mk ::
  /-- Underlying value in `α`. -/
  val : α

instance instGroupoidIndiscreteObj (α : Type u₁) :
    Groupoid.{0} (IndiscreteObj α) where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit

instance instIsThinIndiscreteObj (α : Type u₁) : Quiver.IsThin (IndiscreteObj α) :=
  fun _ _ ↦ inferInstanceAs (Subsingleton PUnit.{1})

/-- Every pair of objects in the indiscrete groupoid `IndiscreteObj α` has a morphism. -/
theorem indiscreteObj_nonempty_hom (α : Type u₁) (X Y : IndiscreteObj α) :
    Nonempty (X ⟶ Y) :=
  ⟨PUnit.unit⟩

instance instMulActionIndiscreteObj {Γ : Type w₁} [Group Γ] {α : Type u₁}
    [MulAction Γ α] : MulAction Γ (IndiscreteObj α) where
  smul γ x := ⟨γ • x.val⟩
  one_smul x := congrArg IndiscreteObj.mk (one_smul Γ x.val)
  mul_smul γ₂ γ₁ x := congrArg IndiscreteObj.mk (mul_smul γ₂ γ₁ x.val)

/-- Left regular translation action of `Multiplicative (ZMod 2)` on `ZMod 2`. -/
instance instMulActionMultZModTwo : MulAction (Multiplicative (ZMod 2)) (ZMod 2) where
  smul γ x := Multiplicative.toAdd γ + x
  one_smul x := zero_add x
  mul_smul γ₂ γ₁ x := add_assoc (Multiplicative.toAdd γ₂) (Multiplicative.toAdd γ₁) x

/-- Positive witness: enhancing the 2-object connected thin groupoid `IndiscreteObj (ZMod 2)` by
`Multiplicative (ZMod 2)` yields an automorphism group canonically isomorphic to
`Multiplicative (ZMod 2)`. -/
@[expose] noncomputable def zmodTwoAutMulEquiv :
    Multiplicative (ZMod 2) ≃*
      Aut (ofObj (A := GroupoidAction.ofThinMulAction
        (Multiplicative (ZMod 2)) (IndiscreteObj (ZMod 2))
        (indiscreteObj_nonempty_hom (ZMod 2))) ⟨0⟩) :=
  autMulEquiv _ (indiscreteObj_nonempty_hom (ZMod 2)) _

/-- Sharpness witness: when the base groupoid `C = SingleObj (Multiplicative (ZMod 2))` is NOT thin,
the projection `projAut` on the enhanced groupoid of the trivial `Multiplicative (ZMod 1)`-action is
NOT injective. -/
theorem not_injective_projAut_singleObjZModTwo :
    ¬ Function.Injective
      (projAut
        (GroupoidAction.trivial (Multiplicative (ZMod 1)) (SingleObj (Multiplicative (ZMod 2))))
        (ofObj (SingleObj.star (Multiplicative (ZMod 2))))) := by
  let A := GroupoidAction.trivial (Multiplicative (ZMod 1)) (SingleObj (Multiplicative (ZMod 2)))
  let X : EnhancedGroupoid A := ofObj (SingleObj.star (Multiplicative (ZMod 2)))
  intro hinj
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let h : X ⟶ X := { γ := 1, mor := g }
  let e : Aut X := Aut.isoEquiv.symm (Groupoid.isoEquivHom X X |>.symm h)
  have heq : projAut A X e = projAut A X 1 := Subsingleton.elim _ _
  have he1 : e = 1 := hinj heq
  have hhom : (Aut.toEnd e).asHom = (Aut.toEnd (1 : Aut X)).asHom :=
    congrArg (fun u : Aut X ↦ (Aut.toEnd u).asHom) he1
  have hmor : Hom.mor h = Hom.mor (𝟙 X : X ⟶ X) := congrArg (Hom.mor (A := A)) hhom
  change g = (1 : Multiplicative (ZMod 2)) at hmor
  have hadd : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hmor
  exact one_ne_zero hadd

end Witnesses

end EnhancedGroupoid

end CategoryTheory
