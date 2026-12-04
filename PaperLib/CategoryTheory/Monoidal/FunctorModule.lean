/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Left Modules over Lax Monoidal Endofunctors, Mixed Convolution Algebras, and Mixed Measurings

Given a monoidal category `C` and a lax monoidal endofunctor `F : C ⥤ C`, a left `F`-module
structure on an endofunctor `G : C ⥤ C` consists of a binatural action
`act X Y : F.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y)` coherent with the tensorator `μ` and unit `ε` of `F`
(Yetter, 2005; Kock, 1972; Aguiar and Mahajan, 2010). This file develops:

1. **Lax monoidal endofunctor modules**: `CategoryTheory.Functor.LaxMonoidalModule` and its
   naturality, associativity, and unitality API (`act_natural`, `act_left_unitality_inv`,
   `act_left_unitality_id`, `act_assoc_inv`).
2. **Canonical instances and strength constructions**: self-modules (`LaxMonoidalModule.ofSelf`,
   `instLaxMonoidalModuleSelf`), left tensorial strengths (`LaxMonoidalModule.ofLeftStrength`),
   composition with a left strong endofunctor (`LaxMonoidalModule.compStrength`,
   `LaxMonoidalModule.ofStrength`), and right tensoring (`LaxMonoidalModule.ofTensorRight`).
3. **Lax closed module maps**: when `C` is monoidal closed, `laxClosedModule F G X Y` with its
   uncurrying and dinaturality laws.
4. **Mixed convolution algebras**: for an `F`-coalgebra `D` and a `G`-algebra `B`, the internal hom
   `(ihom D.V).obj B.a` forms a `G`-algebra `mixedConvAlgebra F G D B`, bifunctorial via
   `mixedConvAlgebraFunctor`.
5. **Mixed measurings and representation**: `MixedMeasuring F G D A B` and the canonical bijection
   `mixedMeasuringEquivConvHom : MixedMeasuring F G D A B ≃ (A ⟶ mixedConvAlgebra F G D B)`.
6. **Concrete example**: on `Type u` with `F = 𝟭 (Type u)` and `G = tensorRight (ULift.{u} Bool)`.

## Main definitions

* `CategoryTheory.Functor.LaxMonoidalModule`: left module structure on an endofunctor `G` over a
  lax monoidal endofunctor `F`.
* `CategoryTheory.Functor.LaxMonoidalModule.ofSelf`,
  `CategoryTheory.Functor.instLaxMonoidalModuleSelf`,
  `CategoryTheory.Functor.LaxMonoidalModule.ofLeftStrength`,
  `CategoryTheory.Functor.LaxMonoidalModule.compStrength`,
  `CategoryTheory.Functor.LaxMonoidalModule.ofStrength`,
  `CategoryTheory.Functor.LaxMonoidalModule.ofTensorRight`: canonical module instances and
  strength-induced constructions.
* `CategoryTheory.Functor.laxClosedModule`: lax closed comparison map induced by a left module in
  a monoidal closed category.
* `CategoryTheory.Functor.mixedConvAlgebra`,
  `CategoryTheory.Functor.mixedConvAlgebraFunctor`: mixed convolution `G`-algebra `[D, B]` and
  its bifunctoriality.
* `CategoryTheory.Functor.MixedMeasuring`,
  `CategoryTheory.Functor.mixedMeasuringEquivConvHom`: mixed measurings between `G`-algebras and
  their representation as `G`-algebra morphisms into `mixedConvAlgebra F G D B`.

## Main results

* `CategoryTheory.Functor.LaxMonoidalModule.act_natural`,
  `CategoryTheory.Functor.LaxMonoidalModule.act_left_unitality_inv`,
  `CategoryTheory.Functor.LaxMonoidalModule.act_left_unitality_id`,
  `CategoryTheory.Functor.LaxMonoidalModule.act_assoc_inv`,
  `CategoryTheory.Functor.LaxMonoidalModule.act_self`: joint naturality, inverse coherence, and
  self-action identities.
* `CategoryTheory.Functor.uncurry_laxClosedModule`,
  `CategoryTheory.Functor.whiskerLeft_laxClosedModule_ev`,
  `CategoryTheory.Functor.laxClosedModule_natural_right`,
  `CategoryTheory.Functor.laxClosedModule_natural_left`: uncurrying and dinaturality of
  `laxClosedModule`.
* `CategoryTheory.Functor.exists_distinct_mixedMeasuring_tensorRight_bool`: concrete example of
  distinct mixed measurings on `Type u`.

## References

* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series
  **29**, American Mathematical Society, 2010, `doi:10.1090/crmm/029`.
* A. Kock, *Strong functors and monoidal monads*, Arch. Math. (Basel) **23** (1972), 113–120,
  `doi:10.1007/bf01304852`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* D. N. Yetter, *Measurable categories*, Appl. Categ. Structures **13** (2005), no. 5–6, 469–500,
  `doi:10.1007/s10485-005-9003-6`.

## Tags

category theory, monoidal category, monoidal endofunctor, tensorial strength, measurable category,
convolution algebra, measuring
-/

public section

universe v u

namespace CategoryTheory.Functor

open CategoryTheory Category MonoidalCategory

/-! ### 1. Left Modules over a Lax Monoidal Endofunctor -/

section Defs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A left module over a lax monoidal endofunctor `F : C ⥤ C` on a monoidal category `C` is an
endofunctor `G : C ⥤ C` equipped with a binatural action `F.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y)`
coherent with the tensorator `LaxMonoidal.μ F` and unit `LaxMonoidal.ε F`. -/
@[ext]
class LaxMonoidalModule (F : C ⥤ C) [F.LaxMonoidal] (G : C ⥤ C) where
  /-- The left action morphism `F.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y)`. -/
  act (F G) : ∀ X Y : C, F.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y)
  /-- Naturality of the action in the first variable. -/
  act_natural_left (F G) :
    ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      F.map f ▷ G.obj Y ≫ act X' Y = act X Y ≫ G.map (f ▷ Y) := by
    cat_disch
  /-- Naturality of the action in the second variable. -/
  act_natural_right (F G) :
    ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      F.obj X ◁ G.map g ≫ act X Y' = act X Y ≫ G.map (X ◁ g) := by
    cat_disch
  /-- Associativity of the action with respect to `LaxMonoidal.μ F`. -/
  act_assoc (F G) :
    ∀ X Y Z : C,
      LaxMonoidal.μ F X Y ▷ G.obj Z ≫ act (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
        (α_ (F.obj X) (F.obj Y) (G.obj Z)).hom ≫ F.obj X ◁ act Y Z ≫ act X (Y ⊗ Z) := by
    cat_disch
  /-- Left unitality of the action with respect to `LaxMonoidal.ε F`. -/
  act_left_unitality (F G) :
    ∀ X : C,
      LaxMonoidal.ε F ▷ G.obj X ≫ act (𝟙_ C) X ≫ G.map (λ_ X).hom = (λ_ (G.obj X)).hom := by
    cat_disch

namespace LaxMonoidalModule

attribute [reassoc (attr := simp)] act_natural_left act_natural_right act_assoc act_left_unitality

variable (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]

/-- Joint naturality of the module action `act F G` in both variables. -/
@[reassoc (attr := simp)]
theorem act_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ G.map g) ≫ act F G X' Y' = act F G X Y ≫ G.map (f ⊗ₘ g) := by
  simp [tensorHom_def]

/-- Inverse left unitality of the module action `act F G`. -/
@[reassoc (attr := simp)]
theorem act_left_unitality_inv (X : C) :
    (λ_ (G.obj X)).inv ≫ LaxMonoidal.ε F ▷ G.obj X ≫ act F G (𝟙_ C) X = G.map (λ_ X).inv := by
  rw [Iso.inv_comp_eq, ← cancel_mono (G.map (λ_ X).hom), assoc, assoc, act_left_unitality,
    ← G.map_comp, Iso.inv_hom_id, G.map_id, comp_id]

/-- Identity form of left unitality for the module action `act F G`. -/
@[reassoc]
theorem act_left_unitality_id (X : C) :
    (λ_ (G.obj X)).inv ≫ LaxMonoidal.ε F ▷ G.obj X ≫ act F G (𝟙_ C) X ≫ G.map (λ_ X).hom =
      𝟙 (G.obj X) := by
  rw [act_left_unitality, Iso.inv_hom_id]

/-- Inverse associativity of the module action `act F G`. -/
@[reassoc (attr := simp)]
theorem act_assoc_inv (X Y Z : C) :
    F.obj X ◁ act F G Y Z ≫ act F G X (Y ⊗ Z) ≫ G.map (α_ X Y Z).inv =
      (α_ (F.obj X) (F.obj Y) (G.obj Z)).inv ≫
        LaxMonoidal.μ F X Y ▷ G.obj Z ≫ act F G (X ⊗ Y) Z := by
  rw [Iso.eq_inv_comp, ← act_assoc_assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, comp_id]

end LaxMonoidalModule

/-! ### 2. Canonical Instances and Constructions from Tensorial Strengths -/

namespace LaxMonoidalModule

/-- Every lax monoidal endofunctor `F` is a left module over itself via its tensorator
`LaxMonoidal.μ F`. -/
@[expose, instance_reducible]
def ofSelf (F : C ⥤ C) [F.LaxMonoidal] : LaxMonoidalModule F F where
  act X Y := LaxMonoidal.μ F X Y
  act_natural_left := fun {_ _} f Y ↦ LaxMonoidal.μ_natural_left F f Y
  act_natural_right := fun X {_ _} g ↦ LaxMonoidal.μ_natural_right F X g
  act_assoc X Y Z := LaxMonoidal.associativity F X Y Z
  act_left_unitality X := (LaxMonoidal.left_unitality F X).symm

end LaxMonoidalModule

/-- Canonical self-module instance on any lax monoidal endofunctor `F`. -/
instance instLaxMonoidalModuleSelf (F : C ⥤ C) [F.LaxMonoidal] : LaxMonoidalModule F F :=
  LaxMonoidalModule.ofSelf F

namespace LaxMonoidalModule

/-- The self-module action on a lax monoidal endofunctor `F` is its tensorator `LaxMonoidal.μ F`.
-/
@[simp]
theorem act_self (F : C ⥤ C) [F.LaxMonoidal] (X Y : C) :
    act F F X Y = LaxMonoidal.μ F X Y :=
  rfl

/-- Construct a `LaxMonoidalModule (𝟭 C) G` structure from a left tensorial strength
`st X Y : X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y)` on an endofunctor `G : C ⥤ C`. -/
@[expose, instance_reducible]
def ofLeftStrength (G : C ⥤ C)
    (st : ∀ X Y : C, X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (st_natural_left : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      f ▷ G.obj Y ≫ st X' Y = st X Y ≫ G.map (f ▷ Y))
    (st_natural_right : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      X ◁ G.map g ≫ st X Y' = st X Y ≫ G.map (X ◁ g))
    (st_assoc : ∀ X Y Z : C,
      st (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
        (α_ X Y (G.obj Z)).hom ≫ X ◁ st Y Z ≫ st X (Y ⊗ Z))
    (st_left_unitality : ∀ X : C,
      st (𝟙_ C) X ≫ G.map (λ_ X).hom = (λ_ (G.obj X)).hom) :
    LaxMonoidalModule (𝟭 C) G where
  act := st
  act_natural_left := fun {_ _} f Y ↦ st_natural_left f Y
  act_natural_right := fun X {_ _} g ↦ st_natural_right X g
  act_assoc X Y Z := by
    simpa only [id_obj, LaxMonoidal.id_μ, id_whiskerRight, id_comp] using st_assoc X Y Z
  act_left_unitality X := by
    simpa only [LaxMonoidal.id_ε, id_whiskerRight, id_comp] using st_left_unitality X

/-- The action of `ofLeftStrength G st ...` is `st`. -/
@[simp]
theorem ofLeftStrength_act (G : C ⥤ C)
    (st : ∀ X Y : C, X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (hL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      f ▷ G.obj Y ≫ st X' Y = st X Y ≫ G.map (f ▷ Y))
    (hR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      X ◁ G.map g ≫ st X Y' = st X Y ≫ G.map (X ◁ g))
    (hA : ∀ X Y Z : C,
      st (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
        (α_ X Y (G.obj Z)).hom ≫ X ◁ st Y Z ≫ st X (Y ⊗ Z))
    (hU : ∀ X : C, st (𝟙_ C) X ≫ G.map (λ_ X).hom = (λ_ (G.obj X)).hom) (X Y : C) :
    (ofLeftStrength G st hL hR hA hU).act X Y = st X Y :=
  rfl

/-- Composing a left `F`-module `H` with a left strong endofunctor `G` (a left `(𝟭 C)`-module)
yields a left `F`-module structure on `H ⋙ G`. -/
@[expose, instance_reducible]
def compStrength (F H G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F H]
    [LaxMonoidalModule (𝟭 C) G] : LaxMonoidalModule F (H ⋙ G) where
  act X Y := act (𝟭 C) G (F.obj X) (H.obj Y) ≫ G.map (act F H X Y)
  act_natural_left := fun {_ _} f Y ↦ by
    dsimp only [comp_obj, comp_map]
    have hL := act_natural_left (F := 𝟭 C) (G := G) (f := F.map f) (Y := H.obj Y)
    dsimp only [id_map] at hL
    rw [← assoc, hL, assoc, ← G.map_comp, act_natural_left, G.map_comp, assoc]
  act_natural_right := fun X {_ _} g ↦ by
    dsimp only [comp_obj, comp_map]
    have hR := act_natural_right (F := 𝟭 C) (G := G) (X := F.obj X) (g := H.map g)
    dsimp only [id_obj] at hR
    rw [← assoc, hR, assoc, ← G.map_comp, act_natural_right, G.map_comp, assoc]
  act_assoc X Y Z := by
    dsimp only [comp_obj, comp_map]
    have hL := act_natural_left (F := 𝟭 C) (G := G) (f := LaxMonoidal.μ F X Y) (Y := H.obj Z)
    have hR := act_natural_right (F := 𝟭 C) (G := G) (X := F.obj X) (g := act F H Y Z)
    have hst := act_assoc (F := 𝟭 C) (G := G) (F.obj X) (F.obj Y) (H.obj Z)
    simp only [id_obj, id_map, LaxMonoidal.id_μ, id_whiskerRight, id_comp] at hL hR hst
    rw [assoc, ← assoc (LaxMonoidal.μ F X Y ▷ _), hL, assoc, ← G.map_comp, ← G.map_comp,
      act_assoc F H X Y Z, G.map_comp, G.map_comp, ← assoc, ← assoc, hst, assoc, assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, ← assoc (F.obj X ◁ G.map _), hR, assoc, assoc]
  act_left_unitality X := by
    dsimp only [comp_obj, comp_map]
    have hL := act_natural_left (F := 𝟭 C) (G := G) (f := LaxMonoidal.ε F) (Y := H.obj X)
    have hst := act_left_unitality (F := 𝟭 C) (G := G) (H.obj X)
    simp only [id_obj, id_map, LaxMonoidal.id_ε, id_whiskerRight, id_comp] at hL hst
    rw [assoc, ← assoc (LaxMonoidal.ε F ▷ _), hL, assoc, ← G.map_comp, ← G.map_comp,
      act_left_unitality F H X]
    exact hst

/-- The action of `compStrength F H G` factors as the strength of `G` followed by `G.map` of the
`F`-module action on `H`. -/
@[simp]
theorem compStrength_act (F H G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F H]
    [LaxMonoidalModule (𝟭 C) G] (X Y : C) :
    (compStrength F H G).act X Y = act (𝟭 C) G (F.obj X) (H.obj Y) ≫ G.map (act F H X Y) :=
  rfl

/-- Given a lax monoidal endofunctor `F` and a left strong endofunctor `G` (a left `(𝟭 C)`-module),
the composite `F ⋙ G` inherits a left `F`-module structure via
`F(X) ⊗ G(F(Y)) ⟶ G(F(X) ⊗ F(Y)) ⟶ G(F(X ⊗ Y))`. -/
@[expose, instance_reducible]
def ofStrength (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule (𝟭 C) G] :
    LaxMonoidalModule F (F ⋙ G) :=
  compStrength F F G

/-- The action of `ofStrength F G` is the strength of `G` followed by `G.map (LaxMonoidal.μ F X Y)`.
-/
@[simp]
theorem ofStrength_act (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule (𝟭 C) G] (X Y : C) :
    (ofStrength F G).act X Y = act (𝟭 C) G (F.obj X) (F.obj Y) ≫ G.map (LaxMonoidal.μ F X Y) :=
  rfl

/-- Every right tensoring endofunctor `tensorRight M = (- ⊗ M)` carries a canonical left tensorial
strength, hence a `LaxMonoidalModule (𝟭 C) (tensorRight M)` structure given by `(α_ X Y M).inv`. -/
@[expose, instance_reducible]
def ofTensorRight (M : C) : LaxMonoidalModule (𝟭 C) (tensorRight M) :=
  ofLeftStrength (tensorRight M) (fun X Y ↦ (α_ X Y M).inv)
    (fun f Y ↦ by simp)
    (fun X g ↦ by simp)
    (fun X Y Z ↦ by
      change (α_ (X ⊗ Y) Z M).inv ≫ (α_ X Y Z).hom ▷ M =
        (α_ X Y (Z ⊗ M)).hom ≫ X ◁ (α_ Y Z M).inv ≫ (α_ X (Y ⊗ Z) M).inv
      rw [Iso.inv_comp_eq, ← cancel_mono (α_ X (Y ⊗ Z) M).hom, assoc, assoc, assoc,
        Iso.inv_hom_id, comp_id, ← cancel_mono (X ◁ (α_ Y Z M).hom), assoc, assoc, assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        comp_id]
      exact MonoidalCategory.pentagon X Y Z M)
    (fun X ↦ (MonoidalCategory.leftUnitor_tensor_hom X M).symm)

/-- The action of `ofTensorRight M` is the inverse associator `(α_ X Y M).inv`. -/
@[simp]
theorem ofTensorRight_act (M X Y : C) :
    (ofTensorRight M).act X Y = (α_ X Y M).inv :=
  rfl

end LaxMonoidalModule

end Defs

/-! ### 3. Lax Closed Module Map -/

section Closed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The lax closed structure map `G.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (G.obj Y)` induced
by a left `F`-module structure on `G` in a monoidal closed category `C`. -/
@[expose]
noncomputable def laxClosedModule (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (X Y : C) : G.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (G.obj Y) :=
  MonoidalClosed.curry (LaxMonoidalModule.act F G X ((ihom X).obj Y) ≫ G.map ((ihom.ev X).app Y))

/-- Definitional expansion of `laxClosedModule`. -/
theorem laxClosedModule_def (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G] (X Y : C) :
    laxClosedModule F G X Y =
      MonoidalClosed.curry
        (LaxMonoidalModule.act F G X ((ihom X).obj Y) ≫ G.map ((ihom.ev X).app Y)) :=
  rfl

/-- Uncurrying `laxClosedModule F G X Y` recovers the module action followed by `G.map` of
evaluation. -/
@[simp]
theorem uncurry_laxClosedModule (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G] (X Y : C) :
    MonoidalClosed.uncurry (laxClosedModule F G X Y) =
      LaxMonoidalModule.act F G X ((ihom X).obj Y) ≫ G.map ((ihom.ev X).app Y) :=
  MonoidalClosed.uncurry_curry _

/-- Evaluation form of `uncurry_laxClosedModule`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_laxClosedModule_ev (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (X Y : C) :
    F.obj X ◁ laxClosedModule F G X Y ≫ (ihom.ev (F.obj X)).app (G.obj Y) =
      LaxMonoidalModule.act F G X ((ihom X).obj Y) ≫ G.map ((ihom.ev X).app Y) :=
  MonoidalClosed.whiskerLeft_curry_ihom_ev_app (A := F.obj X) (X := G.obj Y) _

/-- Naturality of `laxClosedModule F G X Y` in the covariant variable `Y`. -/
@[reassoc]
theorem laxClosedModule_natural_right (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    G.map ((ihom X).map g) ≫ laxClosedModule F G X Y' =
      laxClosedModule F G X Y ≫ (ihom (F.obj X)).map (G.map g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    uncurry_laxClosedModule, uncurry_laxClosedModule, LaxMonoidalModule.act_natural_right_assoc,
    ← G.map_comp, ihom.ev_naturality, G.map_comp, assoc]

/-- Naturality of `laxClosedModule F G X Y` in the contravariant variable `X`. -/
@[reassoc]
theorem laxClosedModule_natural_left (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    {X X' : C} (f : X' ⟶ X) (Y : C) :
    G.map ((MonoidalClosed.pre f).app Y) ≫ laxClosedModule F G X' Y =
      laxClosedModule F G X Y ≫ (MonoidalClosed.pre (F.map f)).app (G.obj Y) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app,
    uncurry_laxClosedModule, uncurry_laxClosedModule, LaxMonoidalModule.act_natural_right_assoc,
    ← G.map_comp, MonoidalClosed.id_tensor_pre_app_comp_ev, G.map_comp,
    LaxMonoidalModule.act_natural_left_assoc]

/-! ### 4. Mixed Convolution `G`-Algebra -/

/-- The mixed convolution `G`-algebra `[D, B]` formed from an `F`-coalgebra `D` and a `G`-algebra
`B` using the left `F`-module structure on `G`. -/
@[expose]
noncomputable def mixedConvAlgebra (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (B : Endofunctor.Algebra G) :
    Endofunctor.Algebra G where
  a := (ihom D.V).obj B.a
  str :=
    laxClosedModule F G D.V B.a ≫
      (ihom (F.obj D.V)).map B.str ≫ (MonoidalClosed.pre D.str).app B.a

/-- The underlying carrier object of `mixedConvAlgebra F G D B` is `(ihom D.V).obj B.a`. -/
@[simp]
theorem mixedConvAlgebra_a (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (B : Endofunctor.Algebra G) :
    (mixedConvAlgebra F G D B).a = (ihom D.V).obj B.a :=
  rfl

/-- The `G`-algebra structure morphism of `mixedConvAlgebra F G D B`. -/
@[simp]
theorem mixedConvAlgebra_str (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (B : Endofunctor.Algebra G) :
    (mixedConvAlgebra F G D B).str =
      laxClosedModule F G D.V B.a ≫
        (ihom (F.obj D.V)).map B.str ≫ (MonoidalClosed.pre D.str).app B.a :=
  rfl

/-- Functoriality of the mixed convolution `G`-algebra, contravariant in the `F`-coalgebra and
covariant in the `G`-algebra. -/
@[expose]
noncomputable def mixedConvAlgebraFunctor (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G] :
    (Endofunctor.Coalgebra F)ᵒᵖ ⥤ Endofunctor.Algebra G ⥤ Endofunctor.Algebra G where
  obj D :=
    { obj := fun B ↦ mixedConvAlgebra F G D.unop B
      map := fun {B₁ B₂} g ↦
        { f := (ihom D.unop.V).map g.f
          h := by
            dsimp only [mixedConvAlgebra]
            rw [laxClosedModule_natural_right_assoc, ← (ihom (F.obj D.unop.V)).map_comp_assoc,
              g.h, (ihom (F.obj D.unop.V)).map_comp_assoc, assoc, assoc,
              MonoidalClosed.pre_comm_ihom_map] }
      map_id := fun B ↦ by ext; exact (ihom D.unop.V).map_id B.a
      map_comp := fun g₁ g₂ ↦ by ext; exact (ihom D.unop.V).map_comp g₁.f g₂.f }
  map {D₁ D₂} φ :=
    { app := fun B ↦
        { f := (MonoidalClosed.pre φ.unop.f).app B.a
          h := by
            dsimp only [mixedConvAlgebra]
            rw [laxClosedModule_natural_left_assoc, assoc, assoc,
              ← (MonoidalClosed.pre (F.map φ.unop.f)).naturality_assoc B.str,
              ← NatTrans.comp_app, ← MonoidalClosed.pre_map, φ.unop.h,
              MonoidalClosed.pre_map, NatTrans.comp_app] }
      naturality := fun {B₁ B₂} g ↦ by ext; exact (MonoidalClosed.pre φ.unop.f).naturality g.f }
  map_id D := by
    ext B : 2
    exact Endofunctor.Algebra.ext
      (congrArg (fun τ : ihom D.unop.V ⟶ ihom D.unop.V ↦ τ.app B.a)
        (MonoidalClosed.pre_id D.unop.V))
  map_comp {D₁ D₂ D₃} φ ψ := by
    ext B : 2
    exact Endofunctor.Algebra.ext
      (congrArg (fun τ : ihom D₁.unop.V ⟶ ihom D₃.unop.V ↦ τ.app B.a)
        (MonoidalClosed.pre_map ψ.unop.f φ.unop.f))

/-- Object action of `mixedConvAlgebraFunctor F G`. -/
@[simp]
theorem mixedConvAlgebraFunctor_obj_obj (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : (Endofunctor.Coalgebra F)ᵒᵖ) (B : Endofunctor.Algebra G) :
    ((mixedConvAlgebraFunctor F G).obj D).obj B = mixedConvAlgebra F G D.unop B :=
  rfl

/-- Morphism action of `(mixedConvAlgebraFunctor F G).obj D` on `G`-algebra morphisms. -/
@[simp]
theorem mixedConvAlgebraFunctor_obj_map (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : (Endofunctor.Coalgebra F)ᵒᵖ) {B₁ B₂ : Endofunctor.Algebra G} (g : B₁ ⟶ B₂) :
    (((mixedConvAlgebraFunctor F G).obj D).map g).f = (ihom D.unop.V).map g.f :=
  rfl

/-- Component action of `(mixedConvAlgebraFunctor F G).map φ` on `G`-algebras. -/
@[simp]
theorem mixedConvAlgebraFunctor_map_app (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    {D₁ D₂ : (Endofunctor.Coalgebra F)ᵒᵖ} (φ : D₁ ⟶ D₂) (B : Endofunctor.Algebra G) :
    (((mixedConvAlgebraFunctor F G).map φ).app B).f =
      (MonoidalClosed.pre φ.unop.f).app B.a :=
  rfl

end Closed

/-! ### 5. Mixed Measurings and Convolution Representation -/

section Measuring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A mixed measuring of `G`-algebras `A` and `B` by an `F`-coalgebra `D` with respect to a left
`F`-module structure on `G`: a morphism `toHom : D.V ⊗ A.a ⟶ B.a` commuting with the coalgebra,
module action, and algebra structure morphisms. -/
@[ext]
structure MixedMeasuring (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (A B : Endofunctor.Algebra G) where
  /-- The underlying morphism `D.V ⊗ A.a ⟶ B.a`. -/
  toHom : D.V ⊗ A.a ⟶ B.a
  /-- Compatibility with the `F`-coalgebra, `F`-module action, and `G`-algebra structures. -/
  comm :
    (D.str ▷ G.obj A.a) ≫ LaxMonoidalModule.act F G D.V A.a ≫ G.map toHom ≫ B.str =
      (D.V ◁ A.str) ≫ toHom

attribute [reassoc (attr := simp)] MixedMeasuring.comm

private theorem uncurry_map_comp_mixedConvAlgebra_str [MonoidalClosed C]
    (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (A B : Endofunctor.Algebra G)
    (f : A.a ⟶ (ihom D.V).obj B.a) :
    MonoidalClosed.uncurry (G.map f ≫ (mixedConvAlgebra F G D B).str) =
      (D.str ▷ G.obj A.a) ≫ LaxMonoidalModule.act F G D.V A.a ≫
        G.map (MonoidalClosed.uncurry f) ≫ B.str := by
  dsimp only [mixedConvAlgebra]
  rw [← assoc, ← assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_left, uncurry_laxClosedModule,
    LaxMonoidalModule.act_natural_right_assoc, assoc, assoc, ← G.map_comp_assoc,
    ← MonoidalClosed.uncurry_eq]

/-- In a monoidal closed category, mixed measurings from `A` to `B` by an `F`-coalgebra `D` are in
canonical bijection with `G`-algebra morphisms from `A` into `mixedConvAlgebra F G D B`. -/
@[expose]
noncomputable def mixedMeasuringEquivConvHom [MonoidalClosed C]
    (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (A B : Endofunctor.Algebra G) :
    MixedMeasuring F G D A B ≃ (A ⟶ mixedConvAlgebra F G D B) where
  toFun m :=
    { f := MonoidalClosed.curry m.toHom
      h := by
        apply MonoidalClosed.uncurry_injective
        change MonoidalClosed.uncurry
            (G.map (MonoidalClosed.curry m.toHom) ≫ (mixedConvAlgebra F G D B).str) =
          MonoidalClosed.uncurry (A.str ≫ MonoidalClosed.curry m.toHom)
        rw [uncurry_map_comp_mixedConvAlgebra_str, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        exact m.comm }
  invFun ψ :=
    { toHom := MonoidalClosed.uncurry (ψ.f : A.a ⟶ (ihom D.V).obj B.a)
      comm := by
        let f : A.a ⟶ (ihom D.V).obj B.a := ψ.f
        change (D.str ▷ G.obj A.a) ≫ LaxMonoidalModule.act F G D.V A.a ≫
            G.map (MonoidalClosed.uncurry f) ≫ B.str =
          (D.V ◁ A.str) ≫ MonoidalClosed.uncurry f
        rw [← uncurry_map_comp_mixedConvAlgebra_str]
        exact (congrArg MonoidalClosed.uncurry ψ.h).trans
          (MonoidalClosed.uncurry_natural_left A.str f) }
  left_inv m := by ext; exact MonoidalClosed.uncurry_curry m.toHom
  right_inv ψ := Endofunctor.Algebra.ext (MonoidalClosed.curry_uncurry ψ.f)

/-- The forward map of `mixedMeasuringEquivConvHom` sends a mixed measuring to its curry. -/
@[simp]
theorem mixedMeasuringEquivConvHom_apply_f [MonoidalClosed C]
    (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (A B : Endofunctor.Algebra G)
    (m : MixedMeasuring F G D A B) :
    (mixedMeasuringEquivConvHom F G D A B m).f = MonoidalClosed.curry m.toHom :=
  rfl

/-- The inverse map of `mixedMeasuringEquivConvHom` sends an algebra morphism to its uncurry. -/
@[simp]
theorem mixedMeasuringEquivConvHom_symm_apply_toHom [MonoidalClosed C]
    (F G : C ⥤ C) [F.LaxMonoidal] [LaxMonoidalModule F G]
    (D : Endofunctor.Coalgebra F) (A B : Endofunctor.Algebra G)
    (ψ : A ⟶ mixedConvAlgebra F G D B) :
    ((mixedMeasuringEquivConvHom F G D A B).symm ψ).toHom = MonoidalClosed.uncurry ψ.f :=
  rfl

end Measuring

/-! ### 6. Concrete Example on `Type u` -/

section Examples

/-- For `F = 𝟭 (Type u)` acting on `G = tensorRight (ULift.{u} Bool)` via
`LaxMonoidalModule.ofTensorRight`, there exist a coalgebra `D` and algebras `A`, `B` admitting two
distinct mixed measurings whose images under `mixedMeasuringEquivConvHom` are distinct `G`-algebra
morphisms `A ⟶ mixedConvAlgebra F G D B`. -/
theorem exists_distinct_mixedMeasuring_tensorRight_bool :
    let _inst : LaxMonoidalModule (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) :=
      LaxMonoidalModule.ofTensorRight (ULift.{u} Bool)
    ∃ (D : Endofunctor.Coalgebra (𝟭 (Type u)))
      (A B : Endofunctor.Algebra (tensorRight (ULift.{u} Bool)))
      (m₁ m₂ : MixedMeasuring (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) D A B),
      m₁ ≠ m₂ ∧
        mixedMeasuringEquivConvHom (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) D A B m₁ ≠
          mixedMeasuringEquivConvHom (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) D A B m₂ := by
  let _inst : LaxMonoidalModule (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) :=
    LaxMonoidalModule.ofTensorRight (ULift.{u} Bool)
  let D : Endofunctor.Coalgebra (𝟭 (Type u)) :=
    { V := ULift.{u} Bool, str := 𝟙 (ULift.{u} Bool) }
  let A : Endofunctor.Algebra (tensorRight (ULift.{u} Bool)) :=
    { a := ULift.{u} Bool, str := ↾fun p ↦ ⟨p.1.down && p.2.down⟩ }
  let m₁ : MixedMeasuring (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) D A A :=
    { toHom := ↾fun p ↦ ⟨p.1.down && p.2.down⟩
      comm := by ext ⟨d, a, b⟩; exact Bool.and_assoc d.down a.down b.down }
  let m₂ : MixedMeasuring (𝟭 (Type u)) (tensorRight (ULift.{u} Bool)) D A A :=
    { toHom := ↾fun p ↦ p.2
      comm := by ext ⟨d, a, b⟩; rfl }
  have hne : m₁ ≠ m₂ := by
    intro h
    have hval := congrArg (fun m ↦ m.toHom (⟨false⟩, ⟨true⟩)) h
    exact Bool.false_ne_true (congrArg ULift.down hval)
  refine ⟨D, A, A, m₁, m₂, hne, ?_⟩
  intro hEq
  exact hne ((mixedMeasuringEquivConvHom (𝟭 (Type u))
    (tensorRight (ULift.{u} Bool)) D A A).injective hEq)

end Examples

end CategoryTheory.Functor
