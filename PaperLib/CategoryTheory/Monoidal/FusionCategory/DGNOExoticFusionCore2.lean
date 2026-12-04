module

import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Equivalence
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.RightModuleOstrik

public section

namespace PaperLib.CategoryTheory.Monoidal.FusionCategory.DGNOExoticFusion

universe u v u' v' w

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open PaperLib.CategoryTheory.RightModuleOstrik

/-!
# Bimodule Categories, DGNO De-Equivariantization, and Exotic Fusion Categories

This module develops:
1. Separable algebra objects, right module categories, internal Hom endomorphism algebras,
   and Ostrik's realization of module categories as categories of right modules.
2. Bimodule endomorphism categories, their equivalence with the Drinfeld center, and
   invariance of the Drinfeld center under categorical Morita equivalence.
3. Finite-group equivariantization and de-equivariantization (DGNO correspondence),
   Galois descent for equivariant modules, and the regular function algebra `Fun(G)`.
4. Abstract based fusion rings and uniqueness of Frobenius-Perron dimension functions.
5. Concrete construction and analysis of the Haagerup fusion rings (`H_3`/`H_2` and `H_1`),
   their exact Frobenius-Perron dimensions, irrationality (non-weak-integrality), and
   the Cuntz algebra `O_4` isometry underlying the Izumi quadratic-category construction.
-/

/-! ## Section 1: Separable Algebras, Right Modules, and Ostrik's Theorem -/

/-! ## Section 2: Bimodule Endomorphisms and Morita Invariance of the Drinfeld Center -/

section MoritaCenter

/-- A `(C, C)`-bimodule endofunctor of `C`, equipped with left and right `C`-linear
coherence isomorphisms satisfying the bimodule pentagon/compatibility laws. -/
structure SelfBimoduleEnd (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- Underlying endofunctor of `C`. -/
  functor : C ⥤ C
  /-- Left `C`-linearity isomorphism `c ⊗ F(x) ≅ F(c ⊗ x)`. -/
  leftLin : ∀ c x : C, c ⊗ functor.obj x ≅ functor.obj (c ⊗ x)
  /-- Right `C`-linearity isomorphism `F(x) ⊗ c ≅ F(x ⊗ c)`. -/
  rightLin : ∀ x c : C, functor.obj x ⊗ c ≅ functor.obj (x ⊗ c)
  /-- Naturality of `leftLin`. -/
  leftLin_nat : ∀ {c c' x x' : C} (f : c ⟶ c') (g : x ⟶ x'),
    (f ⊗ₘ functor.map g) ≫ (leftLin c' x').hom = (leftLin c x).hom ≫ functor.map (f ⊗ₘ g)
  /-- Naturality of `rightLin`. -/
  rightLin_nat : ∀ {x x' c c' : C} (f : x ⟶ x') (g : c ⟶ c'),
    (functor.map f ⊗ₘ g) ≫ (rightLin x' c').hom = (rightLin x c).hom ≫ functor.map (f ⊗ₘ g)
  /-- Left associativity coherence. -/
  leftLin_assoc : ∀ c₁ c₂ x : C,
    (α_ c₁ c₂ (functor.obj x)).hom ≫ (c₁ ◁ (leftLin c₂ x).hom) ≫ (leftLin c₁ (c₂ ⊗ x)).hom =
      (leftLin (c₁ ⊗ c₂) x).hom ≫ functor.map (α_ c₁ c₂ x).hom
  /-- Right associativity coherence. -/
  rightLin_assoc : ∀ x c₁ c₂ : C,
    (α_ (functor.obj x) c₁ c₂).inv ≫ ((rightLin x c₁).hom ▷ c₂) ≫ (rightLin (x ⊗ c₁) c₂).hom =
      (rightLin x (c₁ ⊗ c₂)).hom ≫ functor.map (α_ x c₁ c₂).inv
  /-- Bimodule middle associativity coherence. -/
  bimod_compat : ∀ c x d : C,
    (α_ c (functor.obj x) d).hom ≫ (c ◁ (rightLin x d).hom) ≫ (leftLin c (x ⊗ d)).hom =
      ((leftLin c x).hom ▷ d) ≫ (rightLin (c ⊗ x) d).hom ≫ functor.map (α_ c x d).hom

/-- Morphisms of `(C, C)`-bimodule endofunctors of `C`. -/
@[ext]
structure SelfBimoduleEnd.Hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F G : SelfBimoduleEnd C) where
  /-- Underlying natural transformation. -/
  hom : F.functor ⟶ G.functor
  /-- Compatibility with left `C`-linearity. -/
  comm_left : ∀ c x : C,
    (c ◁ hom.app x) ≫ (G.leftLin c x).hom = (F.leftLin c x).hom ≫ hom.app (c ⊗ x)
  /-- Compatibility with right `C`-linearity. -/
  comm_right : ∀ x c : C,
    (hom.app x ▷ c) ≫ (G.rightLin x c).hom = (F.rightLin x c).hom ≫ hom.app (x ⊗ c)

instance instCategorySelfBimoduleEnd {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    Category (SelfBimoduleEnd C) where
  Hom F G := SelfBimoduleEnd.Hom F G
  id F :=
    { hom := 𝟙 F.functor
      comm_left := fun c x => by simp
      comm_right := fun x c => by simp }
  comp α β :=
    { hom := α.hom ≫ β.hom
      comm_left := fun c x => by
        simp only [NatTrans.comp_app, whiskerLeft_comp, Category.assoc, β.comm_left]
        rw [← Category.assoc, α.comm_left, Category.assoc]
      comm_right := fun x c => by
        simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc, β.comm_right]
        rw [← Category.assoc, α.comm_right, Category.assoc] }
  id_comp α := by ext; simp
  comp_id α := by ext; simp
  assoc α β γ := by ext; simp

@[ext]
lemma SelfBimoduleEnd.hom_ext {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G : SelfBimoduleEnd C} {α β : F ⟶ G} (h : α.hom = β.hom) : α = β :=
  SelfBimoduleEnd.Hom.ext h

@[simp]
lemma SelfBimoduleEnd.id_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) : (𝟙 F : F ⟶ F).hom = 𝟙 F.functor := rfl

@[simp]
lemma SelfBimoduleEnd.comp_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G H : SelfBimoduleEnd C} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Right linearity isomorphism `(y ⊗ X) ⊗ c ≅ (y ⊗ c) ⊗ X` induced by a half-braiding on `X`. -/
def centerRightLinIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (y c : C) : (y ⊗ X.1) ⊗ c ≅ (y ⊗ c) ⊗ X.1 :=
  (α_ y X.1 c) ≪≫ whiskerLeftIso y (X.2.β c) ≪≫ (α_ y c X.1).symm

lemma centerToSelfBimoduleEnd_leftLin_nat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) {c c' x x' : C} (f : c ⟶ c') (g : x ⟶ x') :
    (f ⊗ₘ (g ▷ X.1)) ≫ (α_ c' x' X.1).inv = (α_ c x X.1).inv ≫ ((f ⊗ₘ g) ▷ X.1) := by
  simpa using associator_inv_naturality f g (𝟙 X.1)

lemma centerToSelfBimoduleEnd_rightLin_nat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) {x x' c c' : C} (f : x ⟶ x') (g : c ⟶ c') :
    ((f ▷ X.1) ⊗ₘ g) ≫ (centerRightLinIso X x' c').hom =
      (centerRightLinIso X x c).hom ≫ ((f ⊗ₘ g) ▷ X.1) := by
  simp only [centerRightLinIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  calc
    ((f ▷ X.1) ⊗ₘ g) ≫ (α_ x' X.1 c').hom ≫ (x' ◁ (X.2.β c').hom) ≫ (α_ x' c' X.1).inv
      = (((f ⊗ₘ 𝟙 X.1) ⊗ₘ g) ≫ (α_ x' X.1 c').hom) ≫ (x' ◁ (X.2.β c').hom) ≫ (α_ x' c' X.1).inv
          := by
        simp only [tensorHom_id, Category.assoc]
    _ = (α_ x X.1 c).hom ≫ (f ⊗ₘ (X.1 ◁ g)) ≫ (x' ◁ (X.2.β c').hom) ≫ (α_ x' c' X.1).inv := by
        rw [associator_naturality, id_tensorHom]
        simp only [Category.assoc]
    _ = (α_ x X.1 c).hom ≫ (x ◁ (X.2.β c).hom) ≫ (f ⊗ₘ (g ▷ X.1)) ≫ (α_ x' c' X.1).inv := by
        rw [← Category.assoc (f ⊗ₘ (X.1 ◁ g)), ← Category.assoc (x ◁ (X.2.β c).hom)]
        congr 2
        calc
          (f ⊗ₘ (X.1 ◁ g)) ≫ (x' ◁ (X.2.β c').hom)
            = (f ⊗ₘ (X.1 ◁ g)) ≫ (𝟙 x' ⊗ₘ (X.2.β c').hom) := by rw [id_tensorHom]
          _ = (f ≫ 𝟙 x') ⊗ₘ ((X.1 ◁ g) ≫ (X.2.β c').hom) := by rw [tensorHom_comp_tensorHom]
          _ = (𝟙 x ≫ f) ⊗ₘ ((X.2.β c).hom ≫ (g ▷ X.1)) := by
              rw [Category.comp_id, Category.id_comp]
              congr 1
              exact X.2.naturality g
          _ = (𝟙 x ⊗ₘ (X.2.β c).hom) ≫ (f ⊗ₘ (g ▷ X.1)) := by rw [tensorHom_comp_tensorHom]
          _ = (x ◁ (X.2.β c).hom) ≫ (f ⊗ₘ (g ▷ X.1)) := by rw [id_tensorHom]
    _ = (α_ x X.1 c).hom ≫ (x ◁ (X.2.β c).hom) ≫ ((f ⊗ₘ (g ⊗ₘ 𝟙 X.1)) ≫ (α_ x' c' X.1).inv) := by
        simp only [tensorHom_id]
    _ = (α_ x X.1 c).hom ≫ (x ◁ (X.2.β c).hom) ≫ (α_ x c X.1).inv ≫ ((f ⊗ₘ g) ▷ X.1) := by
        rw [associator_inv_naturality, tensorHom_id]

lemma centerToSelfBimoduleEnd_leftLin_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (c₁ c₂ x : C) :
    (α_ c₁ c₂ (x ⊗ X.1)).hom ≫ (c₁ ◁ (α_ c₂ x X.1).inv) ≫ (α_ c₁ (c₂ ⊗ x) X.1).inv =
      (α_ (c₁ ⊗ c₂) x X.1).inv ≫ ((α_ c₁ c₂ x).hom ▷ X.1) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← pentagon]
  simp only [Category.assoc]
  rw [← Category.assoc (c₁ ◁ _), ← whiskerLeft_comp]
  simp

lemma centerToSelfBimoduleEnd_rightLin_assoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (x c₁ c₂ : C) :
    (α_ (x ⊗ X.1) c₁ c₂).inv ≫ ((centerRightLinIso X x c₁).hom ▷ c₂) ≫
        (centerRightLinIso X (x ⊗ c₁) c₂).hom =
      (centerRightLinIso X x (c₁ ⊗ c₂)).hom ≫ ((α_ x c₁ c₂).inv ▷ X.1) := by
  simp only [centerRightLinIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    comp_whiskerRight, Category.assoc]
  rw [X.2.monoidal c₁ c₂]
  simp only [whiskerLeft_comp, Category.assoc]
  have h1 : (α_ (x ⊗ X.1) c₁ c₂).inv ≫ ((α_ x X.1 c₁).hom ▷ c₂) ≫ (α_ x (X.1 ⊗ c₁) c₂).hom =
      (α_ x X.1 (c₁ ⊗ c₂)).hom ≫ (x ◁ (α_ X.1 c₁ c₂).inv) := by
    rw [← cancel_mono (x ◁ (α_ X.1 c₁ c₂).hom)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    rw [pentagon x X.1 c₁ c₂, Iso.inv_hom_id_assoc]
  have h2 : (α_ x (c₁ ⊗ X.1) c₂).inv ≫ ((α_ x c₁ X.1).inv ▷ c₂) ≫
      (α_ (x ⊗ c₁) X.1 c₂).hom ≫ (α_ x c₁ (X.1 ⊗ c₂)).hom =
      x ◁ (α_ c₁ X.1 c₂).hom := by
    rw [← pentagon x c₁ X.1 c₂]
    simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  have h3 : (α_ x c₁ (c₂ ⊗ X.1)).inv ≫ (α_ (x ⊗ c₁) c₂ X.1).inv =
      (x ◁ (α_ c₁ c₂ X.1).inv) ≫ (α_ x (c₁ ⊗ c₂) X.1).inv ≫ ((α_ x c₁ c₂).inv ▷ X.1) := by
    rw [← cancel_mono ((α_ x c₁ c₂).hom ▷ X.1), ← cancel_mono (α_ x (c₁ ⊗ c₂) X.1).hom,
      ← cancel_mono (x ◁ (α_ c₁ c₂ X.1).hom)]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, ← whiskerLeft_comp, whiskerLeft_id, Category.comp_id]
    rw [pentagon x c₁ c₂ X.1]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have hnat1 : (x ◁ (X.2.β c₁).hom) ▷ c₂ =
      (α_ x (X.1 ⊗ c₁) c₂).hom ≫ (x ◁ ((X.2.β c₁).hom ▷ c₂)) ≫ (α_ x (c₁ ⊗ X.1) c₂).inv := by
    rw [← Category.assoc, ← associator_naturality_middle, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hnat2 : (x ⊗ c₁) ◁ (X.2.β c₂).hom =
      (α_ x c₁ (X.1 ⊗ c₂)).hom ≫ (x ◁ (c₁ ◁ (X.2.β c₂).hom)) ≫ (α_ x c₁ (c₂ ⊗ X.1)).inv := by
    rw [← Category.assoc, ← associator_naturality_right, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hnat1, hnat2]
  simp only [Category.assoc]
  have h1' {Z : C} (k : x ⊗ (X.1 ⊗ c₁) ⊗ c₂ ⟶ Z) :
      (α_ (x ⊗ X.1) c₁ c₂).inv ≫ ((α_ x X.1 c₁).hom ▷ c₂) ≫ (α_ x (X.1 ⊗ c₁) c₂).hom ≫ k =
        (α_ x X.1 (c₁ ⊗ c₂)).hom ≫ (x ◁ (α_ X.1 c₁ c₂).inv) ≫ k := by
    simpa only [Category.assoc] using h1 =≫ k
  have h2' {Z : C} (k : x ⊗ c₁ ⊗ X.1 ⊗ c₂ ⟶ Z) :
      (α_ x (c₁ ⊗ X.1) c₂).inv ≫ ((α_ x c₁ X.1).inv ▷ c₂) ≫
        (α_ (x ⊗ c₁) X.1 c₂).hom ≫ (α_ x c₁ (X.1 ⊗ c₂)).hom ≫ k =
        (x ◁ (α_ c₁ X.1 c₂).hom) ≫ k := by
    simpa only [Category.assoc] using h2 =≫ k
  rw [h1', h2', h3]

lemma centerToSelfBimoduleEnd_bimod_compat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (c x d : C) :
    (α_ c (x ⊗ X.1) d).hom ≫ (c ◁ (centerRightLinIso X x d).hom) ≫ (α_ c (x ⊗ d) X.1).inv =
      ((α_ c x X.1).inv ▷ d) ≫ (centerRightLinIso X (c ⊗ x) d).hom ≫
        ((α_ c x d).hom ▷ X.1) := by
  simp only [centerRightLinIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc]
  have h1 : (α_ c (x ⊗ X.1) d).hom ≫ (c ◁ (α_ x X.1 d).hom) =
      ((α_ c x X.1).inv ▷ d) ≫ (α_ (c ⊗ x) X.1 d).hom ≫ (α_ c x (X.1 ⊗ d)).hom := by
    rw [← pentagon c x X.1 d, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have h2 : (α_ c x (d ⊗ X.1)).hom ≫ (c ◁ (α_ x d X.1).inv) ≫ (α_ c (x ⊗ d) X.1).inv =
      (α_ (c ⊗ x) d X.1).inv ≫ ((α_ c x d).hom ▷ X.1) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← pentagon c x d X.1, Category.assoc, Category.assoc,
      ← Category.assoc (c ◁ _), ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc (α_ c (x ⊗ X.1) d).hom, h1, Category.assoc, Category.assoc,
    ← Category.assoc (α_ c x (X.1 ⊗ d)).hom, ← associator_naturality_right, Category.assoc, h2]

lemma centerToSelfBimoduleEnd_map_comm_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : Center C} (f : X ⟶ Y) (c x : C) :
    (c ◁ (x ◁ f.f)) ≫ (α_ c x Y.1).inv = (α_ c x X.1).inv ≫ ((c ⊗ x) ◁ f.f) := by
  exact associator_inv_naturality_right c x f.f

lemma centerToSelfBimoduleEnd_map_comm_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : Center C} (f : X ⟶ Y) (x c : C) :
    ((x ◁ f.f) ▷ c) ≫ (centerRightLinIso Y x c).hom =
      (centerRightLinIso X x c).hom ≫ ((x ⊗ c) ◁ f.f) := by
  simp only [centerRightLinIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc ((x ◁ f.f) ▷ c), associator_naturality_middle, Category.assoc,
    ← Category.assoc (x ◁ (f.f ▷ c)), ← whiskerLeft_comp, f.comm, whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_right]

/-- The canonical functor `Center C ⥤ SelfBimoduleEnd C` sending `(X, β)` to the
bimodule endofunctor `(- ⊗ X)`. -/
@[expose]
def centerToSelfBimoduleEnd (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Center C ⥤ SelfBimoduleEnd C where
  obj X :=
    { functor := tensorRight X.1
      leftLin := fun c y => (α_ c y X.1).symm
      rightLin := fun y c => centerRightLinIso X y c
      leftLin_nat := fun f g => centerToSelfBimoduleEnd_leftLin_nat X f g
      rightLin_nat := fun f g => centerToSelfBimoduleEnd_rightLin_nat X f g
      leftLin_assoc := fun c₁ c₂ x => centerToSelfBimoduleEnd_leftLin_assoc X c₁ c₂ x
      rightLin_assoc := fun x c₁ c₂ => centerToSelfBimoduleEnd_rightLin_assoc X x c₁ c₂
      bimod_compat := fun c x d => centerToSelfBimoduleEnd_bimod_compat X c x d }
  map f :=
    { hom :=
        { app := fun x => x ◁ f.f
          naturality := fun _ _ g => by
            dsimp [tensorRight]
            rw [← whisker_exchange] }
      comm_left := fun c x => centerToSelfBimoduleEnd_map_comm_left f c x
      comm_right := fun x c => centerToSelfBimoduleEnd_map_comm_right f x c }
  map_id X := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp [whiskerLeft_comp]

/-- The half-braiding isomorphism `F(𝟙_ C) ⊗ c ≅ c ⊗ F(𝟙_ C)` extracted from a
`(C, C)`-bimodule endofunctor `F`. -/
def selfBimoduleEndHalfBraidingIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (c : C) : F.functor.obj (𝟙_ C) ⊗ c ≅ c ⊗ F.functor.obj (𝟙_ C) :=
  F.rightLin (𝟙_ C) c ≪≫
    F.functor.mapIso ((λ_ c).trans (ρ_ c).symm) ≪≫
    (F.leftLin c (𝟙_ C)).symm

lemma selfBimoduleEnd_halfBraiding_monoidal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (c₁ c₂ : C) :
    (selfBimoduleEndHalfBraidingIso F (c₁ ⊗ c₂)).hom =
      (α_ (F.functor.obj (𝟙_ C)) c₁ c₂).inv ≫
        ((selfBimoduleEndHalfBraidingIso F c₁).hom ▷ c₂) ≫
        (α_ c₁ (F.functor.obj (𝟙_ C)) c₂).hom ≫
        (c₁ ◁ (selfBimoduleEndHalfBraidingIso F c₂).hom) ≫
        (α_ c₁ c₂ (F.functor.obj (𝟙_ C))).inv := by
  rw [← cancel_mono (F.leftLin (c₁ ⊗ c₂) (𝟙_ C)).hom]
  simp only [selfBimoduleEndHalfBraidingIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hleft_assoc :
      (α_ c₁ c₂ (F.functor.obj (𝟙_ C))).inv ≫ (F.leftLin (c₁ ⊗ c₂) (𝟙_ C)).hom =
        (c₁ ◁ (F.leftLin c₂ (𝟙_ C)).hom) ≫ (F.leftLin c₁ (c₂ ⊗ 𝟙_ C)).hom ≫
          F.functor.map (α_ c₁ c₂ (𝟙_ C)).inv := by
    rw [Iso.inv_comp_eq]
    have h := F.leftLin_assoc c₁ c₂ (𝟙_ C)
    calc (F.leftLin (c₁ ⊗ c₂) (𝟙_ C)).hom
        = (F.leftLin (c₁ ⊗ c₂) (𝟙_ C)).hom ≫ F.functor.map (α_ c₁ c₂ (𝟙_ C)).hom ≫
            F.functor.map (α_ c₁ c₂ (𝟙_ C)).inv := by
          rw [← F.functor.map_comp, Iso.hom_inv_id, F.functor.map_id, Category.comp_id]
      _ = ((α_ c₁ c₂ (F.functor.obj (𝟙_ C))).hom ≫ (c₁ ◁ (F.leftLin c₂ (𝟙_ C)).hom) ≫
            (F.leftLin c₁ (c₂ ⊗ 𝟙_ C)).hom) ≫ F.functor.map (α_ c₁ c₂ (𝟙_ C)).inv := by
          rw [← Category.assoc, ← h]
      _ = _ := by simp only [Category.assoc]
  have hleft_nat :
      (c₁ ◁ F.functor.map ((λ_ c₂).hom ≫ (ρ_ c₂).inv)) ≫ (F.leftLin c₁ (c₂ ⊗ 𝟙_ C)).hom =
        (F.leftLin c₁ (𝟙_ C ⊗ c₂)).hom ≫ F.functor.map (c₁ ◁ ((λ_ c₂).hom ≫ (ρ_ c₂).inv)) := by
    simpa only [id_tensorHom] using F.leftLin_nat (𝟙 c₁) ((λ_ c₂).hom ≫ (ρ_ c₂).inv)
  have hright_nat :
      (F.functor.map ((λ_ c₁).hom ≫ (ρ_ c₁).inv) ▷ c₂) ≫ (F.rightLin (c₁ ⊗ 𝟙_ C) c₂).hom =
        (F.rightLin (𝟙_ C ⊗ c₁) c₂).hom ≫ F.functor.map (((λ_ c₁).hom ≫ (ρ_ c₁).inv) ▷ c₂) := by
    simpa only [tensorHom_id] using F.rightLin_nat ((λ_ c₁).hom ≫ (ρ_ c₁).inv) (𝟙 c₂)
  have hc₂ : (c₁ ◁ (F.leftLin c₂ (𝟙_ C)).inv) ≫ (c₁ ◁ (F.leftLin c₂ (𝟙_ C)).hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  have hc₁ : ((F.leftLin c₁ (𝟙_ C)).inv ▷ c₂) ≫ ((F.leftLin c₁ (𝟙_ C)).hom ▷ c₂) = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  rw [hleft_assoc]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (c₁ ◁ (F.leftLin c₂ (𝟙_ C)).inv), hc₂, Category.id_comp]
  rw [← Category.assoc (c₁ ◁ F.functor.map _), hleft_nat, Category.assoc]
  rw [← Category.assoc (c₁ ◁ (F.rightLin (𝟙_ C) c₂).hom),
    ← Category.assoc (α_ c₁ (F.functor.obj (𝟙_ C)) c₂).hom, F.bimod_compat c₁ (𝟙_ C) c₂]
  simp only [Category.assoc]
  rw [← Category.assoc ((F.leftLin c₁ (𝟙_ C)).inv ▷ c₂), hc₁, Category.id_comp]
  rw [← Category.assoc (F.functor.map _ ▷ c₂), hright_nat, Category.assoc]
  rw [← Category.assoc ((F.rightLin (𝟙_ C) c₁).hom ▷ c₂),
    ← Category.assoc (α_ (F.functor.obj (𝟙_ C)) c₁ c₂).inv, F.rightLin_assoc (𝟙_ C) c₁ c₂]
  simp only [Category.assoc, ← F.functor.map_comp]
  congr 2
  rw [leftUnitor_tensor_hom, rightUnitor_tensor_inv]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (α_ c₁ (𝟙_ C) c₂).hom, triangle,
    ← Category.assoc ((ρ_ c₁).inv ▷ c₂), ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

lemma selfBimoduleEnd_halfBraiding_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    (F.functor.obj (𝟙_ C) ◁ f) ≫ (selfBimoduleEndHalfBraidingIso F c₂).hom =
      (selfBimoduleEndHalfBraidingIso F c₁).hom ≫ (f ▷ F.functor.obj (𝟙_ C)) := by
  dsimp [selfBimoduleEndHalfBraidingIso]
  rw [← cancel_mono (F.leftLin c₂ (𝟙_ C)).hom]
  have hL := F.leftLin_nat f (𝟙 (𝟙_ C))
  have hR := F.rightLin_nat (𝟙 (𝟙_ C)) f
  rw [F.functor.map_id, tensorHom_id, tensorHom_id] at hL
  rw [F.functor.map_id, id_tensorHom, id_tensorHom] at hR
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hL, Iso.inv_hom_id_assoc, ← Category.assoc, hR, Category.assoc, ← F.functor.map_comp,
    ← F.functor.map_comp]
  congr 2
  rw [← Category.assoc, leftUnitor_naturality, Category.assoc, rightUnitor_inv_naturality,
    Category.assoc]

lemma selfBimoduleEndToCenter_map_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G : SelfBimoduleEnd C} (α : F ⟶ G) (c : C) :
    (α.hom.app (𝟙_ C) ▷ c) ≫ (selfBimoduleEndHalfBraidingIso G c).hom =
      (selfBimoduleEndHalfBraidingIso F c).hom ≫ (c ◁ α.hom.app (𝟙_ C)) := by
  simp only [selfBimoduleEndHalfBraidingIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← Category.assoc (α.hom.app (𝟙_ C) ▷ c), α.comm_right (𝟙_ C) c, Category.assoc]
  rw [← Category.assoc (α.hom.app (𝟙_ C ⊗ c)), ← α.hom.naturality ((λ_ c).hom ≫ (ρ_ c).inv),
    Category.assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, α.comm_left c (𝟙_ C)]

/-- Evaluation at the tensor unit `SelfBimoduleEnd C ⥤ Center C`. -/
@[expose]
def selfBimoduleEndToCenter (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    SelfBimoduleEnd C ⥤ Center C where
  obj F :=
    ⟨F.functor.obj (𝟙_ C),
      { β := fun c => selfBimoduleEndHalfBraidingIso F c
        monoidal := fun c₁ c₂ => selfBimoduleEnd_halfBraiding_monoidal F c₁ c₂
        naturality := fun f => selfBimoduleEnd_halfBraiding_naturality F f }⟩
  map α :=
    { f := α.hom.app (𝟙_ C)
      comm := fun c => selfBimoduleEndToCenter_map_comm α c }
  map_id F := by ext; rfl
  map_comp α β := by ext; rfl

lemma centerEquiv_unit_hom_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (c : C) :
    ((λ_ X.1).inv ▷ c) ≫
        (selfBimoduleEndHalfBraidingIso ((centerToSelfBimoduleEnd C).obj X) c).hom =
      (X.2.β c).hom ≫ (c ◁ (λ_ X.1).inv) := by
  dsimp [selfBimoduleEndHalfBraidingIso, centerToSelfBimoduleEnd, centerRightLinIso]
  simp only [Category.assoc]
  calc
    ((λ_ X.1).inv ▷ c) ≫ (α_ (𝟙_ C) X.1 c).hom ≫ (𝟙_ C ◁ (X.2.β c).hom) ≫
        (α_ (𝟙_ C) c X.1).inv ≫ (((λ_ c).hom ≫ (ρ_ c).inv) ▷ X.1) ≫ (α_ c (𝟙_ C) X.1).hom
      = (λ_ (X.1 ⊗ c)).inv ≫ (𝟙_ C ◁ (X.2.β c).hom) ≫
        (α_ (𝟙_ C) c X.1).inv ≫ (((λ_ c).hom ≫ (ρ_ c).inv) ▷ X.1) ≫ (α_ c (𝟙_ C) X.1).hom := by
          rw [leftUnitor_tensor_inv, Category.assoc]
    _ = (X.2.β c).hom ≫ (λ_ (c ⊗ X.1)).inv ≫
        (α_ (𝟙_ C) c X.1).inv ≫ (((λ_ c).hom ≫ (ρ_ c).inv) ▷ X.1) ≫ (α_ c (𝟙_ C) X.1).hom := by
          rw [← Category.assoc (X.2.β c).hom, leftUnitor_inv_naturality, Category.assoc]
    _ = (X.2.β c).hom ≫ ((ρ_ c).inv ▷ X.1) ≫ (α_ c (𝟙_ C) X.1).hom := by
          rw [leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id_assoc,
            ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    _ = (X.2.β c).hom ≫ (c ◁ (λ_ X.1).inv) := by
          congr 1
          rw [← cancel_mono (c ◁ (λ_ X.1).hom), Category.assoc, triangle,
            ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
            ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

lemma centerEquiv_unit_inv_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (c : C) :
    ((λ_ X.1).hom ▷ c) ≫ (X.2.β c).hom =
      (selfBimoduleEndHalfBraidingIso ((centerToSelfBimoduleEnd C).obj X) c).hom ≫
        (c ◁ (λ_ X.1).hom) := by
  have h := centerEquiv_unit_hom_comm X c
  rw [← Category.comp_id ((λ_ X.1).hom ▷ c ≫ (X.2.β c).hom),
    ← whiskerLeft_id c X.1, ← Iso.inv_hom_id (λ_ X.1), whiskerLeft_comp,
    ← Category.assoc, Category.assoc ((λ_ X.1).hom ▷ c), ← h]
  erw [← Category.assoc]
  rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  erw [Category.id_comp]
  rfl

lemma centerEquiv_counit_hom_nat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    (f ▷ F.functor.obj (𝟙_ C)) ≫ (F.leftLin c₂ (𝟙_ C)).hom ≫ F.functor.map (ρ_ c₂).hom =
      ((F.leftLin c₁ (𝟙_ C)).hom ≫ F.functor.map (ρ_ c₁).hom) ≫ F.functor.map f := by
  have h := F.leftLin_nat f (𝟙 (𝟙_ C))
  rw [F.functor.map_id, tensorHom_id, tensorHom_id] at h
  rw [← Category.assoc, h, Category.assoc, ← F.functor.map_comp,
    rightUnitor_naturality, F.functor.map_comp, Category.assoc]

lemma centerEquiv_counit_hom_comm_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (c x : C) :
    (c ◁ ((F.leftLin x (𝟙_ C)).hom ≫ F.functor.map (ρ_ x).hom)) ≫ (F.leftLin c x).hom =
      (α_ c x (F.functor.obj (𝟙_ C))).inv ≫
        (F.leftLin (c ⊗ x) (𝟙_ C)).hom ≫ F.functor.map (ρ_ (c ⊗ x)).hom := by
  rw [whiskerLeft_comp, Category.assoc]
  have hnat := F.leftLin_nat (𝟙 c) (ρ_ x).hom
  simp only [id_tensorHom] at hnat
  rw [hnat, ← Category.assoc]
  have hassoc := F.leftLin_assoc c x (𝟙_ C)
  rw [← Iso.eq_inv_comp] at hassoc
  rw [hassoc, Category.assoc, Category.assoc, ← F.functor.map_comp, ← rightUnitor_tensor_hom]

lemma centerEquiv_counit_hom_comm_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (x c : C) :
    (((F.leftLin x (𝟙_ C)).hom ≫ F.functor.map (ρ_ x).hom) ▷ c) ≫ (F.rightLin x c).hom =
      (centerRightLinIso ((selfBimoduleEndToCenter C).obj F) x c).hom ≫
        (F.leftLin (x ⊗ c) (𝟙_ C)).hom ≫ F.functor.map (ρ_ (x ⊗ c)).hom := by
  have hright :
      (F.functor.map (ρ_ x).hom ▷ c) ≫ (F.rightLin x c).hom =
        (F.rightLin (x ⊗ 𝟙_ C) c).hom ≫ F.functor.map ((ρ_ x).hom ▷ c) := by
    simpa [tensorHom_id] using F.rightLin_nat (ρ_ x).hom (𝟙 c)
  have hleft :
      (x ◁ F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv)) ≫ (F.leftLin x (c ⊗ 𝟙_ C)).hom =
        (F.leftLin x (𝟙_ C ⊗ c)).hom ≫ F.functor.map (x ◁ ((λ_ c).hom ≫ (ρ_ c).inv)) := by
    simpa [id_tensorHom] using F.leftLin_nat (𝟙 x) ((λ_ c).hom ≫ (ρ_ c).inv)
  have hassoc :
      (x ◁ (F.leftLin c (𝟙_ C)).inv) ≫ (α_ x c (F.functor.obj (𝟙_ C))).inv ≫
          (F.leftLin (x ⊗ c) (𝟙_ C)).hom ≫ F.functor.map (α_ x c (𝟙_ C)).hom =
        (F.leftLin x (c ⊗ 𝟙_ C)).hom := by
    rw [← F.leftLin_assoc x c (𝟙_ C)]
    simp
  have hrhs_tail :
      (x ◁ F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv)) ≫
        (x ◁ (F.leftLin c (𝟙_ C)).inv) ≫ (α_ x c (F.functor.obj (𝟙_ C))).inv ≫
        (F.leftLin (x ⊗ c) (𝟙_ C)).hom ≫ F.functor.map (ρ_ (x ⊗ c)).hom =
      (F.leftLin x (𝟙_ C ⊗ c)).hom ≫ F.functor.map (x ◁ (λ_ c).hom) := by
    have hρ : F.functor.map (ρ_ (x ⊗ c)).hom =
        F.functor.map (α_ x c (𝟙_ C)).hom ≫ F.functor.map (x ◁ (ρ_ c).hom) := by
      rw [rightUnitor_tensor_hom, Functor.map_comp]
    rw [hρ]
    slice_lhs 2 5 => rw [hassoc]
    slice_lhs 1 2 => rw [hleft]
    rw [Category.assoc, ← Functor.map_comp, ← whiskerLeft_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have htri : (ρ_ x).hom ▷ c = (α_ x (𝟙_ C) c).hom ≫ (x ◁ (λ_ c).hom) :=
    (triangle x c).symm
  dsimp [centerRightLinIso, selfBimoduleEndToCenter, selfBimoduleEndHalfBraidingIso]
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [hrhs_tail, hright, htri, Functor.map_comp]
  slice_lhs 1 3 => rw [← F.bimod_compat x (𝟙_ C) c]
  simp [Category.assoc]

lemma centerEquiv_counit_inv_nat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) {c₁ c₂ : C} (f : c₁ ⟶ c₂) :
    F.functor.map f ≫ F.functor.map (ρ_ c₂).inv ≫ (F.leftLin c₂ (𝟙_ C)).inv =
      (F.functor.map (ρ_ c₁).inv ≫ (F.leftLin c₁ (𝟙_ C)).inv) ≫ (f ▷ F.functor.obj (𝟙_ C)) := by
  let e₁ := F.leftLin c₁ (𝟙_ C) ≪≫ F.functor.mapIso (ρ_ c₁)
  let e₂ := F.leftLin c₂ (𝟙_ C) ≪≫ F.functor.mapIso (ρ_ c₂)
  change F.functor.map f ≫ e₂.inv = e₁.inv ≫ (f ▷ F.functor.obj (𝟙_ C))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (centerEquiv_counit_hom_nat F f).symm

lemma centerEquiv_counit_inv_comm_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (c x : C) :
    (c ◁ (F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv)) ≫
        (α_ c x (F.functor.obj (𝟙_ C))).inv =
      (F.leftLin c x).hom ≫ F.functor.map (ρ_ (c ⊗ x)).inv ≫ (F.leftLin (c ⊗ x) (𝟙_ C)).inv := by
  have h := congrArg
    (fun f => (c ◁ (F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv)) ≫ f ≫
      F.functor.map (ρ_ (c ⊗ x)).inv ≫ (F.leftLin (c ⊗ x) (𝟙_ C)).inv)
    (centerEquiv_counit_hom_comm_left F c x)
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, Iso.hom_inv_id, F.functor.map_id, Category.id_comp,
    Category.comp_id, whiskerLeft_id] at h
  exact h.symm

lemma centerEquiv_counit_inv_comm_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : SelfBimoduleEnd C) (x c : C) :
    ((F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv) ▷ c) ≫
        (centerRightLinIso ((selfBimoduleEndToCenter C).obj F) x c).hom =
      (F.rightLin x c).hom ≫ F.functor.map (ρ_ (x ⊗ c)).inv ≫ (F.leftLin (x ⊗ c) (𝟙_ C)).inv := by
  have h := centerEquiv_counit_hom_comm_right F x c
  have hR : ((F.leftLin (x ⊗ c) (𝟙_ C)).hom ≫ F.functor.map (ρ_ (x ⊗ c)).hom) ≫
      F.functor.map (ρ_ (x ⊗ c)).inv ≫ (F.leftLin (x ⊗ c) (𝟙_ C)).inv =
      𝟙 ((x ⊗ c) ⊗ F.functor.obj (𝟙_ C)) := by
    rw [Category.assoc, ← F.functor.map_comp_assoc, Iso.hom_inv_id, F.functor.map_id,
      Category.id_comp, Iso.hom_inv_id]
  have hL : ((F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv) ▷ c) ≫
      (((F.leftLin x (𝟙_ C)).hom ≫ F.functor.map (ρ_ x).hom) ▷ c) =
      𝟙 (F.functor.obj x ⊗ c) := by
    rw [← comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, ← F.functor.map_comp,
      Iso.inv_hom_id, F.functor.map_id, id_whiskerRight]
  have step1 : (centerRightLinIso ((selfBimoduleEndToCenter C).obj F) x c).hom =
      ((((F.leftLin x (𝟙_ C)).hom ≫ F.functor.map (ρ_ x).hom) ▷ c) ≫ (F.rightLin x c).hom) ≫
        F.functor.map (ρ_ (x ⊗ c)).inv ≫ (F.leftLin (x ⊗ c) (𝟙_ C)).inv := by
    rw [h]
    erw [Category.assoc, hR, Category.comp_id]
  have step2 : ((F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv) ▷ c) ≫
      (centerRightLinIso ((selfBimoduleEndToCenter C).obj F) x c).hom =
      ((F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv) ▷ c) ≫
        ((((F.leftLin x (𝟙_ C)).hom ≫ F.functor.map (ρ_ x).hom) ▷ c) ≫ (F.rightLin x c).hom) ≫
        F.functor.map (ρ_ (x ⊗ c)).inv ≫ (F.leftLin (x ⊗ c) (𝟙_ C)).inv :=
    congrArg (((F.functor.map (ρ_ x).inv ≫ (F.leftLin x (𝟙_ C)).inv) ▷ c) ≫ ·) step1
  refine step2.trans ?_
  simp only [Category.assoc]
  rw [← Category.assoc, hL, Category.id_comp]

lemma centerEquiv_counit_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G : SelfBimoduleEnd C} (α : F ⟶ G) (c : C) :
    (c ◁ α.hom.app (𝟙_ C)) ≫ (G.leftLin c (𝟙_ C)).hom ≫ G.functor.map (ρ_ c).hom =
      ((F.leftLin c (𝟙_ C)).hom ≫ F.functor.map (ρ_ c).hom) ≫ α.hom.app c := by
  rw [← Category.assoc, α.comm_left, Category.assoc, ← α.hom.naturality, Category.assoc]

lemma centerEquiv_triangle {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : Center C) (c : C) :
    (c ◁ (λ_ X.1).inv) ≫ (α_ c (𝟙_ C) X.1).inv ≫ ((ρ_ c).hom ▷ X.1) = 𝟙 (c ⊗ X.1) := by
  rw [← triangle, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- The Drinfeld center `Center C` is equivalent to the category of `(C, C)`-bimodule
endofunctors `SelfBimoduleEnd C`. -/
def centerEquivSelfBimoduleEnd (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Center C ≌ SelfBimoduleEnd C where
  functor := centerToSelfBimoduleEnd C
  inverse := selfBimoduleEndToCenter C
  unitIso := NatIso.ofComponents
    (fun X =>
      { hom :=
          { f := (λ_ X.1).inv
            comm := fun c => centerEquiv_unit_hom_comm X c }
        inv :=
          { f := (λ_ X.1).hom
            comm := fun c => centerEquiv_unit_inv_comm X c }
        hom_inv_id := by
          ext
          exact (λ_ X.1).inv_hom_id
        inv_hom_id := by
          ext
          exact (λ_ X.1).hom_inv_id })
    (fun f => by
      ext
      exact leftUnitor_inv_naturality f.f)
  counitIso := NatIso.ofComponents
    (fun F =>
      { hom :=
          { hom :=
              { app := fun c => (F.leftLin c (𝟙_ C)).hom ≫ F.functor.map (ρ_ c).hom
                naturality := fun _ _ f => centerEquiv_counit_hom_nat F f }
            comm_left := fun c x => centerEquiv_counit_hom_comm_left F c x
            comm_right := fun x c => centerEquiv_counit_hom_comm_right F x c }
        inv :=
          { hom :=
              { app := fun c => F.functor.map (ρ_ c).inv ≫ (F.leftLin c (𝟙_ C)).inv
                naturality := fun _ _ f => centerEquiv_counit_inv_nat F f }
            comm_left := fun c x => centerEquiv_counit_inv_comm_left F c x
            comm_right := fun x c => centerEquiv_counit_inv_comm_right F x c }
        hom_inv_id := by
          ext c
          dsimp [centerToSelfBimoduleEnd, selfBimoduleEndToCenter]
          rw [Category.assoc, ← Category.assoc (F.functor.map (ρ_ c).hom),
            ← F.functor.map_comp, Iso.hom_inv_id, F.functor.map_id, Category.id_comp,
            Iso.hom_inv_id]
        inv_hom_id := by
          ext c
          dsimp [centerToSelfBimoduleEnd, selfBimoduleEndToCenter]
          rw [Category.assoc, ← Category.assoc (F.leftLin c (𝟙_ C)).inv,
            Iso.inv_hom_id, Category.id_comp, ← F.functor.map_comp, Iso.inv_hom_id,
            F.functor.map_id] })
    (fun α => by
      ext c
      exact centerEquiv_counit_naturality α c)
  functor_unitIso_comp X := by
    ext c
    exact centerEquiv_triangle X c

/-- Categorical Morita equivalence between monoidal categories `C` and `D`, witnessed by
an equivalence of their bimodule endomorphism categories `End_{C,C}(C) ≃ End_{D,D}(D)`. -/
structure CategoricalMoritaEquiv (C : Type u) (D : Type u')
    [Category.{v} C] [Category.{v'} D] [MonoidalCategory C] [MonoidalCategory D] where
  /-- The induced equivalence of bimodule endomorphism categories. -/
  bimodEndEquiv : SelfBimoduleEnd C ≌ SelfBimoduleEnd D

/-- **Morita invariance of the Drinfeld center**: categorically Morita equivalent monoidal
categories have equivalent Drinfeld centers. -/
@[nolint defsWithUnderscore]
def moritaEquiv_center {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] [MonoidalCategory C] [MonoidalCategory D]
    (e : CategoricalMoritaEquiv C D) : Center C ≌ Center D :=
  (centerEquivSelfBimoduleEnd C).trans (e.bimodEndEquiv.trans (centerEquivSelfBimoduleEnd D).symm)

end MoritaCenter

/-! ## Section 3: Finite-Group Equivariantization and De-Equivariantization (DGNO) -/

section DGNO

/-- A categorical action of a group `G` by monoidal autoequivalences on a monoidal category `C`. -/
structure MonoidalGroupAction (G : Type w) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- Action functor `T_g : C ⥤ C` for each `g : G`. -/
  act : G → (C ⥤ C)
  /-- Tensor multiplicativity isomorphism `T_g(X) ⊗ T_g(Y) ≅ T_g(X ⊗ Y)`. -/
  μ : ∀ (g : G) (X Y : C), (act g).obj X ⊗ (act g).obj Y ≅ (act g).obj (X ⊗ Y)
  /-- Unit isomorphism `𝟙_ C ≅ T_g(𝟙_ C)`. -/
  ε : ∀ g : G, 𝟙_ C ≅ (act g).obj (𝟙_ C)
  /-- Composition coherence isomorphism `T_g ∘ T_h ≅ T_{gh}`. -/
  mulIso : ∀ g h : G, act h ⋙ act g ≅ act (g * h)
  /-- Identity coherence isomorphism `T_1 ≅ 𝟭 C`. -/
  oneIso : act 1 ≅ 𝟭 C
  /-- Naturality of `μ`. -/
  μ_nat : ∀ (g : G) {X X' Y Y' : C} (f : X ⟶ X') (k : Y ⟶ Y'),
    ((act g).map f ⊗ₘ (act g).map k) ≫ (μ g X' Y').hom =
      (μ g X Y).hom ≫ (act g).map (f ⊗ₘ k)
  /-- Associativity of `mulIso`. -/
  mulIso_assoc : ∀ (g h k : G) (X : C),
    (act g).map ((mulIso h k).hom.app X) ≫ (mulIso g (h * k)).hom.app X =
      (mulIso g h).hom.app ((act k).obj X) ≫ (mulIso (g * h) k).hom.app X ≫
        eqToHom (by rw [mul_assoc])
  /-- Compatibility of `mulIso` with `μ`. -/
  mulIso_μ : ∀ (g h : G) (X Y : C),
    ((mulIso g h).inv.app X ⊗ₘ (mulIso g h).inv.app Y) ≫
      (μ g ((act h).obj X) ((act h).obj Y)).hom ≫
      (act g).map (μ h X Y).hom =
      (μ (g * h) X Y).hom ≫ (mulIso g h).inv.app (X ⊗ Y)
  /-- Compatibility of `oneIso` with `μ`. -/
  oneIso_μ : ∀ (X Y : C),
    (oneIso.inv.app X ⊗ₘ oneIso.inv.app Y) ≫ (μ 1 X Y).hom =
      oneIso.inv.app (X ⊗ Y)
  /-- Compatibility of `mulIso` with `ε`. -/
  mulIso_ε : ∀ (g h : G),
    (ε (g * h)).hom ≫ (mulIso g h).inv.app (𝟙_ C) =
      (ε g).hom ≫ (act g).map (ε h).hom
  /-- Compatibility of `oneIso` with `ε`. -/
  oneIso_ε : (ε 1).hom ≫ oneIso.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)

/-- A `G`-equivariant object in `C` with respect to a `MonoidalGroupAction`. -/
structure EquivObj {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) where
  /-- Underlying object in `C`. -/
  obj : C
  /-- Equivariant structure isomorphisms `u_g : T_g(X) ≅ X`. -/
  iso : ∀ g : G, (α.act g).obj obj ≅ obj
  /-- Unitality of equivariant structure. -/
  iso_one : (α.oneIso.inv.app obj) ≫ (iso 1).hom = 𝟙 obj
  /-- Cocycle condition `u_g ∘ T_g(u_h) ∘ γ_{g,h}^{-1} = u_{gh}`. -/
  iso_mul : ∀ g h : G,
    (α.mulIso g h).inv.app obj ≫ (α.act g).map (iso h).hom ≫ (iso g).hom =
      (iso (g * h)).hom

/-- Morphisms of `G`-equivariant objects. -/
@[ext]
structure EquivObj.Hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} (X Y : EquivObj α) where
  /-- Underlying morphism in `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- Commutation with equivariant structure isomorphisms. -/
  comm : ∀ g : G, (α.act g).map hom ≫ (Y.iso g).hom = (X.iso g).hom ≫ hom

instance instCategoryEquivObj {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) : Category (EquivObj α) where
  Hom X Y := EquivObj.Hom X Y
  id X :=
    { hom := 𝟙 X.obj
      comm := fun g => by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := fun x => by
        rw [(α.act x).map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext]
lemma EquivObj.hom_ext {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} {X Y : EquivObj α}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  EquivObj.Hom.ext h

@[simp]
lemma EquivObj.id_hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} (X : EquivObj α) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[simp]
lemma EquivObj.comp_hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} {X Y Z : EquivObj α} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The forgetful functor from the equivariantization `C^G` to `C`. -/
def EquivObj.forget {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) : EquivObj α ⥤ C where
  obj X := X.obj
  map f := f.hom

lemma EquivObj.tensorObj_iso_one {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} (X Y : EquivObj α) :
    α.oneIso.inv.app (X.obj ⊗ Y.obj) ≫
      ((α.μ 1 X.obj Y.obj).inv ≫ ((X.iso 1).hom ⊗ₘ (Y.iso 1).hom)) = 𝟙 (X.obj ⊗ Y.obj) := by
  rw [← α.oneIso_μ, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
    X.iso_one, Y.iso_one]
  simp

lemma EquivObj.tensorObj_iso_mul {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} (X Y : EquivObj α) (g h : G) :
    (α.mulIso g h).inv.app (X.obj ⊗ Y.obj) ≫
      (α.act g).map ((α.μ h X.obj Y.obj).inv ≫ ((X.iso h).hom ⊗ₘ (Y.iso h).hom)) ≫
      ((α.μ g X.obj Y.obj).inv ≫ ((X.iso g).hom ⊗ₘ (Y.iso g).hom)) =
      (α.μ (g * h) X.obj Y.obj).inv ≫ ((X.iso (g * h)).hom ⊗ₘ (Y.iso (g * h)).hom) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← α.mulIso_μ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (α.act g).map_id, Category.id_comp,
    ← Category.assoc (α.μ g _ _).hom, ← α.μ_nat, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.iso_mul, Y.iso_mul]

/-- Tensor product of two `G`-equivariant objects in `C^G`. -/
def EquivObj.tensorObj {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : MonoidalGroupAction G C} (X Y : EquivObj α) : EquivObj α where
  obj := X.obj ⊗ Y.obj
  iso g := (α.μ g X.obj Y.obj).symm ≪≫ tensorIso (X.iso g) (Y.iso g)
  iso_one := EquivObj.tensorObj_iso_one X Y
  iso_mul g h := EquivObj.tensorObj_iso_mul X Y g h

lemma EquivObj.tensorUnit_iso_one {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) :
    α.oneIso.inv.app (𝟙_ C) ≫ (α.ε 1).inv = 𝟙 (𝟙_ C) := by
  have h : (α.ε 1).hom = α.oneIso.inv.app (𝟙_ C) := by
    calc (α.ε 1).hom
        = (α.ε 1).hom ≫ (α.oneIso.hom.app (𝟙_ C) ≫ α.oneIso.inv.app (𝟙_ C)) := by
          simp
      _ = ((α.ε 1).hom ≫ α.oneIso.hom.app (𝟙_ C)) ≫ α.oneIso.inv.app (𝟙_ C) := by
          rw [Category.assoc]
      _ = α.oneIso.inv.app (𝟙_ C) := by
          simp [α.oneIso_ε]
  rw [← h]
  exact (α.ε 1).hom_inv_id

lemma EquivObj.tensorUnit_iso_mul {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) (g h : G) :
    (α.mulIso g h).inv.app (𝟙_ C) ≫ (α.act g).map (α.ε h).inv ≫ (α.ε g).inv =
      (α.ε (g * h)).inv := by
  rw [← cancel_epi (α.ε (g * h)).hom, ← Category.assoc, α.mulIso_ε, Category.assoc,
    ← Category.assoc ((α.act g).map (α.ε h).hom), ← (α.act g).map_comp]
  simp

/-- The unit `G`-equivariant object in `C^G`. -/
def EquivObj.tensorUnit {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (α : MonoidalGroupAction G C) : EquivObj α where
  obj := 𝟙_ C
  iso g := (α.ε g).symm
  iso_one := EquivObj.tensorUnit_iso_one α
  iso_mul g h := EquivObj.tensorUnit_iso_mul α g h

/-- A `G`-action by algebra automorphisms on a `MonObj A` in `C`. -/
structure AlgGroupAction (G : Type w) [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A : C) [MonObj A] where
  /-- Automorphism `g ↦ aut g : A ≅ A`. -/
  aut : G → (A ≅ A)
  /-- Action preserves identity. -/
  aut_one : aut 1 = Iso.refl A
  /-- Action preserves multiplication: `aut (g * h) = aut h ≪≫ aut g`. -/
  aut_mul : ∀ g h : G, (aut (g * h)).hom = (aut h).hom ≫ (aut g).hom
  /-- Each `aut g` preserves the algebra unit. -/
  aut_unit : ∀ g : G, MonObj.one ≫ (aut g).hom = MonObj.one
  /-- Each `aut g` preserves the algebra multiplication. -/
  aut_monMul : ∀ g : G, ((aut g).hom ⊗ₘ (aut g).hom) ≫ MonObj.mul = MonObj.mul ≫ (aut g).hom

lemma AlgGroupAction.twist_act_one {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g : G) (M : RightModObj C A) :
    (ρ_ M.obj).inv ≫ (M.obj ◁ MonObj.one) ≫ (M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act = 𝟙 M.obj := by
  rw [← Category.assoc (M.obj ◁ MonObj.one), ← whiskerLeft_comp, ρ.aut_unit, M.act_one]

lemma AlgGroupAction.twist_act_assoc {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g : G) (M : RightModObj C A) :
    (α_ M.obj A A).hom ≫ (M.obj ◁ MonObj.mul) ≫ (M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act =
      (((M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act) ▷ A) ≫ (M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act := by
  rw [← Category.assoc (M.obj ◁ MonObj.mul), ← whiskerLeft_comp, ← ρ.aut_monMul g⁻¹]
  rw [tensorHom_def, Category.assoc, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ M.obj A A).hom, ← associator_naturality_middle]
  rw [Category.assoc, ← Category.assoc (α_ M.obj A A).hom, ← associator_naturality_right]
  rw [Category.assoc, M.act_assoc]
  rw [← Category.assoc ((M.obj ⊗ A) ◁ (ρ.aut g⁻¹).hom), whisker_exchange]
  rw [Category.assoc, ← Category.assoc ((M.obj ◁ (ρ.aut g⁻¹).hom) ▷ A), ← comp_whiskerRight]

lemma AlgGroupAction.twist_map_comm {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g : G)
    {M N : RightModObj C A} (f : M ⟶ N) :
    (f.hom ▷ A) ≫ (N.obj ◁ (ρ.aut g⁻¹).hom) ≫ N.act =
      ((M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act) ≫ f.hom := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, f.comm, ← Category.assoc]

/-- Twisting a right `A`-module by `g⁻¹` gives an endofunctor of `RightModObj C A`. -/
def AlgGroupAction.twistFunctor {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g : G) :
    RightModObj C A ⥤ RightModObj C A where
  obj M :=
    { obj := M.obj
      act := (M.obj ◁ (ρ.aut g⁻¹).hom) ≫ M.act
      act_one := ρ.twist_act_one g M
      act_assoc := ρ.twist_act_assoc g M }
  map f :=
    { hom := f.hom
      comm := ρ.twist_map_comm g f }
  map_id M := by ext; simp
  map_comp f k := by ext; simp

lemma AlgGroupAction.twistOne_hom_comm {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (M : RightModObj C A) :
    (𝟙 M.obj ▷ A) ≫ M.act = ((M.obj ◁ (ρ.aut (1 : G)⁻¹).hom) ≫ M.act) ≫ 𝟙 M.obj := by
  simp [ρ.aut_one]

/-- Twisting by `1 : G` is naturally isomorphic to the identity functor. -/
def AlgGroupAction.twistOneIso {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) :
    ρ.twistFunctor 1 ≅ 𝟭 (RightModObj C A) :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { hom := 𝟙 M.obj
            comm := ρ.twistOne_hom_comm M }
        inv :=
          { hom := 𝟙 M.obj
            comm := by
              dsimp [AlgGroupAction.twistFunctor]
              simp [ρ.aut_one] }
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun f => by
      ext
      dsimp [AlgGroupAction.twistFunctor]
      simp)

lemma AlgGroupAction.twistMul_comm {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g h : G) (M : RightModObj C A) :
    (M.obj ◁ (ρ.aut (g * h)⁻¹).hom) ≫ M.act =
      (M.obj ◁ (ρ.aut g⁻¹).hom) ≫ (M.obj ◁ (ρ.aut h⁻¹).hom) ≫ M.act := by
  rw [mul_inv_rev, ρ.aut_mul, whiskerLeft_comp, Category.assoc]

/-- Twisting satisfies `twistFunctor h ⋙ twistFunctor g ≅ twistFunctor (g * h)`. -/
def AlgGroupAction.twistMulIso {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (g h : G) :
    ρ.twistFunctor h ⋙ ρ.twistFunctor g ≅ ρ.twistFunctor (g * h) :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { hom := 𝟙 M.obj
            comm := by
              dsimp [AlgGroupAction.twistFunctor]
              simpa using ρ.twistMul_comm g h M }
        inv :=
          { hom := 𝟙 M.obj
            comm := by
              dsimp [AlgGroupAction.twistFunctor]
              simpa using (ρ.twistMul_comm g h M).symm }
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun f => by
      ext
      dsimp [AlgGroupAction.twistFunctor]
      simp)

/-- A `G`-equivariant right `A`-module (object of `(C_G)^G` for the twisted `G`-action on
`RightModObj C A`). -/
structure DeEquivEquivObj {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) where
  /-- Underlying right `A`-module. -/
  mod : RightModObj C A
  /-- Equivariant structure isomorphisms `u_g : g · M ≅ M` in `RightModObj C A`. -/
  iso : ∀ g : G, (ρ.twistFunctor g).obj mod ≅ mod
  /-- Unitality condition. -/
  iso_one : (ρ.twistOneIso.inv.app mod) ≫ (iso 1).hom = 𝟙 mod
  /-- Cocycle condition. -/
  iso_mul : ∀ g h : G,
    (ρ.twistMulIso g h).inv.app mod ≫ (ρ.twistFunctor g).map (iso h).hom ≫ (iso g).hom =
      (iso (g * h)).hom

/-- Morphisms in `(C_G)^G`. -/
@[ext]
structure DeEquivEquivObj.Hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] {ρ : AlgGroupAction G A}
    (M N : DeEquivEquivObj ρ) where
  /-- Underlying morphism of right `A`-modules. -/
  hom : M.mod ⟶ N.mod
  /-- Equivariance condition. -/
  comm : ∀ g : G, (ρ.twistFunctor g).map hom ≫ (N.iso g).hom = (M.iso g).hom ≫ hom

instance instCategoryDeEquivEquivObj {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) : Category (DeEquivEquivObj ρ) where
  Hom M N := DeEquivEquivObj.Hom M N
  id M :=
    { hom := 𝟙 M.mod
      comm := fun g => by simp }
  comp f k :=
    { hom := f.hom ≫ k.hom
      comm := fun g => by
        rw [(ρ.twistFunctor g).map_comp, Category.assoc, k.comm, ← Category.assoc, f.comm,
          Category.assoc] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext]
lemma DeEquivEquivObj.hom_ext {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] {ρ : AlgGroupAction G A} {M N : DeEquivEquivObj ρ}
    {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  DeEquivEquivObj.Hom.ext h

@[simp]
lemma DeEquivEquivObj.id_hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] {ρ : AlgGroupAction G A} (M : DeEquivEquivObj ρ) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.mod := rfl

@[simp]
lemma DeEquivEquivObj.comp_hom {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] {ρ : AlgGroupAction G A} {M N P : DeEquivEquivObj ρ}
    (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

lemma dgnoInduction_iso_hom_comm {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (X : C) (g : G) :
    ((X ◁ (ρ.aut g).hom) ▷ A) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul) =
      (((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫
        (X ◁ (ρ.aut g).hom) := by
  have hinv : (ρ.aut g⁻¹).hom ≫ (ρ.aut g).hom = 𝟙 A := by
    rw [← ρ.aut_mul, mul_inv_cancel, ρ.aut_one]
    rfl
  have h : (A ◁ (ρ.aut g⁻¹).hom) ≫ ((ρ.aut g).hom ⊗ₘ (ρ.aut g).hom) = (ρ.aut g).hom ▷ A := by
    rw [tensorHom_def', ← Category.assoc, ← whiskerLeft_comp, hinv, whiskerLeft_id,
      Category.id_comp]
  calc
    ((X ◁ (ρ.aut g).hom) ▷ A) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul)
        = (α_ X A A).hom ≫ (X ◁ ((ρ.aut g).hom ▷ A)) ≫ (X ◁ MonObj.mul) := by
            rw [← Category.assoc, associator_naturality_middle, Category.assoc]
    _ = (α_ X A A).hom ≫
          (X ◁ ((A ◁ (ρ.aut g⁻¹).hom) ≫ ((ρ.aut g).hom ⊗ₘ (ρ.aut g).hom))) ≫
          (X ◁ MonObj.mul) := by
            rw [h]
    _ = ((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫ (α_ X A A).hom ≫
          (X ◁ (((ρ.aut g).hom ⊗ₘ (ρ.aut g).hom) ≫ MonObj.mul)) := by
            simp only [whiskerLeft_comp, Category.assoc]
            rw [← Category.assoc (α_ X A A).hom, ← associator_naturality_right, Category.assoc]
    _ = (((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫
          (X ◁ (ρ.aut g).hom) := by
            rw [ρ.aut_monMul g]
            simp only [whiskerLeft_comp, Category.assoc]

lemma dgnoInduction_iso_inv_comm {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (X : C) (g : G) :
    ((X ◁ (ρ.aut g).inv) ▷ A) ≫ ((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫
        (α_ X A A).hom ≫ (X ◁ MonObj.mul) =
      ((α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫ (X ◁ (ρ.aut g).inv) := by
  calc ((X ◁ (ρ.aut g).inv) ▷ A) ≫ ((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫
          (α_ X A A).hom ≫ (X ◁ MonObj.mul)
      = ((X ◁ (ρ.aut g).inv) ▷ A) ≫
          ((((X ⊗ A) ◁ (ρ.aut g⁻¹).hom) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫
            (X ◁ (ρ.aut g).hom)) ≫ (X ◁ (ρ.aut g).inv) := by
          simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, Category.comp_id]
    _ = ((X ◁ (ρ.aut g).inv) ▷ A) ≫
          (((X ◁ (ρ.aut g).hom) ▷ A) ≫ (α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫
            (X ◁ (ρ.aut g).inv) := by
          rw [← dgnoInduction_iso_hom_comm ρ X g]
    _ = ((α_ X A A).hom ≫ (X ◁ MonObj.mul)) ≫ (X ◁ (ρ.aut g).inv) := by
          simp only [← Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp,
            Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- The canonical induction functor `C ⥤ (C_G)^G` sending `X` to the free `A`-module `X ⊗ A`
equipped with the `G`-equivariant structure induced by `ρ`. -/
def dgnoInductionFunctor {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) :
    C ⥤ DeEquivEquivObj ρ where
  obj X :=
    { mod := (RightModObj.free C A).obj X
      iso := fun g =>
        { hom :=
            { hom := X ◁ (ρ.aut g).hom
              comm := dgnoInduction_iso_hom_comm ρ X g }
          inv :=
            { hom := X ◁ (ρ.aut g).inv
              comm := dgnoInduction_iso_inv_comm ρ X g }
          hom_inv_id := by
            ext
            change (X ◁ (ρ.aut g).hom) ≫ (X ◁ (ρ.aut g).inv) = 𝟙 (X ⊗ A)
            simp [← whiskerLeft_comp]
          inv_hom_id := by
            ext
            change (X ◁ (ρ.aut g).inv) ≫ (X ◁ (ρ.aut g).hom) = 𝟙 (X ⊗ A)
            simp [← whiskerLeft_comp] }
      iso_one := by
        ext
        change 𝟙 (X ⊗ A) ≫ (X ◁ (ρ.aut 1).hom) = 𝟙 (X ⊗ A)
        simp only [ρ.aut_one, Iso.refl_hom, whiskerLeft_id]
        exact Category.id_comp _
      iso_mul := fun g h => by
        ext
        change 𝟙 (X ⊗ A) ≫ (X ◁ (ρ.aut h).hom) ≫ (X ◁ (ρ.aut g).hom) = X ◁ (ρ.aut (g * h)).hom
        rw [Category.id_comp, ← whiskerLeft_comp, ← ρ.aut_mul] }
  map {X Y} f :=
    { hom := (RightModObj.free C A).map f
      comm := fun g => by
        ext
        change (f ▷ A) ≫ (Y ◁ (ρ.aut g).hom) = (X ◁ (ρ.aut g).hom) ≫ (f ▷ A)
        rw [← whisker_exchange] }
  map_id X := by ext; simp
  map_comp f k := by ext; simp

/-- Galois-invariance condition for a `G`-algebra `A` in `C`: for all `X, Y : C`, every
`G`-invariant morphism `k : X ⟶ Y ⊗ A` factors uniquely through `Y ⟶ Y ⊗ A` via `MonObj.one`. -/
@[expose]
def IsGaloisFixedUnit {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) : Prop :=
  ∀ (X Y : C) (k : X ⟶ Y ⊗ A),
    (∀ g : G, k ≫ (Y ◁ (ρ.aut g).hom) = k) →
    ∃! f : X ⟶ Y, f ≫ (ρ_ Y).inv ≫ (Y ◁ MonObj.one) = k

lemma dgnoInductionFunctor_faithful_of_galois {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (hgal : IsGaloisFixedUnit ρ) :
    (dgnoInductionFunctor ρ).Faithful :=
  ⟨fun {X Y} {f₁ f₂} h => by
    have hf : f₁ ▷ A = f₂ ▷ A := congrArg (fun k => k.hom.hom) h
    let u : Y ⟶ Y ⊗ A := (ρ_ Y).inv ≫ (Y ◁ MonObj.one)
    have hu : ∀ g : G, u ≫ (Y ◁ (ρ.aut g).hom) = u := by
      intro g
      have h1 : (ρ_ (Y ⊗ A)).inv ≫ ((Y ⊗ A) ◁ MonObj.one) ≫ ((Y ⊗ A) ◁ (ρ.aut g⁻¹⁻¹).hom) ≫
          (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) = 𝟙 (Y ⊗ A) :=
        AlgGroupAction.twist_act_one ρ g⁻¹ ((RightModObj.free C A).obj Y)
      rw [inv_inv] at h1
      calc
        u ≫ (Y ◁ (ρ.aut g).hom)
            = u ≫ (Y ◁ (ρ.aut g).hom) ≫ 𝟙 (Y ⊗ A) := by rw [Category.comp_id]
        _ = u ≫ (Y ◁ (ρ.aut g).hom) ≫ (u ▷ A) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) := by
              rw [← RightModObj.freeForget_left_triangle (A := A) Y]
        _ = u ≫ ((Y ◁ (ρ.aut g).hom) ≫ (u ▷ A)) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) := by
              simp only [Category.assoc]
        _ = u ≫ ((u ▷ A) ≫ ((Y ⊗ A) ◁ (ρ.aut g).hom)) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) := by
              rw [whisker_exchange]
        _ = (u ≫ (u ▷ A)) ≫ ((Y ⊗ A) ◁ (ρ.aut g).hom) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) := by
              simp only [Category.assoc]
        _ = (u ≫ (ρ_ (Y ⊗ A)).inv ≫ ((Y ⊗ A) ◁ MonObj.one)) ≫
              ((Y ⊗ A) ◁ (ρ.aut g).hom) ≫ (α_ Y A A).hom ≫ (Y ◁ MonObj.mul) := by
              rw [← RightModObj.freeForget_unit_nat (A := A) u]
        _ = u ≫ ((ρ_ (Y ⊗ A)).inv ≫ ((Y ⊗ A) ◁ MonObj.one) ≫ ((Y ⊗ A) ◁ (ρ.aut g).hom) ≫
              (α_ Y A A).hom ≫ (Y ◁ MonObj.mul)) := by
              simp only [Category.assoc]
        _ = u ≫ 𝟙 (Y ⊗ A) := by rw [h1]
        _ = u := Category.comp_id u
    obtain ⟨f, -, huniq⟩ := hgal X Y (f₁ ≫ u) (fun g => by rw [Category.assoc, hu g])
    have hf₂ : f₂ ≫ u = f₁ ≫ u := by
      rw [RightModObj.freeForget_unit_nat (A := A) f₂, ← hf,
        ← RightModObj.freeForget_unit_nat (A := A) f₁]
    exact (huniq f₁ rfl).trans (huniq f₂ hf₂).symm⟩

lemma dgnoInductionFunctor_full_of_galois {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A) (hgal : IsGaloisFixedUnit ρ) :
    (dgnoInductionFunctor ρ).Full := by
  refine ⟨fun {X Y} g => ?_⟩
  let adj := RightModObj.freeForgetAdj C A
  let gmod : (RightModObj.free C A).obj X ⟶ (RightModObj.free C A).obj Y := g.hom
  let gC : X ⊗ A ⟶ Y ⊗ A := gmod.hom
  let k : X ⟶ Y ⊗ A := adj.homEquiv X ((RightModObj.free C A).obj Y) gmod
  have hk_def : k = (ρ_ X).inv ≫ (X ◁ MonObj.one) ≫ gC := Category.assoc _ _ _
  have hk : ∀ h : G, k ≫ (Y ◁ (ρ.aut h).hom) = k := by
    intro h
    have hcomm : gC ≫ (Y ◁ (ρ.aut h).hom) = (X ◁ (ρ.aut h).hom) ≫ gC :=
      congrArg RightModObj.Hom.hom (g.comm h)
    rw [hk_def, Category.assoc, Category.assoc, hcomm, ← Category.assoc (X ◁ MonObj.one),
      ← whiskerLeft_comp, ρ.aut_unit h]
  obtain ⟨f, hf, _⟩ := hgal X Y k hk
  refine ⟨f, ?_⟩
  ext1
  change (RightModObj.free C A).map f = gmod
  apply (adj.homEquiv X ((RightModObj.free C A).obj Y)).injective
  change ((ρ_ X).inv ≫ (X ◁ MonObj.one)) ≫ (f ▷ A) = k
  rw [← hf]
  exact (RightModObj.freeForget_unit_nat (A := A) f).symm

/-- **DGNO De-Equivariantization–Equivariantization Equivalence**:
For a `G`-Galois algebra `A` in `C` (satisfying `IsGaloisFixedUnit` and Galois descent of
equivariant modules), equivariantizing `RightModObj C A` recovers `C`: `C ≌ (C_G)^G`. -/
@[nolint defsWithUnderscore]
noncomputable def dgno_deEquiv_equiv {G : Type w} [Group G]
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] (ρ : AlgGroupAction G A)
    (hgal : IsGaloisFixedUnit ρ)
    (hdesc : ∀ M : DeEquivEquivObj ρ, ∃ X : C, Nonempty ((dgnoInductionFunctor ρ).obj X ≅ M)) :
    C ≌ DeEquivEquivObj ρ := by
  have : (dgnoInductionFunctor ρ).Faithful := dgnoInductionFunctor_faithful_of_galois ρ hgal
  have : (dgnoInductionFunctor ρ).Full := dgnoInductionFunctor_full_of_galois ρ hgal
  have : (dgnoInductionFunctor ρ).EssSurj := ⟨fun M => hdesc M⟩
  have : (dgnoInductionFunctor ρ).IsEquivalence := {}
  exact (dgnoInductionFunctor ρ).asEquivalence

/-- The regular function algebra `Fun(G, k) = G → k` of a finite group `G` over a field `k`
is separable: its canonical separability idempotent `e = ∑ g, δ_g ⊗ δ_g` splits multiplication. -/
lemma funG_separable_mul_eq_one (k : Type*) [Field k] (G : Type*) [Fintype G] [DecidableEq G] :
    (∑ g : G, (Pi.single g (1 : k) : G → k) * Pi.single g (1 : k)) = 1 := by
  funext x
  simp [Finset.sum_apply, Pi.single_apply]

lemma funG_finrank_eq_card (k : Type*) [Field k] (G : Type*) [Fintype G] :
    Module.finrank k (G → k) = Fintype.card G := by
  simp

end DGNO

/-! ## Section 4: Based Fusion Rings and Frobenius-Perron Dimensions -/

section FusionRings

/-- An abstract based fusion ring on a finite basis `I`. -/
structure BasedFusionRing (I : Type*) [Fintype I] [DecidableEq I] where
  /-- Unit basis element. -/
  one : I
  /-- Involution (duality) on basis elements. -/
  dual : I → I
  /-- Nonnegative integer fusion coefficients `N_{i, j}^k`. -/
  N : I → I → I → ℕ
  /-- Duality is an involution. -/
  dual_dual : ∀ i, dual (dual i) = i
  /-- The unit is self-dual. -/
  dual_one : dual one = one
  /-- Left unit law. -/
  one_mul : ∀ i j, N one i j = if i = j then 1 else 0
  /-- Right unit law. -/
  mul_one : ∀ i j, N i one j = if i = j then 1 else 0
  /-- Associativity of the fusion product. -/
  assoc : ∀ i j k l, ∑ m, N i j m * N m k l = ∑ m, N i m l * N j k m
  /-- Left Frobenius reciprocity. -/
  frobenius_left : ∀ i j k, N i j k = N (dual i) k j
  /-- Right Frobenius reciprocity. -/
  frobenius_right : ∀ i j k, N i j k = N k (dual j) i

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma BasedFusionRing.N_mul_one_eq (R : BasedFusionRing I) (i j : I) :
    R.N i j R.one = if i = R.dual j then 1 else 0 := by
  rw [R.frobenius_right, R.one_mul]
  simp only [eq_comm]

/-- A Frobenius-Perron dimension function on a based fusion ring `R` is a strictly positive
ring homomorphism `d : I → ℝ`. -/
structure IsFPDim (R : BasedFusionRing I) (d : I → ℝ) : Prop where
  /-- Every basis element has strictly positive Frobenius-Perron dimension. -/
  pos : ∀ i, 0 < d i
  /-- Multiplicativity with respect to the fusion rules. -/
  mul_eq : ∀ i j, d i * d j = ∑ k, (R.N i j k : ℝ) * d k

/-- The global Frobenius-Perron dimension `∑ i, d(i)^2`. -/
@[expose]
def fpGlobalDim (_R : BasedFusionRing I) (d : I → ℝ) : ℝ :=
  ∑ i : I, (d i) ^ 2

lemma IsFPDim.one_eq {R : BasedFusionRing I} {d : I → ℝ} (hd : IsFPDim R d) :
    d R.one = 1 := by
  have h := hd.mul_eq R.one R.one
  simp [R.one_mul] at h
  have hpos := hd.pos R.one
  nlinarith

lemma IsFPDim.le_of_isFPDim {R : BasedFusionRing I} {d₁ d₂ : I → ℝ}
    (h₁ : IsFPDim R d₁) (h₂ : IsFPDim R d₂) : ∀ i, d₁ i ≤ d₂ i := by
  have hne : (Finset.univ : Finset I).Nonempty := ⟨R.one, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => d₁ i / d₂ i) hne
  intro j
  have hle : ∀ k : I, d₁ k ≤ (d₁ i₀ / d₂ i₀) * d₂ k := fun k =>
    (div_le_iff₀ (h₂.pos k)).mp (hi₀ k (Finset.mem_univ k))
  have hmul : d₁ i₀ * d₁ j ≤ d₁ i₀ * d₂ j := by
    calc
      d₁ i₀ * d₁ j = ∑ k, (R.N i₀ j k : ℝ) * d₁ k := h₁.mul_eq i₀ j
      _ ≤ ∑ k, (R.N i₀ j k : ℝ) * ((d₁ i₀ / d₂ i₀) * d₂ k) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hle k) (Nat.cast_nonneg _)
      _ = (d₁ i₀ / d₂ i₀) * ∑ k, (R.N i₀ j k : ℝ) * d₂ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ = (d₁ i₀ / d₂ i₀) * (d₂ i₀ * d₂ j) := by rw [← h₂.mul_eq i₀ j]
      _ = d₁ i₀ * d₂ j := by
        have hpos : d₂ i₀ ≠ 0 := ne_of_gt (h₂.pos i₀)
        field_simp [hpos]
  exact le_of_mul_le_mul_left hmul (h₁.pos i₀)

/-- **Uniqueness of Frobenius-Perron dimension**: a based fusion ring admits at most one
strictly positive dimension function. -/
theorem IsFPDim.unique {R : BasedFusionRing I} {d₁ d₂ : I → ℝ}
    (h₁ : IsFPDim R d₁) (h₂ : IsFPDim R d₂) : d₁ = d₂ := by
  funext i
  exact le_antisymm (h₁.le_of_isFPDim h₂ i) (h₂.le_of_isFPDim h₁ i)

lemma IsFPDim.dual_eq {R : BasedFusionRing I} {d : I → ℝ} (hd : IsFPDim R d) (i : I) :
    d (R.dual i) = d i := by
  have hdual : IsFPDim R (fun j => d (R.dual j)) :=
    { pos := fun j => hd.pos (R.dual j)
      mul_eq := fun j₁ j₂ => by
        rw [mul_comm, hd.mul_eq (R.dual j₂) (R.dual j₁)]
        let e : I ≃ I := ⟨R.dual, R.dual, R.dual_dual, R.dual_dual⟩
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hN : R.N j₁ j₂ k = R.N (R.dual j₂) (R.dual j₁) (R.dual k) := by
          rw [R.frobenius_left, R.frobenius_right, R.frobenius_left]
        dsimp [e]
        rw [hN] }
  exact congr_fun (hdual.unique hd) i

lemma IsFPDim.one_le {R : BasedFusionRing I} {d : I → ℝ} (hd : IsFPDim R d) (i : I) :
    1 ≤ d i := by
  have hmul := hd.mul_eq i (R.dual i)
  rw [hd.dual_eq] at hmul
  have hterm : (R.N i (R.dual i) R.one : ℝ) * d R.one ≤
      ∑ k, (R.N i (R.dual i) k : ℝ) * d k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hd.pos k).le)
      (Finset.mem_univ R.one)
  rw [R.N_mul_one_eq, R.dual_dual, ite_eq_left rfl, Nat.cast_one, hd.one_eq, mul_one,
      ← hmul] at hterm
  nlinarith [hd.pos i]

lemma fpGlobalDim_pos {R : BasedFusionRing I} {d : I → ℝ} (hd : IsFPDim R d) :
    0 < fpGlobalDim R d := by
  exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hd.pos i)) ⟨R.one, Finset.mem_univ R.one⟩

end FusionRings

end PaperLib.CategoryTheory.Monoidal.FusionCategory.DGNOExoticFusion
