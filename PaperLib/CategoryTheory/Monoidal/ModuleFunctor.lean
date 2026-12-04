/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Strong Left Module Functors and Bilinear Monoidal Actions

Develops the foundational category `PaperLib.CategoryTheory.LeftLinearFunctor B M N` of strong
left `B`-module functors between left `B`-module categories, the strict-composition monoidal
endomorphism category `PaperLib.CategoryTheory.LeftLinearEnd B M`, left `B`-module categorical
equivalences (`PaperLib.CategoryTheory.IsLeftModuleEquiv`,
`PaperLib.CategoryTheory.IsLinearLeftModuleEquiv`), and the `k`-bilinearity predicate
`PaperLib.CategoryTheory.IsBilinearLeftAction` for left monoidal actions.

## Main declarations

* `PaperLib.CategoryTheory.LeftLinearFunctor`, `PaperLib.CategoryTheory.LeftLinearFunctor.Hom`,
  `PaperLib.CategoryTheory.LeftLinearFunctor.instCategory`,
  `PaperLib.CategoryTheory.LeftLinearFunctor.id`,
  `PaperLib.CategoryTheory.LeftLinearFunctor.comp`: bundled strong left `B`-module functors and
  left-linear natural transformations.
* `PaperLib.CategoryTheory.LeftLinearEnd`,
  `PaperLib.CategoryTheory.LeftLinearFunctor.instMonoidalCategoryEnd`: application-order monoidal
  structure (`F ⊗ G := G.comp F`) on strong left `B`-module endofunctors.
* `PaperLib.CategoryTheory.IsLeftModuleEquiv`,
  `PaperLib.CategoryTheory.IsLinearLeftModuleEquiv`: equivalence relations for left `B`-module
  categories and `k`-linear left `B`-module categories.
* `PaperLib.CategoryTheory.IsBilinearLeftAction`,
  `PaperLib.CategoryTheory.isBilinearLeftAction_self`: `k`-bilinearity of a left monoidal action
  and the canonical self-action instance.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, DOI `10.1090/surv/205`.
* V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transformation Groups
  8 (2003), 177–206, DOI `10.1007/s00031-003-0515-6`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open _root_.CategoryTheory.Functor.LaxLeftLinear
open _root_.CategoryTheory.Functor.OplaxLeftLinear

/-! ### Bundled Strong Left Module Functors and Left Module Equivalences -/

/-- Bundled strong left `B`-module functor between left `B`-module categories `M` and `N`. -/
structure LeftLinearFunctor (B M N : Type*) [Category* B] [MonoidalCategory B]
    [Category* M] [Category* N] [MonoidalLeftAction B M] [MonoidalLeftAction B N] where
  /-- Underlying functor between left `B`-module categories. -/
  toFunctor : M ⥤ N
  /-- Strong left `B`-linearity structure on `toFunctor`. -/
  [leftLinear : toFunctor.LeftLinear B]

attribute [instance] LeftLinearFunctor.leftLinear

namespace LeftLinearFunctor

variable {B M N P : Type*} [Category* B] [MonoidalCategory B] [Category* M] [Category* N]
  [Category* P] [MonoidalLeftAction B M] [MonoidalLeftAction B N] [MonoidalLeftAction B P]

/-- Morphisms in `LeftLinearFunctor B M N`: left-linear natural transformations. -/
structure Hom (F G : LeftLinearFunctor B M N) where
  /-- Underlying natural transformation between module functors. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- Equivariance of `hom` with respect to the left `B`-action lineators. -/
  [isLeftLinear : NatTrans.IsLeftLinear hom B]

attribute [instance] Hom.isLeftLinear

/-- Extensionality for morphisms in `LeftLinearFunctor.Hom`. -/
@[ext]
lemma Hom.ext {F G : LeftLinearFunctor B M N} {α β : Hom F G}
    (h : ∀ m : M, α.hom.app m = β.hom.app m) : α = β := by
  cases α
  cases β
  congr 1
  ext m
  apply h

/-- Category structure on `LeftLinearFunctor B M N`. -/
instance instCategory : Category (LeftLinearFunctor B M N) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor }
  comp α β := { hom := α.hom ≫ β.hom }

variable {F G H : LeftLinearFunctor B M N}

/-- Componentwise extensionality for morphisms in `LeftLinearFunctor B M N`. -/
@[ext]
lemma hom_ext {α β : F ⟶ G} (h : ∀ m : M, α.hom.app m = β.hom.app m) : α = β :=
  Hom.ext h

/-- The underlying natural transformation of an identity morphism in `LeftLinearFunctor B M N`. -/
@[simp]
lemma id_hom (F : LeftLinearFunctor B M N) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := rfl

/-- The underlying natural transformation of a composition in `LeftLinearFunctor B M N`. -/
@[reassoc, simp]
lemma comp_hom (α : F ⟶ G) (β : G ⟶ H) : Hom.hom (α ≫ β) = α.hom ≫ β.hom := rfl

/-- Componentwise evaluation of a composition in `LeftLinearFunctor B M N`. -/
@[reassoc]
lemma comp_hom_app (α : F ⟶ G) (β : G ⟶ H) (m : M) :
    (Hom.hom (α ≫ β)).app m = α.hom.app m ≫ β.hom.app m := rfl

section Builders

variable (hom : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsLeftLinear hom B]
  (e : F.toFunctor ≅ G.toFunctor) [NatTrans.IsLeftLinear e.hom B]

/-- Construct a morphism in `LeftLinearFunctor B M N` from a left-linear natural transformation. -/
@[expose]
def homMk : F ⟶ G := ⟨hom⟩

/-- Definitional unfolding of `LeftLinearFunctor.homMk`. -/
lemma homMk_def : homMk hom = ⟨hom⟩ := rfl

/-- The underlying natural transformation of `LeftLinearFunctor.homMk hom`. -/
@[simp, grind =]
lemma homMk_hom : (homMk hom).hom = hom := rfl

/-- Construct an isomorphism in `LeftLinearFunctor B M N` from a left-linear natural isomorphism. -/
@[expose]
def isoMk : F ≅ G :=
  ⟨homMk e.hom, homMk e.inv, by ext m; simp, by ext m; simp⟩

/-- Definitional unfolding of `LeftLinearFunctor.isoMk`. -/
lemma isoMk_def : isoMk e = ⟨homMk e.hom, homMk e.inv, by ext m; simp, by ext m; simp⟩ := rfl

/-- Forward morphism of `LeftLinearFunctor.isoMk e`. -/
@[simp, grind =]
lemma isoMk_hom : (isoMk e).hom = homMk e.hom := rfl

/-- Inverse morphism of `LeftLinearFunctor.isoMk e`. -/
@[simp, grind =]
lemma isoMk_inv : (isoMk e).inv = homMk e.inv := rfl

end Builders

variable (B M) in
/-- Identity strong left `B`-module functor on `M`. -/
@[expose]
def id : LeftLinearFunctor B M M := { toFunctor := 𝟭 M }

/-- Definitional unfolding of `LeftLinearFunctor.id`. -/
lemma id_def : id B M = { toFunctor := 𝟭 M } := rfl

/-- The underlying functor of `LeftLinearFunctor.id B M` is `𝟭 M`. -/
@[simp, grind =]
lemma id_toFunctor : (id B M).toFunctor = 𝟭 M := rfl

variable (F : LeftLinearFunctor B M N) (G : LeftLinearFunctor B N P)

/-- Diagrammatic composition of strong left `B`-module functors (`F` followed by `G`). -/
@[expose]
def comp : LeftLinearFunctor B M P := { toFunctor := F.toFunctor ⋙ G.toFunctor }

/-- Definitional unfolding of `LeftLinearFunctor.comp`. -/
lemma comp_def : F.comp G = { toFunctor := F.toFunctor ⋙ G.toFunctor } := rfl

/-- The underlying functor of `F.comp G` is `F.toFunctor ⋙ G.toFunctor`. -/
@[simp, grind =]
lemma comp_toFunctor : (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

end LeftLinearFunctor

/-- Category $\mathrm{End}_B(M)$ of strong left `B`-module endofunctors of `M`. -/
abbrev LeftLinearEnd (B M : Type*) [Category* B] [MonoidalCategory B] [Category* M]
    [MonoidalLeftAction B M] := LeftLinearFunctor B M M

namespace LeftLinearFunctor

variable {B M : Type*} [Category* B] [MonoidalCategory B] [Category* M] [MonoidalLeftAction B M]

/-- Canonical monoidal structure on `LeftLinearEnd B M` given by `F ⊗ G := G.comp F`. -/
instance instMonoidalCategoryEnd : MonoidalCategory (LeftLinearEnd B M) where
  tensorObj F G := G.comp F
  whiskerLeft F {_ _} β :=
    { hom := Functor.whiskerRight β.hom F.toFunctor
      isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp]; simp [← Functor.map_comp]⟩ }
  whiskerRight α G :=
    { hom := Functor.whiskerLeft G.toFunctor α.hom
      isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp]; simp⟩ }
  tensorHom {F₁ G₁ F₂ G₂} α β :=
    { hom := Functor.whiskerLeft F₂.toFunctor α.hom ≫ Functor.whiskerRight β.hom G₁.toFunctor
      isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp]; simp [← Functor.map_comp]⟩ }
  tensorUnit := id B M
  associator F G H :=
    { hom :=
        { hom := (Functor.associator H.toFunctor G.toFunctor F.toFunctor).inv
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp]; simp⟩ }
      inv :=
        { hom := (Functor.associator H.toFunctor G.toFunctor F.toFunctor).hom
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp]; simp⟩ }
      hom_inv_id := by ext m; dsimp [comp]; simp
      inv_hom_id := by ext m; dsimp [comp]; simp }
  leftUnitor F :=
    { hom :=
        { hom := F.toFunctor.rightUnitor.hom
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp, id]; simp⟩ }
      inv :=
        { hom := F.toFunctor.rightUnitor.inv
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp, id]; simp⟩ }
      hom_inv_id := by ext m; dsimp [comp, id]; simp
      inv_hom_id := by ext m; dsimp [comp, id]; simp }
  rightUnitor F :=
    { hom :=
        { hom := F.toFunctor.leftUnitor.hom
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp, id]; simp⟩ }
      inv :=
        { hom := F.toFunctor.leftUnitor.inv
          isLeftLinear := ⟨fun _ _ ↦ by dsimp +instances [comp, id]; simp⟩ }
      hom_inv_id := by ext m; dsimp [comp, id]; simp
      inv_hom_id := by ext m; dsimp [comp, id]; simp }
  tensorHom_def _ _ := by ext m; rfl
  id_tensorHom_id _ _ := by ext m; dsimp [comp]; simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext m; dsimp [comp]; simp [NatTrans.naturality_assoc]
  whiskerLeft_id _ _ := by ext m; dsimp [comp]; simp
  id_whiskerRight _ _ := by ext m; rfl
  associator_naturality _ _ _ := by ext m; dsimp [comp]; simp
  leftUnitor_naturality _ := by ext m; dsimp [comp, id]; simp
  rightUnitor_naturality _ := by ext m; dsimp [comp, id]; simp
  pentagon _ _ _ _ := by ext m; dsimp [comp]; simp
  triangle _ _ := by ext m; dsimp [comp, id]; simp

variable (F G H : LeftLinearEnd B M) {F₁ G₁ F₂ G₂ : LeftLinearEnd B M} (m : M)

/-- Object evaluation of the tensor product `F ⊗ G` in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_tensorObj_obj : (F ⊗ G).toFunctor.obj m = F.toFunctor.obj (G.toFunctor.obj m) := rfl

/-- Morphism evaluation of the tensor product `F ⊗ G` in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_tensorObj_map {m' : M} (g : m ⟶ m') :
    (F ⊗ G).toFunctor.map g = F.toFunctor.map (G.toFunctor.map g) := rfl

/-- Object evaluation of the tensor unit in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_tensorUnit_obj : (𝟙_ (LeftLinearEnd B M)).toFunctor.obj m = m := rfl

/-- Morphism evaluation of the tensor unit in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_tensorUnit_map {m' : M} (g : m ⟶ m') : (𝟙_ (LeftLinearEnd B M)).toFunctor.map g = g := rfl

/-- Componentwise evaluation of left whiskering in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_whiskerLeft_app (β : G₁ ⟶ G₂) : (F ◁ β).hom.app m = F.toFunctor.map (β.hom.app m) := rfl

/-- Componentwise evaluation of right whiskering in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_whiskerRight_app (α : F₁ ⟶ F₂) : (α ▷ G).hom.app m = α.hom.app (G.toFunctor.obj m) := rfl

/-- Componentwise evaluation of the tensor product of morphisms in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_tensorHom_app (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂) :
    (α ⊗ₘ β).hom.app m = α.hom.app (F₂.toFunctor.obj m) ≫ G₁.toFunctor.map (β.hom.app m) := rfl

/-- Componentwise evaluation of the associator in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_associator_hom_app :
    (α_ F G H).hom.hom.app m = 𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) := rfl

/-- Componentwise evaluation of the left unitor in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_leftUnitor_hom_app : (λ_ F).hom.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

/-- Componentwise evaluation of the right unitor in `LeftLinearEnd B M`. -/
@[simp, grind =]
lemma end_rightUnitor_hom_app : (ρ_ F).hom.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

end LeftLinearFunctor

section

variable {B M M₁ M₂ M₃ : Type*} [Category* B] [MonoidalCategory B] [Category* M]
  [Category* M₁] [Category* M₂] [Category* M₃] [MonoidalLeftAction B M]
  [MonoidalLeftAction B M₁] [MonoidalLeftAction B M₂] [MonoidalLeftAction B M₃]

variable (B M₁ M₂) in
/-- Left `B`-module categorical equivalence between `M₁` and `M₂`. -/
@[expose]
def IsLeftModuleEquiv : Prop := ∃ F : LeftLinearFunctor B M₁ M₂, F.toFunctor.IsEquivalence

variable (B M₁ M₂) in
/-- Definitional characterization of `IsLeftModuleEquiv`. -/
lemma isLeftModuleEquiv_iff : IsLeftModuleEquiv B M₁ M₂ ↔
    ∃ F : LeftLinearFunctor B M₁ M₂, F.toFunctor.IsEquivalence := Iff.rfl

variable (B M) in
/-- Reflexivity of `IsLeftModuleEquiv`. -/
theorem IsLeftModuleEquiv.refl : IsLeftModuleEquiv B M M :=
  ⟨LeftLinearFunctor.id B M, inferInstanceAs (𝟭 M).IsEquivalence⟩

/-- Symmetry of `IsLeftModuleEquiv` via `Equivalence.inverseLeftLinear`. -/
theorem IsLeftModuleEquiv.symm : IsLeftModuleEquiv B M₁ M₂ → IsLeftModuleEquiv B M₂ M₁ :=
  fun ⟨F, hEqv⟩ ↦ let _ := hEqv; let e := F.toFunctor.asEquivalence
    let _ : e.functor.LeftLinear B := F.leftLinear; let _ := e.inverseLeftLinear B
    ⟨{ toFunctor := e.inverse }, e.isEquivalence_inverse⟩

/-- Transitivity of `IsLeftModuleEquiv`. -/
theorem IsLeftModuleEquiv.trans (h₁ : IsLeftModuleEquiv B M₁ M₂) (h₂ : IsLeftModuleEquiv B M₂ M₃) :
    IsLeftModuleEquiv B M₁ M₃ :=
  let ⟨F, hF⟩ := h₁; let ⟨G, hG⟩ := h₂; let _ := hF; let _ := hG
  ⟨F.comp G, inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence⟩

end

section

variable (k B M : Type*) [Semiring k] [Category* B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [Category* M] [Preadditive M] [Linear k M] [MonoidalLeftAction B M]

/-- Predicate that a left `B`-action on `M` is `k`-bilinear in each variable separately. -/
@[expose]
def IsBilinearLeftAction : Prop := (∀ X : B, (actionLeft M X).Additive ∧
  Functor.Linear k (actionLeft M X)) ∧ ∀ m : M, (actionRight B m).Additive ∧
  Functor.Linear k (actionRight B m)

/-- Definitional characterization of `IsBilinearLeftAction`. -/
lemma isBilinearLeftAction_iff : IsBilinearLeftAction k B M ↔
    (∀ X : B, (actionLeft M X).Additive ∧ Functor.Linear k (actionLeft M X)) ∧
    ∀ m : M, (actionRight B m).Additive ∧ Functor.Linear k (actionRight B m) := Iff.rfl

/-- Every `k`-bilinear monoidal category acts `k`-bilinearly on itself on the left. -/
theorem isBilinearLeftAction_self [MonoidalPreadditive B] [MonoidalLinear k B] :
    IsBilinearLeftAction k B B :=
  ⟨fun X ↦ ⟨⟨fun {_ _} f g ↦ by change X ◁ (f + g) = X ◁ f + X ◁ g; simp⟩,
            ⟨fun {_ _} f r ↦ by change X ◁ (r • f) = r • (X ◁ f); simp⟩⟩,
   fun m ↦ ⟨⟨fun {_ _} f g ↦ by change (f + g) ▷ m = f ▷ m + g ▷ m; simp⟩,
            ⟨fun {_ _} f r ↦ by change (r • f) ▷ m = r • (f ▷ m); simp⟩⟩⟩

end

section

variable {k B M M₁ M₂ M₃ : Type*} [Semiring k] [Category* B] [MonoidalCategory B]
  [Category* M] [Preadditive M] [Linear k M] [Category* M₁] [Preadditive M₁] [Linear k M₁]
  [Category* M₂] [Preadditive M₂] [Linear k M₂] [Category* M₃] [Preadditive M₃] [Linear k M₃]
  [MonoidalLeftAction B M] [MonoidalLeftAction B M₁] [MonoidalLeftAction B M₂]
  [MonoidalLeftAction B M₃]

variable (k B M₁ M₂) in
/-- Additive `k`-linear left `B`-module categorical equivalence. -/
@[expose]
def IsLinearLeftModuleEquiv : Prop := ∃ F : LeftLinearFunctor B M₁ M₂,
  F.toFunctor.Additive ∧ Functor.Linear k F.toFunctor ∧ F.toFunctor.IsEquivalence

variable (k B M₁ M₂) in
/-- Definitional characterization of `IsLinearLeftModuleEquiv`. -/
lemma isLinearLeftModuleEquiv_iff :
    IsLinearLeftModuleEquiv k B M₁ M₂ ↔ ∃ F : LeftLinearFunctor B M₁ M₂,
      F.toFunctor.Additive ∧ Functor.Linear k F.toFunctor ∧ F.toFunctor.IsEquivalence := Iff.rfl

variable (k B M) in
/-- Reflexivity of `IsLinearLeftModuleEquiv`. -/
theorem IsLinearLeftModuleEquiv.refl : IsLinearLeftModuleEquiv k B M M :=
  ⟨LeftLinearFunctor.id B M, inferInstanceAs (𝟭 M).Additive,
    inferInstanceAs (Functor.Linear k (𝟭 M)), inferInstanceAs (𝟭 M).IsEquivalence⟩

/-- Symmetry of `IsLinearLeftModuleEquiv`. -/
theorem IsLinearLeftModuleEquiv.symm (h : IsLinearLeftModuleEquiv k B M₁ M₂) :
    IsLinearLeftModuleEquiv k B M₂ M₁ :=
  let ⟨F, hA, hL, hE⟩ := h; let _ := hE; let e := F.toFunctor.asEquivalence
  let _ : e.functor.LeftLinear B := F.leftLinear; let _ : e.functor.Additive := hA
  let _ : Functor.Linear k e.functor := hL; let _ := e.inverseLeftLinear B
  ⟨{ toFunctor := e.inverse }, inferInstance, inferInstance, e.isEquivalence_inverse⟩

/-- Transitivity of `IsLinearLeftModuleEquiv`. -/
theorem IsLinearLeftModuleEquiv.trans (h₁₂ : IsLinearLeftModuleEquiv k B M₁ M₂)
    (h₂₃ : IsLinearLeftModuleEquiv k B M₂ M₃) : IsLinearLeftModuleEquiv k B M₁ M₃ := by
  rcases h₁₂ with ⟨F, hFA, hFL, hFE⟩; rcases h₂₃ with ⟨G, hGA, hGL, hGE⟩
  let _ := hFA; let _ := hFL; let _ := hFE; let _ := hGA; let _ := hGL; let _ := hGE
  exact ⟨F.comp G, inferInstanceAs (F.toFunctor ⋙ G.toFunctor).Additive,
    inferInstanceAs (Functor.Linear k (F.toFunctor ⋙ G.toFunctor)),
    inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence⟩

/-- Forgetful implication from `IsLinearLeftModuleEquiv` to `IsLeftModuleEquiv`. -/
theorem IsLinearLeftModuleEquiv.toIsLeftModuleEquiv (h : IsLinearLeftModuleEquiv k B M₁ M₂) :
    IsLeftModuleEquiv B M₁ M₂ := let ⟨F, _, _, hEqv⟩ := h; ⟨F, hEqv⟩

end

end PaperLib.CategoryTheory
