module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.Data.PNat.Basic

/-!
# Unitless Linearly Distributive Categories and Frobenius Functors

This module introduces unitless lax monoidal categories, unitless lax linearly distributive (LD)
categories, unitless LD categories, Frobenius LD functors, strict Frobenius LD functors, and
unitless LD Frobenius algebras, following Cockett–Seely and Laplaza.

1. **Unitless lax monoidal categories (`CategoryTheory.UnitlessLaxMonoidalCategory`)**: categories
   equipped with a tensor bifunctor `⊗` and a (not necessarily invertible) associator
   `αᵤ_ X Y Z : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` satisfying Mac Lane's pentagon identity, together with
   the mixin `CategoryTheory.UnitlessMonoidalCategory` requiring invertible associators.
2. **Lax and non-lax LD categories (`CategoryTheory.LaxLinearlyDistributiveCategory`,
   `CategoryTheory.LinearlyDistributiveCategory`)**: categories equipped with two bifunctors
   `⊗` and `⅋`, two associators `αₗ_` and `αₚ_`, and left and right distributors `δₗ_` and `δᵣ_`
   satisfying the eight pentagon coherence axioms `(P1)`–`(P8)`.
3. **Frobenius and strict Frobenius LD functors (`CategoryTheory.Functor.FrobeniusLD`,
   `CategoryTheory.Functor.IsStrictFrobeniusLD`, `CategoryTheory.StrictFrobeniusLDFunctor`)**:
   functors equipped with natural transformations `μ : F X ⊗ F Y ⟶ F (X ⊗ Y)` and
   `Δ : F (X ⅋ Y) ⟶ F X ⅋ F Y` satisfying the four hexagon axioms `(H1)`–`(H4)`, together with
   automatic preservation of associators and distributors in the strict case.
4. **Unitless LD Frobenius algebras and additive semigroup models**:
   `CategoryTheory.UnitlessLDFrobeniusAlgebra` and the discrete LD structure on any
   `AddSemigroup` (in particular `ℕ+` and `PUnit`).

## Main declarations

* `CategoryTheory.UnitlessLaxMonoidalCategory`, `CategoryTheory.UnitlessMonoidalCategory`.
* `CategoryTheory.LaxLinearlyDistributiveCategory`, `CategoryTheory.LinearlyDistributiveCategory`.
* `CategoryTheory.Functor.FrobeniusLD`, `CategoryTheory.Functor.IsStrictFrobeniusLD`,
  `CategoryTheory.StrictFrobeniusLDFunctor`.
* `CategoryTheory.UnitlessLDFrobeniusAlgebra`,
  `CategoryTheory.Discrete.instLinearlyDistributiveOfAddSemigroup`.

## References

* J. R. B. Cockett and R. A. G. Seely, *Weakly distributive categories (corrected version)*,
  J. Pure Appl. Algebra 114 (1997), 133–173.
* J. R. B. Cockett and R. A. G. Seely, *Linearly distributive functors*,
  J. Pure Appl. Algebra 143 (1999), 155–203.
* M. L. Laplaza, *Coherence for associativity not an isomorphism*,
  J. Pure Appl. Algebra 2 (1972), 107–120.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open CategoryTheory.Category

/-! ### 1. Unitless lax monoidal categories -/

/-- A **unitless lax monoidal category**: a category equipped with a bifunctor `⊗` and a
(not necessarily invertible) natural transformation `αᵤ_ X Y Z : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`
satisfying the pentagon coherence axiom `(P1)`. -/
class UnitlessLaxMonoidalCategory (C : Type u) [𝒞 : Category.{v} C] where
  /-- The tensor product of objects. -/
  tensorObj : C → C → C
  /-- Left whiskering for `⊗`. -/
  whiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂
  /-- Right whiskering for `⊗`. -/
  whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : tensorObj X₁ Y ⟶ tensorObj X₂ Y
  /-- The tensor product of morphisms. -/
  tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
    whiskerRight f X₂ ≫ whiskerLeft Y₁ g
  /-- The associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`. -/
  associator (X Y Z : C) : tensorObj X (tensorObj Y Z) ⟶ tensorObj (tensorObj X Y) Z
  /-- Relation between `tensorHom` and whiskerings. -/
  tensorHom_def {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      tensorHom f g = whiskerRight f X₂ ≫ whiskerLeft Y₁ g := by
    cat_disch
  /-- The tensor product of identity morphisms is the identity morphism. -/
  id_tensorHom_id (X₁ X₂ : C) :
      tensorHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (tensorObj X₁ X₂) := by
    cat_disch
  /-- Bifunctoriality: composition distributes over `tensorHom`. -/
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
      tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
    cat_disch
  /-- Left whiskering preserves identity morphisms. -/
  whiskerLeft_id (X Y : C) : whiskerLeft X (𝟙 Y) = 𝟙 (tensorObj X Y) := by cat_disch
  /-- Right whiskering preserves identity morphisms. -/
  id_whiskerRight (X Y : C) : whiskerRight (𝟙 X) Y = 𝟙 (tensorObj X Y) := by cat_disch
  /-- Naturality of the associator. -/
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      tensorHom f₁ (tensorHom f₂ f₃) ≫ associator Y₁ Y₂ Y₃ =
        associator X₁ X₂ X₃ ≫ tensorHom (tensorHom f₁ f₂) f₃ := by
    cat_disch
  /-- Pentagon coherence identity `(P1)` for `associator`. -/
  pentagon (A B C' D : C) :
      whiskerLeft A (associator B C' D) ≫ associator A (tensorObj B C') D ≫
          whiskerRight (associator A B C') D =
        associator A B (tensorObj C' D) ≫ associator (tensorObj A B) C' D := by
    cat_disch

namespace UnitlessMonoidal

/-- Scoped notation for the tensor product of objects in a unitless lax monoidal category. -/
scoped infixr:70 " ⊗ " => UnitlessLaxMonoidalCategory.tensorObj

/-- Scoped notation for left whiskering in a unitless lax monoidal category. -/
scoped infixr:81 " ◁ " => UnitlessLaxMonoidalCategory.whiskerLeft

/-- Scoped notation for right whiskering in a unitless lax monoidal category. -/
scoped infixl:81 " ▷ " => UnitlessLaxMonoidalCategory.whiskerRight

/-- Scoped notation for the tensor product of morphisms in a unitless lax monoidal category. -/
scoped infixr:70 " ⊗ₘ " => UnitlessLaxMonoidalCategory.tensorHom

/-- Scoped notation for the unitless associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`. -/
scoped notation "αᵤ_" => UnitlessLaxMonoidalCategory.associator

end UnitlessMonoidal

namespace UnitlessLaxMonoidalCategory

open UnitlessMonoidal

attribute [reassoc] tensorHom_def id_tensorHom_id associator_naturality
attribute [reassoc, simp] whiskerLeft_id id_whiskerRight
attribute [reassoc (attr := simp)] tensorHom_comp_tensorHom pentagon

section

variable {C : Type u} [Category.{v} C] [UnitlessLaxMonoidalCategory.{v} C]

/-- Tensoring on the left with an identity equals left whiskering. -/
@[simp]
theorem id_tensorHom (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : 𝟙 X ⊗ₘ f = X ◁ f := by
  simp [tensorHom_def]

/-- Tensoring on the right with an identity equals right whiskering. -/
@[simp]
theorem tensorHom_id {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : f ⊗ₘ 𝟙 Y = f ▷ Y := by
  simp [tensorHom_def]

/-- Left whiskering is functorial with respect to composition. -/
@[reassoc, simp]
theorem whiskerLeft_comp (X : C) {Y₁ Y₂ Y₃ : C} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g := by
  have h := tensorHom_comp_tensorHom (𝟙 X) f (𝟙 X) g
  simpa using h.symm

/-- Right whiskering is functorial with respect to composition. -/
@[reassoc, simp]
theorem comp_whiskerRight {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) :
    (f ≫ g) ▷ Y = f ▷ Y ≫ g ▷ Y := by
  have h := tensorHom_comp_tensorHom f (𝟙 Y) g (𝟙 Y)
  simpa using h.symm

/-- Whisker exchange: right whiskering and left whiskering commute. -/
@[reassoc]
theorem whisker_exchange {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ▷ Y₁ ≫ X₂ ◁ g = X₁ ◁ g ≫ f ▷ Y₂ := by
  calc
    f ▷ Y₁ ≫ X₂ ◁ g = (f ⊗ₘ 𝟙 Y₁) ≫ (𝟙 X₂ ⊗ₘ g) := by simp [tensorHom_def]
    _ = (f ≫ 𝟙 X₂) ⊗ₘ (𝟙 Y₁ ≫ g) := tensorHom_comp_tensorHom _ _ _ _
    _ = (𝟙 X₁ ≫ f) ⊗ₘ (g ≫ 𝟙 Y₂) := by simp
    _ = (𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y₂) := (tensorHom_comp_tensorHom _ _ _ _).symm
    _ = X₁ ◁ g ≫ f ▷ Y₂ := by simp [tensorHom_def]

/-- Alternate form of `tensorHom` in terms of `whiskerLeft` then `whiskerRight`. -/
@[reassoc]
theorem tensorHom_def' {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = X₁ ◁ g ≫ f ▷ Y₂ := by
  rw [tensorHom_def, whisker_exchange]

/-- Naturality of the unitless associator in the first variable. -/
@[reassoc, simp]
theorem associator_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ αᵤ_ X' Y Z = αᵤ_ X Y Z ≫ (f ▷ Y) ▷ Z := by
  simpa using associator_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of the unitless associator in the middle variable. -/
@[reassoc, simp]
theorem associator_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    X ◁ (f ▷ Z) ≫ αᵤ_ X Y' Z = αᵤ_ X Y Z ≫ (X ◁ f) ▷ Z := by
  simpa using associator_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of the unitless associator in the third variable. -/
@[reassoc, simp]
theorem associator_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    X ◁ (Y ◁ f) ≫ αᵤ_ X Y Z' = αᵤ_ X Y Z ≫ (X ⊗ Y) ◁ f := by
  simpa using associator_naturality (𝟙 X) (𝟙 Y) f

end

end UnitlessLaxMonoidalCategory

/-- A **unitless monoidal category**: a unitless lax monoidal category whose associator
components are isomorphisms. -/
class UnitlessMonoidalCategory (C : Type u) [𝒞 : Category.{v} C] extends
    UnitlessLaxMonoidalCategory.{v} C where
  /-- Every component of the associator is an isomorphism. -/
  isIso_associator : ∀ X Y Z : C, IsIso (associator X Y Z) := by infer_instance

attribute [instance] UnitlessMonoidalCategory.isIso_associator

/-! ### 2. Lax and non-lax linearly distributive categories -/

/-- A **(unitless) lax linearly distributive (LD) category**: a category equipped with two tensor
bifunctors `⊗` and `⅋`, two (not necessarily invertible) associators `αₗ_` and `αₚ_`, and two
distributors `δₗ_` and `δᵣ_` satisfying the eight pentagon axioms `(P1)`–`(P8)`. -/
class LaxLinearlyDistributiveCategory (C : Type u) [𝒞 : Category.{v} C] where
  /-- The first tensor product `⊗` on objects. -/
  tensorObj : C → C → C
  /-- Left whiskering for `⊗`. -/
  tensorWhiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂
  /-- Right whiskering for `⊗`. -/
  tensorWhiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : tensorObj X₁ Y ⟶ tensorObj X₂ Y
  /-- The first tensor product `⊗` on morphisms. -/
  tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
    tensorWhiskerRight f X₂ ≫ tensorWhiskerLeft Y₁ g
  /-- The second tensor product `⅋` on objects. -/
  parObj : C → C → C
  /-- Left whiskering for `⅋`. -/
  parWhiskerLeft (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : parObj X Y₁ ⟶ parObj X Y₂
  /-- Right whiskering for `⅋`. -/
  parWhiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : parObj X₁ Y ⟶ parObj X₂ Y
  /-- The second tensor product `⅋` on morphisms. -/
  parHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      parObj X₁ X₂ ⟶ parObj Y₁ Y₂ :=
    parWhiskerRight f X₂ ≫ parWhiskerLeft Y₁ g
  /-- Associator for `⊗`: `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`. -/
  tensorAssociator (X Y Z : C) : tensorObj X (tensorObj Y Z) ⟶ tensorObj (tensorObj X Y) Z
  /-- Associator for `⅋`: `X ⅋ (Y ⅋ Z) ⟶ (X ⅋ Y) ⅋ Z`. -/
  parAssociator (X Y Z : C) : parObj X (parObj Y Z) ⟶ parObj (parObj X Y) Z
  /-- Left distributor `δˡ : X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z`. -/
  distLeft (X Y Z : C) : tensorObj X (parObj Y Z) ⟶ parObj (tensorObj X Y) Z
  /-- Right distributor `δʳ : (X ⅋ Y) ⊗ Z ⟶ X ⅋ (Y ⊗ Z)`. -/
  distRight (X Y Z : C) : tensorObj (parObj X Y) Z ⟶ parObj X (tensorObj Y Z)
  /-- Definition of `tensorHom` via whiskerings. -/
  tensorHom_def {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      tensorHom f g = tensorWhiskerRight f X₂ ≫ tensorWhiskerLeft Y₁ g := by
    cat_disch
  /-- `tensorHom` preserves identity morphisms. -/
  id_tensorHom_id (X₁ X₂ : C) :
      tensorHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (tensorObj X₁ X₂) := by
    cat_disch
  /-- Bifunctoriality of `⊗`. -/
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
      tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
    cat_disch
  /-- Left whiskering for `⊗` preserves identities. -/
  tensorWhiskerLeft_id (X Y : C) : tensorWhiskerLeft X (𝟙 Y) = 𝟙 (tensorObj X Y) := by cat_disch
  /-- Right whiskering for `⊗` preserves identities. -/
  id_tensorWhiskerRight (X Y : C) : tensorWhiskerRight (𝟙 X) Y = 𝟙 (tensorObj X Y) := by cat_disch
  /-- Definition of `parHom` via whiskerings. -/
  parHom_def {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      parHom f g = parWhiskerRight f X₂ ≫ parWhiskerLeft Y₁ g := by
    cat_disch
  /-- `parHom` preserves identity morphisms. -/
  id_parHom_id (X₁ X₂ : C) :
      parHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (parObj X₁ X₂) := by
    cat_disch
  /-- Bifunctoriality of `⅋`. -/
  parHom_comp_parHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
      parHom f₁ f₂ ≫ parHom g₁ g₂ = parHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
    cat_disch
  /-- Left whiskering for `⅋` preserves identities. -/
  parWhiskerLeft_id (X Y : C) : parWhiskerLeft X (𝟙 Y) = 𝟙 (parObj X Y) := by cat_disch
  /-- Right whiskering for `⅋` preserves identities. -/
  id_parWhiskerRight (X Y : C) : parWhiskerRight (𝟙 X) Y = 𝟙 (parObj X Y) := by cat_disch
  /-- Naturality of `tensorAssociator`. -/
  tensorAssociator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      tensorHom f₁ (tensorHom f₂ f₃) ≫ tensorAssociator Y₁ Y₂ Y₃ =
        tensorAssociator X₁ X₂ X₃ ≫ tensorHom (tensorHom f₁ f₂) f₃ := by
    cat_disch
  /-- Naturality of `parAssociator`. -/
  parAssociator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      parHom f₁ (parHom f₂ f₃) ≫ parAssociator Y₁ Y₂ Y₃ =
        parAssociator X₁ X₂ X₃ ≫ parHom (parHom f₁ f₂) f₃ := by
    cat_disch
  /-- Naturality of `distLeft`. -/
  distLeft_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      tensorHom f₁ (parHom f₂ f₃) ≫ distLeft Y₁ Y₂ Y₃ =
        distLeft X₁ X₂ X₃ ≫ parHom (tensorHom f₁ f₂) f₃ := by
    cat_disch
  /-- Naturality of `distRight`. -/
  distRight_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      tensorHom (parHom f₁ f₂) f₃ ≫ distRight Y₁ Y₂ Y₃ =
        distRight X₁ X₂ X₃ ≫ parHom f₁ (tensorHom f₂ f₃) := by
    cat_disch
  /-- Pentagon coherence `(P1)`: pure `⊗` associator pentagon. -/
  pentagon₁ (A B C' D : C) :
      tensorWhiskerLeft A (tensorAssociator B C' D) ≫
          tensorAssociator A (tensorObj B C') D ≫
          tensorWhiskerRight (tensorAssociator A B C') D =
        tensorAssociator A B (tensorObj C' D) ≫ tensorAssociator (tensorObj A B) C' D := by
    cat_disch
  /-- Pentagon coherence `(P2)`: `⊗`-`⊗`-`⅋` associator/left-distributor pentagon. -/
  pentagon₂ (A B C' D : C) :
      tensorWhiskerLeft A (distLeft B C' D) ≫
          distLeft A (tensorObj B C') D ≫
          parWhiskerRight (tensorAssociator A B C') D =
        tensorAssociator A B (parObj C' D) ≫ distLeft (tensorObj A B) C' D := by
    cat_disch
  /-- Pentagon coherence `(P3)`: `⊗`-`⅋`-`⊗` mixed distributor pentagon. -/
  pentagon₃ (A B C' D : C) :
      tensorWhiskerLeft A (distRight B C' D) ≫ distLeft A B (tensorObj C' D) =
        tensorAssociator A (parObj B C') D ≫
          tensorWhiskerRight (distLeft A B C') D ≫
          distRight (tensorObj A B) C' D := by
    cat_disch
  /-- Pentagon coherence `(P4)`: `⊗`-`⅋`-`⅋` left-distributor/par-associator pentagon. -/
  pentagon₄ (A B C' D : C) :
      tensorWhiskerLeft A (parAssociator B C' D) ≫
          distLeft A (parObj B C') D ≫
          parWhiskerRight (distLeft A B C') D =
        distLeft A B (parObj C' D) ≫ parAssociator (tensorObj A B) C' D := by
    cat_disch
  /-- Pentagon coherence `(P5)`: `⅋`-`⊗`-`⊗` right-distributor/tensor-associator pentagon. -/
  pentagon₅ (A B C' D : C) :
      distRight A B (tensorObj C' D) ≫ parWhiskerLeft A (tensorAssociator B C' D) =
        tensorAssociator (parObj A B) C' D ≫
          tensorWhiskerRight (distRight A B C') D ≫
          distRight A (tensorObj B C') D := by
    cat_disch
  /-- Pentagon coherence `(P6)`: `⅋`-`⊗`-`⅋` mixed distributor pentagon. -/
  pentagon₆ (A B C' D : C) :
      distRight A B (parObj C' D) ≫
          parWhiskerLeft A (distLeft B C' D) ≫
          parAssociator A (tensorObj B C') D =
        distLeft (parObj A B) C' D ≫ parWhiskerRight (distRight A B C') D := by
    cat_disch
  /-- Pentagon coherence `(P7)`: `⅋`-`⅋`-`⊗` par-associator/right-distributor pentagon. -/
  pentagon₇ (A B C' D : C) :
      tensorWhiskerRight (parAssociator A B C') D ≫ distRight (parObj A B) C' D =
        distRight A (parObj B C') D ≫
          parWhiskerLeft A (distRight B C' D) ≫
          parAssociator A B (tensorObj C' D) := by
    cat_disch
  /-- Pentagon coherence `(P8)`: pure `⅋` associator pentagon. -/
  pentagon₈ (A B C' D : C) :
      parWhiskerLeft A (parAssociator B C' D) ≫
          parAssociator A (parObj B C') D ≫
          parWhiskerRight (parAssociator A B C') D =
        parAssociator A B (parObj C' D) ≫ parAssociator (parObj A B) C' D := by
    cat_disch

namespace LinearlyDistributive

/-- Scoped notation for the first tensor product `⊗` on objects in an LD category. -/
scoped infixr:70 " ⊗ " => LaxLinearlyDistributiveCategory.tensorObj

/-- Scoped notation for left whiskering by `⊗`. -/
scoped infixr:81 " ◁ " => LaxLinearlyDistributiveCategory.tensorWhiskerLeft

/-- Scoped notation for right whiskering by `⊗`. -/
scoped infixl:81 " ▷ " => LaxLinearlyDistributiveCategory.tensorWhiskerRight

/-- Scoped notation for the first tensor product `⊗ₘ` on morphisms. -/
scoped infixr:70 " ⊗ₘ " => LaxLinearlyDistributiveCategory.tensorHom

/-- Scoped notation for the second tensor product `⅋` on objects in an LD category. -/
scoped infixr:70 " ⅋ " => LaxLinearlyDistributiveCategory.parObj

/-- Scoped notation for left whiskering by `⅋`. -/
scoped infixr:81 " ◁ₚ " => LaxLinearlyDistributiveCategory.parWhiskerLeft

/-- Scoped notation for right whiskering by `⅋`. -/
scoped infixl:81 " ▷ₚ " => LaxLinearlyDistributiveCategory.parWhiskerRight

/-- Scoped notation for the second tensor product `⅋ₘ` on morphisms. -/
scoped infixr:70 " ⅋ₘ " => LaxLinearlyDistributiveCategory.parHom

/-- Scoped notation for the `⊗`-associator `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z`. -/
scoped notation "αₗ_" => LaxLinearlyDistributiveCategory.tensorAssociator

/-- Scoped notation for the `⅋`-associator `X ⅋ (Y ⅋ Z) ⟶ (X ⅋ Y) ⅋ Z`. -/
scoped notation "αₚ_" => LaxLinearlyDistributiveCategory.parAssociator

/-- Scoped notation for the left distributor `X ⊗ (Y ⅋ Z) ⟶ (X ⊗ Y) ⅋ Z`. -/
scoped notation "δₗ_" => LaxLinearlyDistributiveCategory.distLeft

/-- Scoped notation for the right distributor `(X ⅋ Y) ⊗ Z ⟶ X ⅋ (Y ⊗ Z)`. -/
scoped notation "δᵣ_" => LaxLinearlyDistributiveCategory.distRight

end LinearlyDistributive

namespace LaxLinearlyDistributiveCategory

open LinearlyDistributive

attribute [reassoc] tensorHom_def id_tensorHom_id parHom_def id_parHom_id
  tensorAssociator_naturality parAssociator_naturality distLeft_naturality distRight_naturality
attribute [reassoc, simp] tensorWhiskerLeft_id id_tensorWhiskerRight
  parWhiskerLeft_id id_parWhiskerRight
attribute [reassoc (attr := simp)] tensorHom_comp_tensorHom parHom_comp_parHom
  pentagon₁ pentagon₂ pentagon₃ pentagon₄ pentagon₅ pentagon₆ pentagon₇ pentagon₈

section

variable {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]

/-- Tensoring on the left with an identity equals left whiskering for `⊗`. -/
@[simp]
theorem id_tensorHom (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : 𝟙 X ⊗ₘ f = X ◁ f := by
  simp [tensorHom_def]

/-- Tensoring on the right with an identity equals right whiskering for `⊗`. -/
@[simp]
theorem tensorHom_id {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : f ⊗ₘ 𝟙 Y = f ▷ Y := by
  simp [tensorHom_def]

/-- Par-tensoring on the left with an identity equals left whiskering for `⅋`. -/
@[simp]
theorem id_parHom (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) : 𝟙 X ⅋ₘ f = X ◁ₚ f := by
  simp [parHom_def]

/-- Par-tensoring on the right with an identity equals right whiskering for `⅋`. -/
@[simp]
theorem parHom_id {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : f ⅋ₘ 𝟙 Y = f ▷ₚ Y := by
  simp [parHom_def]

/-- Left whiskering for `⊗` preserves composition. -/
@[reassoc, simp]
theorem tensorWhiskerLeft_comp (X : C) {Y₁ Y₂ Y₃ : C} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g := by
  have h := tensorHom_comp_tensorHom (𝟙 X) f (𝟙 X) g
  simpa using h.symm

/-- Right whiskering for `⊗` preserves composition. -/
@[reassoc, simp]
theorem comp_tensorWhiskerRight {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) :
    (f ≫ g) ▷ Y = f ▷ Y ≫ g ▷ Y := by
  have h := tensorHom_comp_tensorHom f (𝟙 Y) g (𝟙 Y)
  simpa using h.symm

/-- Whisker exchange for `⊗`. -/
@[reassoc]
theorem tensorWhisker_exchange {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ▷ Y₁ ≫ X₂ ◁ g = X₁ ◁ g ≫ f ▷ Y₂ := by
  calc
    f ▷ Y₁ ≫ X₂ ◁ g = (f ⊗ₘ 𝟙 Y₁) ≫ (𝟙 X₂ ⊗ₘ g) := by simp [tensorHom_def]
    _ = (f ≫ 𝟙 X₂) ⊗ₘ (𝟙 Y₁ ≫ g) := tensorHom_comp_tensorHom _ _ _ _
    _ = (𝟙 X₁ ≫ f) ⊗ₘ (g ≫ 𝟙 Y₂) := by simp
    _ = (𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y₂) := (tensorHom_comp_tensorHom _ _ _ _).symm
    _ = X₁ ◁ g ≫ f ▷ Y₂ := by simp [tensorHom_def]

/-- Alternate form of `tensorHom` via `tensorWhiskerLeft` then `tensorWhiskerRight`. -/
@[reassoc]
theorem tensorHom_def' {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = X₁ ◁ g ≫ f ▷ Y₂ := by
  rw [tensorHom_def, tensorWhisker_exchange]

/-- Left whiskering for `⅋` preserves composition. -/
@[reassoc, simp]
theorem parWhiskerLeft_comp (X : C) {Y₁ Y₂ Y₃ : C} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    X ◁ₚ (f ≫ g) = X ◁ₚ f ≫ X ◁ₚ g := by
  have h := parHom_comp_parHom (𝟙 X) f (𝟙 X) g
  simpa using h.symm

/-- Right whiskering for `⅋` preserves composition. -/
@[reassoc, simp]
theorem comp_parWhiskerRight {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) :
    (f ≫ g) ▷ₚ Y = f ▷ₚ Y ≫ g ▷ₚ Y := by
  have h := parHom_comp_parHom f (𝟙 Y) g (𝟙 Y)
  simpa using h.symm

/-- Whisker exchange for `⅋`. -/
@[reassoc]
theorem parWhisker_exchange {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    f ▷ₚ Y₁ ≫ X₂ ◁ₚ g = X₁ ◁ₚ g ≫ f ▷ₚ Y₂ := by
  calc
    f ▷ₚ Y₁ ≫ X₂ ◁ₚ g = (f ⅋ₘ 𝟙 Y₁) ≫ (𝟙 X₂ ⅋ₘ g) := by simp [parHom_def]
    _ = (f ≫ 𝟙 X₂) ⅋ₘ (𝟙 Y₁ ≫ g) := parHom_comp_parHom _ _ _ _
    _ = (𝟙 X₁ ≫ f) ⅋ₘ (g ≫ 𝟙 Y₂) := by simp
    _ = (𝟙 X₁ ⅋ₘ g) ≫ (f ⅋ₘ 𝟙 Y₂) := (parHom_comp_parHom _ _ _ _).symm
    _ = X₁ ◁ₚ g ≫ f ▷ₚ Y₂ := by simp [parHom_def]

/-- Alternate form of `parHom` via `parWhiskerLeft` then `parWhiskerRight`. -/
@[reassoc]
theorem parHom_def' {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⅋ₘ g = X₁ ◁ₚ g ≫ f ▷ₚ Y₂ := by
  rw [parHom_def, parWhisker_exchange]

/-- Naturality of `tensorAssociator` in the first variable. -/
@[reassoc, simp]
theorem tensorAssociator_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ (αₗ_ X' Y Z) = (αₗ_ X Y Z) ≫ (f ▷ Y) ▷ Z := by
  simpa using tensorAssociator_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of `tensorAssociator` in the middle variable. -/
@[reassoc, simp]
theorem tensorAssociator_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    X ◁ (f ▷ Z) ≫ (αₗ_ X Y' Z) = (αₗ_ X Y Z) ≫ (X ◁ f) ▷ Z := by
  simpa using tensorAssociator_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of `tensorAssociator` in the third variable. -/
@[reassoc, simp]
theorem tensorAssociator_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    X ◁ (Y ◁ f) ≫ (αₗ_ X Y Z') = (αₗ_ X Y Z) ≫ (X ⊗ Y) ◁ f := by
  simpa using tensorAssociator_naturality (𝟙 X) (𝟙 Y) f

/-- Naturality of `parAssociator` in the first variable. -/
@[reassoc, simp]
theorem parAssociator_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ₚ (Y ⅋ Z) ≫ (αₚ_ X' Y Z) = (αₚ_ X Y Z) ≫ (f ▷ₚ Y) ▷ₚ Z := by
  simpa using parAssociator_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of `parAssociator` in the middle variable. -/
@[reassoc, simp]
theorem parAssociator_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    X ◁ₚ (f ▷ₚ Z) ≫ (αₚ_ X Y' Z) = (αₚ_ X Y Z) ≫ (X ◁ₚ f) ▷ₚ Z := by
  simpa using parAssociator_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of `parAssociator` in the third variable. -/
@[reassoc, simp]
theorem parAssociator_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    X ◁ₚ (Y ◁ₚ f) ≫ (αₚ_ X Y Z') = (αₚ_ X Y Z) ≫ (X ⅋ Y) ◁ₚ f := by
  simpa using parAssociator_naturality (𝟙 X) (𝟙 Y) f

/-- Naturality of `distLeft` in the first variable. -/
@[reassoc, simp]
theorem distLeft_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ (Y ⅋ Z) ≫ (δₗ_ X' Y Z) = (δₗ_ X Y Z) ≫ (f ▷ Y) ▷ₚ Z := by
  simpa using distLeft_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of `distLeft` in the middle variable. -/
@[reassoc, simp]
theorem distLeft_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    X ◁ (f ▷ₚ Z) ≫ (δₗ_ X Y' Z) = (δₗ_ X Y Z) ≫ (X ◁ f) ▷ₚ Z := by
  simpa using distLeft_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of `distLeft` in the third variable. -/
@[reassoc, simp]
theorem distLeft_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    X ◁ (Y ◁ₚ f) ≫ (δₗ_ X Y Z') = (δₗ_ X Y Z) ≫ (X ⊗ Y) ◁ₚ f := by
  simpa using distLeft_naturality (𝟙 X) (𝟙 Y) f

/-- Naturality of `distRight` in the first variable. -/
@[reassoc, simp]
theorem distRight_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    (f ▷ₚ Y) ▷ Z ≫ (δᵣ_ X' Y Z) = (δᵣ_ X Y Z) ≫ f ▷ₚ (Y ⊗ Z) := by
  simpa using distRight_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of `distRight` in the middle variable. -/
@[reassoc, simp]
theorem distRight_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (X ◁ₚ f) ▷ Z ≫ (δᵣ_ X Y' Z) = (δᵣ_ X Y Z) ≫ X ◁ₚ (f ▷ Z) := by
  simpa using distRight_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of `distRight` in the third variable. -/
@[reassoc, simp]
theorem distRight_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (X ⅋ Y) ◁ f ≫ (δᵣ_ X Y Z') = (δᵣ_ X Y Z) ≫ X ◁ₚ (Y ◁ f) := by
  simpa using distRight_naturality (𝟙 X) (𝟙 Y) f

/-- Underlying unitless lax monoidal structure for the first tensor product `⊗`. -/
@[instance_reducible]
def toTensorLaxMonoidal (C : Type u) [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C] :
    UnitlessLaxMonoidalCategory.{v} C where
  tensorObj := tensorObj
  whiskerLeft := tensorWhiskerLeft
  whiskerRight := tensorWhiskerRight
  tensorHom := tensorHom
  associator := tensorAssociator
  tensorHom_def := tensorHom_def
  id_tensorHom_id := id_tensorHom_id
  tensorHom_comp_tensorHom := tensorHom_comp_tensorHom
  whiskerLeft_id := tensorWhiskerLeft_id
  id_whiskerRight := id_tensorWhiskerRight
  associator_naturality := tensorAssociator_naturality
  pentagon := pentagon₁

/-- Underlying unitless lax monoidal structure for the second tensor product `⅋`. -/
@[instance_reducible]
def toParLaxMonoidal (C : Type u) [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C] :
    UnitlessLaxMonoidalCategory.{v} C where
  tensorObj := parObj
  whiskerLeft := parWhiskerLeft
  whiskerRight := parWhiskerRight
  tensorHom := parHom
  associator := parAssociator
  tensorHom_def := parHom_def
  id_tensorHom_id := id_parHom_id
  tensorHom_comp_tensorHom := parHom_comp_parHom
  whiskerLeft_id := parWhiskerLeft_id
  id_whiskerRight := id_parWhiskerRight
  associator_naturality := parAssociator_naturality
  pentagon := pentagon₈

end

end LaxLinearlyDistributiveCategory

/-- A **(unitless) linearly distributive (LD) category**: a lax LD category whose associators
`αₗ_` and `αₚ_` are invertible. -/
class LinearlyDistributiveCategory (C : Type u) [𝒞 : Category.{v} C] extends
    LaxLinearlyDistributiveCategory.{v} C where
  /-- Every component of `tensorAssociator` is an isomorphism. -/
  isIso_tensorAssociator : ∀ X Y Z : C, IsIso (tensorAssociator X Y Z) := by infer_instance
  /-- Every component of `parAssociator` is an isomorphism. -/
  isIso_parAssociator : ∀ X Y Z : C, IsIso (parAssociator X Y Z) := by infer_instance

attribute [instance] LinearlyDistributiveCategory.isIso_tensorAssociator
  LinearlyDistributiveCategory.isIso_parAssociator

namespace LinearlyDistributiveCategory

open LinearlyDistributive LaxLinearlyDistributiveCategory

section

variable {C : Type u} [Category.{v} C] [LinearlyDistributiveCategory.{v} C]

/-- Naturality of the inverse `⊗`-associator. -/
@[reassoc]
theorem tensorAssociator_inv_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ inv (αₗ_ Y₁ Y₂ Y₃) =
      inv (αₗ_ X₁ X₂ X₃) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, tensorAssociator_naturality]

/-- Naturality of the inverse `⊗`-associator in the first variable. -/
@[reassoc, simp]
theorem tensorAssociator_inv_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    (f ▷ Y) ▷ Z ≫ inv (αₗ_ X' Y Z) = inv (αₗ_ X Y Z) ≫ f ▷ (Y ⊗ Z) := by
  simpa using tensorAssociator_inv_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of the inverse `⊗`-associator in the middle variable. -/
@[reassoc, simp]
theorem tensorAssociator_inv_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (X ◁ f) ▷ Z ≫ inv (αₗ_ X Y' Z) = inv (αₗ_ X Y Z) ≫ X ◁ (f ▷ Z) := by
  simpa using tensorAssociator_inv_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of the inverse `⊗`-associator in the third variable. -/
@[reassoc, simp]
theorem tensorAssociator_inv_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (X ⊗ Y) ◁ f ≫ inv (αₗ_ X Y Z') = inv (αₗ_ X Y Z) ≫ X ◁ (Y ◁ f) := by
  simpa using tensorAssociator_inv_naturality (𝟙 X) (𝟙 Y) f

/-- Naturality of the inverse `⅋`-associator. -/
@[reassoc]
theorem parAssociator_inv_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⅋ₘ f₂) ⅋ₘ f₃) ≫ inv (αₚ_ Y₁ Y₂ Y₃) =
      inv (αₚ_ X₁ X₂ X₃) ≫ (f₁ ⅋ₘ (f₂ ⅋ₘ f₃)) := by
  rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, parAssociator_naturality]

/-- Naturality of the inverse `⅋`-associator in the first variable. -/
@[reassoc, simp]
theorem parAssociator_inv_naturality_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    (f ▷ₚ Y) ▷ₚ Z ≫ inv (αₚ_ X' Y Z) = inv (αₚ_ X Y Z) ≫ f ▷ₚ (Y ⅋ Z) := by
  simpa using parAssociator_inv_naturality f (𝟙 Y) (𝟙 Z)

/-- Naturality of the inverse `⅋`-associator in the middle variable. -/
@[reassoc, simp]
theorem parAssociator_inv_naturality_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (X ◁ₚ f) ▷ₚ Z ≫ inv (αₚ_ X Y' Z) = inv (αₚ_ X Y Z) ≫ X ◁ₚ (f ▷ₚ Z) := by
  simpa using parAssociator_inv_naturality (𝟙 X) f (𝟙 Z)

/-- Naturality of the inverse `⅋`-associator in the third variable. -/
@[reassoc, simp]
theorem parAssociator_inv_naturality_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (X ⅋ Y) ◁ₚ f ≫ inv (αₚ_ X Y Z') = inv (αₚ_ X Y Z) ≫ X ◁ₚ (Y ◁ₚ f) := by
  simpa using parAssociator_inv_naturality (𝟙 X) (𝟙 Y) f

end

end LinearlyDistributiveCategory

/-! ### 3. Frobenius and strict Frobenius linearly distributive functors -/

namespace Functor

open LinearlyDistributive LaxLinearlyDistributiveCategory

/-- A **Frobenius linearly distributive (LD) functor** `F : C ⥤ D` between lax LD categories
carries natural transformations `μ : F X ⊗ F Y ⟶ F (X ⊗ Y)` and
`Δ : F (X ⅋ Y) ⟶ F X ⅋ F Y` satisfying the four hexagon axioms `(H1)`–`(H4)`. -/
@[ext]
class FrobeniusLD {C : Type u₁} [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D]
    (F : C ⥤ D) where
  /-- Lax tensorator `μ : F X ⊗ F Y ⟶ F (X ⊗ Y)`. -/
  μ (F) (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)
  /-- Oplax par-comultiplicator `Δ : F (X ⅋ Y) ⟶ F X ⅋ F Y`. -/
  Δ (F) (X Y : C) : F.obj (X ⅋ Y) ⟶ F.obj X ⅋ F.obj Y
  /-- Naturality of `μ` in the left argument. -/
  μ_natural_left (F) {X Y : C} (f : X ⟶ Y) (Z : C) :
      F.map f ▷ F.obj Z ≫ μ Y Z = μ X Z ≫ F.map (f ▷ Z) := by
    cat_disch
  /-- Naturality of `μ` in the right argument. -/
  μ_natural_right (F) (X : C) {Y Z : C} (f : Y ⟶ Z) :
      F.obj X ◁ F.map f ≫ μ X Z = μ X Y ≫ F.map (X ◁ f) := by
    cat_disch
  /-- Naturality of `Δ` in the left argument. -/
  Δ_natural_left (F) {X Y : C} (f : X ⟶ Y) (Z : C) :
      F.map (f ▷ₚ Z) ≫ Δ Y Z = Δ X Z ≫ F.map f ▷ₚ F.obj Z := by
    cat_disch
  /-- Naturality of `Δ` in the right argument. -/
  Δ_natural_right (F) (X : C) {Y Z : C} (f : Y ⟶ Z) :
      F.map (X ◁ₚ f) ≫ Δ X Z = Δ X Y ≫ F.obj X ◁ₚ F.map f := by
    cat_disch
  /-- Hexagon axiom `(H1)` for `μ` and `tensorAssociator`. -/
  hexagon₁ (F) (A B C' : C) :
      (αₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫ μ A B ▷ F.obj C' ≫ μ (A ⊗ B) C' =
        F.obj A ◁ μ B C' ≫ μ A (B ⊗ C') ≫ F.map (αₗ_ A B C') := by
    cat_disch
  /-- Hexagon axiom `(H2)` for `μ`, `Δ`, and `distLeft`. -/
  hexagon₂ (F) (A B C' : C) :
      F.obj A ◁ Δ B C' ≫ (δₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫ μ A B ▷ₚ F.obj C' =
        μ A (B ⅋ C') ≫ F.map (δₗ_ A B C') ≫ Δ (A ⊗ B) C' := by
    cat_disch
  /-- Hexagon axiom `(H3)` for `μ`, `Δ`, and `distRight`. -/
  hexagon₃ (F) (A B C' : C) :
      Δ A B ▷ F.obj C' ≫ (δᵣ_ (F.obj A) (F.obj B) (F.obj C')) ≫ F.obj A ◁ₚ μ B C' =
        μ (A ⅋ B) C' ≫ F.map (δᵣ_ A B C') ≫ Δ A (B ⊗ C') := by
    cat_disch
  /-- Hexagon axiom `(H4)` for `Δ` and `parAssociator`. -/
  hexagon₄ (F) (A B C' : C) :
      Δ A (B ⅋ C') ≫ F.obj A ◁ₚ Δ B C' ≫ (αₚ_ (F.obj A) (F.obj B) (F.obj C')) =
        F.map (αₚ_ A B C') ≫ Δ (A ⅋ B) C' ≫ Δ A B ▷ₚ F.obj C' := by
    cat_disch

namespace FrobeniusLD

attribute [reassoc, simp] μ_natural_left μ_natural_right Δ_natural_left Δ_natural_right
  hexagon₁ hexagon₂ hexagon₃ hexagon₄

section

variable {C : Type u₁} [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [LaxLinearlyDistributiveCategory.{v₃} E]

/-- Two-variable naturality of `μ`. -/
@[reassoc]
theorem μ_natural (F : C ⥤ D) [F.FrobeniusLD] {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (F.map f ⊗ₘ F.map g) ≫ μ F Y₁ Y₂ = μ F X₁ X₂ ≫ F.map (f ⊗ₘ g) := by
  simp [tensorHom_def, μ_natural_left_assoc]

/-- Two-variable naturality of `Δ`. -/
@[reassoc]
theorem Δ_natural (F : C ⥤ D) [F.FrobeniusLD] {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⅋ₘ g) ≫ Δ F Y₁ Y₂ = Δ F X₁ X₂ ≫ (F.map f ⅋ₘ F.map g) := by
  simp [parHom_def, Δ_natural_left_assoc]

/-- The identity functor on a lax LD category is Frobenius LD. -/
instance instId (C : Type u₁) [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C] :
    (𝟭 C).FrobeniusLD where
  μ _ _ := 𝟙 _
  Δ _ _ := 𝟙 _

@[simp]
theorem id_μ (X Y : C) : μ (𝟭 C) X Y = 𝟙 (X ⊗ Y) := rfl

@[simp]
theorem id_Δ (X Y : C) : Δ (𝟭 C) X Y = 𝟙 (X ⅋ Y) := rfl

/-- Composition of Frobenius LD functors is Frobenius LD. -/
instance instComp (F : C ⥤ D) (G : D ⥤ E) [F.FrobeniusLD] [G.FrobeniusLD] :
    (F ⋙ G).FrobeniusLD where
  μ X Y := μ G (F.obj X) (F.obj Y) ≫ G.map (μ F X Y)
  Δ X Y := G.map (Δ F X Y) ≫ Δ G (F.obj X) (F.obj Y)
  μ_natural_left f Z := by
    dsimp
    rw [μ_natural_left_assoc, ← G.map_comp, μ_natural_left, G.map_comp, assoc]
  μ_natural_right X {_ _} f := by
    dsimp
    rw [μ_natural_right_assoc, ← G.map_comp, μ_natural_right, G.map_comp, assoc]
  Δ_natural_left f Z := by
    dsimp
    rw [← G.map_comp_assoc, Δ_natural_left, G.map_comp_assoc, Δ_natural_left, assoc]
  Δ_natural_right X {_ _} f := by
    dsimp
    rw [← G.map_comp_assoc, Δ_natural_right, G.map_comp_assoc, Δ_natural_right, assoc]
  hexagon₁ A B C' := by
    simp only [comp_obj, comp_map, assoc, tensorWhiskerLeft_comp, comp_tensorWhiskerRight]
    have h₁ := hexagon₁ G (F.obj A) (F.obj B) (F.obj C')
    calc
      (αₗ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C'))) ≫
          μ G (F.obj A) (F.obj B) ▷ G.obj (F.obj C') ≫
          G.map (μ F A B) ▷ G.obj (F.obj C') ≫ μ G (F.obj (A ⊗ B)) (F.obj C') ≫
          G.map (μ F (A ⊗ B) C')
        = (αₗ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C'))) ≫
            μ G (F.obj A) (F.obj B) ▷ G.obj (F.obj C') ≫
            μ G (F.obj A ⊗ F.obj B) (F.obj C') ≫
            G.map (μ F A B ▷ F.obj C' ≫ μ F (A ⊗ B) C') := by
          simp only [μ_natural_left_assoc, G.map_comp]
      _ = G.obj (F.obj A) ◁ μ G (F.obj B) (F.obj C') ≫
            μ G (F.obj A) (F.obj B ⊗ F.obj C') ≫
            G.map (αₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫
            G.map (μ F A B ▷ F.obj C' ≫ μ F (A ⊗ B) C') := by
          rw [reassoc_of% h₁]
      _ = G.obj (F.obj A) ◁ μ G (F.obj B) (F.obj C') ≫
            μ G (F.obj A) (F.obj B ⊗ F.obj C') ≫
            G.map (F.obj A ◁ μ F B C' ≫ μ F A (B ⊗ C') ≫ F.map (αₗ_ A B C')) := by
          rw [← G.map_comp, hexagon₁ F A B C']
      _ = G.obj (F.obj A) ◁ μ G (F.obj B) (F.obj C') ≫ G.obj (F.obj A) ◁ G.map (μ F B C') ≫
            μ G (F.obj A) (F.obj (B ⊗ C')) ≫ G.map (μ F A (B ⊗ C')) ≫
            G.map (F.map (αₗ_ A B C')) := by
          simp only [G.map_comp, μ_natural_right_assoc]
  hexagon₂ A B C' := by
    simp only [comp_obj, comp_map, assoc, tensorWhiskerLeft_comp, comp_parWhiskerRight]
    calc
      G.obj (F.obj A) ◁ G.map (Δ F B C') ≫ G.obj (F.obj A) ◁ Δ G (F.obj B) (F.obj C') ≫
          (δₗ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C'))) ≫
          μ G (F.obj A) (F.obj B) ▷ₚ G.obj (F.obj C') ≫
          G.map (μ F A B) ▷ₚ G.obj (F.obj C')
        = G.obj (F.obj A) ◁ G.map (Δ F B C') ≫
            (μ G (F.obj A) (F.obj B ⅋ F.obj C') ≫
            G.map (δₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫ Δ G (F.obj A ⊗ F.obj B) (F.obj C')) ≫
            G.map (μ F A B) ▷ₚ G.obj (F.obj C') := by
          simp only [assoc]; rw [hexagon₂_assoc G (F.obj A) (F.obj B) (F.obj C')]
      _ = μ G (F.obj A) (F.obj (B ⅋ C')) ≫
            G.map (F.obj A ◁ Δ F B C' ≫ (δₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫
              μ F A B ▷ₚ F.obj C') ≫ Δ G (F.obj (A ⊗ B)) (F.obj C') := by
          simp only [μ_natural_right_assoc, G.map_comp, assoc, ← Δ_natural_left]
      _ = μ G (F.obj A) (F.obj (B ⅋ C')) ≫
            G.map (μ F A (B ⅋ C') ≫ F.map (δₗ_ A B C') ≫ Δ F (A ⊗ B) C') ≫
            Δ G (F.obj (A ⊗ B)) (F.obj C') := by
          rw [hexagon₂ F A B C']
      _ = μ G (F.obj A) (F.obj (B ⅋ C')) ≫ G.map (μ F A (B ⅋ C')) ≫
            G.map (F.map (δₗ_ A B C')) ≫ G.map (Δ F (A ⊗ B) C') ≫
            Δ G (F.obj (A ⊗ B)) (F.obj C') := by
          simp only [G.map_comp, assoc]
  hexagon₃ A B C' := by
    simp only [comp_obj, comp_map, assoc, comp_tensorWhiskerRight, parWhiskerLeft_comp]
    calc
      G.map (Δ F A B) ▷ G.obj (F.obj C') ≫ Δ G (F.obj A) (F.obj B) ▷ G.obj (F.obj C') ≫
          (δᵣ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C'))) ≫
          G.obj (F.obj A) ◁ₚ μ G (F.obj B) (F.obj C') ≫
          G.obj (F.obj A) ◁ₚ G.map (μ F B C')
        = G.map (Δ F A B) ▷ G.obj (F.obj C') ≫
            (μ G (F.obj A ⅋ F.obj B) (F.obj C') ≫
            G.map (δᵣ_ (F.obj A) (F.obj B) (F.obj C')) ≫ Δ G (F.obj A) (F.obj B ⊗ F.obj C')) ≫
            G.obj (F.obj A) ◁ₚ G.map (μ F B C') := by
          simp only [assoc]; rw [hexagon₃_assoc G (F.obj A) (F.obj B) (F.obj C')]
      _ = μ G (F.obj (A ⅋ B)) (F.obj C') ≫
            G.map (Δ F A B ▷ F.obj C' ≫ (δᵣ_ (F.obj A) (F.obj B) (F.obj C')) ≫
              F.obj A ◁ₚ μ F B C') ≫ Δ G (F.obj A) (F.obj (B ⊗ C')) := by
          simp only [μ_natural_left_assoc, G.map_comp, assoc, ← Δ_natural_right]
      _ = μ G (F.obj (A ⅋ B)) (F.obj C') ≫
            G.map (μ F (A ⅋ B) C' ≫ F.map (δᵣ_ A B C') ≫ Δ F A (B ⊗ C')) ≫
            Δ G (F.obj A) (F.obj (B ⊗ C')) := by
          rw [hexagon₃ F A B C']
      _ = μ G (F.obj (A ⅋ B)) (F.obj C') ≫ G.map (μ F (A ⅋ B) C') ≫
            G.map (F.map (δᵣ_ A B C')) ≫ G.map (Δ F A (B ⊗ C')) ≫
            Δ G (F.obj A) (F.obj (B ⊗ C')) := by
          simp only [G.map_comp, assoc]
  hexagon₄ A B C' := by
    simp only [comp_obj, comp_map, assoc, parWhiskerLeft_comp, comp_parWhiskerRight]
    calc
      G.map (Δ F A (B ⅋ C')) ≫ Δ G (F.obj A) (F.obj (B ⅋ C')) ≫
          G.obj (F.obj A) ◁ₚ G.map (Δ F B C') ≫ G.obj (F.obj A) ◁ₚ Δ G (F.obj B) (F.obj C') ≫
          (αₚ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C')))
        = G.map (Δ F A (B ⅋ C')) ≫ G.map (F.obj A ◁ₚ Δ F B C') ≫
            Δ G (F.obj A) (F.obj B ⅋ F.obj C') ≫
            G.obj (F.obj A) ◁ₚ Δ G (F.obj B) (F.obj C') ≫
            (αₚ_ (G.obj (F.obj A)) (G.obj (F.obj B)) (G.obj (F.obj C'))) := by
          rw [Δ_natural_right_assoc]
      _ = G.map (Δ F A (B ⅋ C')) ≫ G.map (F.obj A ◁ₚ Δ F B C') ≫
            G.map (αₚ_ (F.obj A) (F.obj B) (F.obj C')) ≫
            Δ G (F.obj A ⅋ F.obj B) (F.obj C') ≫ Δ G (F.obj A) (F.obj B) ▷ₚ G.obj (F.obj C') := by
          rw [hexagon₄ G (F.obj A) (F.obj B) (F.obj C')]
      _ = G.map (F.map (αₚ_ A B C') ≫ Δ F (A ⅋ B) C' ≫ Δ F A B ▷ₚ F.obj C') ≫
            Δ G (F.obj A ⅋ F.obj B) (F.obj C') ≫ Δ G (F.obj A) (F.obj B) ▷ₚ G.obj (F.obj C') := by
          rw [← G.map_comp_assoc, ← G.map_comp_assoc, assoc, hexagon₄ F A B C']
      _ = G.map (F.map (αₚ_ A B C')) ≫ G.map (Δ F (A ⅋ B) C') ≫
            Δ G (F.obj (A ⅋ B)) (F.obj C') ≫ G.map (Δ F A B) ▷ₚ G.obj (F.obj C') ≫
            Δ G (F.obj A) (F.obj B) ▷ₚ G.obj (F.obj C') := by
          simp only [G.map_comp, assoc, Δ_natural_left_assoc]

@[simp]
theorem comp_μ (F : C ⥤ D) (G : D ⥤ E) [F.FrobeniusLD] [G.FrobeniusLD] (X Y : C) :
    μ (F ⋙ G) X Y = μ G (F.obj X) (F.obj Y) ≫ G.map (μ F X Y) := rfl

@[simp]
theorem comp_Δ (F : C ⥤ D) (G : D ⥤ E) [F.FrobeniusLD] [G.FrobeniusLD] (X Y : C) :
    Δ (F ⋙ G) X Y = G.map (Δ F X Y) ≫ Δ G (F.obj X) (F.obj Y) := rfl

end

end FrobeniusLD

/-- A Frobenius LD functor `F` is **strict** if it preserves `⊗` and `⅋` strictly on objects and
its coherence morphisms `μ` and `Δ` are identities (up to `eqToHom`). -/
class IsStrictFrobeniusLD {C : Type u₁} [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D]
    (F : C ⥤ D) [F.FrobeniusLD] : Prop where
  /-- Strict preservation of `⊗` on objects. -/
  obj_tensor (F) (X Y : C) : F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- Strict preservation of `⅋` on objects. -/
  obj_par (F) (X Y : C) : F.obj (X ⅋ Y) = F.obj X ⅋ F.obj Y
  /-- `μ` is the identity morphism up to `eqToHom`. -/
  μ_eq (F) (X Y : C) : FrobeniusLD.μ F X Y = eqToHom (obj_tensor X Y).symm
  /-- `Δ` is the identity morphism up to `eqToHom`. -/
  Δ_eq (F) (X Y : C) : FrobeniusLD.Δ F X Y = eqToHom (obj_par X Y)

namespace IsStrictFrobeniusLD

section

variable {C : Type u₁} [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [LaxLinearlyDistributiveCategory.{v₃} E]

instance instId (C : Type u₁) [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C] :
    IsStrictFrobeniusLD (𝟭 C) where
  obj_tensor _ _ := rfl
  obj_par _ _ := rfl
  μ_eq _ _ := rfl
  Δ_eq _ _ := rfl

instance instComp (F : C ⥤ D) (G : D ⥤ E) [F.FrobeniusLD] [G.FrobeniusLD]
    [IsStrictFrobeniusLD F] [IsStrictFrobeniusLD G] : IsStrictFrobeniusLD (F ⋙ G) where
  obj_tensor X Y := by simp [obj_tensor]
  obj_par X Y := by simp [obj_par]
  μ_eq X Y := by
    simp only [FrobeniusLD.comp_μ, μ_eq, eqToHom_map]
    exact eqToHom_trans _ _
  Δ_eq X Y := by
    simp only [FrobeniusLD.comp_Δ, Δ_eq, eqToHom_map]
    exact eqToHom_trans _ _

private theorem tensorWhiskerLeft_eqToHom {C' : Type u} [Category.{v} C']
    [LaxLinearlyDistributiveCategory.{v} C'] (X : C') {Y₁ Y₂ : C'} (h : Y₁ = Y₂) :
    X ◁ eqToHom h = eqToHom (congrArg (fun Y ↦ X ⊗ Y) h) := by
  subst h; simp

private theorem tensorWhiskerRight_eqToHom {C' : Type u} [Category.{v} C']
    [LaxLinearlyDistributiveCategory.{v} C'] {X₁ X₂ : C'} (h : X₁ = X₂) (Y : C') :
    eqToHom h ▷ Y = eqToHom (congrArg (fun X ↦ X ⊗ Y) h) := by
  subst h; simp

private theorem parWhiskerLeft_eqToHom {C' : Type u} [Category.{v} C']
    [LaxLinearlyDistributiveCategory.{v} C'] (X : C') {Y₁ Y₂ : C'} (h : Y₁ = Y₂) :
    X ◁ₚ eqToHom h = eqToHom (congrArg (fun Y ↦ X ⅋ Y) h) := by
  subst h; simp

private theorem parWhiskerRight_eqToHom {C' : Type u} [Category.{v} C']
    [LaxLinearlyDistributiveCategory.{v} C'] {X₁ X₂ : C'} (h : X₁ = X₂) (Y : C') :
    eqToHom h ▷ₚ Y = eqToHom (congrArg (fun X ↦ X ⅋ Y) h) := by
  subst h; simp

variable (F : C ⥤ D) [F.FrobeniusLD] [IsStrictFrobeniusLD F]

/-- Strict Frobenius LD functors preserve `tensorAssociator` strictly up to `eqToHom`. -/
theorem map_tensorAssociator (A B C' : C) :
    F.map (αₗ_ A B C') =
      eqToHom (by rw [obj_tensor, obj_tensor]) ≫
        (αₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫
        eqToHom (by rw [obj_tensor, obj_tensor]) := by
  have h := FrobeniusLD.hexagon₁ F A B C'
  rw [μ_eq, μ_eq, μ_eq, μ_eq, tensorWhiskerLeft_eqToHom, tensorWhiskerRight_eqToHom,
    eqToHom_trans, eqToHom_trans_assoc] at h
  have h' := h.symm
  rw [eqToHom_comp_iff] at h'
  exact h'

/-- Strict Frobenius LD functors preserve `parAssociator` strictly up to `eqToHom`. -/
theorem map_parAssociator (A B C' : C) :
    F.map (αₚ_ A B C') =
      eqToHom (by rw [obj_par, obj_par]) ≫
        (αₚ_ (F.obj A) (F.obj B) (F.obj C')) ≫
        eqToHom (by rw [obj_par, obj_par]) := by
  have h := FrobeniusLD.hexagon₄ F A B C'
  rw [Δ_eq, Δ_eq, Δ_eq, Δ_eq, parWhiskerLeft_eqToHom, parWhiskerRight_eqToHom,
    eqToHom_trans_assoc, eqToHom_trans] at h
  have h' := h.symm
  rw [comp_eqToHom_iff, assoc] at h'
  exact h'

/-- Strict Frobenius LD functors preserve `distLeft` strictly up to `eqToHom`. -/
theorem map_distLeft (A B C' : C) :
    F.map (δₗ_ A B C') =
      eqToHom (by rw [obj_tensor, obj_par]) ≫
        (δₗ_ (F.obj A) (F.obj B) (F.obj C')) ≫
        eqToHom (by rw [obj_par, obj_tensor]) := by
  have h := FrobeniusLD.hexagon₂ F A B C'
  rw [μ_eq, μ_eq, Δ_eq, Δ_eq, tensorWhiskerLeft_eqToHom, parWhiskerRight_eqToHom] at h
  have h' := h.symm
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h'
  simpa only [assoc, eqToHom_trans, eqToHom_trans_assoc] using h'

/-- Strict Frobenius LD functors preserve `distRight` strictly up to `eqToHom`. -/
theorem map_distRight (A B C' : C) :
    F.map (δᵣ_ A B C') =
      eqToHom (by rw [obj_tensor, obj_par]) ≫
        (δᵣ_ (F.obj A) (F.obj B) (F.obj C')) ≫
        eqToHom (by rw [obj_par, obj_tensor]) := by
  have h := FrobeniusLD.hexagon₃ F A B C'
  rw [μ_eq, μ_eq, Δ_eq, Δ_eq, tensorWhiskerRight_eqToHom, parWhiskerLeft_eqToHom] at h
  have h' := h.symm
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h'
  simpa only [assoc, eqToHom_trans, eqToHom_trans_assoc] using h'

/-- Strict Frobenius LD functors preserve `tensorHom` strictly up to `eqToHom`. -/
theorem map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⊗ₘ g) =
      eqToHom (obj_tensor F X₁ X₂) ≫ (F.map f ⊗ₘ F.map g) ≫
        eqToHom (obj_tensor F Y₁ Y₂).symm := by
  have h := FrobeniusLD.μ_natural F f g
  rw [μ_eq, μ_eq] at h
  have h' := h.symm
  rw [eqToHom_comp_iff] at h'
  exact h'

/-- Strict Frobenius LD functors preserve `parHom` strictly up to `eqToHom`. -/
theorem map_parHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map (f ⅋ₘ g) =
      eqToHom (obj_par F X₁ X₂) ≫ (F.map f ⅋ₘ F.map g) ≫
        eqToHom (obj_par F Y₁ Y₂).symm := by
  have h := FrobeniusLD.Δ_natural F f g
  rw [Δ_eq, Δ_eq] at h
  rw [comp_eqToHom_iff, assoc] at h
  exact h

end

end IsStrictFrobeniusLD

end Functor

open LinearlyDistributive in
/-- Bundled **strict Frobenius LD functor** between lax LD categories, convenient as morphisms in
categories of small LD categories and Frobenius LD functors. -/
structure StrictFrobeniusLDFunctor
    (C : Type u₁) [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D] where
  /-- Underlying functor. -/
  toFunctor : C ⥤ D
  /-- Underlying Frobenius LD structure. -/
  frobeniusLD : toFunctor.FrobeniusLD
  /-- Strictness witness. -/
  isStrict : Functor.IsStrictFrobeniusLD toFunctor

namespace StrictFrobeniusLDFunctor

attribute [instance] frobeniusLD isStrict

section

variable {C : Type u₁} [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] [LaxLinearlyDistributiveCategory.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [LaxLinearlyDistributiveCategory.{v₃} E]

/-- Extensionality for `StrictFrobeniusLDFunctor`: determined entirely by the underlying functor,
since `μ` and `Δ` are forced to be `eqToHom`. -/
theorem ext {F G : StrictFrobeniusLDFunctor C D} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F with
  | mk F fF sF =>
    cases G with
    | mk G fG sG =>
      dsimp at h
      subst h
      have hμ : fF.μ = fG.μ := by
        funext X Y
        exact (sF.μ_eq X Y).trans (sG.μ_eq X Y).symm
      have hΔ : fF.Δ = fG.Δ := by
        funext X Y
        exact (sF.Δ_eq X Y).trans (sG.Δ_eq X Y).symm
      have hf : fF = fG := by
        cases fF; cases fG
        congr 1
      subst hf
      rfl

/-- Identity strict Frobenius LD functor. -/
def id (C : Type u₁) [Category.{v₁} C] [LaxLinearlyDistributiveCategory.{v₁} C] :
    StrictFrobeniusLDFunctor C C where
  toFunctor := 𝟭 C
  frobeniusLD := inferInstance
  isStrict := inferInstance

/-- Composition of strict Frobenius LD functors. -/
def comp (F : StrictFrobeniusLDFunctor C D) (G : StrictFrobeniusLDFunctor D E) :
    StrictFrobeniusLDFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  frobeniusLD := inferInstance
  isStrict := inferInstance

end

end StrictFrobeniusLDFunctor

/-! ### 4. Unitless LD Frobenius algebras -/

open LinearlyDistributive in
/-- A **unitless LD Frobenius algebra** in a lax LD category `C` is an object `obj : C` equipped
with multiplication `mul : obj ⊗ obj ⟶ obj` and comultiplication `comul : obj ⟶ obj ⅋ obj`
satisfying the four Frobenius axioms `(H1)`–`(H4)` specialized from `Discrete PUnit ⥤ C`. -/
structure UnitlessLDFrobeniusAlgebra
    (C : Type u) [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C] where
  /-- The underlying object. -/
  obj : C
  /-- Multiplication `A ⊗ A ⟶ A`. -/
  mul : obj ⊗ obj ⟶ obj
  /-- Comultiplication `A ⟶ A ⅋ A`. -/
  comul : obj ⟶ obj ⅋ obj
  /-- Associativity of multiplication with respect to `αₗ_`. -/
  mul_assoc : (αₗ_ obj obj obj) ≫ mul ▷ obj ≫ mul = obj ◁ mul ≫ mul := by cat_disch
  /-- Left Frobenius compatibility with `δₗ_`. -/
  frobenius_left : obj ◁ comul ≫ (δₗ_ obj obj obj) ≫ mul ▷ₚ obj = mul ≫ comul := by
    cat_disch
  /-- Right Frobenius compatibility with `δᵣ_`. -/
  frobenius_right : comul ▷ obj ≫ (δᵣ_ obj obj obj) ≫ obj ◁ₚ mul = mul ≫ comul := by
    cat_disch
  /-- Coassociativity of comultiplication with respect to `αₚ_`. -/
  comul_coassoc : comul ≫ obj ◁ₚ comul ≫ (αₚ_ obj obj obj) = comul ≫ comul ▷ₚ obj := by
    cat_disch

namespace UnitlessLDFrobeniusAlgebra

open LinearlyDistributive

attribute [reassoc, simp] mul_assoc frobenius_left frobenius_right comul_coassoc

end UnitlessLDFrobeniusAlgebra

/-! ### 5. Discrete additive-semigroup models and unitless LD Frobenius functor bridge -/

namespace Discrete

open LinearlyDistributive

/-- Every `AddSemigroup M` makes `Discrete M` into a linearly distributive category with both
`⊗` and `⅋` given by addition `X.as + Y.as`. -/
@[instance_reducible]
def instLinearlyDistributiveOfAddSemigroup (M : Type u) [AddSemigroup M] :
    LinearlyDistributiveCategory.{u} (Discrete M) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  tensorWhiskerLeft X {_ _} f := eqToHom (by rw [Discrete.eq_of_hom f])
  tensorWhiskerRight {_ _} f Y := eqToHom (by rw [Discrete.eq_of_hom f])
  tensorHom {_ _ _ _} f g := eqToHom (by rw [Discrete.eq_of_hom f, Discrete.eq_of_hom g])
  parObj X Y := ⟨X.as + Y.as⟩
  parWhiskerLeft X {_ _} f := eqToHom (by rw [Discrete.eq_of_hom f])
  parWhiskerRight {_ _} f Y := eqToHom (by rw [Discrete.eq_of_hom f])
  parHom {_ _ _ _} f g := eqToHom (by rw [Discrete.eq_of_hom f, Discrete.eq_of_hom g])
  tensorAssociator X Y Z := eqToHom (congrArg Discrete.mk (add_assoc X.as Y.as Z.as).symm)
  parAssociator X Y Z := eqToHom (congrArg Discrete.mk (add_assoc X.as Y.as Z.as).symm)
  distLeft X Y Z := eqToHom (congrArg Discrete.mk (add_assoc X.as Y.as Z.as).symm)
  distRight X Y Z := eqToHom (congrArg Discrete.mk (add_assoc X.as Y.as Z.as))
  isIso_tensorAssociator _ _ _ := inferInstance
  isIso_parAssociator _ _ _ := inferInstance

/-- The discrete category `Discrete PUnit` carries the unique LD structure from `AddSemigroup`. -/
scoped instance instLDDiscretePUnit : LinearlyDistributiveCategory.{0} (Discrete PUnit) :=
  instLinearlyDistributiveOfAddSemigroup PUnit

/-- `Discrete ℕ+` is a linearly distributive category under addition (used for rank functions). -/
scoped instance instLDDiscretePNat : LinearlyDistributiveCategory.{0} (Discrete ℕ+) :=
  instLinearlyDistributiveOfAddSemigroup ℕ+

end Discrete

namespace UnitlessLDFrobeniusAlgebra

open LinearlyDistributive

section

attribute [local instance] Discrete.instLDDiscretePUnit

/-- A unitless LD Frobenius algebra in `C` defines a Frobenius LD functor from `Discrete PUnit`
to `C`. -/
def toFunctor {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]
    (A : UnitlessLDFrobeniusAlgebra C) : Discrete PUnit ⥤ C :=
  Functor.fromPUnit A.obj

@[simp]
theorem toFunctor_obj {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]
    (A : UnitlessLDFrobeniusAlgebra C) (X : Discrete PUnit) :
    A.toFunctor.obj X = A.obj := rfl

@[simp]
theorem toFunctor_map {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]
    (A : UnitlessLDFrobeniusAlgebra C) {X Y : Discrete PUnit} (f : X ⟶ Y) :
    A.toFunctor.map f = 𝟙 A.obj := rfl

/-- The Frobenius LD functor instance associated to a unitless LD Frobenius algebra. -/
instance instFrobeniusLDToFunctor {C : Type u} [Category.{v} C]
    [LaxLinearlyDistributiveCategory.{v} C] (A : UnitlessLDFrobeniusAlgebra C) :
    A.toFunctor.FrobeniusLD where
  μ _ _ := A.mul
  Δ _ _ := A.comul
  μ_natural_left {X Y} f Z := by
    obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y; obtain ⟨⟨⟩⟩ := Z
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf; simp
  μ_natural_right X {Y Z} f := by
    obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y; obtain ⟨⟨⟩⟩ := Z
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf; simp
  Δ_natural_left {X Y} f Z := by
    obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y; obtain ⟨⟨⟩⟩ := Z
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf; simp
  Δ_natural_right X {Y Z} f := by
    obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y; obtain ⟨⟨⟩⟩ := Z
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf; simp
  hexagon₁ _ _ _ := by simp [toFunctor]
  hexagon₂ _ _ _ := by simp [toFunctor]
  hexagon₃ _ _ _ := by simp [toFunctor]
  hexagon₄ _ _ _ := by simp [toFunctor]

@[simp]
theorem toFunctor_μ {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]
    (A : UnitlessLDFrobeniusAlgebra C) (X Y : Discrete PUnit) :
    Functor.FrobeniusLD.μ A.toFunctor X Y = A.mul := rfl

@[simp]
theorem toFunctor_Δ {C : Type u} [Category.{v} C] [LaxLinearlyDistributiveCategory.{v} C]
    (A : UnitlessLDFrobeniusAlgebra C) (X Y : Discrete PUnit) :
    Functor.FrobeniusLD.Δ A.toFunctor X Y = A.comul := rfl

end

/-- Non-vacuity witness: `Discrete ℕ+` is a nontrivial unitless LD category under addition, and
`Discrete ℕ` at `⟨0⟩` supports a canonical unitless LD Frobenius algebra. -/
theorem discrete_nat_witness :
    let _ := Discrete.instLinearlyDistributiveOfAddSemigroup ℕ
    (Nonempty (UnitlessLDFrobeniusAlgebra (Discrete ℕ))) ∧
      (Discrete.instLDDiscretePNat.tensorObj ⟨1⟩ ⟨2⟩ = ⟨3⟩) :=
  let _ := Discrete.instLinearlyDistributiveOfAddSemigroup ℕ
  ⟨⟨{ obj := ⟨0⟩
      mul := eqToHom rfl
      comul := eqToHom rfl }⟩, rfl⟩

end UnitlessLDFrobeniusAlgebra

end CategoryTheory
