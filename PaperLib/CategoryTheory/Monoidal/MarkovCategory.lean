module

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Markov Categories on Cartesian and Affine Commutative Kleisli Categories

This module builds on Mathlib's `CategoryTheory.CopyDiscardCategory`,
`CategoryTheory.MarkovCategory`, and `CategoryTheory.Deterministic` to construct Cartesian and
Kleisli Markov categories following Tobias Fritz, *A synthetic approach to Markov kernels,
conditional independence and theorems on sufficient statistics*, Adv. Math. 370 (2020),
Sections 2–4:

- `CategoryTheory.MarkovCategory.ofCartesian` and
  `CategoryTheory.MarkovCategory.isDeterministic_ofCartesian`: braided Cartesian monoidal
  categories as Markov categories via `CartesianCopyDiscard.ofCartesianMonoidalCategory`, in
  which every morphism is deterministic.
- `CategoryTheory.Monad.IsAffine`: affine monads (`IsIso (T.η.app (𝟙_ C))`) on monoidal and
  semicartesian monoidal categories, characterized by terminality of `T.obj (𝟙_ C)`.
- `CategoryTheory.Monad.RightStrength.dstLeft_mul`, `CategoryTheory.Kleisli.monoidalCategory`,
  `CategoryTheory.Kleisli.symmetricCategory`,
  `CategoryTheory.Kleisli.Adjunction.toKleisliMonoidal`, and
  `CategoryTheory.Kleisli.Adjunction.toKleisliBraided`: Kock's symmetric monoidal structure on
  `Kleisli T` for a commutative strong monad `(T, τ)` and strict symmetric monoidality of
  `Kleisli.Adjunction.toKleisli T`.
- `CategoryTheory.CopyDiscardCategory.ofKleisli`, `CategoryTheory.MarkovCategory.ofKleisli`, and
  `CategoryTheory.MarkovCategory.deterministic_toKleisli_map`: copy-discard and Markov category
  structures on `Kleisli T` when `(T, τ)` is an affine commutative strong monad over a Markov
  category `C`, preserving deterministic morphisms along `Kleisli.Adjunction.toKleisli T`.
- `CategoryTheory.NonemptySet`, `CategoryTheory.Monad.nonemptySetMonad`,
  `CategoryTheory.MarkovCategory.nonemptySetKleisli`, and
  `CategoryTheory.MarkovCategory.not_deterministic_nonemptySetFairCoin`: universe-polymorphic
  non-Cartesian Markov category witness on `Type u` via nonempty subsets, separated by
  `{true, false}`.

## Main declarations

- `CategoryTheory.MarkovCategory.ofCartesian`,
  `CategoryTheory.MarkovCategory.isDeterministic_ofCartesian`.
- `CategoryTheory.Monad.IsAffine`, `CategoryTheory.Monad.isAffine_iff`,
  `CategoryTheory.Monad.isTerminalObjTensorUnit`, `CategoryTheory.Monad.isAffine_of_isTerminal`,
  `CategoryTheory.Monad.isAffine_iff_nonempty_isTerminal`,
  `CategoryTheory.Monad.inv_η_app_tensorUnit_eq_toUnit`.
- `CategoryTheory.Monad.RightStrength.dstLeft_mul`, `CategoryTheory.Kleisli.monoidalCategory`,
  `CategoryTheory.Kleisli.symmetricCategory`,
  `CategoryTheory.Kleisli.Adjunction.toKleisliMonoidal`,
  `CategoryTheory.Kleisli.Adjunction.toKleisliBraided`.
- `CategoryTheory.CopyDiscardCategory.ofKleisli`, `CategoryTheory.MarkovCategory.ofKleisli`,
  `CategoryTheory.MarkovCategory.deterministic_toKleisli_map`.
- `CategoryTheory.NonemptySet`, `CategoryTheory.Monad.nonemptySetMonad`,
  `CategoryTheory.Monad.nonemptySetRightStrength`,
  `CategoryTheory.Monad.isCommutative_nonemptySetRightStrength`,
  `CategoryTheory.Monad.isAffine_nonemptySetMonad`,
  `CategoryTheory.MarkovCategory.nonemptySetKleisli`,
  `CategoryTheory.MarkovCategory.nonemptySetFairCoin`,
  `CategoryTheory.MarkovCategory.not_deterministic_nonemptySetFairCoin`.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory SymmetricCategory

universe v u

namespace MarkovCategory

section Cartesian

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory.{v} C] [BraidedCategory C]

/-- Every braided Cartesian monoidal category is canonically a Markov category whose copy-discard
structure is `CartesianCopyDiscard.ofCartesianMonoidalCategory` (copying via the diagonal
`CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)` and discarding via `toUnit X`). -/
@[instance_reducible]
def ofCartesian : MarkovCategory C :=
  { CartesianCopyDiscard.ofCartesianMonoidalCategory with
    discard_natural := fun f ↦ SemiCartesianMonoidalCategory.comp_toUnit f }

@[simp]
lemma ofCartesian_comul (X : C) :
    @ComonObj.comul C _ _ X ((ofCartesian C).comonObj X) =
      CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) := rfl

@[simp]
lemma ofCartesian_counit (X : C) :
    @ComonObj.counit C _ _ X ((ofCartesian C).comonObj X) =
      SemiCartesianMonoidalCategory.toUnit X := rfl

end Cartesian

/-- Every morphism in a braided Cartesian monoidal category is deterministic with respect to
`MarkovCategory.ofCartesian C`. -/
theorem isDeterministic_ofCartesian {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] {X Y : C} (f : X ⟶ Y) :
    @Deterministic C _ _ (ofCartesian C).toCopyDiscardCategory X Y f :=
  let _ : CopyDiscardCategory.{v} C := (ofCartesian C).toCopyDiscardCategory
  CartesianCopyDiscard.instDeterministic f

end MarkovCategory

namespace Monad

section AffineDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- A monad `T : Monad C` on a monoidal category is *affine* if its unit component
`T.η.app (𝟙_ C) : 𝟙_ C ⟶ T.obj (𝟙_ C)` at the tensor unit is an isomorphism (equivalently,
when `C` is semicartesian, `T.obj (𝟙_ C)` is a terminal object). -/
class IsAffine (T : Monad C) : Prop where
  /-- The unit map `T.η.app (𝟙_ C)` at the tensor unit is an isomorphism. -/
  isIso_η_tensorUnit : IsIso (T.η.app (𝟙_ C))

attribute [instance] IsAffine.isIso_η_tensorUnit

@[simp]
lemma isAffine_iff (T : Monad C) : T.IsAffine ↔ IsIso (T.η.app (𝟙_ C)) :=
  ⟨fun h ↦ h.isIso_η_tensorUnit, fun h ↦ ⟨h⟩⟩

end AffineDef

section AffineSemiCartesian

variable {C : Type u} [Category.{v} C] [SemiCartesianMonoidalCategory.{v} C]

/-- When `T` is an affine monad on a semicartesian monoidal category, `T.obj (𝟙_ C)` is a terminal
object. -/
noncomputable def isTerminalObjTensorUnit (T : Monad C) [T.IsAffine] :
    Limits.IsTerminal (T.obj (𝟙_ C)) :=
  SemiCartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (T.η.app (𝟙_ C)))

/-- Any monad `T` on a semicartesian monoidal category for which `T.obj (𝟙_ C)` is terminal is
affine. -/
theorem isAffine_of_isTerminal {T : Monad C} (h : Limits.IsTerminal (T.obj (𝟙_ C))) :
    T.IsAffine := by
  rw [isAffine_iff]
  let e : 𝟙_ C ≅ T.obj (𝟙_ C) := SemiCartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso h
  have heq : T.η.app (𝟙_ C) = e.hom := h.hom_ext _ _
  rw [heq]
  infer_instance

/-- A monad `T` on a semicartesian monoidal category is affine if and only if `T.obj (𝟙_ C)` is
terminal. -/
theorem isAffine_iff_nonempty_isTerminal (T : Monad C) :
    T.IsAffine ↔ Nonempty (Limits.IsTerminal (T.obj (𝟙_ C))) :=
  ⟨fun _ ↦ ⟨isTerminalObjTensorUnit T⟩, fun ⟨h⟩ ↦ isAffine_of_isTerminal h⟩

@[simp]
lemma inv_η_app_tensorUnit_eq_toUnit (T : Monad C) [T.IsAffine] :
    inv (T.η.app (𝟙_ C)) = SemiCartesianMonoidalCategory.toUnit (T.obj (𝟙_ C)) :=
  SemiCartesianMonoidalCategory.toUnit_unique _ _

end AffineSemiCartesian

namespace RightStrength

section CommutativeMul

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Multiplication coherence of Kock's double strength `dstLeft` for a commutative strong monad,
equipping `T` with the tensorator multiplication law of a lax monoidal monad. -/
@[reassoc]
theorem dstLeft_mul {T : Monad C} {τ : T.RightStrength} (hτ : τ.IsCommutative) (A B : C) :
    τ.dstLeft (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) =
      (T.μ.app A ⊗ₘ T.μ.app B) ≫ τ.dstLeft A B := by
  let σ := τ.toLeftStrength
  have step1 :
      σ.app (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) =
        (T.obj A ◁ T.μ.app B) ≫ τ.dstLeft A B := by
    calc
      σ.app (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B)
        = σ.app (T.obj A) (T.obj B) ≫ T.map (τ.dstRight A B) ≫ T.μ.app (A ⊗ B) := by
          rw [hτ A B]
      _ = σ.app (T.obj A) (T.obj B) ≫ T.map (σ.app (T.obj A) B) ≫
            T.map (T.map (τ.app A B)) ≫ T.map (T.μ.app (A ⊗ B)) ≫ T.μ.app (A ⊗ B) := by
          rw [dstRight_def]
          dsimp only [σ]
          simp only [Functor.map_comp, Category.assoc]
      _ = (σ.app (T.obj A) (T.obj B) ≫ T.map (σ.app (T.obj A) B) ≫ T.μ.app (T.obj A ⊗ B)) ≫
            T.map (τ.app A B) ≫ T.μ.app (A ⊗ B) := by
          rw [T.assoc (A ⊗ B), T.mu_naturality_assoc]
          simp only [Category.assoc]
      _ = (T.obj A ◁ T.μ.app B) ≫ τ.dstRight A B := by
          rw [← σ.mul (T.obj A) B, dstRight_def]
          dsimp only [σ]
          simp only [Category.assoc]
      _ = (T.obj A ◁ T.μ.app B) ≫ τ.dstLeft A B := by
          rw [hτ A B]
  calc
    τ.dstLeft (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B)
      = τ.app (T.obj A) (T.obj (T.obj B)) ≫
          T.map (σ.app (T.obj A) (T.obj B)) ≫ T.μ.app (T.obj A ⊗ T.obj B) ≫
          T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) := by
        rw [dstLeft_def]
        dsimp only [σ]
        simp only [Category.assoc]
    _ = τ.app (T.obj A) (T.obj (T.obj B)) ≫
          T.map (σ.app (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B)) ≫
          T.μ.app (A ⊗ B) := by
        simp only [Functor.map_comp, Category.assoc, T.mu_naturality_assoc, T.assoc]
    _ = (τ.app (T.obj A) (T.obj (T.obj B)) ≫ T.map (T.obj A ◁ T.μ.app B)) ≫
          T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) := by
        rw [step1]
        simp only [Functor.map_comp, Category.assoc]
    _ = (T.obj (T.obj A) ◁ T.μ.app B) ≫ τ.app (T.obj A) (T.obj B) ≫
          T.map (τ.app A (T.obj B)) ≫ T.map (T.map (σ.app A B)) ≫
          T.map (T.μ.app (A ⊗ B)) ≫ T.μ.app (A ⊗ B) := by
        have hnat : τ.app (T.obj A) (T.obj (T.obj B)) ≫ T.map (T.obj A ◁ T.μ.app B) =
            (T.obj (T.obj A) ◁ T.μ.app B) ≫ τ.app (T.obj A) (T.obj B) :=
          (τ.naturality_right (T.obj A) (T.μ.app B)).symm
        rw [hnat, dstLeft_def]
        dsimp only [σ]
        simp only [Functor.map_comp, Category.assoc]
    _ = (T.obj (T.obj A) ◁ T.μ.app B) ≫
          (τ.app (T.obj A) (T.obj B) ≫ T.map (τ.app A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B)) ≫
          T.map (σ.app A B) ≫ T.μ.app (A ⊗ B) := by
        rw [T.assoc (A ⊗ B), T.mu_naturality_assoc]
        simp only [Category.assoc]
    _ = (T.μ.app A ⊗ₘ T.μ.app B) ≫ τ.dstLeft A B := by
        rw [← τ.mul A (T.obj B), tensorHom_def', dstLeft_def]
        dsimp only [σ]
        simp only [Category.assoc]
        rfl

end CommutativeMul

end RightStrength

end Monad

namespace Kleisli

section SymmetricMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Kock's monoidal category structure on `Kleisli T` induced by a commutative right tensorial
strength `τ : T.RightStrength`, with tensor product `(f ⊗ₘ g).of = (f.of ⊗ₘ g.of) ≫ τ.dstLeft`. -/
@[instance_reducible]
def monoidalCategory {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    MonoidalCategory (Kleisli T) :=
  let _ : MonoidalCategoryStruct (Kleisli T) :=
    { tensorUnit := Kleisli.mk T (𝟙_ C)
      tensorObj := fun X Y ↦ Kleisli.mk T (X.of ⊗ Y.of)
      tensorHom := fun {X₁ Y₁ X₂ Y₂} f g ↦
        Kleisli.Hom.mk ((f.of ⊗ₘ g.of) ≫ τ.dstLeft Y₁.of Y₂.of)
      whiskerLeft := fun X {Y₁ Y₂} g ↦
        Kleisli.Hom.mk ((X.of ◁ g.of) ≫ τ.toLeftStrength.app X.of Y₂.of)
      whiskerRight := fun {X₁ Y₁} f X₂ ↦
        Kleisli.Hom.mk ((f.of ▷ X₂.of) ≫ τ.app Y₁.of X₂.of)
      associator := fun X Y Z ↦ (Kleisli.Adjunction.toKleisli T).mapIso (α_ X.of Y.of Z.of)
      leftUnitor := fun X ↦ (Kleisli.Adjunction.toKleisli T).mapIso (λ_ X.of)
      rightUnitor := fun X ↦ (Kleisli.Adjunction.toKleisli T).mapIso (ρ_ X.of) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      ext
      change (T.η.app X.of ⊗ₘ T.η.app Y.of) ≫ τ.dstLeft X.of Y.of = T.η.app (X.of ⊗ Y.of)
      exact τ.dstLeft_unit X.of Y.of)
    (id_tensorHom := fun X {Y₁ Y₂} g ↦ by
      ext
      change (T.η.app X.of ⊗ₘ g.of) ≫ τ.dstLeft X.of Y₂.of =
        (X.of ◁ g.of) ≫ τ.toLeftStrength.app X.of Y₂.of
      rw [tensorHom_def', Category.assoc]
      dsimp only [Functor.id_obj]
      rw [τ.dstLeft_unit_left]
      rfl)
    (tensorHom_id := fun {X₁ Y₁} f X₂ ↦ by
      ext
      change (f.of ⊗ₘ T.η.app X₂.of) ≫ τ.dstLeft Y₁.of X₂.of =
        (f.of ▷ X₂.of) ≫ τ.app Y₁.of X₂.of
      rw [tensorHom_def, Category.assoc]
      dsimp only [Functor.id_obj]
      rw [τ.dstLeft_unit_right])
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
      ext
      change ((f₁.of ⊗ₘ f₂.of) ≫ τ.dstLeft Y₁.of Y₂.of) ≫
          T.map ((g₁.of ⊗ₘ g₂.of) ≫ τ.dstLeft Z₁.of Z₂.of) ≫ T.μ.app (Z₁.of ⊗ Z₂.of) =
        ((f₁.of ≫ T.map g₁.of ≫ T.μ.app Z₁.of) ⊗ₘ (f₂.of ≫ T.map g₂.of ≫ T.μ.app Z₂.of)) ≫
          τ.dstLeft Z₁.of Z₂.of
      rw [Functor.map_comp, Category.assoc, Category.assoc, ← τ.dstLeft_naturality_assoc,
        τ.dstLeft_mul hτ, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      ext
      change ((((f₁.of ⊗ₘ f₂.of) ≫ τ.dstLeft Y₁.of Y₂.of) ⊗ₘ f₃.of) ≫
          τ.dstLeft (Y₁.of ⊗ Y₂.of) Y₃.of) ≫
          T.map ((α_ Y₁.of Y₂.of Y₃.of).hom ≫ T.η.app (Y₁.of ⊗ (Y₂.of ⊗ Y₃.of))) ≫
          T.μ.app (Y₁.of ⊗ (Y₂.of ⊗ Y₃.of)) =
        ((α_ X₁.of X₂.of X₃.of).hom ≫ T.η.app (X₁.of ⊗ (X₂.of ⊗ X₃.of))) ≫
          T.map ((f₁.of ⊗ₘ ((f₂.of ⊗ₘ f₃.of) ≫ τ.dstLeft Y₂.of Y₃.of)) ≫
            τ.dstLeft Y₁.of (Y₂.of ⊗ Y₃.of)) ≫
          T.μ.app (Y₁.of ⊗ (Y₂.of ⊗ Y₃.of))
      simp only [Functor.map_comp, Functor.id_obj, Functor.id_map, Category.assoc, T.right_unit,
        ← T.η.naturality_assoc, T.left_unit, Category.comp_id]
      rw [← Category.comp_id f₃.of, ← tensorHom_comp_tensorHom_assoc, Category.comp_id,
        tensorHom_id, τ.dstLeft_associativity hτ Y₁.of Y₂.of Y₃.of, associator_naturality_assoc,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
      simp only [Category.comp_id])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      ext
      change ((T.η.app (𝟙_ C) ⊗ₘ f.of) ≫ τ.dstLeft (𝟙_ C) Y.of) ≫
          T.map ((λ_ Y.of).hom ≫ T.η.app Y.of) ≫ T.μ.app Y.of =
        ((λ_ X.of).hom ≫ T.η.app X.of) ≫ T.map f.of ≫ T.μ.app Y.of
      simp only [Functor.map_comp, Category.assoc, Functor.id_obj, Functor.id_map,
        ← T.η.naturality_assoc, T.right_unit, T.left_unit, Category.comp_id]
      rw [tensorHom_def', Category.assoc, τ.dstLeft_leftUnitality Y.of, leftUnitor_naturality])
    (rightUnitor_naturality := fun {X Y} f ↦ by
      ext
      change ((f.of ⊗ₘ T.η.app (𝟙_ C)) ≫ τ.dstLeft Y.of (𝟙_ C)) ≫
          T.map ((ρ_ Y.of).hom ≫ T.η.app Y.of) ≫ T.μ.app Y.of =
        ((ρ_ X.of).hom ≫ T.η.app X.of) ≫ T.map f.of ≫ T.μ.app Y.of
      simp only [Functor.map_comp, Category.assoc, Functor.id_obj, Functor.id_map,
        ← T.η.naturality_assoc, T.right_unit, T.left_unit, Category.comp_id]
      rw [tensorHom_def, Category.assoc, τ.dstLeft_rightUnitality Y.of, rightUnitor_naturality])
    (pentagon := fun W X Y Z ↦ by
      have h1 : (α_ W X Y).hom ⊗ₘ 𝟙 Z = (α_ W X Y).hom ▷ Z := by
        ext
        change (((α_ W.of X.of Y.of).hom ≫ T.η.app _) ⊗ₘ T.η.app Z.of) ≫
            τ.dstLeft (W.of ⊗ (X.of ⊗ Y.of)) Z.of =
          (((α_ W.of X.of Y.of).hom ≫ T.η.app _) ▷ Z.of) ≫
            τ.app (W.of ⊗ (X.of ⊗ Y.of)) Z.of
        rw [tensorHom_def, Category.assoc]
        dsimp only [Functor.id_obj]
        rw [τ.dstLeft_unit_right]
      have h2 : 𝟙 W ⊗ₘ (α_ X Y Z).hom = W ◁ (α_ X Y Z).hom := by
        ext
        change (T.η.app W.of ⊗ₘ ((α_ X.of Y.of Z.of).hom ≫ T.η.app _)) ≫
            τ.dstLeft W.of (X.of ⊗ (Y.of ⊗ Z.of)) =
          (W.of ◁ ((α_ X.of Y.of Z.of).hom ≫ T.η.app _)) ≫
            τ.toLeftStrength.app W.of (X.of ⊗ (Y.of ⊗ Z.of))
        rw [tensorHom_def', Category.assoc]
        dsimp only [Functor.id_obj]
        rw [τ.dstLeft_unit_left]
        rfl
      have hw1 : (α_ W X Y).hom ▷ Z =
          (Kleisli.Adjunction.toKleisli T).map ((α_ W.of X.of Y.of).hom ▷ Z.of) := by
        ext
        change (((α_ W.of X.of Y.of).hom ≫ T.η.app _) ▷ Z.of) ≫ τ.app _ Z.of =
          ((α_ W.of X.of Y.of).hom ▷ Z.of) ≫ T.η.app _
        rw [comp_whiskerRight, Category.assoc, τ.unit]
      have hw2 : W ◁ (α_ X Y Z).hom =
          (Kleisli.Adjunction.toKleisli T).map (W.of ◁ (α_ X.of Y.of Z.of).hom) := by
        ext
        change (W.of ◁ ((α_ X.of Y.of Z.of).hom ≫ T.η.app _)) ≫ τ.toLeftStrength.app W.of _ =
          (W.of ◁ (α_ X.of Y.of Z.of).hom) ≫ T.η.app _
        rw [whiskerLeft_comp, Category.assoc, τ.toLeftStrength.unit]
      rw [h1, h2, hw1, hw2]
      have h := congrArg (Kleisli.Adjunction.toKleisli T).map
        (MonoidalCategory.pentagon W.of X.of Y.of Z.of)
      simp only [Functor.map_comp] at h
      exact h)
    (triangle := fun X Y ↦ by
      have h1 : 𝟙 X ⊗ₘ (λ_ Y).hom = X ◁ (λ_ Y).hom := by
        ext
        change (T.η.app X.of ⊗ₘ ((λ_ Y.of).hom ≫ T.η.app Y.of)) ≫ τ.dstLeft X.of Y.of =
          (X.of ◁ ((λ_ Y.of).hom ≫ T.η.app Y.of)) ≫ τ.toLeftStrength.app X.of Y.of
        rw [tensorHom_def', Category.assoc]
        dsimp only [Functor.id_obj]
        rw [τ.dstLeft_unit_left]
        rfl
      have h2 : (ρ_ X).hom ⊗ₘ 𝟙 Y = (ρ_ X).hom ▷ Y := by
        ext
        change (((ρ_ X.of).hom ≫ T.η.app X.of) ⊗ₘ T.η.app Y.of) ≫ τ.dstLeft X.of Y.of =
          (((ρ_ X.of).hom ≫ T.η.app X.of) ▷ Y.of) ≫ τ.app X.of Y.of
        rw [tensorHom_def, Category.assoc]
        dsimp only [Functor.id_obj]
        rw [τ.dstLeft_unit_right]
      have hw1 : X ◁ (λ_ Y).hom =
          (Kleisli.Adjunction.toKleisli T).map (X.of ◁ (λ_ Y.of).hom) := by
        ext
        change (X.of ◁ ((λ_ Y.of).hom ≫ T.η.app Y.of)) ≫ τ.toLeftStrength.app X.of Y.of =
          (X.of ◁ (λ_ Y.of).hom) ≫ T.η.app (X.of ⊗ Y.of)
        rw [whiskerLeft_comp, Category.assoc, τ.toLeftStrength.unit]
      have hw2 : (ρ_ X).hom ▷ Y =
          (Kleisli.Adjunction.toKleisli T).map ((ρ_ X.of).hom ▷ Y.of) := by
        ext
        change (((ρ_ X.of).hom ≫ T.η.app X.of) ▷ Y.of) ≫ τ.app X.of Y.of =
          ((ρ_ X.of).hom ▷ Y.of) ≫ T.η.app (X.of ⊗ Y.of)
        rw [comp_whiskerRight, Category.assoc, τ.unit]
      rw [h1, h2, hw1, hw2]
      have h := congrArg (Kleisli.Adjunction.toKleisli T).map
        (MonoidalCategory.triangle X.of Y.of)
      simp only [Functor.map_comp] at h
      exact h)

/-- Symmetric monoidal category structure on `Kleisli T` induced by a commutative right tensorial
strength `τ : T.RightStrength`, with braiding inherited along `Kleisli.Adjunction.toKleisli T`. -/
@[instance_reducible]
def symmetricCategory {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    @SymmetricCategory (Kleisli T) _ (monoidalCategory τ hτ) :=
  let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
  { braiding := fun X Y ↦ (Kleisli.Adjunction.toKleisli T).mapIso (β_ X.of Y.of)
    braiding_naturality_left := fun {X Y} f Z ↦ by
      ext
      change ((f.of ▷ Z.of) ≫ τ.app Y.of Z.of) ≫
          T.map ((β_ Y.of Z.of).hom ≫ T.η.app (Z.of ⊗ Y.of)) ≫ T.μ.app (Z.of ⊗ Y.of) =
        ((β_ X.of Z.of).hom ≫ T.η.app (Z.of ⊗ X.of)) ≫
          T.map ((Z.of ◁ f.of) ≫ τ.toLeftStrength.app Z.of Y.of) ≫ T.μ.app (Z.of ⊗ Y.of)
      simp only [Functor.map_comp, Functor.id_obj, Functor.id_map, Category.assoc,
        ← T.η.naturality_assoc, T.right_unit, T.left_unit, Category.comp_id]
      simp only [Monad.RightStrength.toLeftStrength_app,
        braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
    braiding_naturality_right := fun Z {X Y} g ↦ by
      ext
      change ((Z.of ◁ g.of) ≫ τ.toLeftStrength.app Z.of Y.of) ≫
          T.map ((β_ Z.of Y.of).hom ≫ T.η.app (Y.of ⊗ Z.of)) ≫ T.μ.app (Y.of ⊗ Z.of) =
        ((β_ Z.of X.of).hom ≫ T.η.app (X.of ⊗ Z.of)) ≫
          T.map ((g.of ▷ Z.of) ≫ τ.app Y.of Z.of) ≫ T.μ.app (Y.of ⊗ Z.of)
      simp only [Functor.map_comp, Functor.id_obj, Functor.id_map, Category.assoc,
        ← T.η.naturality_assoc, T.right_unit, T.left_unit, Category.comp_id]
      simp only [Monad.RightStrength.toLeftStrength_app, Category.assoc,
        ← Functor.map_comp, symmetry, Functor.map_id, Category.comp_id,
        braiding_naturality_right_assoc]
    hexagon_forward := fun X Y Z ↦ by
      have hw1 : ((Kleisli.Adjunction.toKleisli T).mapIso (β_ X.of Y.of)).hom ▷ Z =
          (Kleisli.Adjunction.toKleisli T).map ((β_ X.of Y.of).hom ▷ Z.of) := by
        ext
        change ((β_ X.of Y.of).hom ≫ T.η.app _) ▷ Z.of ≫ τ.app _ Z.of =
          ((β_ X.of Y.of).hom ▷ Z.of) ≫ T.η.app _
        rw [comp_whiskerRight, Category.assoc, τ.unit]
      have hw2 : Y ◁ ((Kleisli.Adjunction.toKleisli T).mapIso (β_ X.of Z.of)).hom =
          (Kleisli.Adjunction.toKleisli T).map (Y.of ◁ (β_ X.of Z.of).hom) := by
        ext
        change (Y.of ◁ ((β_ X.of Z.of).hom ≫ T.η.app _)) ≫ τ.toLeftStrength.app Y.of _ =
          (Y.of ◁ (β_ X.of Z.of).hom) ≫ T.η.app _
        rw [whiskerLeft_comp, Category.assoc, τ.toLeftStrength.unit]
      rw [hw1, hw2]
      have h := congrArg (Kleisli.Adjunction.toKleisli T).map
        (BraidedCategory.hexagon_forward X.of Y.of Z.of)
      simp only [Functor.map_comp] at h
      exact h
    hexagon_reverse := fun X Y Z ↦ by
      have hw1 : X ◁ ((Kleisli.Adjunction.toKleisli T).mapIso (β_ Y.of Z.of)).hom =
          (Kleisli.Adjunction.toKleisli T).map (X.of ◁ (β_ Y.of Z.of).hom) := by
        ext
        change (X.of ◁ ((β_ Y.of Z.of).hom ≫ T.η.app _)) ≫ τ.toLeftStrength.app X.of _ =
          (X.of ◁ (β_ Y.of Z.of).hom) ≫ T.η.app _
        rw [whiskerLeft_comp, Category.assoc, τ.toLeftStrength.unit]
      have hw2 : ((Kleisli.Adjunction.toKleisli T).mapIso (β_ X.of Z.of)).hom ▷ Y =
          (Kleisli.Adjunction.toKleisli T).map ((β_ X.of Z.of).hom ▷ Y.of) := by
        ext
        change ((β_ X.of Z.of).hom ≫ T.η.app _) ▷ Y.of ≫ τ.app _ Y.of =
          ((β_ X.of Z.of).hom ▷ Y.of) ≫ T.η.app _
        rw [comp_whiskerRight, Category.assoc, τ.unit]
      rw [hw1, hw2]
      have h := congrArg (Kleisli.Adjunction.toKleisli T).map
        (BraidedCategory.hexagon_reverse X.of Y.of Z.of)
      simp only [Functor.map_comp] at h
      exact h
    symmetry := fun X Y ↦ by
      have h := congrArg (Kleisli.Adjunction.toKleisli T).map
        (SymmetricCategory.symmetry X.of Y.of)
      rw [Functor.map_comp, Functor.map_id] at h
      exact h }

/-- The canonical functor `Kleisli.Adjunction.toKleisli T : C ⥤ Kleisli T` is a strict monoidal
functor (`ε = 𝟙 _` and `μ X Y = 𝟙 _`) for any commutative strong monad `(T, τ)`. -/
@[instance_reducible]
def Adjunction.toKleisliMonoidal {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    @Functor.Monoidal C _ _ (Kleisli T) _ (monoidalCategory τ hτ)
      (Kleisli.Adjunction.toKleisli T) :=
  let : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
  { ε := 𝟙 (𝟙_ (Kleisli T))
    μ := fun X Y ↦
      𝟙 ((Kleisli.Adjunction.toKleisli T).obj X ⊗ (Kleisli.Adjunction.toKleisli T).obj Y)
    μ_natural_left := fun {X Y} f Z ↦ by
      ext
      dsimp only [Kleisli.Adjunction.toKleisli, Kleisli.monoidalCategory,
        MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.tensorObj,
        CategoryStruct.comp, CategoryStruct.id, Functor.id_obj, Functor.id_map]
      have hru : T.map (T.η.app (Kleisli.mk T Y ⊗ Kleisli.mk T Z).of) ≫ T.μ.app (Y ⊗ Z) =
          𝟙 (T.obj (Y ⊗ Z)) := T.right_unit (Y ⊗ Z)
      rw [comp_whiskerRight, Category.assoc, Category.assoc, τ.unit_assoc, hru, Category.comp_id]
      simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
      exact T.η.naturality (f ▷ Z)
    μ_natural_right := fun Z {X Y} g ↦ by
      ext
      dsimp only [Kleisli.Adjunction.toKleisli, Kleisli.monoidalCategory,
        MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
        CategoryStruct.comp, CategoryStruct.id, Functor.id_obj, Functor.id_map]
      have hru : T.map (T.η.app (Kleisli.mk T Y ⊗ Kleisli.mk T X).of) ≫ T.μ.app (Y ⊗ X) =
          𝟙 (T.obj (Y ⊗ X)) := T.right_unit (Y ⊗ X)
      rw [whiskerLeft_comp, Category.assoc, Category.assoc, τ.toLeftStrength.unit_assoc, hru,
        Category.comp_id]
      simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
      exact T.η.naturality (Y ◁ g)
    associativity := fun X Y Z ↦ by
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := fun X ↦ by
      simp only [id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := fun X ↦ by
      simp only [whiskerLeft_id, Category.id_comp]
      rfl
    η := 𝟙 (𝟙_ (Kleisli T))
    δ := fun X Y ↦
      𝟙 ((Kleisli.Adjunction.toKleisli T).obj X ⊗ (Kleisli.Adjunction.toKleisli T).obj Y)
    δ_natural_left := fun {X Y} f Z ↦ by
      ext
      dsimp only [Kleisli.Adjunction.toKleisli, Kleisli.monoidalCategory,
        MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.tensorObj,
        CategoryStruct.comp, CategoryStruct.id, Functor.id_obj, Functor.id_map]
      have hru : T.map (T.η.app (Kleisli.mk T Y ⊗ Kleisli.mk T Z).of) ≫ T.μ.app (Y ⊗ Z) =
          𝟙 (T.obj (Y ⊗ Z)) := T.right_unit (Y ⊗ Z)
      rw [comp_whiskerRight, Category.assoc, τ.unit, hru, Category.comp_id]
      simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
      exact (T.η.naturality (f ▷ Z)).symm
    δ_natural_right := fun Z {X Y} g ↦ by
      ext
      dsimp only [Kleisli.Adjunction.toKleisli, Kleisli.monoidalCategory,
        MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
        CategoryStruct.comp, CategoryStruct.id, Functor.id_obj, Functor.id_map]
      have hru : T.map (T.η.app (Kleisli.mk T Y ⊗ Kleisli.mk T X).of) ≫ T.μ.app (Y ⊗ X) =
          𝟙 (T.obj (Y ⊗ X)) := T.right_unit (Y ⊗ X)
      rw [whiskerLeft_comp, Category.assoc, τ.toLeftStrength.unit, hru, Category.comp_id]
      simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
      exact (T.η.naturality (Y ◁ g)).symm
    oplax_associativity := fun X Y Z ↦ by
      rw [id_whiskerRight ((Kleisli.Adjunction.toKleisli T).obj X ⊗
            (Kleisli.Adjunction.toKleisli T).obj Y) ((Kleisli.Adjunction.toKleisli T).obj Z),
        whiskerLeft_id ((Kleisli.Adjunction.toKleisli T).obj X)
          ((Kleisli.Adjunction.toKleisli T).obj Y ⊗ (Kleisli.Adjunction.toKleisli T).obj Z)]
      erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      rfl
    oplax_left_unitality := fun X ↦ by
      rw [id_whiskerRight (𝟙_ (Kleisli T)) ((Kleisli.Adjunction.toKleisli T).obj X)]
      erw [Category.comp_id, Category.comp_id]
      rfl
    oplax_right_unitality := fun X ↦ by
      rw [whiskerLeft_id ((Kleisli.Adjunction.toKleisli T).obj X) (𝟙_ (Kleisli T))]
      erw [Category.comp_id, Category.comp_id]
      rfl
    ε_η := Category.id_comp _
    η_ε := Category.id_comp _
    μ_δ := fun _ _ ↦ Category.id_comp _
    δ_μ := fun _ _ ↦ Category.id_comp _ }

lemma Adjunction.toKleisliMonoidal_ε {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
    let _ : (Kleisli.Adjunction.toKleisli T).Monoidal := Adjunction.toKleisliMonoidal τ hτ
    Functor.LaxMonoidal.ε (Kleisli.Adjunction.toKleisli T) =
      𝟙 (𝟙_ (Kleisli T)) := rfl

lemma Adjunction.toKleisliMonoidal_η {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
    let _ : (Kleisli.Adjunction.toKleisli T).Monoidal := Adjunction.toKleisliMonoidal τ hτ
    Functor.OplaxMonoidal.η (Kleisli.Adjunction.toKleisli T) =
      𝟙 (𝟙_ (Kleisli T)) := rfl

lemma Adjunction.toKleisliMonoidal_μ {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (X Y : C) :
    let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
    let _ : (Kleisli.Adjunction.toKleisli T).Monoidal := Adjunction.toKleisliMonoidal τ hτ
    Functor.LaxMonoidal.μ (Kleisli.Adjunction.toKleisli T) X Y =
      𝟙 ((Kleisli.Adjunction.toKleisli T).obj X ⊗ (Kleisli.Adjunction.toKleisli T).obj Y) := rfl

lemma Adjunction.toKleisliMonoidal_δ {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (X Y : C) :
    let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
    let _ : (Kleisli.Adjunction.toKleisli T).Monoidal := Adjunction.toKleisliMonoidal τ hτ
    Functor.OplaxMonoidal.δ (Kleisli.Adjunction.toKleisli T) X Y =
      𝟙 ((Kleisli.Adjunction.toKleisli T).obj X ⊗ (Kleisli.Adjunction.toKleisli T).obj Y) := rfl

/-- The strict monoidal functor `Kleisli.Adjunction.toKleisli T : C ⥤ Kleisli T` is braided (and
hence symmetric between symmetric monoidal categories). -/
@[instance_reducible]
def Adjunction.toKleisliBraided {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    @Functor.Braided C _ _ _ (Kleisli T) _ (monoidalCategory τ hτ)
      (symmetricCategory τ hτ).toBraidedCategory (Kleisli.Adjunction.toKleisli T) :=
  let _ : MonoidalCategory.{v} (Kleisli T) := monoidalCategory τ hτ
  let _ : BraidedCategory.{v} (Kleisli T) := (symmetricCategory τ hτ).toBraidedCategory
  { toMonoidal := Adjunction.toKleisliMonoidal τ hτ
    braided := fun X Y ↦ by
      rw [Adjunction.toKleisliMonoidal_μ, Adjunction.toKleisliMonoidal_μ,
        Category.id_comp, Category.comp_id]
      rfl }

end SymmetricMonoidal

end Kleisli

open CopyDiscardCategory ComonObj

namespace CopyDiscardCategory

section KleisliCopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- The Kleisli category `Kleisli T` of a commutative strong monad `(T, τ)` over a copy-discard
category `C` inherits a canonical copy-discard category structure with
`Δ[X] = (Kleisli.Adjunction.toKleisli T).map Δ[X.of]` and
`ε[X] = (Kleisli.Adjunction.toKleisli T).map ε[X.of]`. -/
@[instance_reducible]
def ofKleisli {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    @CopyDiscardCategory (Kleisli T) _ (Kleisli.monoidalCategory τ hτ) := by
  let : MonoidalCategory.{v} (Kleisli T) := Kleisli.monoidalCategory τ hτ
  let : SymmetricCategory.{v} (Kleisli T) := Kleisli.symmetricCategory τ hτ
  let : (Kleisli.Adjunction.toKleisli T).Monoidal :=
    Kleisli.Adjunction.toKleisliMonoidal τ hτ
  let : (Kleisli.Adjunction.toKleisli T).Braided :=
    Kleisli.Adjunction.toKleisliBraided τ hτ
  refine
    { toSymmetricCategory := Kleisli.symmetricCategory τ hτ
      comonObj := fun X ↦
        { counit := (Kleisli.Adjunction.toKleisli T).map ε[X.of]
          comul := (Kleisli.Adjunction.toKleisli T).map Δ[X.of]
          counit_comul := by
            have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.counit_comul X.of)
            simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
              Functor.Monoidal.map_leftUnitor_inv, Kleisli.Adjunction.toKleisliMonoidal_ε,
              Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
              id_whiskerRight, Category.comp_id] at h
            erw [Category.id_comp] at h
            exact h
          comul_counit := by
            have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.comul_counit X.of)
            simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
              Functor.Monoidal.map_rightUnitor_inv, Kleisli.Adjunction.toKleisliMonoidal_ε,
              Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
              whiskerLeft_id, Category.comp_id] at h
            erw [Category.id_comp] at h
            exact h
          comul_assoc := by
            have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.comul_assoc X.of)
            simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
              Functor.Monoidal.map_whiskerRight, Kleisli.Adjunction.toKleisliMonoidal_μ,
              Kleisli.Adjunction.toKleisliMonoidal_δ, Category.comp_id] at h
            erw [Category.id_comp, Category.id_comp] at h
            exact h }
      isCommComonObj := fun X ↦ by
        let _ : ComonObj X :=
          { counit := (Kleisli.Adjunction.toKleisli T).map ε[X.of]
            comul := (Kleisli.Adjunction.toKleisli T).map Δ[X.of]
            counit_comul := by
              have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.counit_comul X.of)
              simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
                Functor.Monoidal.map_leftUnitor_inv, Kleisli.Adjunction.toKleisliMonoidal_ε,
                Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
                id_whiskerRight, Category.comp_id] at h
              erw [Category.id_comp] at h
              exact h
            comul_counit := by
              have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.comul_counit X.of)
              simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
                Functor.Monoidal.map_rightUnitor_inv, Kleisli.Adjunction.toKleisliMonoidal_ε,
                Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
                whiskerLeft_id, Category.comp_id] at h
              erw [Category.id_comp] at h
              exact h
            comul_assoc := by
              have h := congrArg (Kleisli.Adjunction.toKleisli T).map (ComonObj.comul_assoc X.of)
              simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
                Functor.Monoidal.map_whiskerRight, Kleisli.Adjunction.toKleisliMonoidal_μ,
                Kleisli.Adjunction.toKleisliMonoidal_δ, Category.comp_id] at h
              erw [Category.id_comp, Category.id_comp] at h
              exact h }
        refine
          { comul_comm := by
              have h := congrArg (Kleisli.Adjunction.toKleisli T).map
                (IsCommComonObj.comul_comm X.of)
              simp only [Functor.map_comp, Functor.map_braiding] at h
              erw [Category.id_comp, Category.comp_id] at h
              exact h }
      copy_tensor := fun X Y ↦ by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map
          (CopyDiscardCategory.copy_tensor X.of Y.of)
        have hμ : (Kleisli.Adjunction.toKleisli T).map (tensorμ X.of X.of Y.of Y.of) =
            tensorμ X X Y Y := by
          dsimp only [tensorμ]
          simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
            Functor.Monoidal.map_whiskerRight, Functor.map_braiding,
            Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
            Category.comp_id]
          erw [Category.id_comp, Category.id_comp, Category.id_comp,
            Category.id_comp, Category.id_comp]
          rfl
        simp only [Functor.map_comp, Functor.Monoidal.map_tensor, hμ,
          Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
          Category.comp_id] at h
        erw [Category.id_comp] at h
        exact h
      discard_tensor := fun X Y ↦ by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map
          (CopyDiscardCategory.discard_tensor X.of Y.of)
        simp only [Functor.map_comp, Functor.Monoidal.map_tensor,
          Kleisli.Adjunction.toKleisliMonoidal_μ,
          Kleisli.Adjunction.toKleisliMonoidal_δ, Category.comp_id] at h
        erw [Category.id_comp] at h
        exact h
      copy_unit := by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map
          (CopyDiscardCategory.copy_unit (C := C))
        simp only [Functor.Monoidal.map_leftUnitor_inv,
          Kleisli.Adjunction.toKleisliMonoidal_ε, Kleisli.Adjunction.toKleisliMonoidal_μ,
          id_whiskerRight, Category.comp_id] at h
        exact h
      discard_unit := by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map
          (CopyDiscardCategory.discard_unit (C := C))
        rw [Functor.map_id] at h
        exact h }

lemma ofKleisli_comul {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) (X : Kleisli T) :
    ((ofKleisli τ hτ).comonObj X).comul =
      (Kleisli.Adjunction.toKleisli T).map Δ[X.of] := rfl

lemma ofKleisli_counit {T : Monad C} (τ : T.RightStrength) (hτ : τ.IsCommutative) (X : Kleisli T) :
    ((ofKleisli τ hτ).comonObj X).counit =
      (Kleisli.Adjunction.toKleisli T).map ε[X.of] := rfl

end KleisliCopyDiscard

end CopyDiscardCategory

namespace MarkovCategory

section KleisliMarkov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The Kleisli category `Kleisli T` of an affine commutative strong monad `(T, τ)` over a Markov
category `C` inherits a canonical Markov category structure with
`Δ[X] = (Kleisli.Adjunction.toKleisli T).map Δ[X.of]` and
`ε[X] = (Kleisli.Adjunction.toKleisli T).map ε[X.of]`. -/
@[instance_reducible]
def ofKleisli {T : Monad C} [T.IsAffine] (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    @MarkovCategory (Kleisli T) _ (Kleisli.monoidalCategory τ hτ) := by
  let : MonoidalCategory.{v} (Kleisli T) := Kleisli.monoidalCategory τ hτ
  refine
    { toCopyDiscardCategory := CopyDiscardCategory.ofKleisli τ hτ
      discard_natural := fun {X Y} f ↦ by
        have hterm : Limits.IsTerminal (T.obj (𝟙_ C)) :=
          MarkovCategory.isTerminalUnit.ofIso (asIso (T.η.app (𝟙_ C)))
        ext
        exact hterm.hom_ext _ _ }

lemma ofKleisli_comul {T : Monad C} [T.IsAffine] (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (X : Kleisli T) :
    ((ofKleisli τ hτ).comonObj X).comul =
      (Kleisli.Adjunction.toKleisli T).map Δ[X.of] := rfl

lemma ofKleisli_counit {T : Monad C} [T.IsAffine] (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (X : Kleisli T) :
    ((ofKleisli τ hτ).comonObj X).counit =
      (Kleisli.Adjunction.toKleisli T).map ε[X.of] := rfl

/-- The image `(Kleisli.Adjunction.toKleisli T).map f` of any deterministic morphism `f` in `C` is
deterministic in `Kleisli T`. -/
theorem deterministic_toKleisli_map {T : Monad C} [T.IsAffine] (τ : T.RightStrength)
    (hτ : τ.IsCommutative) {X Y : C} {f : X ⟶ Y} (hf : Deterministic f) :
    let _ : MonoidalCategory.{v} (Kleisli T) := Kleisli.monoidalCategory τ hτ
    let _ : CopyDiscardCategory.{v} (Kleisli T) := (ofKleisli τ hτ).toCopyDiscardCategory
    Deterministic ((Kleisli.Adjunction.toKleisli T).map f) := by
  let _ : MonoidalCategory.{v} (Kleisli T) := Kleisli.monoidalCategory τ hτ
  let _ : CopyDiscardCategory.{v} (Kleisli T) := (ofKleisli τ hτ).toCopyDiscardCategory
  let _ : (Kleisli.Adjunction.toKleisli T).Monoidal :=
    Kleisli.Adjunction.toKleisliMonoidal τ hτ
  refine
    { hom_counit := by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map hf.hom_counit
        rw [Functor.map_comp] at h
        exact h
      hom_comul := by
        have h := congrArg (Kleisli.Adjunction.toKleisli T).map hf.hom_comul
        simp only [Functor.map_comp, Functor.Monoidal.map_tensor,
          Kleisli.Adjunction.toKleisliMonoidal_μ, Kleisli.Adjunction.toKleisliMonoidal_δ,
          Category.comp_id] at h
        erw [Category.id_comp] at h
        exact h }

end KleisliMarkov

end MarkovCategory

section NonemptySetWitness

/-- The type of nonempty subsets of `X : Type u`. -/
abbrev NonemptySet (X : Type u) : Type u :=
  { s : Set X // s.Nonempty }

namespace NonemptySet

lemma ext {X : Type u} {s t : NonemptySet X} (h : s.1 = t.1) : s = t :=
  Subtype.ext h

/-- The singleton nonempty subset `{x}`. -/
def singleton {X : Type u} (x : X) : NonemptySet X :=
  ⟨{x}, Set.singleton_nonempty x⟩

@[simp]
lemma mem_singleton_iff {X : Type u} (x y : X) : y ∈ (singleton x).1 ↔ y = x :=
  Set.mem_singleton_iff

/-- Direct image of a nonempty subset along `f : X → Y`. -/
def map {X Y : Type u} (f : X → Y) (s : NonemptySet X) : NonemptySet Y :=
  ⟨f '' s.1, s.2.image f⟩

@[simp]
lemma mem_map_iff {X Y : Type u} (f : X → Y) (s : NonemptySet X) (y : Y) :
    y ∈ (map f s).1 ↔ ∃ x ∈ s.1, f x = y :=
  Set.mem_image f s.1 y

/-- Kleisli bind (indexed union) for nonempty subsets. -/
def bind {X Y : Type u} (s : NonemptySet X) (f : X → NonemptySet Y) : NonemptySet Y :=
  ⟨⋃ x ∈ s.1, (f x).1, by
    rcases s.2 with ⟨x, hx⟩
    rcases (f x).2 with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨x, hx, hy⟩⟩

@[simp]
lemma mem_bind_iff {X Y : Type u} (s : NonemptySet X) (f : X → NonemptySet Y) (y : Y) :
    y ∈ (bind s f).1 ↔ ∃ x ∈ s.1, y ∈ (f x).1 := by
  simp only [bind, Set.mem_iUnion, exists_prop]

end NonemptySet

namespace Monad

/-- The covariant nonempty-subset monad `X ↦ NonemptySet X` on `Type u`. -/
abbrev nonemptySetMonad : Monad (Type u) where
  toFunctor :=
    { obj := NonemptySet
      map := fun f ↦ ↾NonemptySet.map f
      map_id := fun _ ↦ by ext s; simp
      map_comp := fun _ _ ↦ by ext s; simp }
  η :=
    { app := fun _ ↦ ↾NonemptySet.singleton
      naturality := fun _ _ _ ↦ by ext x; simp [eq_comm] }
  μ :=
    { app := fun _ ↦ ↾fun S ↦ NonemptySet.bind S _root_.id
      naturality := fun _ _ f ↦ by
        ext S y
        dsimp [NonemptySet.bind, NonemptySet.map]
        simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro ⟨U, ⟨V, hV, rfl⟩, y', hy', rfl⟩
          exact ⟨y', ⟨V, hV, hy'⟩, rfl⟩
        · rintro ⟨y', ⟨V, hV, hy'⟩, rfl⟩
          exact ⟨NonemptySet.map f V, ⟨V, hV, rfl⟩, y', hy', rfl⟩ }
  assoc := fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun S ↦
    Subtype.ext <| Set.ext fun x ↦ by
      change x ∈ (NonemptySet.bind (NonemptySet.map (fun U ↦ NonemptySet.bind U _root_.id) S)
          _root_.id).1 ↔
        x ∈ (NonemptySet.bind (NonemptySet.bind S _root_.id) _root_.id).1
      simp only [NonemptySet.mem_bind_iff, NonemptySet.mem_map_iff, id_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨U, hU, rfl⟩, hx⟩
        rw [NonemptySet.mem_bind_iff] at hx
        rcases hx with ⟨V, hVU, hx⟩
        exact ⟨V, ⟨U, hU, hVU⟩, hx⟩
      · rintro ⟨V, ⟨U, hU, hVU⟩, hx⟩
        refine ⟨NonemptySet.bind U _root_.id, ⟨U, hU, rfl⟩, ?_⟩
        rw [NonemptySet.mem_bind_iff]
        exact ⟨V, hVU, hx⟩
  left_unit := fun _ ↦ by ext s; simp
  right_unit := fun _ ↦ by ext s; simp

lemma nonemptySetMonad_obj (X : Type u) :
    (nonemptySetMonad.{u}).obj X = NonemptySet X := rfl

@[simp, grind =]
lemma nonemptySetMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (s : NonemptySet X) :
    ((nonemptySetMonad.{u}).map f s) = NonemptySet.map f s := rfl

@[simp, grind =]
lemma nonemptySetMonad_η_app_apply (X : Type u) (x : X) :
    ((nonemptySetMonad.{u}).η.app X x) = NonemptySet.singleton x := rfl

@[simp, grind =]
lemma nonemptySetMonad_μ_app_apply (X : Type u) (S : NonemptySet (NonemptySet X)) :
    ((nonemptySetMonad.{u}).μ.app X S) = NonemptySet.bind S _root_.id := rfl

/-- Canonical right tensorial strength on `nonemptySetMonad.{u}` over `Type u`, pairing each
element `a ∈ s` with `b : B`. -/
def nonemptySetRightStrength : (nonemptySetMonad.{u}).RightStrength where
  app A B := ↾fun p ↦ NonemptySet.map (fun a : A ↦ ((a, p.2) : A × B)) p.1
  naturality {A A' B B'} f g := by
    ext ⟨s, b⟩ ⟨a', b'⟩
    change (a', b') ∈
        (NonemptySet.map (fun a : A' ↦ ((a, g b) : A' × B')) (NonemptySet.map f s)).1 ↔
      (a', b') ∈
        (NonemptySet.map (fun p : A × B ↦ ((f p.1, g p.2) : A' × B'))
          (NonemptySet.map (fun a : A ↦ ((a, b) : A × B)) s)).1
    simp [NonemptySet.map]
  mul A B := by
    ext ⟨(S : NonemptySet (NonemptySet A)), b⟩ ⟨a', b'⟩
    change (a', b') ∈
        (NonemptySet.map (fun a : A ↦ ((a, b) : A × B)) (NonemptySet.bind S _root_.id)).1 ↔
      (a', b') ∈
        (NonemptySet.bind
          (NonemptySet.map (fun p : NonemptySet A × B ↦
            NonemptySet.map (fun a : A ↦ ((a, p.2) : A × B)) p.1)
            (NonemptySet.map (fun a : NonemptySet A ↦ ((a, b) : NonemptySet A × B)) S))
          _root_.id).1
    simp only [NonemptySet.mem_map_iff, NonemptySet.mem_bind_iff, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨U, hUS, hxU⟩, rfl, rfl⟩
      refine Exists.intro (NonemptySet.map (fun a : A ↦ ((a, b) : A × B)) U)
        ⟨?_, Exists.intro x ⟨hxU, rfl⟩⟩
      exact Exists.intro ((U, b) : NonemptySet A × B)
        ⟨Exists.intro U ⟨hUS, rfl⟩, rfl⟩
    · rintro ⟨V, ⟨⟨U, b₀⟩, ⟨U', hUS, hpair⟩, rfl⟩, x, hxV, rfl, rfl⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact Exists.intro a' ⟨Exists.intro U' ⟨hUS, hxV⟩, ⟨rfl, rfl⟩⟩
  rightUnitor A := by
    ext ⟨(s : NonemptySet A), ⟨⟩⟩ a'
    change a' ∈
        (NonemptySet.map (fun p : A × PUnit ↦ p.1)
          (NonemptySet.map (fun a : A ↦ ((a, PUnit.unit) : A × PUnit)) s)).1 ↔
      a' ∈ s.1
    simp [NonemptySet.map]
  associator A B D := by
    ext ⟨⟨(s : NonemptySet A), b⟩, d⟩ ⟨a', ⟨b', d'⟩⟩
    change (a', (b', d')) ∈
        (NonemptySet.map (fun p : (A × B) × D ↦ (p.1.1, (p.1.2, p.2)))
          (NonemptySet.map (fun p : A × B ↦ ((p, d) : (A × B) × D))
            (NonemptySet.map (fun a : A ↦ ((a, b) : A × B)) s))).1 ↔
      (a', (b', d')) ∈ (NonemptySet.map (fun a : A ↦ ((a, (b, d)) : A × (B × D))) s).1
    simp [NonemptySet.map]
  unit A B := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    change (a', b') ∈
        (NonemptySet.map (fun a₀ : A ↦ ((a₀, b) : A × B)) (NonemptySet.singleton a)).1 ↔
      (a', b') ∈ (NonemptySet.singleton ((a, b) : A × B)).1
    simp [NonemptySet.map, NonemptySet.singleton]

@[simp, grind =]
lemma nonemptySetRightStrength_app_apply {A B : Type u} (p : NonemptySet A × B) :
    (dsimp% (nonemptySetRightStrength.{u}).app A B p) =
      NonemptySet.map (fun a : A ↦ ((a, p.2) : A × B)) p.1 := rfl

@[simp, grind =]
lemma nonemptySetRightStrength_toLeftStrength_app_apply {A B : Type u} (p : A × NonemptySet B) :
    (dsimp% (nonemptySetRightStrength.{u}).toLeftStrength.app A B p) =
      NonemptySet.map (fun b : B ↦ ((p.1, b) : A × B)) p.2 := by
  rcases p with ⟨a, (s : NonemptySet B)⟩
  apply Subtype.ext
  ext ⟨a', b'⟩
  change (a', b') ∈
      (NonemptySet.map (fun q : B × A ↦ ((q.2, q.1) : A × B))
        (NonemptySet.map (fun b : B ↦ ((b, a) : B × A)) s)).1 ↔
    (a', b') ∈ (NonemptySet.map (fun b : B ↦ ((a, b) : A × B)) s).1
  simp [NonemptySet.map]

@[simp, grind =]
lemma nonemptySetRightStrength_dstLeft_apply {A B : Type u}
    (p : (nonemptySetMonad.{u}).obj A ⊗ (nonemptySetMonad.{u}).obj B) :
    ((nonemptySetRightStrength.{u}).dstLeft A B p) =
      ⟨p.1.1 ×ˢ p.2.1, p.1.2.prod p.2.2⟩ := by
  rcases p with ⟨(s : NonemptySet A), (t : NonemptySet B)⟩
  apply Subtype.ext
  ext ⟨a', b'⟩
  change (a', b') ∈
      (NonemptySet.bind
        (NonemptySet.map
          (fun q : A × NonemptySet B ↦
            NonemptySet.map (fun r : B × A ↦ (r.2, r.1))
              (NonemptySet.map (fun b : B ↦ (b, q.1)) q.2))
          (NonemptySet.map (fun a : A ↦ (a, t)) s))
        _root_.id).1 ↔
    (a', b') ∈ s.1 ×ˢ t.1
  simp only [NonemptySet.mem_bind_iff, NonemptySet.mem_map_iff, id_eq, Set.mem_prod]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨b, hb, rfl⟩, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine Exists.intro
      (NonemptySet.map (fun r : B × A ↦ (r.2, r.1))
        (NonemptySet.map (fun b : B ↦ (b, a')) t))
      ⟨Exists.intro ((a', t) : A × NonemptySet B) ⟨Exists.intro a' ⟨ha, rfl⟩, rfl⟩,
       Exists.intro ((b', a') : B × A) ⟨Exists.intro b' ⟨hb, rfl⟩, rfl⟩⟩

@[simp, grind =]
lemma nonemptySetRightStrength_dstRight_apply {A B : Type u}
    (p : (nonemptySetMonad.{u}).obj A ⊗ (nonemptySetMonad.{u}).obj B) :
    ((nonemptySetRightStrength.{u}).dstRight A B p) =
      ⟨p.1.1 ×ˢ p.2.1, p.1.2.prod p.2.2⟩ := by
  rcases p with ⟨(s : NonemptySet A), (t : NonemptySet B)⟩
  apply Subtype.ext
  ext ⟨a', b'⟩
  change (a', b') ∈
      (NonemptySet.bind
        (NonemptySet.map
          (fun q : NonemptySet A × B ↦
            NonemptySet.map (fun a : A ↦ (a, q.2)) q.1)
          (NonemptySet.map
            (fun r : B × NonemptySet A ↦ (r.2, r.1))
            (NonemptySet.map (fun b : B ↦ (b, s)) t)))
        _root_.id).1 ↔
    (a', b') ∈ s.1 ×ˢ t.1
  simp only [NonemptySet.mem_bind_iff, NonemptySet.mem_map_iff, id_eq, Set.mem_prod]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, a, ha, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine Exists.intro (NonemptySet.map (fun a : A ↦ (a, b')) s)
      ⟨Exists.intro ((s, b') : NonemptySet A × B)
        ⟨Exists.intro ((b', s) : B × NonemptySet A) ⟨Exists.intro b' ⟨hb, rfl⟩, rfl⟩, rfl⟩,
       Exists.intro a' ⟨ha, rfl⟩⟩

/-- The nonempty-subset monad `nonemptySetMonad.{u}` is commutative on `Type u`. -/
theorem isCommutative_nonemptySetRightStrength :
    (nonemptySetRightStrength.{u}).IsCommutative := by
  intro A B
  refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨s, t⟩ ↦ ?_))
  exact (nonemptySetRightStrength_dstLeft_apply (s, t)).trans
    (nonemptySetRightStrength_dstRight_apply (s, t)).symm

/-- The nonempty-subset monad `nonemptySetMonad.{u}` is affine on `Type u`: every nonempty subset
of `𝟙_ (Type u) = PUnit.{u + 1}` is the singleton `{PUnit.unit}`. -/
instance isAffine_nonemptySetMonad : (nonemptySetMonad.{u}).IsAffine := by
  rw [isAffine_iff, isIso_iff_bijective]
  refine ⟨fun x y _ ↦ ?_, fun s ↦ ⟨PUnit.unit, ?_⟩⟩
  · rcases x with ⟨⟩; rcases y with ⟨⟩; rfl
  · apply Subtype.ext
    ext ⟨⟩
    rcases s.2 with ⟨⟨⟩, hp⟩
    exact iff_of_true (Set.mem_singleton _) hp

end Monad

namespace MarkovCategory

/-- Concrete universe-polymorphic Markov category structure on `Kleisli Monad.nonemptySetMonad.{u}`
(the category of total multivalued relations / nonempty-valued transition kernels on `Type u`). -/
@[instance_reducible]
noncomputable def nonemptySetKleisli :
    @MarkovCategory (Kleisli Monad.nonemptySetMonad.{u}) _
      (Kleisli.monoidalCategory Monad.nonemptySetRightStrength.{u}
        Monad.isCommutative_nonemptySetRightStrength.{u}) :=
  let _ : MonoidalCategory.{u} (Kleisli Monad.nonemptySetMonad.{u}) :=
    Kleisli.monoidalCategory Monad.nonemptySetRightStrength.{u}
      Monad.isCommutative_nonemptySetRightStrength.{u}
  @ofKleisli (Type u) _ _ (ofCartesian (Type u)) Monad.nonemptySetMonad.{u}
    Monad.isAffine_nonemptySetMonad.{u} Monad.nonemptySetRightStrength.{u}
    Monad.isCommutative_nonemptySetRightStrength.{u}

/-- The nondeterministic fair coin flip `{true, false} : Bool ⟶ Kleisli.mk Bool` in
`Kleisli Monad.nonemptySetMonad.{0}`. -/
def nonemptySetFairCoin :
    Kleisli.mk Monad.nonemptySetMonad.{0} Bool ⟶ Kleisli.mk Monad.nonemptySetMonad.{0} Bool :=
  Kleisli.Hom.mk (↾fun _ ↦ show NonemptySet Bool from ⟨Set.univ, Set.univ_nonempty⟩)

/-- The fair coin flip `{true, false} : Bool ⟶ Kleisli.mk Bool` is not deterministic in
`Kleisli Monad.nonemptySetMonad.{0}`, witnessing that this Markov category is genuinely
non-Cartesian (`[Nontrivial]`). -/
theorem not_deterministic_nonemptySetFairCoin :
    @Deterministic (Kleisli Monad.nonemptySetMonad.{0}) _
      (Kleisli.monoidalCategory Monad.nonemptySetRightStrength.{0}
        Monad.isCommutative_nonemptySetRightStrength.{0})
      nonemptySetKleisli.{0}.toCopyDiscardCategory
      (Kleisli.mk Monad.nonemptySetMonad.{0} Bool)
      (Kleisli.mk Monad.nonemptySetMonad.{0} Bool)
      nonemptySetFairCoin → False := by
  intro hdet
  let _ : MonoidalCategory.{0} (Kleisli Monad.nonemptySetMonad.{0}) :=
    Kleisli.monoidalCategory Monad.nonemptySetRightStrength.{0}
      Monad.isCommutative_nonemptySetRightStrength.{0}
  let _ : MarkovCategory (Kleisli Monad.nonemptySetMonad.{0}) := nonemptySetKleisli.{0}
  have hcopy :
      nonemptySetFairCoin ≫ Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool] =
        Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool] ≫
          (nonemptySetFairCoin ⊗ₘ nonemptySetFairCoin) :=
    Deterministic.copy_natural nonemptySetFairCoin
  have heq :
      ((true, false) : Bool × Bool) ∈
          ((nonemptySetFairCoin ≫ Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool]).of true).1 ↔
        ((true, false) : Bool × Bool) ∈
          ((Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool] ≫
            (nonemptySetFairCoin ⊗ₘ nonemptySetFairCoin)).of true).1 :=
    iff_of_eq (congrArg
      (fun f : Kleisli.mk Monad.nonemptySetMonad.{0} Bool ⟶
        Kleisli.mk Monad.nonemptySetMonad.{0} (Bool ⊗ Bool) ↦
          ((true, false) : Bool × Bool) ∈ (f.of true).1) hcopy)
  have hrhs : ((true, false) : Bool × Bool) ∈
      ((Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool] ≫
        (nonemptySetFairCoin ⊗ₘ nonemptySetFairCoin)).of true).1 := by
    have hval : ((Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool] ≫
        (nonemptySetFairCoin ⊗ₘ nonemptySetFairCoin)).of true) =
        NonemptySet.bind
          (NonemptySet.map
            (fun p : Bool × Bool ↦
              ((Monad.nonemptySetRightStrength.{0}).dstLeft Bool Bool)
                (nonemptySetFairCoin.of p.1, nonemptySetFairCoin.of p.2))
            (NonemptySet.singleton (true, true)))
          _root_.id := rfl
    rw [hval, NonemptySet.mem_bind_iff]
    refine ⟨((Monad.nonemptySetRightStrength.{0}).dstLeft Bool Bool)
        (nonemptySetFairCoin.of true, nonemptySetFairCoin.of true), ?_, ?_⟩
    · rw [NonemptySet.mem_map_iff]
      exact ⟨(true, true), (NonemptySet.mem_singleton_iff _ _).mpr rfl, rfl⟩
    · rw [id_eq, Monad.nonemptySetRightStrength_dstLeft_apply]
      exact ⟨Set.mem_univ true, Set.mem_univ false⟩
  have hlhs : ((true, false) : Bool × Bool) ∈
      ((nonemptySetFairCoin ≫ Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool]).of true).1 :=
    heq.mpr hrhs
  have hval2 : ((nonemptySetFairCoin ≫ Δ[Kleisli.mk Monad.nonemptySetMonad.{0} Bool]).of true) =
      NonemptySet.bind
        (NonemptySet.map (fun b : Bool ↦ NonemptySet.singleton (b, b))
          (⟨Set.univ, Set.univ_nonempty⟩ : NonemptySet Bool))
        _root_.id := rfl
  rw [hval2, NonemptySet.mem_bind_iff] at hlhs
  rcases hlhs with ⟨_, hb1, hb2⟩
  rw [NonemptySet.mem_map_iff] at hb1
  rcases hb1 with ⟨b, _, rfl⟩
  rw [id_eq, NonemptySet.mem_singleton_iff, Prod.mk.injEq] at hb2
  exact Bool.noConfusion (hb2.1.trans hb2.2.symm)

end MarkovCategory

end NonemptySetWitness

end CategoryTheory
