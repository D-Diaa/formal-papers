/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
public import PaperLib.CategoryTheory.Monoidal.MonoidalMonad

/-!
# Monoidal, Braided, Symmetric, and Copy-Discard Structures on Kleisli Categories

For any monad `T : Monad C` on a monoidal category `C`, a monoidal monad structure on `T`
(`[(T : C ⥤ C).LaxMonoidal]`, `[T.IsMonoidal]`) canonically equips the Kleisli category
`Kleisli T` with a monoidal category structure `Kleisli.instMonoidalCategory` in which the free
functor `Adjunction.toKleisli T : C ⥤ Kleisli T` is strict strong monoidal
(`Kleisli.instMonoidalToKleisli`).

When `C` is braided (respectively symmetric) and `T` is a symmetric monoidal monad
(`[(T : C ⥤ C).LaxBraided]`, `[T.IsSymmMonoidal]`), `Kleisli T` inherits a braided
(`Kleisli.instBraidedCategory`) respectively symmetric (`Kleisli.instSymmetricCategory`) monoidal
structure making `Adjunction.toKleisli T` a braided monoidal functor
(`Kleisli.instBraidedToKleisli`).

Moreover, when `C` is a copy-discard category (`CopyDiscardCategory C`) and `T` is a symmetric
monoidal monad, every object of `Kleisli T` inherits a canonical commutative comonoid structure
via `Adjunction.toKleisli T`, making `Kleisli T` a copy-discard category
(`Kleisli.instCopyDiscardCategory`) for which every pure morphism `(Adjunction.toKleisli T).map f`
coming from a deterministic morphism `f` in `C` is deterministic. We illustrate this on `Type 0`
with the commutative writer monad `writerTypeMonad ℕ`, exhibiting distinct deterministic and
non-copyable endomorphisms on `Bool`. All constructions and proofs are carried out under
standard Lean axioms.

## Main definitions

* `CategoryTheory.Kleisli.instMonoidalCategory`, `CategoryTheory.Kleisli.instMonoidalToKleisli`:
  monoidal category structure on `Kleisli T` and strict monoidality of `Adjunction.toKleisli T`.
* `CategoryTheory.Kleisli.instBraidedCategory`, `CategoryTheory.Kleisli.instBraidedToKleisli`,
  `CategoryTheory.Kleisli.instSymmetricCategory`: braided and symmetric monoidal structures on
  `Kleisli T` and braided monoidality of `Adjunction.toKleisli T`.
* `CategoryTheory.Kleisli.instComonObj`, `CategoryTheory.Kleisli.instIsCommComonObj`,
  `CategoryTheory.Kleisli.instCopyDiscardCategory`,
  `CategoryTheory.Kleisli.isComonHom_toKleisli_map`: copy-discard structure on `Kleisli T` and
  preservation of deterministic morphisms under `Adjunction.toKleisli T`.

## Main results

* `CategoryTheory.Kleisli.tensorObj_of`, `CategoryTheory.Kleisli.tensorUnit_of`,
  `CategoryTheory.Kleisli.tensorHom_of`, `CategoryTheory.Kleisli.whiskerLeft_of`,
  `CategoryTheory.Kleisli.whiskerRight_of`, `CategoryTheory.Kleisli.associator_hom_of`,
  `CategoryTheory.Kleisli.associator_inv_of`, `CategoryTheory.Kleisli.leftUnitor_hom_of`,
  `CategoryTheory.Kleisli.leftUnitor_inv_of`, `CategoryTheory.Kleisli.rightUnitor_hom_of`,
  `CategoryTheory.Kleisli.rightUnitor_inv_of`, `CategoryTheory.Kleisli.toKleisli_ε`,
  `CategoryTheory.Kleisli.toKleisli_η`, `CategoryTheory.Kleisli.toKleisli_μ`,
  `CategoryTheory.Kleisli.toKleisli_δ`, `CategoryTheory.Kleisli.braiding_hom_of`,
  `CategoryTheory.Kleisli.braiding_inv_of`, `CategoryTheory.Kleisli.counit_of`,
  `CategoryTheory.Kleisli.comul_of`: `@[simp]` evaluation lemmas for underlying objects and
  morphisms in `Kleisli T`.
* `CategoryTheory.Kleisli.writerTypeMonad_nat_kleisli_copyDiscard`,
  `CategoryTheory.Kleisli.nontrivial_hom_writerTypeMonad_nat_bool`,
  `CategoryTheory.Kleisli.isComonHom_writerTypeMonad_nat_id_bool`,
  `CategoryTheory.Kleisli.not_copyable_writerTypeMonad_nat_double_bool`: concrete `[Nontrivial]`
  witnesses on `Kleisli (writerTypeMonad ℕ)` separating deterministic and non-copyable morphisms.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer (1971), doi:10.1007/978-1-4612-9839-7.
* F. Borceux, *Handbook of Categorical Algebra*, Vol. 2, Cambridge Univ. Press (1994),
  doi:10.1017/cbo9780511525865.
* A. Kock, *Monads on symmetric monoidal closed categories*, Arch. Math. 21 (1970), 1–10,
  doi:10.1007/bf01220868.
* A. Kock, *Strong functors and monoidal monads*, Arch. Math. 23 (1972), 113–120,
  doi:10.1007/bf01304852.
* T. Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Adv. Math. 370 (2020), 107239, doi:10.1016/j.aim.2020.107239.
-/

public section

universe v u

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.BraidedCategory
open CategoryTheory.SymmetricCategory CategoryTheory.ComonObj

namespace CategoryTheory.Kleisli

section

variable {C : Type u} [Category.{v} C] {T : Monad C}

private lemma η_comp_map_comp_μ {A B : C} (g : A ⟶ T.obj B) :
    T.η.app A ≫ T.map g ≫ T.μ.app B = g := by
  slice_lhs 1 2 => rw [← T.η.naturality]
  dsimp
  rw [Category.assoc, T.left_unit, Category.comp_id]

end

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable {T : Monad C} [(T : C ⥤ C).LaxMonoidal] [T.IsMonoidal]

private lemma kleisli_tensorHom_comp_aux
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Kleisli T}
    (f₁ : X₁.of ⟶ T.obj Y₁.of) (f₂ : X₂.of ⟶ T.obj Y₂.of)
    (g₁ : Y₁.of ⟶ T.obj Z₁.of) (g₂ : Y₂.of ⟶ T.obj Z₂.of) :
    ((f₁ ⊗ₘ f₂) ≫ LaxMonoidal.μ (T : C ⥤ C) Y₁.of Y₂.of) ≫
        T.map ((g₁ ⊗ₘ g₂) ≫ LaxMonoidal.μ (T : C ⥤ C) Z₁.of Z₂.of) ≫
          T.μ.app (Z₁.of ⊗ Z₂.of) =
      ((f₁ ≫ T.map g₁ ≫ T.μ.app Z₁.of) ⊗ₘ (f₂ ≫ T.map g₂ ≫ T.μ.app Z₂.of)) ≫
        LaxMonoidal.μ (T : C ⥤ C) Z₁.of Z₂.of := by
  rw [Functor.map_comp, Category.assoc]
  slice_lhs 2 3 => rw [← LaxMonoidal.μ_natural]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [Monad.μ_app_tensor_comp_μ]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

private lemma toKleisli_whiskerRight_mk {A B : C} (u : A ⟶ B) (D : C) :
    (Kleisli.Hom.mk
        ((((Adjunction.toKleisli T).map u).of ⊗ₘ T.η.app D) ≫
          LaxMonoidal.μ (T : C ⥤ C) B D) :
        Kleisli.mk T (A ⊗ D) ⟶ Kleisli.mk T (B ⊗ D)) =
      (Adjunction.toKleisli T).map (u ▷ D) := by
  apply Kleisli.hom_ext
  dsimp [Adjunction.toKleisli]
  rw [← Category.id_comp (T.η.app D), ← tensorHom_comp_tensorHom_assoc,
    Monad.η_app_tensor_comp_μ]
  simp only [Functor.id_obj, tensorHom_id]

private lemma toKleisli_whiskerLeft_mk (A : C) {B D : C} (u : B ⟶ D) :
    (Kleisli.Hom.mk
        ((T.η.app A ⊗ₘ ((Adjunction.toKleisli T).map u).of) ≫
          LaxMonoidal.μ (T : C ⥤ C) A D) :
        Kleisli.mk T (A ⊗ B) ⟶ Kleisli.mk T (A ⊗ D)) =
      (Adjunction.toKleisli T).map (A ◁ u) := by
  apply Kleisli.hom_ext
  dsimp [Adjunction.toKleisli]
  rw [← Category.id_comp (T.η.app A), ← tensorHom_comp_tensorHom_assoc,
    Monad.η_app_tensor_comp_μ]
  simp only [Functor.id_obj, id_tensorHom]

/-- Monoidal category structure on the Kleisli category `Kleisli T` of a monoidal monad `T`. -/
scoped instance instMonoidalCategory : MonoidalCategory (Kleisli T) where
  tensorObj X Y := .mk T (X.of ⊗ Y.of)
  tensorUnit := .mk T (𝟙_ C)
  tensorHom {_ Y₁ _ Y₂} f g :=
    .mk <| (f.of ⊗ₘ g.of) ≫ LaxMonoidal.μ (T : C ⥤ C) Y₁.of Y₂.of
  whiskerLeft X {_ Y₂} g :=
    .mk <| (T.η.app X.of ⊗ₘ g.of) ≫ LaxMonoidal.μ (T : C ⥤ C) X.of Y₂.of
  whiskerRight {_ X₂} f Y :=
    .mk <| (f.of ⊗ₘ T.η.app Y.of) ≫ LaxMonoidal.μ (T : C ⥤ C) X₂.of Y.of
  associator X Y Z := (Adjunction.toKleisli T).mapIso (α_ X.of Y.of Z.of)
  leftUnitor X := (Adjunction.toKleisli T).mapIso (λ_ X.of)
  rightUnitor X := (Adjunction.toKleisli T).mapIso (ρ_ X.of)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    apply Kleisli.hom_ext
    have h := kleisli_tensorHom_comp_aux (X₂ := X₂) (Y₂ := X₂) (Z₂ := Y₂)
      f.of (T.η.app X₂.of) (T.η.app Y₁.of) g.of
    dsimp
    rw [h, T.right_unit, Category.comp_id, η_comp_map_comp_μ]
  id_tensorHom_id X₁ X₂ := by
    apply Kleisli.hom_ext
    exact Monad.η_app_tensor_comp_μ T X₁.of X₂.of
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply Kleisli.hom_ext
    exact kleisli_tensorHom_comp_aux f₁.of f₂.of g₁.of g₂.of
  whiskerLeft_id X Y := by
    apply Kleisli.hom_ext
    exact Monad.η_app_tensor_comp_μ T X.of Y.of
  id_whiskerRight X Y := by
    apply Kleisli.hom_ext
    exact Monad.η_app_tensor_comp_μ T X.of Y.of
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply Kleisli.hom_ext
    dsimp [Adjunction.toKleisli]
    slice_rhs 2 4 => rw [η_comp_map_comp_μ]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    slice_lhs 1 1 =>
      rw [← Category.comp_id f₃.of, ← tensorHom_comp_tensorHom]
    rw [Category.assoc, Category.assoc, tensorHom_id]
    slice_rhs 2 2 =>
      rw [← Category.comp_id f₁.of, ← tensorHom_comp_tensorHom]
    rw [id_tensorHom]
    simp only [Category.assoc]
    rw [LaxMonoidal.associativity, ← associator_naturality_assoc]
  leftUnitor_naturality {X Y} f := by
    apply Kleisli.hom_ext
    dsimp [Adjunction.toKleisli]
    slice_rhs 2 4 => rw [η_comp_map_comp_μ]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    rw [Monad.η_app_unit_eq_ε]
    slice_lhs 1 1 =>
      rw [← Category.id_comp (LaxMonoidal.ε (T : C ⥤ C)), ← Category.comp_id f.of,
        ← tensorHom_comp_tensorHom]
    rw [Category.assoc, Category.assoc, id_tensorHom, tensorHom_id,
      ← LaxMonoidal.left_unitality, leftUnitor_naturality]
  rightUnitor_naturality {X Y} f := by
    apply Kleisli.hom_ext
    dsimp [Adjunction.toKleisli]
    slice_rhs 2 4 => rw [η_comp_map_comp_μ]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    rw [Monad.η_app_unit_eq_ε]
    slice_lhs 1 1 =>
      rw [← Category.id_comp (LaxMonoidal.ε (T : C ⥤ C)), ← Category.comp_id f.of,
        ← tensorHom_comp_tensorHom]
    rw [Category.assoc, Category.assoc, tensorHom_id, id_tensorHom,
      ← LaxMonoidal.right_unitality, rightUnitor_naturality]
  pentagon W X Y Z := by
    dsimp only [Functor.mapIso_hom]
    rw [toKleisli_whiskerRight_mk, toKleisli_whiskerLeft_mk, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, MonoidalCategory.pentagon]
  triangle X Y := by
    dsimp only [Functor.mapIso_hom]
    rw [toKleisli_whiskerRight_mk, toKleisli_whiskerLeft_mk, ← Functor.map_comp,
      MonoidalCategory.triangle]

/-- Underlying object of `X ⊗ Y` in `Kleisli T`. -/
@[simp]
lemma tensorObj_of (X Y : Kleisli T) : (X ⊗ Y).of = X.of ⊗ Y.of := rfl

/-- Underlying object of `𝟙_ (Kleisli T)`. -/
@[simp]
lemma tensorUnit_of : (𝟙_ (Kleisli T)).of = 𝟙_ C := rfl

/-- Underlying morphism of `f ⊗ₘ g` in `Kleisli T`. -/
@[simp]
lemma tensorHom_of {X₁ Y₁ X₂ Y₂ : Kleisli T} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).of = (f.of ⊗ₘ g.of) ≫ LaxMonoidal.μ (T : C ⥤ C) Y₁.of Y₂.of := rfl

/-- Underlying morphism of `X ◁ g` in `Kleisli T`. -/
@[simp]
lemma whiskerLeft_of (X : Kleisli T) {Y₁ Y₂ : Kleisli T} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).of = (T.η.app X.of ⊗ₘ g.of) ≫ LaxMonoidal.μ (T : C ⥤ C) X.of Y₂.of := rfl

/-- Underlying morphism of `f ▷ Y` in `Kleisli T`. -/
@[simp]
lemma whiskerRight_of {X₁ X₂ : Kleisli T} (f : X₁ ⟶ X₂) (Y : Kleisli T) :
    (f ▷ Y).of = (f.of ⊗ₘ T.η.app Y.of) ≫ LaxMonoidal.μ (T : C ⥤ C) X₂.of Y.of := rfl

/-- Underlying morphism of `(α_ X Y Z).hom` in `Kleisli T`. -/
@[simp]
lemma associator_hom_of (X Y Z : Kleisli T) :
    (α_ X Y Z).hom.of = (α_ X.of Y.of Z.of).hom ≫ T.η.app (X.of ⊗ (Y.of ⊗ Z.of)) := rfl

/-- Underlying morphism of `(α_ X Y Z).inv` in `Kleisli T`. -/
@[simp]
lemma associator_inv_of (X Y Z : Kleisli T) :
    (α_ X Y Z).inv.of = (α_ X.of Y.of Z.of).inv ≫ T.η.app ((X.of ⊗ Y.of) ⊗ Z.of) := rfl

/-- Underlying morphism of `(λ_ X).hom` in `Kleisli T`. -/
@[simp]
lemma leftUnitor_hom_of (X : Kleisli T) :
    (λ_ X).hom.of = (λ_ X.of).hom ≫ T.η.app X.of := rfl

/-- Underlying morphism of `(λ_ X).inv` in `Kleisli T`. -/
@[simp]
lemma leftUnitor_inv_of (X : Kleisli T) :
    (λ_ X).inv.of = (λ_ X.of).inv ≫ T.η.app (𝟙_ C ⊗ X.of) := rfl

/-- Underlying morphism of `(ρ_ X).hom` in `Kleisli T`. -/
@[simp]
lemma rightUnitor_hom_of (X : Kleisli T) :
    (ρ_ X).hom.of = (ρ_ X.of).hom ≫ T.η.app X.of := rfl

/-- Underlying morphism of `(ρ_ X).inv` in `Kleisli T`. -/
@[simp]
lemma rightUnitor_inv_of (X : Kleisli T) :
    (ρ_ X).inv.of = (ρ_ X.of).inv ≫ T.η.app (X.of ⊗ 𝟙_ C) := rfl

/-- The canonical left-adjoint functor `Adjunction.toKleisli T : C ⥤ Kleisli T` is strict
strong monoidal. -/
scoped instance instMonoidalToKleisli : (Adjunction.toKleisli T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' ↦ by
        dsimp only [Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp]
        exact toKleisli_whiskerRight_mk f X'
      μIso_hom_natural_right := fun {X Y} X' f ↦ by
        dsimp only [Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp]
        exact toKleisli_whiskerLeft_mk X' f
      associativity := fun X Y Z ↦ by
        apply Kleisli.hom_ext
        simp [Adjunction.toKleisli]
      left_unitality := fun X ↦ by
        apply Kleisli.hom_ext
        simp [Adjunction.toKleisli]
      right_unitality := fun X ↦ by
        apply Kleisli.hom_ext
        simp [Adjunction.toKleisli] }

/-- Unit comparator `ε` of `Adjunction.toKleisli T` is the identity. -/
@[simp]
lemma toKleisli_ε :
    LaxMonoidal.ε (Adjunction.toKleisli T) = 𝟙 (𝟙_ (Kleisli T)) := rfl

/-- Counit comparator `η` of `Adjunction.toKleisli T` is the identity. -/
@[simp]
lemma toKleisli_η :
    OplaxMonoidal.η (Adjunction.toKleisli T) = 𝟙 (𝟙_ (Kleisli T)) := rfl

/-- Tensorator `μ` of `Adjunction.toKleisli T` is the identity. -/
@[simp]
lemma toKleisli_μ (X Y : C) :
    LaxMonoidal.μ (Adjunction.toKleisli T) X Y = 𝟙 (Kleisli.mk T (X ⊗ Y)) := rfl

/-- Cotensorator `δ` of `Adjunction.toKleisli T` is the identity. -/
@[simp]
lemma toKleisli_δ (X Y : C) :
    OplaxMonoidal.δ (Adjunction.toKleisli T) X Y = 𝟙 (Kleisli.mk T (X ⊗ Y)) := rfl

private lemma toKleisli_map_whiskerLeft (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    (Adjunction.toKleisli T).map (X ◁ g) =
      (Adjunction.toKleisli T).obj X ◁ (Adjunction.toKleisli T).map g :=
  (toKleisli_whiskerLeft_mk X g).symm

private lemma toKleisli_map_whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    (Adjunction.toKleisli T).map (f ▷ Y) =
      (Adjunction.toKleisli T).map f ▷ (Adjunction.toKleisli T).obj Y :=
  (toKleisli_whiskerRight_mk f Y).symm

private lemma toKleisli_map_tensor {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (Adjunction.toKleisli T).map (f ⊗ₘ g) =
      (Adjunction.toKleisli T).map f ⊗ₘ (Adjunction.toKleisli T).map g := by
  apply Kleisli.hom_ext
  dsimp [Adjunction.toKleisli]
  rw [← tensorHom_comp_tensorHom_assoc, Monad.η_app_tensor_comp_μ]

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
variable {T : Monad C} [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal]

/-- Braided monoidal category structure on `Kleisli T` for a symmetric monoidal monad `T`. -/
scoped instance instBraidedCategory : BraidedCategory (Kleisli T) where
  braiding X Y := (Adjunction.toKleisli T).mapIso (β_ X.of Y.of)
  braiding_naturality_right X {Y Z} f := by
    apply Kleisli.hom_ext
    dsimp [Adjunction.toKleisli]
    slice_rhs 2 4 => rw [η_comp_map_comp_μ]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    rw [LaxBraided.braided, braiding_naturality_assoc]
  braiding_naturality_left {X Y} f Z := by
    apply Kleisli.hom_ext
    dsimp [Adjunction.toKleisli]
    slice_rhs 2 4 => rw [η_comp_map_comp_μ]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    rw [LaxBraided.braided, braiding_naturality_assoc]
  hexagon_forward X Y Z := by
    have hwR :
        ((Adjunction.toKleisli T).map (β_ X.of Y.of).hom ▷ Z) =
          (Adjunction.toKleisli T).map ((β_ X.of Y.of).hom ▷ Z.of) :=
      (toKleisli_map_whiskerRight (β_ X.of Y.of).hom Z.of).symm
    have hwL :
        (Y ◁ (Adjunction.toKleisli T).map (β_ X.of Z.of).hom) =
          (Adjunction.toKleisli T).map (Y.of ◁ (β_ X.of Z.of).hom) :=
      (toKleisli_map_whiskerLeft Y.of (β_ X.of Z.of).hom).symm
    change (Adjunction.toKleisli T).map (α_ X.of Y.of Z.of).hom ≫
        (Adjunction.toKleisli T).map (β_ X.of (Y.of ⊗ Z.of)).hom ≫
        (Adjunction.toKleisli T).map (α_ Y.of Z.of X.of).hom =
      ((Adjunction.toKleisli T).map (β_ X.of Y.of).hom ▷ Z) ≫
        (Adjunction.toKleisli T).map (α_ Y.of X.of Z.of).hom ≫
        (Y ◁ (Adjunction.toKleisli T).map (β_ X.of Z.of).hom)
    rw [hwR, hwL, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, hexagon_forward]
  hexagon_reverse X Y Z := by
    have hwL :
        (X ◁ (Adjunction.toKleisli T).map (β_ Y.of Z.of).hom) =
          (Adjunction.toKleisli T).map (X.of ◁ (β_ Y.of Z.of).hom) :=
      (toKleisli_map_whiskerLeft X.of (β_ Y.of Z.of).hom).symm
    have hwR :
        ((Adjunction.toKleisli T).map (β_ X.of Z.of).hom ▷ Y) =
          (Adjunction.toKleisli T).map ((β_ X.of Z.of).hom ▷ Y.of) :=
      (toKleisli_map_whiskerRight (β_ X.of Z.of).hom Y.of).symm
    change (Adjunction.toKleisli T).map (α_ X.of Y.of Z.of).inv ≫
        (Adjunction.toKleisli T).map (β_ (X.of ⊗ Y.of) Z.of).hom ≫
        (Adjunction.toKleisli T).map (α_ Z.of X.of Y.of).inv =
      (X ◁ (Adjunction.toKleisli T).map (β_ Y.of Z.of).hom) ≫
        (Adjunction.toKleisli T).map (α_ X.of Z.of Y.of).inv ≫
        ((Adjunction.toKleisli T).map (β_ X.of Z.of).hom ▷ Y)
    rw [hwL, hwR, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, hexagon_reverse]

/-- Underlying morphism of `(β_ X Y).hom` in `Kleisli T`. -/
@[simp]
lemma braiding_hom_of (X Y : Kleisli T) :
    (β_ X Y).hom.of = (β_ X.of Y.of).hom ≫ T.η.app (Y.of ⊗ X.of) := rfl

/-- Underlying morphism of `(β_ X Y).inv` in `Kleisli T`. -/
@[simp]
lemma braiding_inv_of (X Y : Kleisli T) :
    (β_ X Y).inv.of = (β_ X.of Y.of).inv ≫ T.η.app (X.of ⊗ Y.of) := rfl

/-- The free functor `Adjunction.toKleisli T : C ⥤ Kleisli T` is braided monoidal. -/
scoped instance instBraidedToKleisli : (Adjunction.toKleisli T).Braided where
  braided X Y := by
    apply Kleisli.hom_ext
    rw [toKleisli_μ, toKleisli_μ]
    dsimp [Adjunction.toKleisli]
    simp only [Functor.map_comp, Category.assoc, T.right_unit, Category.comp_id]
    simpa only [Functor.id_map] using (T.η.naturality (β_ X Y).hom).symm

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]
variable {T : Monad C} [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal]

/-- Symmetric monoidal category structure on `Kleisli T` for a symmetric monoidal monad `T`. -/
scoped instance instSymmetricCategory : SymmetricCategory (Kleisli T) where
  symmetry X Y := by
    have h :
        (Adjunction.toKleisli T).map (β_ X.of Y.of).hom ≫
            (Adjunction.toKleisli T).map (β_ Y.of X.of).hom =
          𝟙 (Kleisli.mk T (X.of ⊗ Y.of)) := by
      rw [← Functor.map_comp, symmetry, Functor.map_id]
      rfl
    exact h

end Symmetric

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
variable {T : Monad C} [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal]

/-- Canonical comonoid object structure on `X : Kleisli T` lifted along
`Adjunction.toKleisli T`. -/
scoped instance instComonObj (X : Kleisli T) : ComonObj X where
  counit := (Adjunction.toKleisli T).map ε[X.of]
  comul := (Adjunction.toKleisli T).map Δ[X.of]
  counit_comul := by
    have hw :
        ((Adjunction.toKleisli T).map ε[X.of] ▷ X) =
          (Adjunction.toKleisli T).map (ε[X.of] ▷ X.of) :=
      (toKleisli_map_whiskerRight ε[X.of] X.of).symm
    change (Adjunction.toKleisli T).map Δ[X.of] ≫
        ((Adjunction.toKleisli T).map ε[X.of] ▷ X) =
      (Adjunction.toKleisli T).map (λ_ X.of).inv
    rw [hw, ← Functor.map_comp, ComonObj.counit_comul]
  comul_counit := by
    have hw :
        (X ◁ (Adjunction.toKleisli T).map ε[X.of]) =
          (Adjunction.toKleisli T).map (X.of ◁ ε[X.of]) :=
      (toKleisli_map_whiskerLeft X.of ε[X.of]).symm
    change (Adjunction.toKleisli T).map Δ[X.of] ≫
        (X ◁ (Adjunction.toKleisli T).map ε[X.of]) =
      (Adjunction.toKleisli T).map (ρ_ X.of).inv
    rw [hw, ← Functor.map_comp, ComonObj.comul_counit]
  comul_assoc := by
    have hwL :
        (X ◁ (Adjunction.toKleisli T).map Δ[X.of]) =
          (Adjunction.toKleisli T).map (X.of ◁ Δ[X.of]) :=
      (toKleisli_map_whiskerLeft X.of Δ[X.of]).symm
    have hwR :
        ((Adjunction.toKleisli T).map Δ[X.of] ▷ X) =
          (Adjunction.toKleisli T).map (Δ[X.of] ▷ X.of) :=
      (toKleisli_map_whiskerRight Δ[X.of] X.of).symm
    change (Adjunction.toKleisli T).map Δ[X.of] ≫
        (X ◁ (Adjunction.toKleisli T).map Δ[X.of]) =
      (Adjunction.toKleisli T).map Δ[X.of] ≫
        ((Adjunction.toKleisli T).map Δ[X.of] ▷ X) ≫
        (Adjunction.toKleisli T).map (α_ X.of X.of X.of).hom
    rw [hwL, hwR, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ComonObj.comul_assoc]

/-- Underlying morphism of the counit `ε[X]` in `Kleisli T`. -/
@[simp]
lemma counit_of (X : Kleisli T) : ε[X].of = ε[X.of] ≫ T.η.app (𝟙_ C) := rfl

/-- Underlying morphism of the comultiplication `Δ[X]` in `Kleisli T`. -/
@[simp]
lemma comul_of (X : Kleisli T) : Δ[X].of = Δ[X.of] ≫ T.η.app (X.of ⊗ X.of) := rfl

/-- Commutative comonoid instance on every object `X : Kleisli T`. -/
scoped instance instIsCommComonObj (X : Kleisli T) : IsCommComonObj X where
  comul_comm := by
    change (Adjunction.toKleisli T).map Δ[X.of] ≫
        (Adjunction.toKleisli T).map (β_ X.of X.of).hom =
      (Adjunction.toKleisli T).map Δ[X.of]
    rw [← Functor.map_comp, IsCommComonObj.comul_comm]

private lemma toKleisli_map_tensorμ (X₁ X₂ Y₁ Y₂ : C) :
    (Adjunction.toKleisli T).map (tensorμ X₁ X₂ Y₁ Y₂) =
      tensorμ (Kleisli.mk T X₁) (Kleisli.mk T X₂) (Kleisli.mk T Y₁) (Kleisli.mk T Y₂) := by
  dsimp only [tensorμ]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    toKleisli_map_whiskerLeft, toKleisli_map_whiskerLeft, toKleisli_map_whiskerRight,
    toKleisli_map_whiskerLeft]
  rfl

/-- Copy-discard category structure on `Kleisli T` for a symmetric monoidal monad `T` over a
copy-discard category `C`. -/
scoped instance instCopyDiscardCategory : CopyDiscardCategory (Kleisli T) where
  comonObj := instComonObj
  isCommComonObj := instIsCommComonObj
  copy_tensor X Y := by
    have hΔ : (Δ[X] ⊗ₘ Δ[Y]) =
        (Adjunction.toKleisli T).map (Δ[X.of] ⊗ₘ Δ[Y.of]) :=
      (toKleisli_map_tensor Δ[X.of] Δ[Y.of]).symm
    rw [hΔ, ← toKleisli_map_tensorμ X.of X.of Y.of Y.of, ← Functor.map_comp,
      ← CopyDiscardCategory.copy_tensor]
    apply Kleisli.hom_ext
    simp [comul_of, Adjunction.toKleisli]
  discard_tensor X Y := by
    have hε : (ε[X] ⊗ₘ ε[Y]) =
        (Adjunction.toKleisli T).map (ε[X.of] ⊗ₘ ε[Y.of]) :=
      (toKleisli_map_tensor ε[X.of] ε[Y.of]).symm
    have hL : (λ_ (𝟙_ (Kleisli T))).hom = (Adjunction.toKleisli T).map (λ_ (𝟙_ C)).hom := rfl
    rw [hε, hL, ← Functor.map_comp, ← CopyDiscardCategory.discard_tensor]
    apply Kleisli.hom_ext
    simp [counit_of, Adjunction.toKleisli]
  copy_unit := by
    change (Adjunction.toKleisli T).map Δ[𝟙_ C] =
      (Adjunction.toKleisli T).map (λ_ (𝟙_ C)).inv
    rw [CopyDiscardCategory.copy_unit]
  discard_unit := by
    change (Adjunction.toKleisli T).map ε[𝟙_ C] = 𝟙 (Kleisli.mk T (𝟙_ C))
    rw [CopyDiscardCategory.discard_unit, Functor.map_id]
    rfl

/-- Every comonoid morphism (in particular, every deterministic morphism) in `C` maps under
`Adjunction.toKleisli T` to a comonoid morphism (deterministic morphism) in `Kleisli T`. -/
scoped instance isComonHom_toKleisli_map {X Y : C} (f : X ⟶ Y) [IsComonHom f] :
    IsComonHom ((Adjunction.toKleisli T).map f) where
  hom_counit := by
    change (Adjunction.toKleisli T).map f ≫ (Adjunction.toKleisli T).map ε[Y] =
      (Adjunction.toKleisli T).map ε[X]
    rw [← Functor.map_comp, IsComonHom.hom_counit]
  hom_comul := by
    have ht : ((Adjunction.toKleisli T).map f ⊗ₘ (Adjunction.toKleisli T).map f) =
        (Adjunction.toKleisli T).map (f ⊗ₘ f) :=
      (toKleisli_map_tensor f f).symm
    change (Adjunction.toKleisli T).map f ≫ (Adjunction.toKleisli T).map Δ[Y] =
      (Adjunction.toKleisli T).map Δ[X] ≫
        ((Adjunction.toKleisli T).map f ⊗ₘ (Adjunction.toKleisli T).map f)
    rw [ht, ← Functor.map_comp, ← Functor.map_comp, IsComonHom.hom_comul]

end CopyDiscard

section Witnesses

/-- Concrete `[Nontrivial]` copy-discard witness on `Type 0`: the Kleisli category of the
commutative writer monad `writerTypeMonad ℕ` carries a canonical `CopyDiscardCategory`
structure. -/
theorem writerTypeMonad_nat_kleisli_copyDiscard :
    let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
    let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
    let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
    Nonempty (CopyDiscardCategory (Kleisli (Monad.writerTypeMonad ℕ))) := by
  let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
  let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
  let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
  let _ : CopyDiscardCategory (Type 0) := CartesianCopyDiscard.ofCartesianMonoidalCategory
  exact ⟨instCopyDiscardCategory⟩

/-- Non-degeneracy of the Kleisli hom-set on `Bool` for `writerTypeMonad ℕ`: the pure identity
and the `2`-scaled Kleisli endomorphism are distinct. -/
theorem nontrivial_hom_writerTypeMonad_nat_bool :
    Nontrivial
      (Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⟶
        Kleisli.mk (Monad.writerTypeMonad ℕ) Bool) := by
  refine ⟨⟨𝟙 (Kleisli.mk (Monad.writerTypeMonad ℕ) Bool),
    Kleisli.Hom.mk (TypeCat.ofHom fun b : Bool ↦ (2, b)), fun h ↦ ?_⟩⟩
  have hev := congr_arg (fun k : Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⟶
    Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ↦ (k.of true).1) h
  have h12 : (1 : ℕ) = 2 := hev
  omega

/-- The identity morphism on `Bool` in `Kleisli (writerTypeMonad ℕ)` is deterministic
(`IsComonHom`). -/
theorem isComonHom_writerTypeMonad_nat_id_bool :
    let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
    let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
    let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
    let _ : CopyDiscardCategory (Type 0) := CartesianCopyDiscard.ofCartesianMonoidalCategory
    let _ := instCopyDiscardCategory (T := Monad.writerTypeMonad ℕ)
    IsComonHom (𝟙 (Kleisli.mk (Monad.writerTypeMonad ℕ) Bool)) := by
  let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
  let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
  let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
  let _ : CopyDiscardCategory (Type 0) := CartesianCopyDiscard.ofCartesianMonoidalCategory
  let _ := instCopyDiscardCategory (T := Monad.writerTypeMonad ℕ)
  infer_instance

/-- Concrete separation witness on `Bool` in `Kleisli (writerTypeMonad ℕ)`: scaling the writer
weight by `2` yields a morphism that fails copyability (`f ≫ Δ ≠ Δ ≫ (f ⊗ₘ f)`), hence is
not deterministic (`¬ IsComonHom f`). -/
theorem not_copyable_writerTypeMonad_nat_double_bool :
    let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
    let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
    let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
    let _ : CopyDiscardCategory (Type 0) := CartesianCopyDiscard.ofCartesianMonoidalCategory
    let _ := instCopyDiscardCategory (T := Monad.writerTypeMonad ℕ)
    let f : Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⟶
        Kleisli.mk (Monad.writerTypeMonad ℕ) Bool :=
      Kleisli.Hom.mk (TypeCat.ofHom fun b : Bool ↦ (2, b))
    f ≫ Δ[Kleisli.mk (Monad.writerTypeMonad ℕ) Bool] ≠
        Δ[Kleisli.mk (Monad.writerTypeMonad ℕ) Bool] ≫ (f ⊗ₘ f) ∧
      ¬ IsComonHom f := by
  let _ := Monad.MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
  let _ := Monad.MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ
  let _ := instMonoidalCategory (T := Monad.writerTypeMonad ℕ)
  let _ : CopyDiscardCategory (Type 0) := CartesianCopyDiscard.ofCartesianMonoidalCategory
  let _ := instCopyDiscardCategory (T := Monad.writerTypeMonad ℕ)
  let f : Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⟶
      Kleisli.mk (Monad.writerTypeMonad ℕ) Bool :=
    Kleisli.Hom.mk (TypeCat.ofHom fun b : Bool ↦ (2, b))
  have hneq :
      f ≫ Δ[Kleisli.mk (Monad.writerTypeMonad ℕ) Bool] ≠
        Δ[Kleisli.mk (Monad.writerTypeMonad ℕ) Bool] ≫ (f ⊗ₘ f) := by
    intro h
    have hev := congr_arg (fun k : Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⟶
      Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ⊗
        Kleisli.mk (Monad.writerTypeMonad ℕ) Bool ↦ (k.of true).1) h
    have hmul : (2 : ℕ) = 4 := hev
    omega
  exact ⟨hneq, fun hcom ↦ hneq hcom.hom_comul⟩

end Witnesses

end CategoryTheory.Kleisli
