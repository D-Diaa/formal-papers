module

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal Monads, Symmetric Monoidal Monads, and Kock's Equivalence

A **monoidal monad** (`CategoryTheory.Monad.IsMonoidal`) on a monoidal category `C` is a monad
`T : Monad C` equipped with a lax monoidal structure `[(T : C ⥤ C).LaxMonoidal]` whose unit `T.η`
and multiplication `T.μ` are monoidal natural transformations (`NatTrans.IsMonoidal`). When `C` is
symmetric monoidal and `T` is lax braided (`[(T : C ⥤ C).LaxBraided]`), `T` is a **symmetric
monoidal monad** (`CategoryTheory.Monad.IsSymmMonoidal`).

Following Kock (1970, 1972), symmetric monoidal monads on a symmetric monoidal category `C` are
canonically equivalent to commutative strong monads (`CategoryTheory.Monad.RightStrength`
satisfying `RightStrength.IsCommutative`).

## Main declarations

* `CategoryTheory.Monad.IsMonoidal`, `CategoryTheory.Monad.isMonoidal_iff`:
  monoidal monad predicate and unpacked `@[reassoc]` coherence laws `η_app_unit_eq_ε`,
  `η_app_tensor_comp_μ`, `μ_app_unit_eq`, `μ_app_tensor_comp_μ`.
* `CategoryTheory.Monad.IsSymmMonoidal`, `CategoryTheory.Monad.isSymmMonoidal_iff`:
  symmetric monoidal monad predicate.
* `CategoryTheory.Monad.RightStrength.toLaxBraided`,
  `CategoryTheory.Monad.RightStrength.isSymmMonoidal_toLaxBraided`:
  symmetric monoidal monad induced by a commutative strong monad.
* `CategoryTheory.Monad.IsSymmMonoidal.toRightStrength`,
  `CategoryTheory.Monad.IsSymmMonoidal.isCommutative_toRightStrength`:
  commutative strong monad induced by a symmetric monoidal monad.
* `CategoryTheory.Monad.symmMonoidalEquivCommutativeRightStrength`:
  Kock's equivalence between symmetric monoidal monads and commutative strong monads.
* Concrete `[Nontrivial]` witnesses on `Type 0`: `Monad.id`, `writerTypeMonad ℕ` (symmetric
  monoidal), and `writerTypeMonad (FreeMonoid Bool)` (no compatible symmetric monoidal monad
  structure with product writer multiplication).
-/

public section

universe v u

open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.BraidedCategory
open CategoryTheory.SymmetricCategory

namespace CategoryTheory

namespace Monad

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monad `T : Monad C` equipped with a lax monoidal structure `[(T : C ⥤ C).LaxMonoidal]` is a
**monoidal monad** if both its unit `T.η` and its multiplication `T.μ` are monoidal natural
transformations. -/
class IsMonoidal (T : Monad C) [(T : C ⥤ C).LaxMonoidal] : Prop where
  /-- The monad unit `T.η : 𝟭 C ⟶ T` is a monoidal natural transformation. -/
  [isMonoidal_η : NatTrans.IsMonoidal T.η]
  /-- The monad multiplication `T.μ : T ⋙ T ⟶ T` is a monoidal natural transformation. -/
  [isMonoidal_μ : NatTrans.IsMonoidal T.μ]

attribute [instance] IsMonoidal.isMonoidal_η IsMonoidal.isMonoidal_μ

@[simp, grind =]
lemma isMonoidal_iff (T : Monad C) [(T : C ⥤ C).LaxMonoidal] :
    T.IsMonoidal ↔ NatTrans.IsMonoidal T.η ∧ NatTrans.IsMonoidal T.μ :=
  ⟨fun h ↦ ⟨h.isMonoidal_η, h.isMonoidal_μ⟩,
    fun ⟨h₁, h₂⟩ ↦ { isMonoidal_η := h₁, isMonoidal_μ := h₂ }⟩

section Axioms

variable (T : Monad C) [(T : C ⥤ C).LaxMonoidal] [T.IsMonoidal]

/-- First monoidal monad coherence: `T.η.app (𝟙_ C) = LaxMonoidal.ε (T : C ⥤ C)`. -/
@[reassoc]
lemma η_app_unit_eq_ε : T.η.app (𝟙_ C) = LaxMonoidal.ε (T : C ⥤ C) := by
  simpa using NatTrans.IsMonoidal.unit (τ := T.η)

/-- Second monoidal monad coherence:
`(T.η.app X ⊗ₘ T.η.app Y) ≫ LaxMonoidal.μ (T : C ⥤ C) X Y = T.η.app (X ⊗ Y)`. -/
@[reassoc]
lemma η_app_tensor_comp_μ (X Y : C) :
    (T.η.app X ⊗ₘ T.η.app Y) ≫ LaxMonoidal.μ (T : C ⥤ C) X Y = T.η.app (X ⊗ Y) := by
  simpa using (NatTrans.IsMonoidal.tensor (τ := T.η) X Y).symm

/-- Third monoidal monad coherence:
`LaxMonoidal.ε (T : C ⥤ C) ≫ (T : C ⥤ C).map (LaxMonoidal.ε (T : C ⥤ C)) ≫ T.μ.app (𝟙_ C) =
  LaxMonoidal.ε (T : C ⥤ C)`. -/
@[reassoc]
lemma μ_app_unit_eq :
    LaxMonoidal.ε (T : C ⥤ C) ≫ (T : C ⥤ C).map (LaxMonoidal.ε (T : C ⥤ C)) ≫
        T.μ.app (𝟙_ C) =
      LaxMonoidal.ε (T : C ⥤ C) := by
  simpa [Category.assoc] using NatTrans.IsMonoidal.unit (τ := T.μ)

/-- Fourth monoidal monad coherence:
`LaxMonoidal.μ (T : C ⥤ C) (T.obj X) (T.obj Y) ≫
    (T : C ⥤ C).map (LaxMonoidal.μ (T : C ⥤ C) X Y) ≫ T.μ.app (X ⊗ Y) =
  (T.μ.app X ⊗ₘ T.μ.app Y) ≫ LaxMonoidal.μ (T : C ⥤ C) X Y`. -/
@[reassoc]
lemma μ_app_tensor_comp_μ (X Y : C) :
    LaxMonoidal.μ (T : C ⥤ C) (T.obj X) (T.obj Y) ≫
        (T : C ⥤ C).map (LaxMonoidal.μ (T : C ⥤ C) X Y) ≫ T.μ.app (X ⊗ Y) =
      (T.μ.app X ⊗ₘ T.μ.app Y) ≫ LaxMonoidal.μ (T : C ⥤ C) X Y := by
  simpa [Category.assoc] using NatTrans.IsMonoidal.tensor (τ := T.μ) X Y

end Axioms

namespace MonoidalMonad

/-- Canonical lax monoidal structure on the underlying functor of `Monad.id C`. -/
@[instance_reducible]
scoped instance instLaxMonoidalId : ((Monad.id C : Monad C) : C ⥤ C).LaxMonoidal :=
  inferInstanceAs (𝟭 C).LaxMonoidal

/-- The identity monad `Monad.id C` equipped with its canonical lax monoidal structure is a
monoidal monad. -/
scoped instance instIsMonoidalId : (Monad.id C).IsMonoidal where
  isMonoidal_η :=
    { unit := Category.id_comp (𝟙 (𝟙_ C))
      tensor := fun X Y ↦ by
        change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)
        simp }
  isMonoidal_μ :=
    { unit := by change (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C); simp
      tensor := fun X Y ↦ by
        change (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)
        simp }

end MonoidalMonad

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A **symmetric monoidal monad** (or braided monoidal monad) on a braided/symmetric monoidal
category `C` is a monad `T : Monad C` with a lax braided structure `[(T : C ⥤ C).LaxBraided]`
whose unit `T.η` and multiplication `T.μ` are monoidal natural transformations. -/
class IsSymmMonoidal (T : Monad C) [(T : C ⥤ C).LaxBraided] : Prop extends T.IsMonoidal

@[simp, grind =]
lemma isSymmMonoidal_iff (T : Monad C) [(T : C ⥤ C).LaxBraided] :
    T.IsSymmMonoidal ↔ NatTrans.IsMonoidal T.η ∧ NatTrans.IsMonoidal T.μ :=
  ⟨fun h ↦ ⟨h.isMonoidal_η, h.isMonoidal_μ⟩,
    fun ⟨h₁, h₂⟩ ↦ { isMonoidal_η := h₁, isMonoidal_μ := h₂ }⟩

namespace MonoidalMonad

/-- Canonical lax braided structure on the underlying functor of `Monad.id C`. -/
@[instance_reducible]
scoped instance instLaxBraidedId : ((Monad.id C : Monad C) : C ⥤ C).LaxBraided :=
  inferInstanceAs (𝟭 C).LaxBraided

/-- The identity monad `Monad.id C` equipped with its canonical lax braided structure is a
symmetric monoidal monad. -/
scoped instance instIsSymmMonoidalId : (Monad.id C).IsSymmMonoidal where
  isMonoidal_η := (instIsMonoidalId (C := C)).isMonoidal_η
  isMonoidal_μ := (instIsMonoidalId (C := C)).isMonoidal_μ

end MonoidalMonad

end Braided

/-! ### Kock's Equivalence Between Commutative Strong Monads and Symmetric Monoidal Monads -/

section KockEquivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace RightStrength

variable {T : Monad C}

/-- Every commutative right tensorial strength `(τ, hτ)` on `T : Monad C` induces a lax braided
structure on `(T : C ⥤ C)` with unit `T.η.app (𝟙_ C)` and tensorator `τ.dstLeft`. -/
@[expose, instance_reducible]
def toLaxBraided (τ : T.RightStrength) (hτ : τ.IsCommutative) : (T : C ⥤ C).LaxBraided where
  ε := T.η.app (𝟙_ C)
  μ A B := τ.dstLeft A B
  μ_natural_left f X' := τ.dstLeft_naturality_left f X'
  μ_natural_right X' f := τ.dstLeft_naturality_right X' f
  associativity A B D := τ.dstLeft_associativity hτ A B D
  left_unitality B := (τ.dstLeft_leftUnitality B).symm
  right_unitality A := (τ.dstLeft_rightUnitality A).symm
  braided A B := τ.dstLeft_braiding hτ A B

lemma toLaxBraided_ε (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    let := τ.toLaxBraided hτ
    LaxMonoidal.ε (T : C ⥤ C) = T.η.app (𝟙_ C) := rfl

lemma toLaxBraided_μ (τ : T.RightStrength) (hτ : τ.IsCommutative) (A B : C) :
    let := τ.toLaxBraided hτ
    LaxMonoidal.μ (T : C ⥤ C) A B = τ.dstLeft A B := rfl

private lemma dstLeft_mu_tensor_aux (τ : T.RightStrength) (hτ : τ.IsCommutative) (A B : C) :
    τ.dstLeft (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) =
      (T.μ.app A ⊗ₘ T.μ.app B) ≫ τ.dstLeft A B := by
  let σ := τ.toLeftStrength
  have hL :
      τ.dstLeft (T.obj A) (T.obj B) ≫ T.map (τ.dstLeft A B) ≫ T.μ.app (A ⊗ B) =
        τ.app (T.obj A) (T.obj (T.obj B)) ≫
          T.map (τ.dstRight A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B) ≫
          T.map (σ.app A B) ≫ T.μ.app (A ⊗ B) := by
    simp only [dstLeft_def, dstRight_def, σ, Functor.map_comp, Category.assoc]
    congr 1
    rw [T.assoc (A ⊗ B)]
    slice_lhs 4 5 => rw [T.mu_naturality]
    slice_lhs 2 3 => rw [← T.mu_naturality]
    slice_lhs 3 4 => rw [← T.assoc (A ⊗ T.obj B)]
    simp only [Category.assoc]
  rw [hL, ← hτ A (T.obj B)]
  have hmid :
      τ.app (T.obj A) (T.obj (T.obj B)) ≫
          T.map (τ.dstLeft A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B) =
        (T.μ.app A ▷ T.obj (T.obj B)) ≫ τ.app A (T.obj (T.obj B)) ≫
          T.map (σ.app A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B) := by
    simp only [dstLeft_def, σ, Functor.map_comp, Category.assoc]
    rw [T.assoc (A ⊗ T.obj B)]
    slice_lhs 3 4 => rw [T.mu_naturality]
    simp only [Category.assoc]
    slice_lhs 1 3 => rw [← τ.mul A (T.obj (T.obj B))]
    simp only [Category.assoc]
  slice_lhs 1 3 => rw [hmid]
  simp only [Category.assoc]
  have h2 :
      T.map (σ.app A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B) ≫
          T.map (σ.app A B) ≫ T.μ.app (A ⊗ B) =
        T.map (A ◁ T.μ.app B) ≫ T.map (σ.app A B) ≫ T.μ.app (A ⊗ B) := by
    calc
      T.map (σ.app A (T.obj B)) ≫ T.μ.app (A ⊗ T.obj B) ≫
          T.map (σ.app A B) ≫ T.μ.app (A ⊗ B)
        = T.map (σ.app A (T.obj B)) ≫ T.map (T.map (σ.app A B)) ≫
            T.μ.app (T.obj (A ⊗ B)) ≫ T.μ.app (A ⊗ B) := by
          slice_lhs 2 3 => rw [← T.mu_naturality]
          simp only [Category.assoc]
      _ = T.map (σ.app A (T.obj B) ≫ T.map (σ.app A B) ≫ T.μ.app (A ⊗ B)) ≫
            T.μ.app (A ⊗ B) := by
          rw [← T.assoc (A ⊗ B)]
          slice_lhs 1 3 => simp only [← Functor.map_comp]
      _ = T.map ((A ◁ T.μ.app B) ≫ σ.app A B) ≫ T.μ.app (A ⊗ B) := by
          rw [← σ.mul A B]
      _ = T.map (A ◁ T.μ.app B) ≫ T.map (σ.app A B) ≫ T.μ.app (A ⊗ B) := by
          simp only [Functor.map_comp, Category.assoc]
  rw [h2]
  have hnr : τ.app A (T.obj (T.obj B)) ≫ T.map (A ◁ T.μ.app B) =
      (T.obj A ◁ T.μ.app B) ≫ τ.app A (T.obj B) :=
    (τ.naturality_right A (T.μ.app B)).symm
  slice_lhs 2 3 => rw [hnr]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← tensorHom_def]
  simp only [Category.assoc]
  rfl

/-- Under `RightStrength.toLaxBraided`, `T : Monad C` is a symmetric monoidal monad. -/
theorem isSymmMonoidal_toLaxBraided (τ : T.RightStrength) (hτ : τ.IsCommutative) :
    let := τ.toLaxBraided hτ
    T.IsSymmMonoidal := by
  let L := τ.toLaxBraided hτ
  let : (T : C ⥤ C).LaxBraided := L
  rw [isSymmMonoidal_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [toLaxBraided_ε]
  · intro X Y
    simp [toLaxBraided_μ]
  · dsimp only [comp_ε]
    rw [toLaxBraided_ε, Category.assoc]
    have hn : T.η.app (𝟙_ C) ≫ T.map (T.η.app (𝟙_ C)) =
        T.η.app (𝟙_ C) ≫ T.η.app (T.obj (𝟙_ C)) := by
      simpa using (T.η.naturality (T.η.app (𝟙_ C))).symm
    rw [← Category.assoc (T.η.app (𝟙_ C)), hn, Category.assoc, T.left_unit, Category.comp_id]
  · intro X Y
    simpa [toLaxBraided_μ, Category.assoc] using dstLeft_mu_tensor_aux τ hτ X Y

end RightStrength

namespace IsSymmMonoidal

variable {T : Monad C} [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal]

/-- Right tensorial strength induced by a symmetric monoidal monad:
`τ.app A B = (T.obj A ◁ T.η.app B) ≫ LaxMonoidal.μ (T : C ⥤ C) A B`. -/
@[expose]
def toRightStrength (T : Monad C) [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal] :
    T.RightStrength where
  app A B := (T.obj A ◁ T.η.app B) ≫ LaxMonoidal.μ (T : C ⥤ C) A B
  naturality {A A' B B'} f g := by
    rw [← Category.assoc, tensorHom_def', Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    simp only [Category.assoc]
    have hn : g ≫ T.η.app B' = T.η.app B ≫ T.map g := by
      simpa using T.η.naturality g
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hn,
      MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def'_assoc,
      LaxMonoidal.μ_natural]
  rightUnitor A := by
    rw [Category.assoc, η_app_unit_eq_ε]
    exact (right_unitality (T : C ⥤ C) A).symm
  associator A B D := by
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    slice_lhs 3 5 => rw [LaxMonoidal.associativity]
    have h1 :
        ((T.obj A ◁ T.η.app B) ▷ D) ≫ ((T.obj A ⊗ T.obj B) ◁ T.η.app D) ≫
            (α_ (T.obj A) (T.obj B) (T.obj D)).hom =
          (α_ (T.obj A) B D).hom ≫ (T.obj A ◁ (T.η.app B ⊗ₘ T.η.app D)) := by
      rw [← id_tensorHom, ← tensorHom_def_assoc, associator_naturality]
      simp [id_tensorHom]
    slice_lhs 1 3 => rw [h1]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, η_app_tensor_comp_μ]
  unit A B := by
    rw [← Category.assoc, ← tensorHom_def, η_app_tensor_comp_μ]
  mul A B := by
    symm
    simp only [(T : C ⥤ C).map_comp, Category.assoc]
    slice_lhs 2 3 => rw [← μ_natural_right]
    simp only [Category.assoc]
    slice_lhs 3 5 => rw [μ_app_tensor_comp_μ]
    rw [tensorHom_def]
    simp only [Functor.comp_obj, Category.assoc]
    have hwe :
        T.obj (T.obj A) ◁ T.map (T.η.app B) ≫ T.μ.app A ▷ T.obj (T.obj B) =
          T.μ.app A ▷ T.obj B ≫ T.obj A ◁ T.map (T.η.app B) :=
      whisker_exchange (T.μ.app A) (T.map (T.η.app B))
    slice_lhs 2 3 => rw [hwe]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, T.right_unit,
      MonoidalCategory.whiskerLeft_id]
    rw [Category.id_comp]
    slice_lhs 1 2 => rw [whisker_exchange]
    simp only [Category.assoc]

@[simp]
lemma toRightStrength_app (A B : C) :
    (toRightStrength T).app A B =
      (T.obj A ◁ T.η.app B) ≫ LaxMonoidal.μ (T : C ⥤ C) A B := rfl

lemma toRightStrength_toLeftStrength_app (A B : C) :
    (toRightStrength T).toLeftStrength.app A B =
      (T.η.app A ▷ T.obj B) ≫ LaxMonoidal.μ (T : C ⥤ C) A B := by
  rw [RightStrength.toLeftStrength_app, toRightStrength_app]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [LaxBraided.braided]
  slice_lhs 2 3 => rw [braiding_naturality_right]
  simp only [Functor.id_obj, Category.assoc]
  rw [symmetry_assoc]

@[simp]
lemma toRightStrength_dstLeft (A B : C) :
    (toRightStrength T).dstLeft A B = LaxMonoidal.μ (T : C ⥤ C) A B := by
  rw [RightStrength.dstLeft_def, toRightStrength_app, toRightStrength_toLeftStrength_app]
  simp only [(T : C ⥤ C).map_comp, Category.assoc]
  slice_lhs 2 3 => rw [← μ_natural_left]
  simp only [Category.assoc]
  rw [μ_app_tensor_comp_μ, ← Category.assoc, ← tensorHom_def',
    ← Category.assoc, tensorHom_comp_tensorHom]
  simp [T.right_unit, T.left_unit]

/-- The right tensorial strength induced by a symmetric monoidal monad is commutative. -/
theorem isCommutative_toRightStrength (T : Monad C) [(T : C ⥤ C).LaxBraided] [T.IsSymmMonoidal] :
    (toRightStrength T).IsCommutative := by
  rw [RightStrength.isCommutative_iff_braiding]
  intro A B
  simp only [toRightStrength_dstLeft]
  slice_lhs 2 3 => rw [LaxBraided.braided]
  rw [← Category.assoc (β_ (T.obj A) (T.obj B)).hom, symmetry, Category.id_comp]

end IsSymmMonoidal

private lemma laxBraided_ext {F : C ⥤ C} {L₁ L₂ : F.LaxBraided}
    (hε : L₁.ε = L₂.ε) (hμ : ∀ A B, L₁.μ A B = L₂.μ A B) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr 1
  exact LaxMonoidal.ext hε (funext fun A ↦ funext fun B ↦ hμ A B)

/-- **Kock's Equivalence**: on any symmetric monoidal category `C`, symmetric monoidal monad
structures on `T : Monad C` correspond bijectively to commutative right tensorial strengths on
`T`. -/
@[expose]
noncomputable def symmMonoidalEquivCommutativeRightStrength (T : Monad C) :
    { L : (T : C ⥤ C).LaxBraided // let := L; T.IsSymmMonoidal } ≃
      { τ : T.RightStrength // τ.IsCommutative } where
  toFun L :=
    ⟨@IsSymmMonoidal.toRightStrength C _ _ _ T L.1 L.2,
      @IsSymmMonoidal.isCommutative_toRightStrength C _ _ _ T L.1 L.2⟩
  invFun τ := ⟨τ.1.toLaxBraided τ.2, τ.1.isSymmMonoidal_toLaxBraided τ.2⟩
  left_inv L := by
    apply Subtype.ext
    apply laxBraided_ext
    · exact @η_app_unit_eq_ε C _ _ T L.1.toLaxMonoidal L.2.toIsMonoidal
    · intro A B
      exact @IsSymmMonoidal.toRightStrength_dstLeft C _ _ _ T L.1 L.2 A B
  right_inv τ := by
    apply Subtype.ext
    exact RightStrength.ext (funext fun A ↦ funext fun B ↦ τ.1.dstLeft_unit_right A B)

@[simp]
lemma symmMonoidalEquivCommutativeRightStrength_apply_coe (T : Monad C)
    (L : { L : (T : C ⥤ C).LaxBraided // let := L; T.IsSymmMonoidal }) :
    (symmMonoidalEquivCommutativeRightStrength T L).1 =
      @IsSymmMonoidal.toRightStrength C _ _ _ T L.1 L.2 := rfl

@[simp]
lemma symmMonoidalEquivCommutativeRightStrength_symm_apply_coe (T : Monad C)
    (τ : { τ : T.RightStrength // τ.IsCommutative }) :
    ((symmMonoidalEquivCommutativeRightStrength T).symm τ).1 =
      τ.1.toLaxBraided τ.2 := rfl

end KockEquivalence

/-! ### Concrete Symmetric Monoidal Monad and Separation Witnesses -/

section Witnesses

namespace MonoidalMonad

/-- For any commutative monoid `W : Type u`, the writer monad `writerTypeMonad W` carries a
canonical lax braided structure induced by its commutative right strength. -/
@[instance_reducible]
scoped instance instLaxBraidedWriterTypeMonad (W : Type u) [CommMonoid W] :
    ((writerTypeMonad W : Monad (Type u)) : Type u ⥤ Type u).LaxBraided :=
  (writerRightStrength W).toLaxBraided (isCommutative_writerRightStrength W)

/-- For any commutative monoid `W : Type u`, the writer monad `writerTypeMonad W` is a symmetric
monoidal monad. -/
scoped instance instIsSymmMonoidalWriterTypeMonad (W : Type u) [CommMonoid W] :
    (writerTypeMonad W).IsSymmMonoidal :=
  (writerRightStrength W).isSymmMonoidal_toLaxBraided (isCommutative_writerRightStrength W)

end MonoidalMonad

/-- Concrete `[Nontrivial]` symmetric monoidal monad witness on `Type 0`: the writer monad for
the multiplicative commutative monoid `ℕ`. -/
theorem writerTypeMonad_nat_isSymmMonoidal :
    let := MonoidalMonad.instLaxBraidedWriterTypeMonad ℕ
    (writerTypeMonad ℕ).IsSymmMonoidal :=
  MonoidalMonad.instIsSymmMonoidalWriterTypeMonad ℕ

/-- Concrete `[Nontrivial]` non-commutative separation witness on `Type 0`: no symmetric monoidal
monad structure on `writerTypeMonad (FreeMonoid Bool)` can induce monoid multiplication in the
writer coordinate at `(PUnit, PUnit)`. -/
theorem not_exists_symmMonoidal_writerFreeMonoidBool_with_mul :
    ¬ ∃ L : ((writerTypeMonad (FreeMonoid Bool) : Monad (Type 0)) : Type 0 ⥤ Type 0).LaxBraided,
      (let := L; (writerTypeMonad (FreeMonoid Bool)).IsSymmMonoidal) ∧
        ∀ w₁ w₂ : FreeMonoid Bool,
          (L.μ PUnit PUnit ((w₁, PUnit.unit), (w₂, PUnit.unit))).1 = w₁ * w₂ := by
  rintro ⟨L, _, hmul⟩
  let a : FreeMonoid Bool := FreeMonoid.of true
  let b : FreeMonoid Bool := FreeMonoid.of false
  have hbr := congrArg
    (fun f : ((writerTypeMonad (FreeMonoid Bool)).obj PUnit ⊗
        (writerTypeMonad (FreeMonoid Bool)).obj PUnit) ⟶
        (writerTypeMonad (FreeMonoid Bool)).obj (PUnit ⊗ PUnit) ↦
      (f ((a, PUnit.unit), (b, PUnit.unit))).1)
    (L.braided PUnit PUnit)
  have hL :
      ((L.μ PUnit PUnit ≫
          (writerTypeMonad (FreeMonoid Bool)).map (β_ PUnit PUnit).hom)
        ((a, PUnit.unit), (b, PUnit.unit))).1 = a * b := hmul a b
  have hR :
      (((β_ ((writerTypeMonad (FreeMonoid Bool)).obj PUnit)
            ((writerTypeMonad (FreeMonoid Bool)).obj PUnit)).hom ≫
          L.μ PUnit PUnit) ((a, PUnit.unit), (b, PUnit.unit))).1 = b * a := hmul b a
  have hab : a * b = b * a := hL.symm.trans (hbr.trans hR)
  have htf := congrArg FreeMonoid.toList hab
  have hlist : ([true, false] : List Bool) = [false, true] := htf
  injection hlist with hhead
  cases hhead

end Witnesses

end Monad

end CategoryTheory
