module

public import PaperLib.CategoryTheory.Monad.Strong
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.Enriched.HomCongr
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
import Mathlib.CategoryTheory.Monoidal.Closed.Zero
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.FinCases

/-!
# Internal-Hom Calculus, Exponential Arithmetic, and Tensorial Strength

This module develops the closed-category internal-Hom calculus, limit preservation, exponential
arithmetic isomorphisms, and the canonical tensorial strength on self-enriched endofunctors and
monads, using only standard Lean axioms:

1. **Internal identity and internal composition** (`internalId`, `internalComp`, `internalId_comp`,
   `comp_internalId`, `internalComp_assoc`): categorical-order internal composition on a braided
   monoidal closed category via the currying-evaluation adjunction, with left/right unitality,
   associativity, naturality, dinaturality, and comparison with `MonoidalClosed.comp`.
2. **Symmetric transposition and currying** (`symmTranspose`, `symmTransposeIso`): transposition
   of iterated internal Homs `(ihom X).obj ((ihom Y).obj Z) ≅ (ihom Y).obj ((ihom X).obj Z)`
   under `[SymmetricCategory C]`, its involution law, naturality, and comparison with
   `MonoidalClosed.ihomCurryIso`.
3. **Limit preservation and exponential arithmetic**: universe-polymorphic limit preservation of
   `ihom X`, `MonoidalClosed.internalHom.obj`, and `MonoidalClosed.internalHom.flip.obj`, together
   with currying, unit, terminal, right-product, and left-coproduct exponential isomorphisms
   (`exponentialIsoProdCurrying`, `exponentialIsoBinaryProdCurrying`, `exponentialIsoUnit`,
   `exponentialIsoTerminal`, `exponentialIsoProdRight`, `exponentialIsoBinaryProdRight`,
   `exponentialIsoCoprodLeft`, `exponentialIsoCoprodLeftCartesian`).
4. **Self-enriched monads and tensorial strength** (`enrichedRightStrength`,
   `enrichedTensorialStrength`, `SelfEnrichedMonad`, `rightStrengthOfMonoidalClosed`,
   `strongMonadOfSymmetricMonoidalClosed`): canonical right and left tensorial strengths on
   self-enriched endofunctors and monads, proving all naturality, unitor, associator, unit, and
   multiplication coherence laws.
5. **Concrete witnesses on `Type u`, `Bool`, and `Fin 2`**: `writerSelfEnrichedMonad` (`X ↦ M × X`)
   whose induced strength evaluates to `(x, (m, y)) ↦ (m, (x, y))`, concrete exponential evaluations
   on `Bool` and `Fin 2`, and negative sharpness witnesses (non-commutativity of `internalComp`,
   failure of `ihom Bool` to preserve binary coproducts, and non-commutativity of
   `writerSelfEnrichedMonad (FreeMonoid Bool)`).

## Main declarations

`internalId`, `internalComp`, `internalId_comp`, `comp_internalId`, `internalComp_assoc`,
`symmTranspose`, `symmTransposeIso`, `internalHom_preservesLimits_right`,
`internalHom_flip_preservesLimits`, `internalHomColimitIsoLimit`,
`exponentialIsoProdCurrying`, `exponentialIsoBinaryProdCurrying`, `exponentialIsoUnit`,
`exponentialIsoTerminal`, `exponentialIsoProdRight`, `exponentialIsoBinaryProdRight`,
`exponentialIsoCoprodLeft`, `exponentialIsoCoprodLeftCartesian`, `SelfEnrichedEndofunctor`,
`enrichedRightStrength`, `enrichedTensorialStrength`, `SelfEnrichedMonad`,
`rightStrengthOfMonoidalClosed`, `strongMonadOfSymmetricMonoidalClosed`, and
`writerSelfEnrichedMonad` (all in `namespace PaperLib.CategoryTheory.Closed.InternalHom`).
-/

public section

open CategoryTheory Category MonoidalCategory BraidedCategory SymmetricCategory
open Limits MonoidalClosed

namespace PaperLib.CategoryTheory.Closed.InternalHom

universe w w' v u

section InternalIdAndComp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The internal identity morphism `𝟙_ C ⟶ (ihom X).obj X` for a closed object `X`, defined as
the adjoint transpose of the right unitor `(ρ_ X).hom : X ⊗ 𝟙_ C ⟶ X`. -/
noncomputable def internalId (X : C) [Closed X] : 𝟙_ C ⟶ (ihom X).obj X :=
  curry (ρ_ X).hom

/-- Definitional unfolding of `internalId`. -/
theorem internalId_def (X : C) [Closed X] : internalId X = curry (ρ_ X).hom := by rfl

/-- `internalId X` coincides with Mathlib's `MonoidalClosed.id X`. -/
theorem internalId_eq_id (X : C) [Closed X] : internalId X = MonoidalClosed.id X := by rfl

/-- Uncurrying `internalId X` yields `(ρ_ X).hom`. -/
@[simp]
theorem uncurry_internalId (X : C) [Closed X] : uncurry (internalId X) = (ρ_ X).hom :=
  uncurry_curry _

/-- Under `uncurry'`, `internalId X` corresponds to `𝟙 X`. -/
@[simp]
theorem uncurry'_internalId (X : C) [Closed X] : uncurry' (internalId X) = 𝟙 X := by
  simp [internalId, uncurry']

/-- Categorical-order internal composition `(ihom Y).obj Z ⊗ (ihom X).obj Y ⟶ (ihom X).obj Z`
in a braided monoidal closed category, defined as the curry of braided two-step evaluation. -/
noncomputable def internalComp [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    (ihom Y).obj Z ⊗ (ihom X).obj Y ⟶ (ihom X).obj Z :=
  curry ((X ◁ (β_ ((ihom Y).obj Z) ((ihom X).obj Y)).hom) ≫
    (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
      ((ihom.ev X).app Y ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z)

/-- Definitional unfolding of `internalComp`. -/
theorem internalComp_def [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    internalComp X Y Z =
      curry ((X ◁ (β_ ((ihom Y).obj Z) ((ihom X).obj Y)).hom) ≫
        (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
          ((ihom.ev X).app Y ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z) := by rfl

/-- Uncurrying `internalComp X Y Z` yields braided two-step evaluation. -/
@[simp]
theorem uncurry_internalComp [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    uncurry (internalComp X Y Z) =
      (X ◁ (β_ ((ihom Y).obj Z) ((ihom X).obj Y)).hom) ≫
        (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
          ((ihom.ev X).app Y ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z :=
  uncurry_curry _

/-- `internalComp X Y Z` factors as the braiding followed by `MonoidalClosed.comp X Y Z`. -/
theorem internalComp_eq_braiding_comp [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    internalComp X Y Z =
      (β_ ((ihom Y).obj Z) ((ihom X).obj Y)).hom ≫ MonoidalClosed.comp X Y Z := by
  apply uncurry_injective
  rw [uncurry_internalComp, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]

private lemma braiding_tensor_comp_assoc_aux [BraidedCategory C] (A B D : C) :
    ((β_ A B).hom ▷ D) ≫ (β_ (B ⊗ A) D).hom =
      (α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (β_ A (D ⊗ B)).hom ≫ (α_ D B A).hom := by
  rw [braiding_tensor_left_hom B A D, braiding_tensor_right_hom A D B]
  simp only [Category.assoc]
  rw [← cancel_mono (α_ D B A).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_epi (α_ A B D).inv, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (· ≫ (α_ D B A).inv) (yang_baxter A B D)

/-- Left unitality of `internalComp` with respect to `internalId`, proved via the
currying-evaluation adjunction. -/
@[reassoc (attr := simp)]
theorem internalId_comp [BraidedCategory C] (X Y : C) [Closed X] [Closed Y] :
    (λ_ ((ihom X).obj Y)).inv ≫ (internalId Y ▷ (ihom X).obj Y) ≫ internalComp X Y Y =
      𝟙 ((ihom X).obj Y) := by
  rw [internalId_eq_id, internalComp_eq_braiding_comp, braiding_naturality_left_assoc,
    ← Category.assoc (λ_ ((ihom X).obj Y)).inv, leftUnitor_inv_braiding]
  exact MonoidalClosed.comp_id X Y

/-- Right unitality of `internalComp` with respect to `internalId`, proved via the
currying-evaluation adjunction. -/
@[reassoc (attr := simp)]
theorem comp_internalId [BraidedCategory C] (X Y : C) [Closed X] :
    (ρ_ ((ihom X).obj Y)).inv ≫ ((ihom X).obj Y ◁ internalId X) ≫ internalComp X X Y =
      𝟙 ((ihom X).obj Y) := by
  rw [internalId_eq_id, internalComp_eq_braiding_comp, braiding_naturality_right_assoc,
    ← Category.assoc (ρ_ ((ihom X).obj Y)).inv, rightUnitor_inv_braiding]
  exact MonoidalClosed.id_comp X Y

/-- Associativity of `internalComp` in any braided monoidal closed category, proved via the
currying-evaluation adjunction and the Yang-Baxter equation. -/
@[reassoc]
theorem internalComp_assoc [BraidedCategory C] (W X Y Z : C)
    [Closed W] [Closed X] [Closed Y] :
    (α_ ((ihom Y).obj Z) ((ihom X).obj Y) ((ihom W).obj X)).inv ≫
        (internalComp X Y Z ▷ (ihom W).obj X) ≫ internalComp W X Z =
      ((ihom Y).obj Z ◁ internalComp W X Y) ≫ internalComp W Y Z := by
  rw [internalComp_eq_braiding_comp X Y Z, internalComp_eq_braiding_comp W X Y,
    internalComp_eq_braiding_comp W X Z, internalComp_eq_braiding_comp W Y Z,
    comp_whiskerRight_assoc, braiding_naturality_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc]
  have hbraid : (α_ ((ihom Y).obj Z) ((ihom X).obj Y) ((ihom W).obj X)).inv ≫
      ((β_ ((ihom Y).obj Z) ((ihom X).obj Y)).hom ▷ (ihom W).obj X) ≫
      (β_ ((ihom X).obj Y ⊗ (ihom Y).obj Z) ((ihom W).obj X)).hom =
      ((ihom Y).obj Z ◁ (β_ ((ihom X).obj Y) ((ihom W).obj X)).hom) ≫
      (β_ ((ihom Y).obj Z) ((ihom W).obj X ⊗ (ihom X).obj Y)).hom ≫
      (α_ ((ihom W).obj X) ((ihom X).obj Y) ((ihom Y).obj Z)).hom := by
    rw [Iso.inv_comp_eq]
    simpa only [Category.assoc] using
      braiding_tensor_comp_assoc_aux ((ihom Y).obj Z) ((ihom X).obj Y) ((ihom W).obj X)
  rw [← Category.assoc ((β_ _ _).hom ▷ _), ← Category.assoc (α_ _ _ _).inv, hbraid]
  have hass := MonoidalClosed.assoc W X Y Z
  rw [Iso.inv_comp_eq] at hass
  simp only [Category.assoc, ← hass]

/-- Alternative associativity of `internalComp` with `.hom` associator on the right. -/
@[reassoc]
theorem internalComp_assoc' [BraidedCategory C] (W X Y Z : C)
    [Closed W] [Closed X] [Closed Y] :
    (internalComp X Y Z ▷ (ihom W).obj X) ≫ internalComp W X Z =
      (α_ ((ihom Y).obj Z) ((ihom X).obj Y) ((ihom W).obj X)).hom ≫
        ((ihom Y).obj Z ◁ internalComp W X Y) ≫ internalComp W Y Z := by
  rw [← internalComp_assoc W X Y Z, Iso.hom_inv_id_assoc]

/-- Naturality of `internalComp` in the codomain argument `Z`. -/
@[reassoc (attr := simp)]
theorem internalComp_natural_right [BraidedCategory C] (X Y : C) {Z Z' : C}
    [Closed X] [Closed Y] (g : Z ⟶ Z') :
    ((ihom Y).map g ▷ (ihom X).obj Y) ≫ internalComp X Y Z' =
      internalComp X Y Z ≫ (ihom X).map g := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_internalComp, uncurry_internalComp,
    ← whiskerLeft_comp_assoc, braiding_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [Category.assoc]
  congr 3
  exact (ihom.ev Y).naturality g

/-- Contravariant naturality of `internalComp` in the domain argument `X` via `pre`. -/
@[reassoc (attr := simp)]
theorem internalComp_natural_left [BraidedCategory C] {X X' : C} (Y Z : C)
    [Closed X] [Closed X'] [Closed Y] (f : X ⟶ X') :
    ((ihom Y).obj Z ◁ (pre f).app Y) ≫ internalComp X Y Z =
      internalComp X' Y Z ≫ (pre f).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_internalComp, uncurry_internalComp,
    ← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    id_tensor_pre_app_comp_ev, comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc]
  simp only [whisker_exchange_assoc]

/-- Dinaturality of `internalComp` in the middle argument `Y`. -/
@[reassoc]
theorem internalComp_dinatural [BraidedCategory C] (X : C) {Y Y' : C} (Z : C)
    [Closed X] [Closed Y] [Closed Y'] (h : Y ⟶ Y') :
    ((pre h).app Z ▷ (ihom X).obj Y) ≫ internalComp X Y Z =
      ((ihom Y').obj Z ◁ (ihom X).map h) ≫ internalComp X Y' Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_internalComp, uncurry_internalComp,
    ← whiskerLeft_comp_assoc, braiding_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
  dsimp only [Functor.id_obj]
  rw [id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  have hevX : (X ◁ (ihom X).map h) ≫ (ihom.ev X).app Y' = (ihom.ev X).app Y ≫ h :=
    (ihom.ev X).naturality h
  rw [← hevX, comp_whiskerRight_assoc]

/-- Internal composition with `curry' f` on the right recovers `pre f`. -/
@[reassoc]
theorem whiskerLeft_curry'_internalComp [BraidedCategory C] {X Y : C} (Z : C)
    [Closed X] [Closed Y] (f : X ⟶ Y) :
    ((ihom Y).obj Z ◁ curry' f) ≫ internalComp X Y Z =
      (ρ_ ((ihom Y).obj Z)).hom ≫ (pre f).app Z := by
  rw [internalComp_eq_braiding_comp, braiding_naturality_right_assoc,
    curry'_whiskerRight_comp, braiding_leftUnitor_assoc]

/-- Internal composition with `curry' g` on the left recovers `(ihom X).map g`. -/
@[reassoc]
theorem curry'_whiskerRight_internalComp [BraidedCategory C] (X : C) {Y Z : C}
    [Closed X] [Closed Y] (g : Y ⟶ Z) :
    (curry' g ▷ (ihom X).obj Y) ≫ internalComp X Y Z =
      (λ_ ((ihom X).obj Y)).hom ≫ (ihom X).map g := by
  rw [internalComp_eq_braiding_comp, braiding_naturality_left_assoc,
    whiskerLeft_curry'_comp, braiding_rightUnitor_assoc]

/-- Internal composition of `curry' g` and `curry' f` equals `curry' (f ≫ g)`. -/
theorem curry'_comp_eq_internalComp [BraidedCategory C] {X Y Z : C}
    [Closed X] [Closed Y] (f : X ⟶ Y) (g : Y ⟶ Z) :
    (λ_ (𝟙_ C)).inv ≫ (curry' g ⊗ₘ curry' f) ≫ internalComp X Y Z = curry' (f ≫ g) := by
  rw [tensorHom_def'_assoc, curry'_whiskerRight_internalComp, ← Category.assoc (λ_ (𝟙_ C)).inv,
    ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id_assoc]
  dsimp [curry']
  rw [← curry_natural_right, Category.assoc]

end InternalIdAndComp

section SymmetricTranspose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Braided transposition of iterated internal Homs
`(ihom X).obj ((ihom Y).obj Z) ⟶ (ihom Y).obj ((ihom X).obj Z)`. -/
noncomputable def symmTranspose [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    (ihom X).obj ((ihom Y).obj Z) ⟶ (ihom Y).obj ((ihom X).obj Z) :=
  curry (curry ((α_ X Y ((ihom X).obj ((ihom Y).obj Z))).inv ≫
    ((β_ X Y).hom ▷ (ihom X).obj ((ihom Y).obj Z)) ≫
      (α_ Y X ((ihom X).obj ((ihom Y).obj Z))).hom ≫
        (Y ◁ (ihom.ev X).app ((ihom Y).obj Z)) ≫ (ihom.ev Y).app Z))

/-- Definitional unfolding of `symmTranspose`. -/
theorem symmTranspose_def [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    symmTranspose X Y Z =
      curry (curry ((α_ X Y ((ihom X).obj ((ihom Y).obj Z))).inv ≫
        ((β_ X Y).hom ▷ (ihom X).obj ((ihom Y).obj Z)) ≫
          (α_ Y X ((ihom X).obj ((ihom Y).obj Z))).hom ≫
            (Y ◁ (ihom.ev X).app ((ihom Y).obj Z)) ≫ (ihom.ev Y).app Z)) := by rfl

/-- Single uncurrying of `symmTranspose X Y Z`. -/
@[simp]
theorem uncurry_symmTranspose [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    uncurry (symmTranspose X Y Z) =
      curry ((α_ X Y ((ihom X).obj ((ihom Y).obj Z))).inv ≫
        ((β_ X Y).hom ▷ (ihom X).obj ((ihom Y).obj Z)) ≫
          (α_ Y X ((ihom X).obj ((ihom Y).obj Z))).hom ≫
            (Y ◁ (ihom.ev X).app ((ihom Y).obj Z)) ≫ (ihom.ev Y).app Z) :=
  uncurry_curry _

/-- Double uncurrying of `symmTranspose X Y Z`. -/
theorem uncurry_uncurry_symmTranspose [BraidedCategory C] (X Y Z : C) [Closed X] [Closed Y] :
    uncurry (uncurry (symmTranspose X Y Z)) =
      (α_ X Y ((ihom X).obj ((ihom Y).obj Z))).inv ≫
        ((β_ X Y).hom ▷ (ihom X).obj ((ihom Y).obj Z)) ≫
          (α_ Y X ((ihom X).obj ((ihom Y).obj Z))).hom ≫
            (Y ◁ (ihom.ev X).app ((ihom Y).obj Z)) ≫ (ihom.ev Y).app Z := by
  simp [uncurry_symmTranspose]

/-- Naturality of `symmTranspose` in the third argument `Z`. -/
@[reassoc (attr := simp)]
theorem symmTranspose_natural_right [BraidedCategory C] (X Y : C) {Z Z' : C}
    [Closed X] [Closed Y] (g : Z ⟶ Z') :
    symmTranspose X Y Z ≫ (ihom Y).map ((ihom X).map g) =
      (ihom X).map ((ihom Y).map g) ≫ symmTranspose X Y Z' := by
  apply uncurry_injective; apply uncurry_injective
  have h1 : (X ◁ (ihom X).map ((ihom Y).map g)) ≫ (ihom.ev X).app ((ihom Y).obj Z') =
      (ihom.ev X).app ((ihom Y).obj Z) ≫ (ihom Y).map g := (ihom.ev X).naturality ((ihom Y).map g)
  have hevY : (Y ◁ (ihom Y).map g) ≫ (ihom.ev Y).app Z' = (ihom.ev Y).app Z ≫ g :=
    (ihom.ev Y).naturality g
  rw [uncurry_natural_right, uncurry_natural_right, uncurry_natural_left, uncurry_natural_left,
    uncurry_uncurry_symmTranspose, uncurry_uncurry_symmTranspose,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h1, whiskerLeft_comp_assoc, hevY]
  simp only [Category.assoc]

/-- Naturality of `symmTranspose` in the first argument `X` via `pre`. -/
@[reassoc (attr := simp)]
theorem symmTranspose_natural_left_one [BraidedCategory C] {X' X : C} (Y Z : C)
    [Closed X'] [Closed X] [Closed Y] (f : X' ⟶ X) :
    (pre f).app ((ihom Y).obj Z) ≫ symmTranspose X' Y Z =
      symmTranspose X Y Z ≫ (ihom Y).map ((pre f).app Z) := by
  apply uncurry_injective; apply uncurry_injective
  have hR : uncurry (uncurry (symmTranspose X Y Z ≫ (ihom Y).map ((pre f).app Z))) =
      (f ▷ (Y ⊗ (ihom X).obj ((ihom Y).obj Z))) ≫ uncurry (uncurry (symmTranspose X Y Z)) := by
    simp only [uncurry_eq, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    have hevY : (Y ◁ (ihom Y).map ((pre f).app Z)) ≫ (ihom.ev Y).app ((ihom X').obj Z) =
        (ihom.ev Y).app ((ihom X).obj Z) ≫ (pre f).app Z := (ihom.ev Y).naturality ((pre f).app Z)
    rw [← Category.assoc (X' ◁ (Y ◁ (ihom Y).map ((pre f).app Z))), ← whiskerLeft_comp, hevY,
      whiskerLeft_comp, Category.assoc, id_tensor_pre_app_comp_ev, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc]
  rw [uncurry_natural_left, uncurry_natural_left, hR, uncurry_uncurry_symmTranspose,
    uncurry_uncurry_symmTranspose, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev,
    whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← braiding_naturality_left, comp_whiskerRight_assoc]
  let Q := (ihom X).obj ((ihom Y).obj Z)
  rw [← Category.assoc (α_ X' Y Q).inv, ← associator_inv_naturality_left, Category.assoc]

/-- Naturality of `symmTranspose` in the second argument `Y` via `pre`. -/
@[reassoc (attr := simp)]
theorem symmTranspose_natural_left_two [BraidedCategory C] (X : C) {Y' Y : C} (Z : C)
    [Closed X] [Closed Y'] [Closed Y] (g : Y' ⟶ Y) :
    (ihom X).map ((pre g).app Z) ≫ symmTranspose X Y' Z =
      symmTranspose X Y Z ≫ (pre g).app ((ihom X).obj Z) := by
  apply uncurry_injective; apply uncurry_injective
  have hR : uncurry (uncurry (symmTranspose X Y Z ≫ (pre g).app ((ihom X).obj Z))) =
      (X ◁ (g ▷ (ihom X).obj ((ihom Y).obj Z))) ≫ uncurry (uncurry (symmTranspose X Y Z)) := by
    rw [uncurry_pre_app (X := (ihom X).obj Z) (f := symmTranspose X Y Z) (g := g),
      uncurry_natural_left]
  have h1 : (X ◁ (ihom X).map ((pre g).app Z)) ≫ (ihom.ev X).app ((ihom Y').obj Z) =
      (ihom.ev X).app ((ihom Y).obj Z) ≫ (pre g).app Z := (ihom.ev X).naturality ((pre g).app Z)
  rw [uncurry_natural_left, uncurry_natural_left, hR, uncurry_uncurry_symmTranspose,
    uncurry_uncurry_symmTranspose, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h1, whiskerLeft_comp_assoc,
    id_tensor_pre_app_comp_ev]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [← Category.assoc (Y' ◁ _), whisker_exchange, Category.assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← braiding_naturality_right, comp_whiskerRight_assoc, associator_inv_naturality_middle_assoc]

/-- In a symmetric monoidal closed category, `symmTranspose` is an involution. -/
@[reassoc (attr := simp)]
theorem symmTranspose_symmTranspose [SymmetricCategory C] (X Y Z : C)
    [Closed X] [Closed Y] :
    symmTranspose X Y Z ≫ symmTranspose Y X Z =
      𝟙 ((ihom X).obj ((ihom Y).obj Z)) := by
  apply uncurry_injective; apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_symmTranspose,
    uncurry_id_eq_ev, uncurry_eq, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    (uncurry_eq (symmTranspose X Y Z)).symm, ← uncurry_eq, uncurry_uncurry_symmTranspose]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ Y X).hom ▷ _), ← comp_whiskerRight, symmetry, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- Under `[SymmetricCategory C]`, `symmTranspose` promotes to a natural isomorphism
`(ihom X).obj ((ihom Y).obj Z) ≅ (ihom Y).obj ((ihom X).obj Z)`. -/
@[expose, simps]
noncomputable def symmTransposeIso [SymmetricCategory C] (X Y Z : C)
    [Closed X] [Closed Y] :
    (ihom X).obj ((ihom Y).obj Z) ≅ (ihom Y).obj ((ihom X).obj Z) where
  hom := symmTranspose X Y Z
  inv := symmTranspose Y X Z
  hom_inv_id := symmTranspose_symmTranspose X Y Z
  inv_hom_id := symmTranspose_symmTranspose Y X Z

/-- Comparison of `symmTranspose` with Mathlib's `MonoidalClosed.ihomCurryIso`. -/
theorem symmTranspose_eq_ihomCurryIso [BraidedCategory C] (X Y Z : C)
    [Closed X] [Closed Y] [Closed (X ⊗ Y)] [Closed (Y ⊗ X)] :
    symmTranspose X Y Z =
      (ihomCurryIso Y X Z).inv ≫ (pre (β_ X Y).hom).app Z ≫ (ihomCurryIso X Y Z).hom := by
  apply uncurry_injective; apply uncurry_injective
  have hR : uncurry (uncurry ((ihomCurryIso Y X Z).inv ≫
      (pre (β_ X Y).hom).app Z ≫ (ihomCurryIso X Y Z).hom)) =
      (X ◁ (Y ◁ (ihomCurryIso Y X Z).inv)) ≫ (X ◁ (Y ◁ (pre (β_ X Y).hom).app Z)) ≫
        uncurry (uncurry (ihomCurry X Y Z)) := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      ihomCurryIso_hom]
  rw [hR, uncurry_uncurry_ihomCurry X Y Z, uncurry_uncurry_symmTranspose,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev,
    associator_inv_naturality_right_assoc, ← Category.assoc ((X ⊗ Y) ◁ (ihomCurryIso Y X Z).inv),
    whisker_exchange, Category.assoc]
  have hev : (Y ⊗ X) ◁ (ihomCurryIso Y X Z).inv ≫ (ihom.ev (Y ⊗ X)).app Z =
      uncurry (ihomUncurry Y X Z) := by rw [ihomCurryIso_inv, uncurry_eq]
  rw [hev, uncurry_ihomUncurry]

/-- Alternative comparison expressing `ihomCurryIso` via `symmTranspose`. -/
theorem ihomCurryIso_hom_eq_symmTranspose [SymmetricCategory C] (X Y Z : C)
    [Closed X] [Closed Y] [Closed (X ⊗ Y)] [Closed (Y ⊗ X)] :
    (ihomCurryIso Y X Z).hom =
      (pre (β_ X Y).hom).app Z ≫ (ihomCurryIso X Y Z).hom ≫ symmTranspose Y X Z := by
  have h := congrArg (fun k ↦ (pre (β_ X Y).hom).app Z ≫ (ihomCurryIso X Y Z).hom ≫ k)
    (symmTranspose_eq_ihomCurryIso Y X Z)
  rw [Iso.hom_inv_id_assoc, ← NatTrans.comp_app_assoc, ← pre_map, symmetry, pre_id,
    NatTrans.id_app, Category.id_comp] at h
  exact h.symm

end SymmetricTranspose

section LimitPreservation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For every closed object `X : C`, `ihom X : C ⥤ C` preserves all limits of arbitrary universe
size. -/
noncomputable scoped instance internalHom_preservesLimits_right (X : C) [Closed X] :
    PreservesLimitsOfSize.{w', w} (ihom X) :=
  (ihom.adjunction X).rightAdjoint_preservesLimits

/-- For every `X : Cᵒᵖ` in a monoidal closed category `C`, `internalHom.obj X : C ⥤ C` preserves
all limits of arbitrary universe size. -/
noncomputable scoped instance internalHom_obj_preservesLimits [MonoidalClosed C] (X : Cᵒᵖ) :
    PreservesLimitsOfSize.{w', w} (internalHom.obj X) :=
  internalHom_preservesLimits_right X.unop

private def flipLimitCocone [BraidedCategory C] [MonoidalClosed C]
    {J : Type w} [Category.{w'} J] (K : J ⥤ Cᵒᵖ) (Z : C) (s : Cone (K ⋙ internalHom.flip.obj Z)) :
    Cocone (K.leftOp ⋙ tensorLeft s.pt) where
  pt := Z
  ι :=
    { app := fun j ↦ (β_ s.pt (K.leftOp.obj j)).hom ≫
        uncurry (s.π.app j.unop : s.pt ⟶ (ihom (K.obj j.unop).unop).obj Z)
      naturality := fun j j' f ↦ by
        let A : C := (K.obj j'.unop).unop
        let B : C := (K.obj j.unop).unop
        let πj' : s.pt ⟶ (ihom A).obj Z := s.π.app j'.unop
        let πj : s.pt ⟶ (ihom B).obj Z := s.π.app j.unop
        let g : B ⟶ A := (K.map f.unop).unop
        have hw : πj' ≫ (pre g).app Z = πj := s.w f.unop
        change (s.pt ◁ g) ≫ (β_ s.pt A).hom ≫ uncurry πj' =
          ((β_ s.pt B).hom ≫ uncurry πj) ≫ 𝟙 Z
        rw [Category.comp_id, ← hw, uncurry_pre_app, ← braiding_naturality_right_assoc] }

/-- In a braided monoidal closed category `C`, the contravariant internal-Hom functor
`internalHom.flip.obj Z : Cᵒᵖ ⥤ C` preserves all limits of arbitrary universe size. -/
noncomputable scoped instance internalHom_flip_preservesLimits [BraidedCategory C]
    [MonoidalClosed C] (Z : C) : PreservesLimitsOfSize.{w', w} (internalHom.flip.obj Z) where
  preservesLimitsOfShape {J} _ :=
    ⟨fun {K} ↦
      ⟨fun {c} hc ↦
        ⟨{
          lift := fun s ↦ curry ((β_ s.pt c.pt.unop).inv ≫
            (isColimitOfPreserves (tensorLeft s.pt)
              (isColimitCoconeLeftOpOfCone K hc)).desc (flipLimitCocone K Z s))
          fac := fun s j ↦ by
            apply uncurry_injective
            let A : C := c.pt.unop
            let B : C := (K.obj j).unop
            let colimS := isColimitOfPreserves (tensorLeft s.pt)
              (isColimitCoconeLeftOpOfCone K hc)
            let descS : s.pt ⊗ A ⟶ Z := colimS.desc (flipLimitCocone K Z s)
            let liftS : s.pt ⟶ (ihom A).obj Z := curry ((β_ s.pt A).inv ≫ descS)
            let g : B ⟶ A := (c.π.app j).unop
            let sj : s.pt ⟶ (ihom B).obj Z := s.π.app j
            change uncurry (liftS ≫ (pre g).app Z) = uncurry sj
            rw [uncurry_pre_app]; dsimp only [liftS]; rw [uncurry_curry]
            have hbr : (g ▷ s.pt) ≫ (β_ s.pt A).inv = (β_ s.pt B).inv ≫ (s.pt ◁ g) := by
              rw [Iso.comp_inv_eq, Category.assoc, braiding_naturality_right, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (g ▷ s.pt), hbr, Category.assoc]
            have hfac : (s.pt ◁ g) ≫ descS = (β_ s.pt B).hom ≫ uncurry sj :=
              colimS.fac (flipLimitCocone K Z s) (Opposite.op j)
            exact (congrArg ((β_ s.pt B).inv ≫ ·) hfac).trans
              (Iso.inv_hom_id_assoc (β_ s.pt B) (uncurry sj))
          uniq := fun s m hm ↦ by
            apply uncurry_injective
            let A : C := c.pt.unop
            let m' : s.pt ⟶ (ihom A).obj Z := m
            let colimS := isColimitOfPreserves (tensorLeft s.pt)
              (isColimitCoconeLeftOpOfCone K hc)
            let descS : s.pt ⊗ A ⟶ Z := colimS.desc (flipLimitCocone K Z s)
            change uncurry m' = uncurry (curry ((β_ s.pt A).inv ≫ descS))
            rw [uncurry_curry, Iso.eq_inv_comp]
            apply colimS.uniq (flipLimitCocone K Z s)
            intro j
            let B : C := (K.obj j.unop).unop
            let g : B ⟶ A := (c.π.app j.unop).unop
            let sj : s.pt ⟶ (ihom B).obj Z := s.π.app j.unop
            change (s.pt ◁ g) ≫ (β_ s.pt A).hom ≫ uncurry m' = (β_ s.pt B).hom ≫ uncurry sj
            rw [← Category.assoc (s.pt ◁ g), braiding_naturality_right, Category.assoc]
            have hmj : m' ≫ (pre g).app Z = sj := hm j.unop
            rw [← hmj, uncurry_pre_app] }⟩⟩⟩

/-- Canonical isomorphism converting a colimit in the first variable of `internalHom` into a
limit in `C`: `(ihom (colimit K)).obj Z ≅ limit (K.op ⋙ internalHom.flip.obj Z)`. -/
noncomputable def internalHomColimitIsoLimit [BraidedCategory C] [MonoidalClosed C]
    {J : Type w} [Category.{w'} J] (K : J ⥤ C) [HasColimit K] (Z : C) :
    (ihom (colimit K)).obj Z ≅ limit (K.op ⋙ internalHom.flip.obj Z) :=
  IsLimit.conePointUniqueUpToIso
    (isLimitOfPreserves (internalHom.flip.obj Z) (colimit.isColimit K).op)
    (limit.isLimit (K.op ⋙ internalHom.flip.obj Z))

@[reassoc (attr := simp)]
theorem internalHomColimitIsoLimit_hom_π [BraidedCategory C] [MonoidalClosed C]
    {J : Type w} [Category.{w'} J] (K : J ⥤ C) [HasColimit K] (Z : C) (j : J) :
    (internalHomColimitIsoLimit K Z).hom ≫
        limit.π (K.op ⋙ internalHom.flip.obj Z) (Opposite.op j) =
      (pre (colimit.ι K j)).app Z := by
  dsimp [internalHomColimitIsoLimit]
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfPreserves (internalHom.flip.obj Z) (colimit.isColimit K).op)
    (limit.isLimit (K.op ⋙ internalHom.flip.obj Z)) (Opposite.op j)

end LimitPreservation

section ExponentialArithmetic

variable {C : Type u} [Category.{v} C]

/-- Exponential currying isomorphism `(ihom (X ⊗ Y)).obj Z ≅ (ihom X).obj ((ihom Y).obj Z)` in
any symmetric monoidal closed category. -/
noncomputable def exponentialIsoProdCurrying [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) [Closed X] [Closed Y] [Closed (X ⊗ Y)] :
    (ihom (X ⊗ Y)).obj Z ≅ (ihom X).obj ((ihom Y).obj Z) :=
  ihomCurryIso X Y Z ≪≫ symmTransposeIso Y X Z

theorem exponentialIsoProdCurrying_hom [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) [Closed X] [Closed Y] [Closed (X ⊗ Y)] :
    (exponentialIsoProdCurrying X Y Z).hom = ihomCurry X Y Z ≫ symmTranspose Y X Z := by rfl

theorem exponentialIsoProdCurrying_inv [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) [Closed X] [Closed Y] [Closed (X ⊗ Y)] :
    (exponentialIsoProdCurrying X Y Z).inv = symmTranspose X Y Z ≫ ihomUncurry X Y Z := by rfl

/-- Naturality of `exponentialIsoProdCurrying` in the target object `Z`. -/
@[reassoc (attr := simp)]
theorem exponentialIsoProdCurrying_natural_right [MonoidalCategory C] [SymmetricCategory C]
    (X Y : C) {Z Z' : C} [Closed X] [Closed Y] [Closed (X ⊗ Y)] (g : Z ⟶ Z') :
    (ihom (X ⊗ Y)).map g ≫ (exponentialIsoProdCurrying X Y Z').hom =
      (exponentialIsoProdCurrying X Y Z).hom ≫ (ihom X).map ((ihom Y).map g) := by
  rw [exponentialIsoProdCurrying_hom, exponentialIsoProdCurrying_hom, ← Category.assoc]
  have h1 : (ihom (X ⊗ Y)).map g ≫ ihomCurry X Y Z' =
      ihomCurry X Y Z ≫ (ihom Y).map ((ihom X).map g) := by
    apply uncurry_injective; apply uncurry_injective
    have hev : ((X ⊗ Y) ◁ (ihom (X ⊗ Y)).map g) ≫ (ihom.ev (X ⊗ Y)).app Z' =
        (ihom.ev (X ⊗ Y)).app Z ≫ g := (ihom.ev (X ⊗ Y)).naturality g
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_right, uncurry_natural_right,
      uncurry_uncurry_ihomCurry, uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc,
      hev]
    simp only [Category.assoc]
  rw [h1, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (ihomCurry X Y Z ≫ ·) (symmTranspose_natural_right Y X g).symm

private noncomputable def preIso [MonoidalCategory C] {X Y : C} [Closed X] [Closed Y]
    (e : X ≅ Y) (Z : C) : (ihom Y).obj Z ≅ (ihom X).obj Z :=
  (Iso.mk (pre e.hom) (pre e.inv)
    (by ext; rw [NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id])
    (by ext; rw [NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id])).app Z

/-- Exponential currying isomorphism for categorical binary products `X ⨯ Y`:
`(ihom (X ⨯ Y)).obj Z ≅ (ihom X).obj ((ihom Y).obj Z)` in a Cartesian closed category. -/
noncomputable def exponentialIsoBinaryProdCurrying [CartesianMonoidalCategory C]
    [MonoidalClosed C] (X Y Z : C) : (ihom (X ⨯ Y)).obj Z ≅ (ihom X).obj ((ihom Y).obj Z) :=
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  preIso ((CartesianMonoidalCategory.tensorLeftIsoProd X).app Y) Z ≪≫
    exponentialIsoProdCurrying X Y Z

/-- Exponential unit isomorphism `(ihom (𝟙_ C)).obj X ≅ X` for `[Closed (𝟙_ C)]`. -/
noncomputable def exponentialIsoUnit [MonoidalCategory C] (X : C) [Closed (𝟙_ C)] :
    (ihom (𝟙_ C)).obj X ≅ X := unitIsoSelf X

theorem exponentialIsoUnit_hom_eq [MonoidalCategory C] [Closed (𝟙_ C)] (X : C) :
    (exponentialIsoUnit X).hom = (unitNatIso.app X).inv := by rfl

/-- Naturality of `exponentialIsoUnit` in `X`. -/
@[reassoc (attr := simp)]
theorem exponentialIsoUnit_natural [MonoidalCategory C] [Closed (𝟙_ C)] {X Y : C} (f : X ⟶ Y) :
    (ihom (𝟙_ C)).map f ≫ (exponentialIsoUnit Y).hom = (exponentialIsoUnit X).hom ≫ f :=
  (unitNatIso.inv).naturality f

/-- Exponential terminal-object isomorphism `(ihom (⊤_ C)).obj X ≅ X` in a Cartesian closed
category. -/
noncomputable def exponentialIsoTerminal [CartesianMonoidalCategory C] [MonoidalClosed C] (X : C) :
    (ihom (⊤_ C)).obj X ≅ X :=
  preIso (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal) X ≪≫
    exponentialIsoUnit X

/-- Exponential right-product isomorphism `(ihom X).obj (Y ⊗ Z) ≅ (ihom X).obj Y ⊗ (ihom X).obj Z`
in a Cartesian closed category. -/
noncomputable def exponentialIsoProdRight [CartesianMonoidalCategory C] (X Y Z : C) [Closed X] :
    (ihom X).obj (Y ⊗ Z) ≅ (ihom X).obj Y ⊗ (ihom X).obj Z :=
  CartesianMonoidalCategory.prodComparisonIso (ihom X) Y Z

@[reassoc (attr := simp)]
theorem exponentialIsoProdRight_hom_fst [CartesianMonoidalCategory C] (X Y Z : C) [Closed X] :
    (exponentialIsoProdRight X Y Z).hom ≫
        CartesianMonoidalCategory.fst ((ihom X).obj Y) ((ihom X).obj Z) =
      (ihom X).map (CartesianMonoidalCategory.fst Y Z) := by
  dsimp [exponentialIsoProdRight]; exact CartesianMonoidalCategory.prodComparison_fst (ihom X) Y Z

@[reassoc (attr := simp)]
theorem exponentialIsoProdRight_hom_snd [CartesianMonoidalCategory C] (X Y Z : C) [Closed X] :
    (exponentialIsoProdRight X Y Z).hom ≫
        CartesianMonoidalCategory.snd ((ihom X).obj Y) ((ihom X).obj Z) =
      (ihom X).map (CartesianMonoidalCategory.snd Y Z) := by
  dsimp [exponentialIsoProdRight]; exact CartesianMonoidalCategory.prodComparison_snd (ihom X) Y Z

/-- Exponential right-binary-product isomorphism
`(ihom X).obj (Y ⨯ Z) ≅ (ihom X).obj Y ⨯ (ihom X).obj Z` for `[Closed X] [HasBinaryProducts C]`. -/
noncomputable def exponentialIsoBinaryProdRight [MonoidalCategory C] [HasBinaryProducts C]
    (X Y Z : C) [Closed X] : (ihom X).obj (Y ⨯ Z) ≅ (ihom X).obj Y ⨯ (ihom X).obj Z :=
  PreservesLimitPair.iso (ihom X) Y Z

@[reassoc (attr := simp)]
theorem exponentialIsoBinaryProdRight_hom_fst [MonoidalCategory C] [HasBinaryProducts C]
    (X Y Z : C) [Closed X] :
    (exponentialIsoBinaryProdRight X Y Z).hom ≫ Limits.prod.fst = (ihom X).map Limits.prod.fst :=
  Limits.prodComparison_fst (ihom X) Y Z

@[reassoc (attr := simp)]
theorem exponentialIsoBinaryProdRight_hom_snd [MonoidalCategory C] [HasBinaryProducts C]
    (X Y Z : C) [Closed X] :
    (exponentialIsoBinaryProdRight X Y Z).hom ≫ Limits.prod.snd = (ihom X).map Limits.prod.snd :=
  Limits.prodComparison_snd (ihom X) Y Z

/-- Exponential left-coproduct isomorphism
`(ihom (X ⨿ Y)).obj Z ≅ (ihom X).obj Z ⨯ (ihom Y).obj Z` under
`[SymmetricCategory C] [HasBinaryCoproducts C] [HasBinaryProducts C] [MonoidalClosed C]`. -/
noncomputable def exponentialIsoCoprodLeft [MonoidalCategory C] [SymmetricCategory C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] [MonoidalClosed C] (X Y Z : C) :
    (ihom (X ⨿ Y)).obj Z ≅ (ihom X).obj Z ⨯ (ihom Y).obj Z :=
  let P := (ihom X).obj Z ⨯ (ihom Y).obj Z
  let hcolimP : IsColimit (BinaryCofan.mk
      (P ◁ (coprod.inl : X ⟶ X ⨿ Y)) (P ◁ (coprod.inr : Y ⟶ X ⨿ Y))) :=
    mapIsColimitOfPreservesOfIsColimit (tensorLeft P) _ _ (coprodIsCoprod X Y)
  let cP : BinaryCofan (P ⊗ X) (P ⊗ Y) := BinaryCofan.mk
    ((β_ P X).hom ≫ (X ◁ Limits.prod.fst) ≫ (ihom.ev X).app Z)
    ((β_ P Y).hom ≫ (Y ◁ Limits.prod.snd) ≫ (ihom.ev Y).app Z)
  { hom := Limits.prod.lift ((pre Limits.coprod.inl).app Z) ((pre Limits.coprod.inr).app Z)
    inv := curry ((β_ (X ⨿ Y) P).hom ≫ hcolimP.desc cP)
    hom_inv_id := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_id_eq_ev, uncurry_curry]
      let Q := (ihom (X ⨿ Y)).obj Z
      rw [← cancel_epi (β_ Q (X ⨿ Y)).hom, ← Category.assoc (β_ Q (X ⨿ Y)).hom,
        ← braiding_naturality_left, Category.assoc]
      change _ ≫ ((β_ P (X ⨿ Y)).hom ≫ (β_ (X ⨿ Y) P).hom ≫ hcolimP.desc cP) = _
      rw [symmetry_assoc]
      apply BinaryCofan.IsColimit.hom_ext
        (mapIsColimitOfPreservesOfIsColimit (tensorLeft Q) _ _ (coprodIsCoprod X Y))
      · change (Q ◁ coprod.inl) ≫ _ = (Q ◁ coprod.inl) ≫ _
        have hfac : (P ◁ coprod.inl) ≫ hcolimP.desc cP =
            (β_ P X).hom ≫ (X ◁ Limits.prod.fst) ≫ (ihom.ev X).app Z :=
          hcolimP.fac cP ⟨WalkingPair.left⟩
        rw [whisker_exchange_assoc, hfac, ← Category.assoc, braiding_naturality_left,
          Category.assoc, ← Category.assoc (X ◁ Limits.prod.lift _ _), ← whiskerLeft_comp,
          Limits.prod.lift_fst, id_tensor_pre_app_comp_ev, ← braiding_naturality_right_assoc]
      · change (Q ◁ coprod.inr) ≫ _ = (Q ◁ coprod.inr) ≫ _
        have hfac : (P ◁ coprod.inr) ≫ hcolimP.desc cP =
            (β_ P Y).hom ≫ (Y ◁ Limits.prod.snd) ≫ (ihom.ev Y).app Z :=
          hcolimP.fac cP ⟨WalkingPair.right⟩
        rw [whisker_exchange_assoc, hfac, ← Category.assoc, braiding_naturality_left,
          Category.assoc, ← Category.assoc (Y ◁ Limits.prod.lift _ _), ← whiskerLeft_comp,
          Limits.prod.lift_snd, id_tensor_pre_app_comp_ev, ← braiding_naturality_right_assoc]
    inv_hom_id := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp]
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_curry, braiding_naturality_left_assoc]
        have hfac : (P ◁ coprod.inl) ≫ hcolimP.desc cP =
            (β_ P X).hom ≫ (X ◁ Limits.prod.fst) ≫ (ihom.ev X).app Z :=
          hcolimP.fac cP ⟨WalkingPair.left⟩
        simpa only [Category.assoc, symmetry_assoc, ← uncurry_eq] using
          congrArg ((β_ X P).hom ≫ ·) hfac
      · rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp]
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_curry, braiding_naturality_left_assoc]
        have hfac : (P ◁ coprod.inr) ≫ hcolimP.desc cP =
            (β_ P Y).hom ≫ (Y ◁ Limits.prod.snd) ≫ (ihom.ev Y).app Z :=
          hcolimP.fac cP ⟨WalkingPair.right⟩
        simpa only [Category.assoc, symmetry_assoc, ← uncurry_eq] using
          congrArg ((β_ Y P).hom ≫ ·) hfac }

@[reassoc (attr := simp)]
theorem exponentialIsoCoprodLeft_hom_fst [MonoidalCategory C] [SymmetricCategory C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] [MonoidalClosed C] (X Y Z : C) :
    (exponentialIsoCoprodLeft X Y Z).hom ≫ Limits.prod.fst = (pre Limits.coprod.inl).app Z :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem exponentialIsoCoprodLeft_hom_snd [MonoidalCategory C] [SymmetricCategory C]
    [HasBinaryCoproducts C] [HasBinaryProducts C] [MonoidalClosed C] (X Y Z : C) :
    (exponentialIsoCoprodLeft X Y Z).hom ≫ Limits.prod.snd = (pre Limits.coprod.inr).app Z :=
  Limits.prod.lift_snd _ _

/-- Cartesian version of the exponential left-coproduct isomorphism:
`(ihom (X ⨿ Y)).obj Z ≅ (ihom X).obj Z ⊗ (ihom Y).obj Z`. -/
noncomputable def exponentialIsoCoprodLeftCartesian [CartesianMonoidalCategory C]
    [HasBinaryCoproducts C] [MonoidalClosed C] (X Y Z : C) :
    (ihom (X ⨿ Y)).obj Z ≅ (ihom X).obj Z ⊗ (ihom Y).obj Z :=
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  let _ := CartesianMonoidalCategory.toSymmetricCategory (C := C)
  exponentialIsoCoprodLeft X Y Z ≪≫
    (CartesianMonoidalCategory.tensorLeftIsoProd ((ihom X).obj Z)).symm.app ((ihom Y).obj Z)

@[reassoc (attr := simp)]
theorem exponentialIsoCoprodLeftCartesian_hom_fst [CartesianMonoidalCategory C]
    [HasBinaryCoproducts C] [MonoidalClosed C] (X Y Z : C) :
    (exponentialIsoCoprodLeftCartesian X Y Z).hom ≫
        CartesianMonoidalCategory.fst ((ihom X).obj Z) ((ihom Y).obj Z) =
      (pre Limits.coprod.inl).app Z := by
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  let _ := CartesianMonoidalCategory.toSymmetricCategory (C := C)
  dsimp [exponentialIsoCoprodLeftCartesian, CartesianMonoidalCategory.tensorLeftIsoProd]
  have h1 : ((CartesianMonoidalCategory.tensorProductIsBinaryProduct
      ((ihom X).obj Z) ((ihom Y).obj Z)).conePointUniqueUpToIso
        (limit.isLimit (pair ((ihom X).obj Z) ((ihom Y).obj Z)))).inv ≫
      CartesianMonoidalCategory.fst ((ihom X).obj Z) ((ihom Y).obj Z) = Limits.prod.fst :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct ((ihom X).obj Z) ((ihom Y).obj Z))
      (limit.isLimit (pair ((ihom X).obj Z) ((ihom Y).obj Z))) ⟨WalkingPair.left⟩
  rw [Category.assoc, h1]
  exact exponentialIsoCoprodLeft_hom_fst X Y Z

@[reassoc (attr := simp)]
theorem exponentialIsoCoprodLeftCartesian_hom_snd [CartesianMonoidalCategory C]
    [HasBinaryCoproducts C] [MonoidalClosed C] (X Y Z : C) :
    (exponentialIsoCoprodLeftCartesian X Y Z).hom ≫
        CartesianMonoidalCategory.snd ((ihom X).obj Z) ((ihom Y).obj Z) =
      (pre Limits.coprod.inr).app Z := by
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  let _ := CartesianMonoidalCategory.toSymmetricCategory (C := C)
  dsimp [exponentialIsoCoprodLeftCartesian, CartesianMonoidalCategory.tensorLeftIsoProd]
  have h1 : ((CartesianMonoidalCategory.tensorProductIsBinaryProduct
      ((ihom X).obj Z) ((ihom Y).obj Z)).conePointUniqueUpToIso
        (limit.isLimit (pair ((ihom X).obj Z) ((ihom Y).obj Z)))).inv ≫
      CartesianMonoidalCategory.snd ((ihom X).obj Z) ((ihom Y).obj Z) = Limits.prod.snd :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct ((ihom X).obj Z) ((ihom Y).obj Z))
      (limit.isLimit (pair ((ihom X).obj Z) ((ihom Y).obj Z))) ⟨WalkingPair.right⟩
  rw [Category.assoc, h1]
  exact exponentialIsoCoprodLeft_hom_snd X Y Z

end ExponentialArithmetic

/-- A self-enriched endofunctor on a monoidal closed category `C`, i.e. an `EnrichedFunctor C C C`
with respect to `MonoidalClosed.enrichedCategorySelf C`. -/
abbrev SelfEnrichedEndofunctor (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [MonoidalClosed C] : Type (max u v) :=
  let _ := MonoidalClosed.enrichedCategorySelf C
  EnrichedFunctor C C C

section SelfEnrichedStrengthAndMonads

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

private lemma eHomWhiskerLeft_self_eq (X : C) {Y Z : C} (g : Y ⟶ Z) :
    let _ := MonoidalClosed.enrichedCategorySelf C
    eHomWhiskerLeft C X g = (ihom X).map g :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft C X g

private lemma eHomWhiskerRight_self_eq {X Y : C} (f : X ⟶ Y) (Z : C) :
    let _ := MonoidalClosed.enrichedCategorySelf C
    eHomWhiskerRight C f Z = (pre f).app Z :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight C f Z

/-- Underlying morphism `F.obj X ⟶ F.obj Y` in `C` induced by a self-enriched endofunctor
`F : SelfEnrichedEndofunctor C`. -/
noncomputable def enrichedFunctorMap (F : SelfEnrichedEndofunctor C)
    {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  uncurry' (curry' f ≫ F.map X Y)

@[simp]
theorem curry'_enrichedFunctorMap (F : SelfEnrichedEndofunctor C) {X Y : C} (f : X ⟶ Y) :
    curry' (enrichedFunctorMap F f) = curry' f ≫ F.map X Y :=
  curry'_uncurry' _

@[simp]
theorem enrichedFunctorMap_id (F : SelfEnrichedEndofunctor C) (X : C) :
    enrichedFunctorMap F (𝟙 X) = 𝟙 (F.obj X) := by
  let _ := MonoidalClosed.enrichedCategorySelf C
  apply curry'_injective
  rw [curry'_enrichedFunctorMap, curry'_id, curry'_id]
  exact F.map_id X

@[simp]
theorem enrichedFunctorMap_comp (F : SelfEnrichedEndofunctor C)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    enrichedFunctorMap F (f ≫ g) = enrichedFunctorMap F f ≫ enrichedFunctorMap F g := by
  let _ := MonoidalClosed.enrichedCategorySelf C
  apply curry'_injective
  rw [curry'_enrichedFunctorMap, curry'_comp, curry'_comp, curry'_enrichedFunctorMap,
    curry'_enrichedFunctorMap, Category.assoc, Category.assoc]
  have hcomp : MonoidalClosed.comp X Y Z ≫ F.map X Z =
      (F.map X Y ⊗ₘ F.map Y Z) ≫ MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) :=
    F.map_comp X Y Z
  rw [hcomp, tensorHom_comp_tensorHom_assoc]

private lemma enrichedFunctor_map_comp_left (F : SelfEnrichedEndofunctor C)
    (X : C) {Y Z : C} (g : Y ⟶ Z) :
    F.map X Y ≫ (ihom (F.obj X)).map (enrichedFunctorMap F g) =
      (ihom X).map g ≫ F.map X Z := by
  let _ := MonoidalClosed.enrichedCategorySelf C
  have hcomp : MonoidalClosed.comp X Y Z ≫ F.map X Z =
      (F.map X Y ⊗ₘ F.map Y Z) ≫ MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) :=
    F.map_comp X Y Z
  have h1 := congrArg (fun k ↦ (ρ_ ((ihom X).obj Y)).inv ≫
      (((ihom X).obj Y) ◁ curry' g) ≫ k) hcomp
  have hL : (ρ_ ((ihom X).obj Y)).inv ≫ (((ihom X).obj Y) ◁ curry' g) ≫
      (F.map X Y ⊗ₘ F.map Y Z) =
      F.map X Y ≫ (ρ_ ((ihom (F.obj X)).obj (F.obj Y))).inv ≫
        (((ihom (F.obj X)).obj (F.obj Y)) ◁ curry' (enrichedFunctorMap F g)) := by
    let m1 : (ihom X).obj Y ⟶ (ihom (F.obj X)).obj (F.obj Y) := F.map X Y
    let m2 : (ihom Y).obj Z ⟶ (ihom (F.obj Y)).obj (F.obj Z) := F.map Y Z
    rw [curry'_enrichedFunctorMap]
    change (ρ_ ((ihom X).obj Y)).inv ≫ (((ihom X).obj Y) ◁ curry' g) ≫ (m1 ⊗ₘ m2) =
      m1 ≫ (ρ_ ((ihom (F.obj X)).obj (F.obj Y))).inv ≫
        (((ihom (F.obj X)).obj (F.obj Y)) ◁ (curry' g ≫ m2))
    rw [tensorHom_def', ← Category.assoc (((ihom X).obj Y) ◁ curry' g),
      ← MonoidalCategory.whiskerLeft_comp]
    have hstep1 := congrArg ((ρ_ ((ihom X).obj Y)).inv ≫ ·) (whisker_exchange m1 (curry' g ≫ m2))
    have hstep2 := congrArg (· ≫ (((ihom (F.obj X)).obj (F.obj Y)) ◁ (curry' g ≫ m2)))
      (rightUnitor_inv_naturality m1).symm
    rw [Category.assoc (ρ_ ((ihom X).obj Y)).inv, Category.assoc m1] at hstep2
    exact hstep1.trans hstep2
  have h1L : ((ρ_ ((ihom X).obj Y)).inv ≫ (((ihom X).obj Y) ◁ curry' g) ≫
      MonoidalClosed.comp X Y Z) ≫ F.map X Z = (ihom X).map g ≫ F.map X Z :=
    congrArg (· ≫ F.map X Z) (eHomWhiskerLeft_self_eq X g)
  have h1R : ((ρ_ ((ihom X).obj Y)).inv ≫ (((ihom X).obj Y) ◁ curry' g) ≫
      (F.map X Y ⊗ₘ F.map Y Z)) ≫ MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) =
      F.map X Y ≫ (ihom (F.obj X)).map (enrichedFunctorMap F g) := by
    rw [hL, Category.assoc, Category.assoc]
    exact congrArg (F.map X Y ≫ ·) (eHomWhiskerLeft_self_eq (F.obj X) (enrichedFunctorMap F g))
  simp only [Category.assoc] at h1 h1L h1R
  exact h1R.symm.trans (h1.symm.trans h1L)

private lemma enrichedFunctor_map_comp_right (F : SelfEnrichedEndofunctor C)
    {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map Y Z ≫ (pre (enrichedFunctorMap F f)).app (F.obj Z) =
      (pre f).app Z ≫ F.map X Z := by
  let _ := MonoidalClosed.enrichedCategorySelf C
  have hcomp : MonoidalClosed.comp X Y Z ≫ F.map X Z =
      (F.map X Y ⊗ₘ F.map Y Z) ≫ MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) :=
    F.map_comp X Y Z
  have h1 := congrArg (fun k ↦ (λ_ ((ihom Y).obj Z)).inv ≫
      (curry' f ▷ ((ihom Y).obj Z)) ≫ k) hcomp
  have hL : (λ_ ((ihom Y).obj Z)).inv ≫ (curry' f ▷ ((ihom Y).obj Z)) ≫
      (F.map X Y ⊗ₘ F.map Y Z) =
      F.map Y Z ≫ (λ_ ((ihom (F.obj Y)).obj (F.obj Z))).inv ≫
        (curry' (enrichedFunctorMap F f) ▷ ((ihom (F.obj Y)).obj (F.obj Z))) := by
    let m1 : (ihom X).obj Y ⟶ (ihom (F.obj X)).obj (F.obj Y) := F.map X Y
    let m2 : (ihom Y).obj Z ⟶ (ihom (F.obj Y)).obj (F.obj Z) := F.map Y Z
    rw [curry'_enrichedFunctorMap]
    change (λ_ ((ihom Y).obj Z)).inv ≫ (curry' f ▷ ((ihom Y).obj Z)) ≫ (m1 ⊗ₘ m2) =
      m2 ≫ (λ_ ((ihom (F.obj Y)).obj (F.obj Z))).inv ≫
        ((curry' f ≫ m1) ▷ ((ihom (F.obj Y)).obj (F.obj Z)))
    rw [tensorHom_def, ← Category.assoc (curry' f ▷ _), ← comp_whiskerRight]
    have hstep1 := congrArg ((λ_ ((ihom Y).obj Z)).inv ≫ ·)
      (whisker_exchange (curry' f ≫ m1) m2).symm
    have hstep2 := congrArg (· ≫ ((curry' f ≫ m1) ▷ ((ihom (F.obj Y)).obj (F.obj Z))))
      (leftUnitor_inv_naturality m2).symm
    rw [Category.assoc (λ_ ((ihom Y).obj Z)).inv, Category.assoc m2] at hstep2
    exact hstep1.trans hstep2
  have h1L : ((λ_ ((ihom Y).obj Z)).inv ≫ (curry' f ▷ ((ihom Y).obj Z)) ≫
      MonoidalClosed.comp X Y Z) ≫ F.map X Z = (pre f).app Z ≫ F.map X Z :=
    congrArg (· ≫ F.map X Z) (eHomWhiskerRight_self_eq f Z)
  have h1R : ((λ_ ((ihom Y).obj Z)).inv ≫ (curry' f ▷ ((ihom Y).obj Z)) ≫
      (F.map X Y ⊗ₘ F.map Y Z)) ≫ MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) =
      F.map Y Z ≫ (pre (enrichedFunctorMap F f)).app (F.obj Z) := by
    rw [hL, Category.assoc, Category.assoc]
    exact congrArg (F.map Y Z ≫ ·) (eHomWhiskerRight_self_eq (enrichedFunctorMap F f) (F.obj Z))
  simp only [Category.assoc] at h1 h1L h1R
  exact h1R.symm.trans (h1.symm.trans h1L)

/-- Canonical right tensorial strength `F.obj A ⊗ B ⟶ F.obj (A ⊗ B)` on a self-enriched
endofunctor `F : SelfEnrichedEndofunctor C`. -/
noncomputable def enrichedRightStrength (F : SelfEnrichedEndofunctor C) (A B : C) :
    F.obj A ⊗ B ⟶ F.obj (A ⊗ B) :=
  (F.obj A ◁ (curry (𝟙 (A ⊗ B)) : B ⟶ (ihom A).obj (A ⊗ B))) ≫
    (F.obj A ◁ F.map A (A ⊗ B)) ≫ (ihom.ev (F.obj A)).app (F.obj (A ⊗ B))

/-- Definitional unfolding of `enrichedRightStrength`. -/
theorem enrichedRightStrength_def (F : SelfEnrichedEndofunctor C) (A B : C) :
    enrichedRightStrength F A B =
      (F.obj A ◁ (curry (𝟙 (A ⊗ B)) : B ⟶ (ihom A).obj (A ⊗ B))) ≫
        (F.obj A ◁ F.map A (A ⊗ B)) ≫ (ihom.ev (F.obj A)).app (F.obj (A ⊗ B)) := by rfl

/-- Uncurrying characterization of `enrichedRightStrength F A B`. -/
@[simp]
theorem curry_enrichedRightStrength (F : SelfEnrichedEndofunctor C) (A B : C) :
    curry (enrichedRightStrength F A B) = curry (𝟙 (A ⊗ B)) ≫ F.map A (A ⊗ B) := by
  dsimp [enrichedRightStrength]
  rw [← whiskerLeft_comp_assoc, ← uncurry_eq, curry_uncurry]

/-- Naturality of `enrichedRightStrength` in both arguments `A` and `B`. -/
@[reassoc (attr := simp)]
theorem enrichedRightStrength_naturality (F : SelfEnrichedEndofunctor C)
    {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (enrichedFunctorMap F f ⊗ₘ g) ≫ enrichedRightStrength F A' B' =
      enrichedRightStrength F A B ≫ enrichedFunctorMap F (f ⊗ₘ g) := by
  apply curry_injective
  have h1 : curry ((enrichedFunctorMap F f ⊗ₘ g) ≫ enrichedRightStrength F A' B') =
      g ≫ curry (𝟙 (A' ⊗ B')) ≫ F.map A' (A' ⊗ B') ≫
        (pre (enrichedFunctorMap F f)).app (F.obj (A' ⊗ B')) := by
    rw [tensorHom_def', Category.assoc, curry_natural_left]
    apply congrArg (g ≫ ·)
    apply uncurry_injective
    rw [uncurry_curry, ← Category.assoc (curry (𝟙 (A' ⊗ B'))), uncurry_pre_app,
      ← curry_enrichedRightStrength, uncurry_curry]
  have h3 : g ≫ curry (𝟙 (A' ⊗ B')) ≫ (pre f).app (A' ⊗ B') = curry (f ⊗ₘ g) := by
    rw [curry_pre_app, Category.comp_id, ← curry_natural_left, ← tensorHom_def']
  have h4 : curry (f ⊗ₘ g) ≫ F.map A (A' ⊗ B') =
      curry (enrichedRightStrength F A B ≫ enrichedFunctorMap F (f ⊗ₘ g)) := by
    have h0 : curry (f ⊗ₘ g) = curry (𝟙 (A ⊗ B)) ≫ (ihom A).map (f ⊗ₘ g) := by
      rw [← curry_natural_right, Category.id_comp]
    rw [h0, Category.assoc, ← enrichedFunctor_map_comp_left F A (f ⊗ₘ g),
      ← Category.assoc (curry (𝟙 (A ⊗ B))), ← curry_enrichedRightStrength, ← curry_natural_right]
  rw [h1, enrichedFunctor_map_comp_right F f (A' ⊗ B')]
  have h12 : g ≫ curry (𝟙 (A' ⊗ B')) ≫ (pre f).app (A' ⊗ B') ≫ F.map A (A' ⊗ B') =
      (g ≫ curry (𝟙 (A' ⊗ B')) ≫ (pre f).app (A' ⊗ B')) ≫ F.map A (A' ⊗ B') := by
    simp only [Category.assoc]
  rw [h12, h3, h4]

/-- Right unitor coherence for `enrichedRightStrength`. -/
@[reassoc (attr := simp)]
theorem enrichedRightStrength_rightUnitor (F : SelfEnrichedEndofunctor C) (A : C) :
    enrichedRightStrength F A (𝟙_ C) ≫ enrichedFunctorMap F (ρ_ A).hom = (ρ_ (F.obj A)).hom := by
  apply curry_injective
  rw [curry_natural_right, curry_enrichedRightStrength, Category.assoc,
    enrichedFunctor_map_comp_left F A (ρ_ A).hom, ← Category.assoc, ← curry_natural_right,
    Category.id_comp]
  have hL : curry (ρ_ A).hom = curry' (𝟙 A) := by rw [← Category.comp_id (ρ_ A).hom]; rfl
  have hR : curry (ρ_ (F.obj A)).hom = curry' (𝟙 (F.obj A)) := by
    rw [← Category.comp_id (ρ_ (F.obj A)).hom]; rfl
  rw [hL, hR]
  let _ := MonoidalClosed.enrichedCategorySelf C
  have hid : MonoidalClosed.id A ≫ F.map A A = MonoidalClosed.id (F.obj A) := F.map_id A
  rwa [← curry'_id A, ← curry'_id (F.obj A)] at hid

private lemma curry_comp_curry_eq
    (X Y Z B D : C) (u : X ⊗ B ⟶ Y) (v : Y ⊗ D ⟶ Z) :
    (curry u ⊗ₘ curry v) ≫ MonoidalClosed.comp X Y Z =
      curry ((α_ X B D).inv ≫ (u ▷ D) ≫ v) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    tensorHom_def, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    ← Category.assoc (X ◁ (curry u ▷ D)), associator_inv_naturality_middle, Category.assoc,
    ← whisker_exchange_assoc, ← Category.assoc ((X ◁ curry u) ▷ _), ← comp_whiskerRight,
    whiskerLeft_curry_ihom_ev_app, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [whiskerLeft_curry_ihom_ev_app]

/-- Associator coherence for `enrichedRightStrength`. -/
@[reassoc]
theorem enrichedRightStrength_associator (F : SelfEnrichedEndofunctor C) (A B D : C) :
    (enrichedRightStrength F A B ▷ D) ≫ enrichedRightStrength F (A ⊗ B) D ≫
        enrichedFunctorMap F (α_ A B D).hom =
      (α_ (F.obj A) B D).hom ≫ enrichedRightStrength F A (B ⊗ D) := by
  rw [← Iso.inv_comp_eq]
  have h1 : (curry (𝟙 (A ⊗ B)) ⊗ₘ curry (α_ A B D).hom) ≫
      MonoidalClosed.comp A (A ⊗ B) (A ⊗ (B ⊗ D)) = curry (𝟙 (A ⊗ (B ⊗ D))) := by
    rw [curry_comp_curry_eq]
    simp only [Category.id_comp, id_whiskerRight, Iso.inv_hom_id]
  let _ := MonoidalClosed.enrichedCategorySelf C
  have hcomp : MonoidalClosed.comp A (A ⊗ B) (A ⊗ (B ⊗ D)) ≫ F.map A (A ⊗ (B ⊗ D)) =
      (F.map A (A ⊗ B) ⊗ₘ F.map (A ⊗ B) (A ⊗ (B ⊗ D))) ≫
        MonoidalClosed.comp (F.obj A) (F.obj (A ⊗ B)) (F.obj (A ⊗ (B ⊗ D))) :=
    F.map_comp A (A ⊗ B) (A ⊗ (B ⊗ D))
  have h2 := congrArg (fun k ↦ (curry (𝟙 (A ⊗ B)) ⊗ₘ curry (α_ A B D).hom) ≫ k) hcomp
  rw [← Category.assoc _ (MonoidalClosed.comp A (A ⊗ B) (A ⊗ (B ⊗ D))), h1,
    ← Category.assoc _ (F.map A (A ⊗ B) ⊗ₘ F.map (A ⊗ B) (A ⊗ (B ⊗ D))),
    tensorHom_comp_tensorHom, ← curry_enrichedRightStrength F A B] at h2
  have hv : curry (enrichedRightStrength F (A ⊗ B) D ≫ enrichedFunctorMap F (α_ A B D).hom) =
      curry (α_ A B D).hom ≫ F.map (A ⊗ B) (A ⊗ (B ⊗ D)) := by
    rw [curry_natural_right, curry_enrichedRightStrength, Category.assoc,
      enrichedFunctor_map_comp_left F (A ⊗ B) (α_ A B D).hom, ← Category.assoc,
      ← curry_natural_right, Category.id_comp]
  rw [← hv, curry_comp_curry_eq, ← curry_enrichedRightStrength F A (B ⊗ D)] at h2
  exact curry_injective (by simpa only [Category.assoc] using h2.symm)

/-- Canonical left tensorial strength `A ⊗ F.obj B ⟶ F.obj (A ⊗ B)` on a self-enriched
endofunctor `F : SelfEnrichedEndofunctor C` over a symmetric monoidal closed category `C`. -/
noncomputable def enrichedTensorialStrength [SymmetricCategory C]
    (F : SelfEnrichedEndofunctor C) (A B : C) : A ⊗ F.obj B ⟶ F.obj (A ⊗ B) :=
  (β_ A (F.obj B)).hom ≫ enrichedRightStrength F B A ≫ enrichedFunctorMap F (β_ B A).hom

/-- Definitional unfolding of `enrichedTensorialStrength`. -/
theorem enrichedTensorialStrength_def [SymmetricCategory C]
    (F : SelfEnrichedEndofunctor C) (A B : C) :
    enrichedTensorialStrength F A B =
      (β_ A (F.obj B)).hom ≫ enrichedRightStrength F B A ≫ enrichedFunctorMap F (β_ B A).hom := by
  rfl

/-- Naturality of `enrichedTensorialStrength` in both variables `A` and `B`. -/
@[reassoc (attr := simp)]
theorem enrichedTensorialStrength_naturality [SymmetricCategory C]
    (F : SelfEnrichedEndofunctor C) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ enrichedFunctorMap F g) ≫ enrichedTensorialStrength F A' B' =
      enrichedTensorialStrength F A B ≫ enrichedFunctorMap F (f ⊗ₘ g) := by
  rw [enrichedTensorialStrength_def, enrichedTensorialStrength_def, braiding_naturality_assoc,
    enrichedRightStrength_naturality_assoc, ← enrichedFunctorMap_comp, braiding_naturality,
    enrichedFunctorMap_comp]
  simp only [Category.assoc]

/-- Left unitor coherence for `enrichedTensorialStrength`. -/
@[reassoc (attr := simp)]
theorem enrichedTensorialStrength_leftUnitor [SymmetricCategory C]
    (F : SelfEnrichedEndofunctor C) (B : C) :
    enrichedTensorialStrength F (𝟙_ C) B ≫ enrichedFunctorMap F (λ_ B).hom =
      (λ_ (F.obj B)).hom := by
  rw [enrichedTensorialStrength_def, Category.assoc, Category.assoc, ← enrichedFunctorMap_comp,
    braiding_leftUnitor, enrichedRightStrength_rightUnitor, braiding_rightUnitor]

omit [MonoidalClosed C] in
private lemma enrichedTensorialStrength_braiding_aux1 [BraidedCategory C] (A X B : C) :
    (A ◁ (β_ B X).hom) ≫ (β_ A (X ⊗ B)).hom =
      (α_ A B X).inv ≫ (β_ (A ⊗ B) X).hom ≫ (X ◁ (β_ A B).hom) ≫ (α_ X B A).inv := by
  rw [BraidedCategory.braiding_tensor_left_hom A B X,
    BraidedCategory.braiding_tensor_right_hom A X B]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [MonoidalClosed C] in
private lemma enrichedTensorialStrength_braiding_aux2 [BraidedCategory C] (A B D : C) :
    ((β_ D B).hom ▷ A) ≫ (β_ (B ⊗ D) A).hom ≫ (α_ A B D).inv =
      (α_ D B A).hom ≫ (D ◁ (β_ B A).hom) ≫ (β_ D (A ⊗ B)).hom := by
  have h := congrArg (· ≫ (α_ A B D).inv) (braiding_tensor_comp_assoc_aux D B A)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- Associator coherence for `enrichedTensorialStrength`. -/
@[reassoc]
theorem enrichedTensorialStrength_associator [SymmetricCategory C]
    (F : SelfEnrichedEndofunctor C) (A B D : C) :
    (A ◁ enrichedTensorialStrength F B D) ≫ enrichedTensorialStrength F A (B ⊗ D) ≫
        enrichedFunctorMap F (α_ A B D).inv =
      (α_ A B (F.obj D)).inv ≫ enrichedTensorialStrength F (A ⊗ B) D := by
  rw [enrichedTensorialStrength_def, enrichedTensorialStrength_def, enrichedTensorialStrength_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [braiding_naturality_right_assoc, ← Category.assoc (A ◁ enrichedRightStrength F D B),
    braiding_naturality_right, Category.assoc, ← Category.assoc (A ◁ (β_ B (F.obj D)).hom),
    enrichedTensorialStrength_braiding_aux1 A (F.obj D) B,
    Category.assoc, Category.assoc, Category.assoc]
  have hnatL : (enrichedFunctorMap F (β_ D B).hom ▷ A) ≫ enrichedRightStrength F (B ⊗ D) A =
      enrichedRightStrength F (D ⊗ B) A ≫ enrichedFunctorMap F ((β_ D B).hom ▷ A) := by
    simpa only [tensorHom_id] using enrichedRightStrength_naturality F (β_ D B).hom (𝟙 A)
  rw [← Category.assoc (enrichedFunctorMap F (β_ D B).hom ▷ A), hnatL, Category.assoc]
  have hass := enrichedRightStrength_associator F D B A
  rw [← Iso.inv_comp_eq] at hass
  have hsub : (F.obj D ◁ (β_ A B).hom) ≫ (α_ (F.obj D) B A).inv ≫
      (enrichedRightStrength F D B ▷ A) ≫ enrichedRightStrength F (D ⊗ B) A =
      enrichedRightStrength F D (A ⊗ B) ≫ enrichedFunctorMap F (D ◁ (β_ A B).hom) ≫
        enrichedFunctorMap F (α_ D B A).inv := by
    have hass1 := congrArg (· ≫ enrichedFunctorMap F (α_ D B A).inv) hass
    simp only [Category.assoc, ← enrichedFunctorMap_comp, Iso.hom_inv_id, enrichedFunctorMap_id,
      Category.comp_id] at hass1
    rw [← Category.assoc (α_ (F.obj D) B A).inv, show ((α_ (F.obj D) B A).inv ≫
        (enrichedRightStrength F D B ▷ A)) ≫ enrichedRightStrength F (D ⊗ B) A =
        enrichedRightStrength F D (B ⊗ A) ≫ enrichedFunctorMap F (α_ D B A).inv by
      simpa only [Category.assoc] using hass1]
    have hnatR : (F.obj D ◁ (β_ A B).hom) ≫ enrichedRightStrength F D (B ⊗ A) =
        enrichedRightStrength F D (A ⊗ B) ≫ enrichedFunctorMap F (D ◁ (β_ A B).hom) := by
      simpa only [id_tensorHom, enrichedFunctorMap_id] using
        enrichedRightStrength_naturality F (𝟙 D) (β_ A B).hom
    rw [← Category.assoc (F.obj D ◁ (β_ A B).hom), hnatR, Category.assoc]
  rw [← Category.assoc (enrichedRightStrength F D B ▷ A),
    ← Category.assoc (α_ (F.obj D) B A).inv, ← Category.assoc (F.obj D ◁ (β_ A B).hom),
    hsub, Category.assoc, Category.assoc]
  congr 3
  rw [← enrichedFunctorMap_comp, ← enrichedFunctorMap_comp, ← enrichedFunctorMap_comp,
    ← enrichedFunctorMap_comp]
  congr 1
  rw [enrichedTensorialStrength_braiding_aux2 A B D, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, symmetry, whiskerLeft_id, Category.id_comp]

end SelfEnrichedStrengthAndMonads

/-- A `SelfEnrichedMonad C` extends `T : Monad C` with enriched action on internal Homs
`mapHom : ∀ X Y : C, (ihom X).obj Y ⟶ (ihom (T.obj X)).obj (T.obj Y)` preserving enriched
identities and composition and compatible with `T.map`, `T.η`, and `T.μ`. -/
structure SelfEnrichedMonad (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [MonoidalClosed C] extends Monad C where
  /-- Enriched functor action on internal Homs. -/
  mapHom : ∀ X Y : C, (ihom X).obj Y ⟶ (ihom (toFunctor.obj X)).obj (toFunctor.obj Y)
  /-- Compatibility with enriched identities `MonoidalClosed.id`. -/
  mapHom_id : ∀ X : C,
    MonoidalClosed.id X ≫ mapHom X X = MonoidalClosed.id (toFunctor.obj X) := by cat_disch
  /-- Compatibility with enriched composition `MonoidalClosed.comp`. -/
  mapHom_comp : ∀ X Y Z : C,
    MonoidalClosed.comp X Y Z ≫ mapHom X Z =
      (mapHom X Y ⊗ₘ mapHom Y Z) ≫
        MonoidalClosed.comp (toFunctor.obj X) (toFunctor.obj Y) (toFunctor.obj Z) := by cat_disch
  /-- Compatibility with the underlying functor `map` via `curry'`. -/
  curry'_map : ∀ {X Y : C} (f : X ⟶ Y),
    curry' f ≫ mapHom X Y = curry' (toFunctor.map f) := by cat_disch
  /-- Enriched naturality of the monad unit `η` with respect to `mapHom`. -/
  mapHom_η : ∀ X Y : C,
    curry (η.app (X ⊗ Y)) =
      curry (𝟙 (X ⊗ Y)) ≫ mapHom X (X ⊗ Y) ≫
        (pre (η.app X)).app (toFunctor.obj (X ⊗ Y)) := by
    cat_disch
  /-- Enriched naturality of the monad multiplication `μ` with respect to `mapHom`. -/
  mapHom_μ : ∀ X Y : C,
    mapHom X Y ≫ (pre (μ.app X)).app (toFunctor.obj Y) =
      mapHom X Y ≫ mapHom (toFunctor.obj X) (toFunctor.obj Y) ≫
        (ihom (toFunctor.obj (toFunctor.obj X))).map (μ.app Y) := by
    cat_disch

attribute [reassoc (attr := simp)]
  SelfEnrichedMonad.mapHom_id
  SelfEnrichedMonad.mapHom_comp
  SelfEnrichedMonad.curry'_map
  SelfEnrichedMonad.mapHom_μ

attribute [reassoc] SelfEnrichedMonad.mapHom_η

section SelfEnrichedMonadStrength

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Every `SelfEnrichedMonad C` determines a `SelfEnrichedEndofunctor C`. -/
@[expose] def SelfEnrichedMonad.toEnrichedFunctor (T : SelfEnrichedMonad C) :
    SelfEnrichedEndofunctor C where
  obj := T.obj
  map := T.mapHom
  map_id := T.mapHom_id
  map_comp := T.mapHom_comp

lemma SelfEnrichedMonad.toEnrichedFunctor_obj (T : SelfEnrichedMonad C) (X : C) :
    T.toEnrichedFunctor.obj X = T.obj X := rfl

lemma SelfEnrichedMonad.toEnrichedFunctor_map (T : SelfEnrichedMonad C) (X Y : C) :
    T.toEnrichedFunctor.map X Y = T.mapHom X Y := rfl

@[simp]
lemma SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor (T : SelfEnrichedMonad C)
    {X Y : C} (f : X ⟶ Y) :
    enrichedFunctorMap T.toEnrichedFunctor f = T.map f := by
  apply curry'_injective
  rw [curry'_enrichedFunctorMap]
  exact T.curry'_map f

theorem SelfEnrichedMonad.rightStrengthOfMonoidalClosed_mul (T : SelfEnrichedMonad C)
    (A B : C) :
    (T.μ.app A ▷ B) ≫ enrichedRightStrength T.toEnrichedFunctor A B =
      enrichedRightStrength T.toEnrichedFunctor (T.obj A) B ≫
        T.map (enrichedRightStrength T.toEnrichedFunctor A B) ≫ T.μ.app (A ⊗ B) := by
  apply curry_injective
  have hL : curry ((T.μ.app A ▷ B) ≫ enrichedRightStrength T.toEnrichedFunctor A B) =
      curry (𝟙 (A ⊗ B)) ≫ T.mapHom A (A ⊗ B) ≫ (pre (T.μ.app A)).app (T.obj (A ⊗ B)) := by
    apply uncurry_injective
    rw [uncurry_curry]
    change (T.μ.app A ▷ B) ≫ ((T.obj A ◁ curry (𝟙 (A ⊗ B))) ≫
      (T.obj A ◁ T.mapHom A (A ⊗ B)) ≫ (ihom.ev (T.obj A)).app (T.obj (A ⊗ B))) =
      ((T.toFunctor ⋙ T.toFunctor).obj A ◁
        (curry (𝟙 (A ⊗ B)) ≫ T.mapHom A (A ⊗ B) ≫ (pre (T.μ.app A)).app (T.obj (A ⊗ B)))) ≫
        (ihom.ev ((T.toFunctor ⋙ T.toFunctor).obj A)).app (T.obj (A ⊗ B))
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← id_tensor_pre_app_comp_ev (T.μ.app A) (T.obj (A ⊗ B))]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  let stAB : T.obj A ⊗ B ⟶ T.obj (A ⊗ B) := enrichedRightStrength T.toEnrichedFunctor A B
  let stTAB : T.obj (T.obj A) ⊗ B ⟶ T.obj (T.obj A ⊗ B) :=
    enrichedRightStrength T.toEnrichedFunctor (T.obj A) B
  have hc2 : T.mapHom (T.obj A) (T.obj A ⊗ B) ≫ (ihom (T.obj (T.obj A))).map (T.map stAB) =
      (ihom (T.obj A)).map stAB ≫ T.mapHom (T.obj A) (T.obj (A ⊗ B)) := by
    have h := enrichedFunctor_map_comp_left T.toEnrichedFunctor (T.obj A) stAB
    rw [SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor] at h; exact h
  have hcur : curry (𝟙 (T.obj A ⊗ B)) ≫ (ihom (T.obj A)).map stAB =
      curry (𝟙 (A ⊗ B)) ≫ T.mapHom A (A ⊗ B) := by
    have hnat := curry_natural_right (𝟙 (T.obj A ⊗ B)) stAB
    rw [Category.id_comp] at hnat
    exact hnat.symm.trans (curry_enrichedRightStrength T.toEnrichedFunctor A B)
  have h1c : curry stTAB = curry (𝟙 (T.obj A ⊗ B)) ≫ T.mapHom (T.obj A) (T.obj A ⊗ B) :=
    curry_enrichedRightStrength T.toEnrichedFunctor (T.obj A) B
  have h1a : curry ((stTAB ≫ T.map stAB) ≫ T.μ.app (A ⊗ B)) =
      curry (stTAB ≫ T.map stAB) ≫ (ihom (T.obj (T.obj A))).map (T.μ.app (A ⊗ B)) :=
    curry_natural_right _ _
  have h1b : curry (stTAB ≫ T.map stAB) =
      curry stTAB ≫ (ihom (T.obj (T.obj A))).map (T.map stAB) := curry_natural_right _ _
  have hR : curry (stTAB ≫ T.map stAB ≫ T.μ.app (A ⊗ B)) =
      curry (𝟙 (A ⊗ B)) ≫ T.mapHom A (A ⊗ B) ≫ (pre (T.μ.app A)).app (T.obj (A ⊗ B)) := by
    rw [← Category.assoc stTAB, h1a, h1b, h1c, Category.assoc (curry (𝟙 (T.obj A ⊗ B))), hc2,
      ← Category.assoc (curry (𝟙 (T.obj A ⊗ B))), hcur, Category.assoc, Category.assoc,
      ← T.mapHom_μ A (A ⊗ B)]
  exact hL.trans hR.symm

/-- Canonical right tensorial strength `T.toMonad.RightStrength` induced by a
`SelfEnrichedMonad C` over any monoidal closed category `C`. -/
noncomputable def rightStrengthOfMonoidalClosed (T : SelfEnrichedMonad C) :
    T.toMonad.RightStrength where
  app A B := enrichedRightStrength T.toEnrichedFunctor A B
  naturality {A A' B B'} f g := by
    have h := enrichedRightStrength_naturality T.toEnrichedFunctor f g
    rw [SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor,
      SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor] at h; exact h
  rightUnitor A := by
    have h := enrichedRightStrength_rightUnitor T.toEnrichedFunctor A
    rw [SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor] at h; exact h
  associator A B D := by
    have h := enrichedRightStrength_associator T.toEnrichedFunctor A B D
    rw [SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor] at h; exact h
  unit A B := by
    apply curry_injective
    let k : B ⟶ (ihom A).obj (T.obj (A ⊗ B)) :=
      curry (𝟙 (A ⊗ B)) ≫ T.mapHom A (A ⊗ B) ≫ (pre (T.η.app A)).app (T.obj (A ⊗ B))
    have hL : (T.η.app A ▷ B) ≫ enrichedRightStrength T.toEnrichedFunctor A B =
        (A ◁ k) ≫ (ihom.ev A).app (T.obj (A ⊗ B)) := by
      dsimp only [k]
      change (T.η.app A ▷ B) ≫ ((T.obj A ◁ curry (𝟙 (A ⊗ B))) ≫
        (T.obj A ◁ T.mapHom A (A ⊗ B)) ≫ (ihom.ev (T.obj A)).app (T.obj (A ⊗ B))) = _
      dsimp only [Functor.id_obj]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← id_tensor_pre_app_comp_ev]
      simp only [← whiskerLeft_comp_assoc]
    exact (by rw [hL, ← uncurry_eq]; exact curry_uncurry k :
      curry ((T.η.app A ▷ B) ≫ enrichedRightStrength T.toEnrichedFunctor A B) = k).trans
      (T.mapHom_η A B).symm
  mul := T.rightStrengthOfMonoidalClosed_mul

/-- Canonical left tensorial strength `_root_.CategoryTheory.Monad.LeftStrength T.toMonad`
induced by any `SelfEnrichedMonad C` over a symmetric monoidal closed category `C`. -/
noncomputable def strongMonadOfSymmetricMonoidalClosed [SymmetricCategory C]
    (T : SelfEnrichedMonad C) : _root_.CategoryTheory.Monad.LeftStrength T.toMonad :=
  (rightStrengthOfMonoidalClosed T).toLeftStrength

@[simp]
theorem strongMonadOfSymmetricMonoidalClosed_app [SymmetricCategory C]
    (T : SelfEnrichedMonad C) (A B : C) :
    (strongMonadOfSymmetricMonoidalClosed T).app A B =
      enrichedTensorialStrength T.toEnrichedFunctor A B := by
  change (β_ A (T.obj B)).hom ≫ enrichedRightStrength T.toEnrichedFunctor B A ≫
      T.map (β_ B A).hom =
    (β_ A (T.obj B)).hom ≫ enrichedRightStrength T.toEnrichedFunctor B A ≫
      enrichedFunctorMap T.toEnrichedFunctor (β_ B A).hom
  rw [SelfEnrichedMonad.enrichedFunctorMap_toEnrichedFunctor]; rfl

end SelfEnrichedMonadStrength

section ConcreteWitnesses

open _root_.CategoryTheory.Monad

/-- Concrete `SelfEnrichedMonad (Type u)` given by the writer monad `X ↦ M × X` for any
monoid `M : Type u`, with `mapHom X Y g (m, x) = (m, g x)`. -/
@[expose] def writerSelfEnrichedMonad (M : Type u) [Monoid M] : SelfEnrichedMonad (Type u) where
  toMonad := writerTypeMonad M
  mapHom X Y := TypeCat.ofHom fun g : X ⟶ Y ↦ TypeCat.ofHom fun p : M × X ↦ (p.1, g.hom p.2)
  mapHom_id X := rfl
  mapHom_comp X Y Z := by ext g; rfl
  curry'_map f := rfl
  mapHom_η X Y := rfl
  mapHom_μ X Y := rfl

@[simp, grind =]
theorem writerSelfEnrichedMonad_mapHom_apply (M : Type u) [Monoid M] {X Y : Type u}
    (g : X ⟶ Y) (m : M) (x : X) :
    (((writerSelfEnrichedMonad M).mapHom X Y g : M × X ⟶ M × Y)).hom (m, x) = (m, g.hom x) := rfl

/-- Pointwise evaluation of `enrichedTensorialStrength` on
`(writerSelfEnrichedMonad M).toEnrichedFunctor`. -/
@[simp, grind =]
theorem enrichedTensorialStrength_writer_apply (M : Type u) [Monoid M] {A B : Type u}
    (a : A) (m : M) (b : B) :
    (enrichedTensorialStrength (writerSelfEnrichedMonad M).toEnrichedFunctor A B).hom
      (a, (m, b)) = (m, (a, b)) := by rfl

/-- Pointwise evaluation of the induced left tensorial strength on `writerSelfEnrichedMonad M`:
`(x, (m, y)) ↦ (m, (x, y))`. -/
theorem strongMonad_writerSelfEnrichedMonad_apply (M : Type u) [Monoid M] {A B : Type u}
    (a : A) (m : M) (b : B) :
    ((strongMonadOfSymmetricMonoidalClosed
      (writerSelfEnrichedMonad M)).app A B).hom (a, (m, b)) = (m, (a, b)) := by
  rw [strongMonadOfSymmetricMonoidalClosed_app]; rfl

/-- Concrete positive witness of exponential currying on `Bool` and `Fin 2` in `Type 0`. -/
theorem exponentialIsoProdCurrying_bool_fin2_apply
    (f : (Bool ⊗ Fin 2) ⟶ Bool) (b : Bool) (i : Fin 2) :
    (((exponentialIsoProdCurrying Bool (Fin 2) Bool).hom.hom f :
      Bool ⟶ (Fin 2 ⟶ Bool)).hom b).hom i = f.hom (b, i) := by rfl

/-- Concrete positive witness of the left-coproduct exponential isomorphism on `Bool` and `Fin 2`
in `Type 0`. -/
theorem exponentialIsoCoprodLeft_bool_fin2_apply (f : (Bool ⨿ Fin 2) ⟶ Bool) :
    ((Limits.prod.fst : ((ihom Bool).obj Bool ⨯ (ihom (Fin 2)).obj Bool) ⟶
        (ihom Bool).obj Bool).hom ((exponentialIsoCoprodLeft Bool (Fin 2) Bool).hom.hom f),
      (Limits.prod.snd : ((ihom Bool).obj Bool ⨯ (ihom (Fin 2)).obj Bool) ⟶
        (ihom (Fin 2)).obj Bool).hom ((exponentialIsoCoprodLeft Bool (Fin 2) Bool).hom.hom f)) =
      (Limits.coprod.inl ≫ f, Limits.coprod.inr ≫ f) := by
  have h1 : ((exponentialIsoCoprodLeft Bool (Fin 2) Bool).hom ≫ Limits.prod.fst).hom f =
      Limits.coprod.inl ≫ f := by rw [exponentialIsoCoprodLeft_hom_fst]; rfl
  have h2 : ((exponentialIsoCoprodLeft Bool (Fin 2) Bool).hom ≫ Limits.prod.snd).hom f =
      Limits.coprod.inr ≫ f := by rw [exponentialIsoCoprodLeft_hom_snd]; rfl
  exact Prod.ext h1 h2

/-- Negative sharpness witness:
`internalComp Bool Bool Bool ≠ MonoidalClosed.comp Bool Bool Bool`. -/
theorem internalComp_ne_monoidalClosed_comp_bool :
    internalComp Bool Bool Bool ≠ MonoidalClosed.comp Bool Bool Bool := by
  intro h
  let f : ((ihom Bool).obj Bool : Type) := TypeCat.ofHom (fun _ : Bool ↦ true)
  let g : ((ihom Bool).obj Bool : Type) := TypeCat.ofHom (fun _ : Bool ↦ false)
  have hval := congrArg (fun k : ((ihom Bool).obj Bool ⊗ (ihom Bool).obj Bool ⟶
      (ihom Bool).obj Bool) ↦ ((k.hom (g, f) : Bool ⟶ Bool)).hom true) h
  change false = true at hval
  cases hval

/-- Negative sharpness witness:
`ihom Bool : Type 0 ⥤ Type 0` does not preserve binary coproducts. -/
theorem not_preservesBinaryCoproducts_ihom_bool :
    ¬ PreservesColimit (pair Bool Bool) (ihom Bool) := by
  intro hpres
  let e : ((ihom Bool).obj Bool ⨿ (ihom Bool).obj Bool) ≅ (ihom Bool).obj (Bool ⨿ Bool) :=
    PreservesColimitPair.iso (ihom Bool) Bool Bool
  let eHom : ((ihom Bool).obj Bool : Type) ≃ (Bool → Bool) :=
    ⟨fun f b ↦ (f : Bool ⟶ Bool).hom b, TypeCat.ofHom, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eHomCop : ((ihom Bool).obj (Bool ⨿ Bool) : Type) ≃ (Bool → (Bool ⨿ Bool)) :=
    ⟨fun f b ↦ (f : Bool ⟶ (Bool ⨿ Bool)).hom b, TypeCat.ofHom, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcop1 : ((ihom Bool).obj Bool ⨿ (ihom Bool).obj Bool) ≃ ((Bool → Bool) ⊕ (Bool → Bool)) :=
    (Types.binaryCoproductIso ((ihom Bool).obj Bool) ((ihom Bool).obj Bool)).toEquiv.trans
      (Equiv.sumCongr eHom eHom)
  have hfun2 : (ihom Bool).obj (Bool ⨿ Bool) ≃ (Bool → (Bool ⊕ Bool)) :=
    eHomCop.trans (Equiv.arrowCongr (Equiv.refl Bool) (Types.binaryCoproductIso Bool Bool).toEquiv)
  have hcard := Fintype.card_congr (hcop1.symm.trans (e.toEquiv.trans hfun2))
  have h1 : Fintype.card ((Bool → Bool) ⊕ (Bool → Bool)) = 8 := by
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool]; decide
  have h2 : Fintype.card (Bool → (Bool ⊕ Bool)) = 16 := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_bool]; decide
  omega

/-- Negative sharpness witness: the strong monad on `FreeMonoid Bool` induced by
`writerSelfEnrichedMonad (FreeMonoid Bool)` is not commutative. -/
theorem not_isCommutative_writerSelfEnrichedMonad_freeMonoid_bool :
    ¬ (rightStrengthOfMonoidalClosed (writerSelfEnrichedMonad (FreeMonoid Bool))).IsCommutative :=
  by
  intro hcomm
  apply not_isCommutative_writerRightStrength_freeMonoid_bool
  intro A B
  let τ1 := rightStrengthOfMonoidalClosed (writerSelfEnrichedMonad (FreeMonoid Bool))
  let τ2 := writerRightStrength (FreeMonoid Bool)
  have happ : ∀ X Y : Type, τ1.app X Y = τ2.app X Y := fun X Y ↦ rfl
  have hL : τ1.dstLeft A B = τ2.dstLeft A B := by
    rw [RightStrength.dstLeft_def, RightStrength.dstLeft_def,
      RightStrength.toLeftStrength_app, RightStrength.toLeftStrength_app, happ, happ]; rfl
  have hR : τ1.dstRight A B = τ2.dstRight A B := by
    rw [RightStrength.dstRight_def, RightStrength.dstRight_def,
      RightStrength.toLeftStrength_app, RightStrength.toLeftStrength_app, happ, happ]; rfl
  rw [← hL, ← hR]; exact hcomm A B

end ConcreteWitnesses

end PaperLib.CategoryTheory.Closed.InternalHom
