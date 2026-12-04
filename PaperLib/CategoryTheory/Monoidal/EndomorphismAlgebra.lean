module

public import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra

import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Internal Endomorphism Algebras of Dualizable Objects and Morita Full Faithfulness

This module connects exact pairings in a monoidal category `C` to internal Frobenius monoid
objects, separable algebra objects, and module categories via the internal endomorphism monoid
`X ⊗ Y` of an exact pairing `(X, Y)`:

- Internal endomorphism monoid and coendomorphism comonoid
  (`PaperLib.CategoryTheory.ExactPairing.endMonObj`,
  `PaperLib.CategoryTheory.ExactPairing.endMon`,
  `PaperLib.CategoryTheory.ExactPairing.coendComonObj`,
  `PaperLib.CategoryTheory.ExactPairing.coendComon`) associated to any `ExactPairing X Y`.
- General middle-insertion identities (`PaperLib.CategoryTheory.ExactPairing.middleInsert`,
  `PaperLib.CategoryTheory.ExactPairing.middleInsert_comp_endMul`,
  `PaperLib.CategoryTheory.ExactPairing.endMul_comp_middleInsert_left`,
  `PaperLib.CategoryTheory.ExactPairing.endMul_comp_middleInsert_right`) showing that for
  ambidextrous exact pairings `(X, Y)` and `(Y, X)`, `X ⊗ Y` is canonically a Frobenius monoid
  object (`PaperLib.CategoryTheory.ExactPairing.coendComul_comp_endMul`,
  `PaperLib.CategoryTheory.ExactPairing.isFrobeniusMonObj_endMonObj`), with specializations to
  braided categories (`PaperLib.CategoryTheory.ExactPairing.isFrobeniusMonObj_endMonObj_braided`)
  and pivotal rigid categories (`PaperLib.CategoryTheory.pivotalEndIsFrobeniusMonObj`).
- Canonical separable splittings
  (`PaperLib.CategoryTheory.ExactPairing.endSeparableSplittingOfSection`) induced by any section
  of `ε_ X Y`, yielding separability whenever `ε_ X Y` is a split epimorphism
  (`PaperLib.CategoryTheory.ExactPairing.isSeparableMonObj_endMonObj_of_isSplitEpi`) and in
  particular whenever `TauCeti.leftDim X` is invertible in a pivotal rigid category
  (`PaperLib.CategoryTheory.isSeparableMonObj_pivotalEnd_of_isIso_leftDim`).
- Tautological left `(X ⊗ Y)`-module actions on `X ⊗ Z` and `X`
  (`PaperLib.CategoryTheory.ExactPairing.endTensorModObj`,
  `PaperLib.CategoryTheory.ExactPairing.endSelfModObj`,
  `PaperLib.CategoryTheory.ExactPairing.endSelfMod`), the Morita tensor functor `Z ↦ X ⊗ Z`
  (`PaperLib.CategoryTheory.ExactPairing.endTensorFunctor`), and its full faithfulness whenever
  `ε_ X Y` is a split epimorphism
  (`PaperLib.CategoryTheory.ExactPairing.endTensorFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.ExactPairing.endTensorFunctor_full`,
  `PaperLib.CategoryTheory.ExactPairing.endTensorFunctor_faithful`).
- Zero-object exact pairings (`PaperLib.CategoryTheory.ExactPairing.ofIsZero`,
  `PaperLib.CategoryTheory.exactPairingZero`), negative sharpness witnesses on
  `(0 : FGModuleCat ℚ)` (`PaperLib.CategoryTheory.not_isSplitEpi_evaluation_zero_fgModuleCat_rat`,
  `PaperLib.CategoryTheory.not_faithful_endTensorFunctor_zero_fgModuleCat_rat`), and positive
  nontrivial witnesses on `FGModuleCat.of ℚ (ℚ × ℚ)`
  (`PaperLib.CategoryTheory.isIso_leftDim_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.nontrivial_pivotalEnd_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_pivotalEnd_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.isSeparableMonObj_pivotalEnd_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.full_endTensorFunctor_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.faithful_endTensorFunctor_ratProd_fgModuleCat`).

## Main declarations

- `PaperLib.CategoryTheory.ExactPairing.endMonObj`, `PaperLib.CategoryTheory.ExactPairing.endMon`,
  `PaperLib.CategoryTheory.ExactPairing.coendComonObj`,
  `PaperLib.CategoryTheory.ExactPairing.coendComon`: internal endomorphism monoid on `X ⊗ Y` and
  coendomorphism comonoid on `Y ⊗ X`.
- `PaperLib.CategoryTheory.ExactPairing.isFrobeniusMonObj_endMonObj`,
  `PaperLib.CategoryTheory.ExactPairing.isFrobeniusMonObj_endMonObj_braided`,
  `PaperLib.CategoryTheory.pivotalEndIsFrobeniusMonObj`: canonical Frobenius monoid structures on
  internal endomorphism algebras.
- `PaperLib.CategoryTheory.ExactPairing.endSeparableSplittingOfSection`,
  `PaperLib.CategoryTheory.ExactPairing.isSeparableMonObj_endMonObj_of_isSplitEpi`,
  `PaperLib.CategoryTheory.isSeparableMonObj_pivotalEnd_of_isIso_leftDim`: explicit separable
  splittings and separability from split evaluation or invertible left dimension.
- `PaperLib.CategoryTheory.ExactPairing.endTensorModObj`,
  `PaperLib.CategoryTheory.ExactPairing.endSelfModObj`,
  `PaperLib.CategoryTheory.ExactPairing.endTensorFunctor`,
  `PaperLib.CategoryTheory.ExactPairing.endTensorFunctorFullyFaithful`: tautological module actions
  and Morita full faithfulness.
- `PaperLib.CategoryTheory.not_faithful_endTensorFunctor_zero_fgModuleCat_rat`,
  `PaperLib.CategoryTheory.nontrivial_pivotalEnd_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.isSeparableMonObj_pivotalEnd_ratProd_fgModuleCat`: negative sharpness
  and positive nontrivial witnesses in `FGModuleCat ℚ`.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open MonoidalCategory Limits
open scoped MonObj ComonObj ModObj ZeroObject

section EndMonAndCoendComon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The internal endomorphism monoid structure on `X ⊗ Y` associated to an exact pairing `(X, Y)`,
with unit `η_ X Y` and multiplication contracting the inner `Y ⊗ X` factor via `ε_ X Y`. -/
@[expose, instance_reducible]
def ExactPairing.endMonObj (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    MonObj (X ⊗ Y) where
  one := η_ X Y
  mul := (α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y
  one_mul := by
    calc
      η_ X Y ▷ (X ⊗ Y) ≫
          ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y)
        = 𝟙 _ ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by monoidal
      _ = 𝟙 _ ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by
          rw [_root_.CategoryTheory.ExactPairing.evaluation_coevaluation]
      _ = (λ_ (X ⊗ Y)).hom := by monoidal
  mul_one := by
    calc
      (X ⊗ Y) ◁ η_ X Y ≫
          ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y)
        = 𝟙 _ ⊗≫ X ◁ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 (X ⊗ Y) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv) ⊗≫ 𝟙 (X ⊗ Y) := by
          rw [_root_.CategoryTheory.ExactPairing.coevaluation_evaluation]
      _ = (ρ_ (X ⊗ Y)).hom := by monoidal
  mul_assoc := by
    calc
      ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y) ▷
            (X ⊗ Y) ≫
          ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y)
        = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ (Y ⊗ X) ≫ (𝟙_ C) ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ (𝟙_ C)) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by
          rw [← whisker_exchange]
      _ = (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫
          (X ⊗ Y) ◁
            ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y) ≫
          ((α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y) := by
          monoidal

/-- The unit of `ExactPairing.endMonObj X Y` is the coevaluation `η_ X Y`. -/
lemma ExactPairing.endMonObj_one (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.endMonObj X Y).one = η_ X Y :=
  rfl

/-- The multiplication of `ExactPairing.endMonObj X Y` contracts the inner `Y ⊗ X` factor via
`ε_ X Y`. -/
lemma ExactPairing.endMonObj_mul (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.endMonObj X Y).mul =
      (α_ (X ⊗ Y) X Y).inv ≫ (α_ X Y X).hom ▷ Y ≫ (X ◁ ε_ X Y) ▷ Y ≫ (ρ_ X).hom ▷ Y :=
  rfl

/-- The bundled internal endomorphism monoid `X ⊗ Y` in `Mon C` associated to an exact pairing
`(X, Y)`. -/
@[expose, simps]
def ExactPairing.endMon (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] : Mon C :=
  { X := X ⊗ Y
    mon := ExactPairing.endMonObj X Y }

/-- The internal coendomorphism comonoid structure on `Y ⊗ X` associated to an exact pairing
`(X, Y)`, with counit `ε_ X Y` and comultiplication inserting `η_ X Y` in the middle. -/
@[expose, instance_reducible]
def ExactPairing.coendComonObj (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    ComonObj (Y ⊗ X) where
  counit := ε_ X Y
  comul := (ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom
  counit_comul := by
    calc
      ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom) ≫
          ε_ X Y ▷ (Y ⊗ X)
        = 𝟙 (Y ⊗ X) ⊗≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 (Y ⊗ X) ⊗≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ▷ X ⊗≫ 𝟙 _ := by
          rw [_root_.CategoryTheory.ExactPairing.coevaluation_evaluation]
      _ = (λ_ (Y ⊗ X)).inv := by monoidal
  comul_counit := by
    calc
      ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom) ≫
          (Y ⊗ X) ◁ ε_ X Y
        = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ 𝟙 _ := by
          rw [_root_.CategoryTheory.ExactPairing.evaluation_coevaluation]
      _ = (ρ_ (Y ⊗ X)).inv := by monoidal
  comul_assoc := by
    have hmid :
        (η_ X Y ≫ (ρ_ (X ⊗ Y)).inv) ≫ (X ⊗ Y) ◁ η_ X Y =
          (η_ X Y ≫ (λ_ (X ⊗ Y)).inv) ≫ η_ X Y ▷ (X ⊗ Y) := by
      have hu : (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by monoidal_coherence
      rw [rightUnitor_inv_naturality, Category.assoc, ← whisker_exchange, hu,
        ← Category.assoc, ← leftUnitor_inv_naturality]
    calc
      ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom) ≫
          (Y ⊗ X) ◁
            ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom)
        = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ ((η_ X Y ≫ (ρ_ (X ⊗ Y)).inv) ≫ (X ⊗ Y) ◁ η_ X Y) ▷ X ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ ((η_ X Y ≫ (λ_ (X ⊗ Y)).inv) ≫ η_ X Y ▷ (X ⊗ Y)) ▷ X ⊗≫ 𝟙 _ := by
          rw [hmid]
      _ = ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom) ≫
          ((ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom) ▷
            (Y ⊗ X) ≫
          (α_ (Y ⊗ X) (Y ⊗ X) (Y ⊗ X)).hom := by monoidal

/-- The counit of `ExactPairing.coendComonObj X Y` is the evaluation `ε_ X Y`. -/
lemma ExactPairing.coendComonObj_counit (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.coendComonObj X Y).counit = ε_ X Y :=
  rfl

/-- The comultiplication of `ExactPairing.coendComonObj X Y` inserts `η_ X Y` between `Y` and
`X`. -/
lemma ExactPairing.coendComonObj_comul (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.coendComonObj X Y).comul =
      (ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y) ▷ X ≫ (α_ Y X Y).inv ▷ X ≫ (α_ (Y ⊗ X) Y X).hom :=
  rfl

/-- The bundled internal coendomorphism comonoid `Y ⊗ X` in `Comon C` associated to an exact
pairing `(X, Y)`. -/
@[expose, simps]
def ExactPairing.coendComon (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] : Comon C :=
  { X := Y ⊗ X
    comon := ExactPairing.coendComonObj X Y }

end EndMonAndCoendComon

section FrobeniusAndSeparable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Middle-insertion morphism `X ⊗ Y ⟶ (X ⊗ Y) ⊗ (X ⊗ Y)` inserting `t : 𝟙_ C ⟶ Y ⊗ X` between
the `X` and `Y` factors. -/
@[expose]
def ExactPairing.middleInsert (X Y : C) (t : 𝟙_ C ⟶ Y ⊗ X) : X ⊗ Y ⟶ (X ⊗ Y) ⊗ (X ⊗ Y) :=
  (ρ_ X).inv ▷ Y ≫ (X ◁ t) ▷ Y ≫ (α_ X Y X).inv ▷ Y ≫ (α_ (X ⊗ Y) X Y).hom

/-- Definitional unfolding of `ExactPairing.middleInsert`. -/
lemma ExactPairing.middleInsert_def (X Y : C) (t : 𝟙_ C ⟶ Y ⊗ X) :
    ExactPairing.middleInsert X Y t =
      (ρ_ X).inv ▷ Y ≫ (X ◁ t) ▷ Y ≫ (α_ X Y X).inv ▷ Y ≫ (α_ (X ⊗ Y) X Y).hom :=
  rfl

/-- Composing `ExactPairing.middleInsert X Y t` with multiplication on `ExactPairing.endMonObj X Y`
whiskers the scalar composite `t ≫ ε_ X Y : 𝟙_ C ⟶ 𝟙_ C` in the middle of `X ⊗ Y`. -/
theorem ExactPairing.middleInsert_comp_endMul (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    (t : 𝟙_ C ⟶ Y ⊗ X) :
    ExactPairing.middleInsert X Y t ≫ (ExactPairing.endMonObj X Y).mul =
      (ρ_ X).inv ▷ Y ≫ (X ◁ (t ≫ ε_ X Y)) ▷ Y ≫ (ρ_ X).hom ▷ Y := by
  simp only [ExactPairing.middleInsert_def, ExactPairing.endMonObj_mul, Category.assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- Left `(X ⊗ Y)`-linearity of `ExactPairing.middleInsert X Y t` with respect to
`ExactPairing.endMonObj X Y`. -/
theorem ExactPairing.endMul_comp_middleInsert_left (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] (t : 𝟙_ C ⟶ Y ⊗ X) :
    (ExactPairing.endMonObj X Y).mul ≫ ExactPairing.middleInsert X Y t =
      (X ⊗ Y) ◁ ExactPairing.middleInsert X Y t ≫
        (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).inv ≫ (ExactPairing.endMonObj X Y).mul ▷ (X ⊗ Y) := by
  calc
    (ExactPairing.endMonObj X Y).mul ≫ ExactPairing.middleInsert X Y t
      = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ (𝟙_ C) ≫ (𝟙_ C) ◁ t) ▷ Y ⊗≫ 𝟙 _ := by
        rw [ExactPairing.endMonObj_mul, ExactPairing.middleInsert_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ t ≫ ε_ X Y ▷ (Y ⊗ X)) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (X ⊗ Y) ◁ ExactPairing.middleInsert X Y t ≫
          (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).inv ≫ (ExactPairing.endMonObj X Y).mul ▷ (X ⊗ Y) := by
        rw [ExactPairing.endMonObj_mul, ExactPairing.middleInsert_def]
        monoidal

/-- Right `(X ⊗ Y)`-linearity of `ExactPairing.middleInsert X Y t` with respect to
`ExactPairing.endMonObj X Y`. -/
theorem ExactPairing.endMul_comp_middleInsert_right (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] (t : 𝟙_ C ⟶ Y ⊗ X) :
    (ExactPairing.endMonObj X Y).mul ≫ ExactPairing.middleInsert X Y t =
      ExactPairing.middleInsert X Y t ▷ (X ⊗ Y) ≫
        (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫ (X ⊗ Y) ◁ (ExactPairing.endMonObj X Y).mul := by
  calc
    (ExactPairing.endMonObj X Y).mul ≫ ExactPairing.middleInsert X Y t
      = 𝟙 _ ⊗≫ X ◁ ((𝟙_ C) ◁ ε_ X Y ≫ t ▷ (𝟙_ C)) ▷ Y ⊗≫ 𝟙 _ := by
        rw [ExactPairing.endMonObj_mul, ExactPairing.middleInsert_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (t ▷ (Y ⊗ X) ≫ (Y ⊗ X) ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = ExactPairing.middleInsert X Y t ▷ (X ⊗ Y) ≫
          (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫ (X ⊗ Y) ◁ (ExactPairing.endMonObj X Y).mul := by
        rw [ExactPairing.endMonObj_mul, ExactPairing.middleInsert_def]
        monoidal

/-- Given exact pairings `(X, Y)` and `(Y, X)`, the window composite of the coendomorphism
comultiplication of `(Y, X)` followed by the endomorphism multiplication of `(X, Y)` on `X ⊗ Y`
acts as middle whiskering by the scalar loop `η_ Y X ≫ ε_ X Y : 𝟙_ C ⟶ 𝟙_ C`. -/
theorem ExactPairing.coendComul_comp_endMul (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    [_root_.CategoryTheory.ExactPairing Y X] :
    (ExactPairing.coendComonObj Y X).comul ≫ (ExactPairing.endMonObj X Y).mul =
      (ρ_ X).inv ▷ Y ≫ (X ◁ (η_ Y X ≫ ε_ X Y)) ▷ Y ≫ (ρ_ X).hom ▷ Y :=
  ExactPairing.middleInsert_comp_endMul X Y (η_ Y X)

/-- Given ambidextrous exact pairings `(X, Y)` and `(Y, X)`, equipping `X ⊗ Y` with the internal
endomorphism monoid structure of `(X, Y)` and the internal coendomorphism comonoid structure of
`(Y, X)` makes `X ⊗ Y` a Frobenius monoid object. -/
theorem ExactPairing.isFrobeniusMonObj_endMonObj (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    [_root_.CategoryTheory.ExactPairing Y X] :
    @IsFrobeniusMonObj C _ _ (X ⊗ Y) (ExactPairing.endMonObj X Y)
      (ExactPairing.coendComonObj Y X) := by
  rw [@isFrobeniusMonObj_iff C _ _ (X ⊗ Y) (ExactPairing.endMonObj X Y)
      (ExactPairing.coendComonObj Y X),
    @FrobeniusMonObj.left_def C _ _ (X ⊗ Y) (ExactPairing.endMonObj X Y)
      (ExactPairing.coendComonObj Y X),
    @FrobeniusMonObj.right_def C _ _ (X ⊗ Y) (ExactPairing.endMonObj X Y)
      (ExactPairing.coendComonObj Y X)]
  exact (ExactPairing.endMul_comp_middleInsert_right X Y (η_ Y X)).symm.trans
    (ExactPairing.endMul_comp_middleInsert_left X Y (η_ Y X))

/-- In a braided monoidal category, for any object `X` with a right dual `Xᘁ`, `X ⊗ Xᘁ` is
canonically a Frobenius monoid object via `BraidedCategory.exactPairing_swap X (Xᘁ)`. -/
theorem ExactPairing.isFrobeniusMonObj_endMonObj_braided [BraidedCategory C] (X : C)
    [HasRightDual X] :
    @IsFrobeniusMonObj C _ _ (X ⊗ Xᘁ) (ExactPairing.endMonObj X (Xᘁ))
      (@ExactPairing.coendComonObj C _ _ (Xᘁ) X (BraidedCategory.exactPairing_swap X (Xᘁ))) :=
  @ExactPairing.isFrobeniusMonObj_endMonObj C _ _ X (Xᘁ) inferInstance
    (BraidedCategory.exactPairing_swap X (Xᘁ))

/-- In a pivotal rigid monoidal category, for every object `X`, the internal endomorphism algebra
`X ⊗ Xᘁ` is canonically a Frobenius monoid object via `TauCeti.pivotalExactPairing X`. -/
theorem pivotalEndIsFrobeniusMonObj [RigidCategory C] [TauCeti.PivotalCategory C] (X : C) :
    @IsFrobeniusMonObj C _ _ (X ⊗ Xᘁ) (ExactPairing.endMonObj X (Xᘁ))
      (@ExactPairing.coendComonObj C _ _ (Xᘁ) X (TauCeti.pivotalExactPairing X)) :=
  @ExactPairing.isFrobeniusMonObj_endMonObj C _ _ X (Xᘁ) inferInstance
    (TauCeti.pivotalExactPairing X)

section SeparableEnd

attribute [local instance] ExactPairing.endMonObj

/-- Any section `s : 𝟙_ C ⟶ Y ⊗ X` of the evaluation `ε_ X Y` induces an explicit separable
splitting of the internal endomorphism monoid `X ⊗ Y` by middle insertion of `s`. -/
@[expose, simps]
def ExactPairing.endSeparableSplittingOfSection (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    (s : 𝟙_ C ⟶ Y ⊗ X) (hs : s ≫ ε_ X Y = 𝟙 (𝟙_ C)) :
    SeparableSplitting (X ⊗ Y) where
  section_ := (ρ_ X).inv ▷ Y ≫ (X ◁ s) ▷ Y ≫ (α_ X Y X).inv ▷ Y ≫ (α_ (X ⊗ Y) X Y).hom
  section_mul := by
    calc
      ExactPairing.middleInsert X Y s ≫ (ExactPairing.endMonObj X Y).mul
        = (ρ_ X).inv ▷ Y ≫ (X ◁ (s ≫ ε_ X Y)) ▷ Y ≫ (ρ_ X).hom ▷ Y :=
          ExactPairing.middleInsert_comp_endMul X Y s
      _ = (ρ_ X).inv ▷ Y ≫ (X ◁ 𝟙 (𝟙_ C)) ▷ Y ≫ (ρ_ X).hom ▷ Y := by rw [hs]
      _ = 𝟙 (X ⊗ Y) := by simp
  mul_section_left := ExactPairing.endMul_comp_middleInsert_left X Y s
  mul_section_right := ExactPairing.endMul_comp_middleInsert_right X Y s

/-- Whenever the evaluation `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` of an exact pairing `(X, Y)` is a split
epimorphism, the internal endomorphism monoid `X ⊗ Y` is separable. -/
theorem ExactPairing.isSeparableMonObj_endMonObj_of_isSplitEpi (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] [IsSplitEpi (ε_ X Y)] :
    IsSeparableMonObj (X ⊗ Y) :=
  isSeparableMonObj_iff.mpr
    ⟨ExactPairing.endSeparableSplittingOfSection X Y (section_ (ε_ X Y)) (IsSplitEpi.id (ε_ X Y))⟩

/-- In a pivotal rigid category, if the left dimension `TauCeti.leftDim X` of `X` is invertible,
then the internal endomorphism algebra `X ⊗ Xᘁ` is separable. -/
theorem isSeparableMonObj_pivotalEnd_of_isIso_leftDim [RigidCategory C]
    [TauCeti.PivotalCategory C] (X : C) [IsIso (TauCeti.leftDim X)] :
    IsSeparableMonObj (X ⊗ Xᘁ) := by
  have : IsSplitEpi (ε_ X (Xᘁ)) := isSplitEpi_evaluation_of_isIso_leftDim X
  exact ExactPairing.isSeparableMonObj_endMonObj_of_isSplitEpi X (Xᘁ)

end SeparableEnd

end FrobeniusAndSeparable

section MoritaTensorFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] ExactPairing.endMonObj

/-- For any exact pairing `(X, Y)` and object `Z`, `X ⊗ Z` carries a canonical left
`(X ⊗ Y)`-module structure contracting the inner `Y ⊗ X` factor via `ε_ X Y`. -/
@[expose, instance_reducible]
def ExactPairing.endTensorModObj (X Y Z : C) [_root_.CategoryTheory.ExactPairing X Y] :
    ModObj (X ⊗ Y) (X ⊗ Z) where
  smul := (α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z
  one_smul := by
    change η_ X Y ▷ (X ⊗ Z) ≫
        ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) =
      (λ_ (X ⊗ Z)).hom
    calc
      η_ X Y ▷ (X ⊗ Z) ≫
          ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z)
        = 𝟙 _ ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ Z ⊗≫ 𝟙 (X ⊗ Z) := by monoidal
      _ = 𝟙 _ ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ Z ⊗≫ 𝟙 (X ⊗ Z) := by
          rw [_root_.CategoryTheory.ExactPairing.evaluation_coevaluation]
      _ = (λ_ (X ⊗ Z)).hom := by monoidal
  mul_smul := by
    change (ExactPairing.endMonObj X Y).mul ▷ (X ⊗ Z) ≫
        ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) =
      (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Z)).hom ≫
        (X ⊗ Y) ◁
          ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫
        ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z)
    calc
      ((ExactPairing.endMonObj X Y).mul ▷ (X ⊗ Z)) ≫
          ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z)
        = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ (Y ⊗ X) ≫ (𝟙_ C) ◁ ε_ X Y) ▷ Z ⊗≫ 𝟙 (X ⊗ Z) := by
          rw [ExactPairing.endMonObj_mul]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ (𝟙_ C)) ▷ Z ⊗≫ 𝟙 (X ⊗ Z) := by
          rw [← whisker_exchange]
      _ = (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Z)).hom ≫
          (X ⊗ Y) ◁
            ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫
          ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) := by
          monoidal

/-- The scalar multiplication of `ExactPairing.endTensorModObj X Y Z`. -/
lemma ExactPairing.endTensorModObj_smul (X Y Z : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.endTensorModObj X Y Z).smul =
      (α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z :=
  rfl

/-- For any exact pairing `(X, Y)`, the object `X` itself carries a canonical tautological left
`(X ⊗ Y)`-module structure via `(α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom`. -/
@[expose, instance_reducible]
def ExactPairing.endSelfModObj (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    ModObj (X ⊗ Y) X where
  smul := (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom
  one_smul := by
    change η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = (λ_ X).hom
    rw [_root_.CategoryTheory.ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id,
      Category.comp_id]
  mul_smul := by
    change (ExactPairing.endMonObj X Y).mul ▷ X ≫ ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) =
      (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫
        (X ⊗ Y) ◁ ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫
        ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
    calc
      (ExactPairing.endMonObj X Y).mul ▷ X ≫ ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
        = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ (Y ⊗ X) ≫ (𝟙_ C) ◁ ε_ X Y) ⊗≫ 𝟙 X := by
          rw [ExactPairing.endMonObj_mul]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ (𝟙_ C)) ⊗≫ 𝟙 X := by
          rw [← whisker_exchange]
      _ = (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫
          (X ⊗ Y) ◁ ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫
          ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) := by monoidal

/-- The scalar multiplication of `ExactPairing.endSelfModObj X Y`. -/
lemma ExactPairing.endSelfModObj_smul (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    (ExactPairing.endSelfModObj X Y).smul = (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom :=
  rfl

/-- The bundled tautological left `(X ⊗ Y)`-module `X` in `Mod C (X ⊗ Y)`. -/
@[expose, simps]
def ExactPairing.endSelfMod (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    _root_.CategoryTheory.Mod C (X ⊗ Y) :=
  { X := X
    mod := ExactPairing.endSelfModObj X Y }

section Functor

attribute [local instance] ExactPairing.endTensorModObj

/-- The Morita tensor functor `C ⥤ Mod C (X ⊗ Y)` associated to an exact pairing `(X, Y)`, sending
`Z ↦ X ⊗ Z` and `f ↦ X ◁ f`. -/
@[expose, simps!]
def ExactPairing.endTensorFunctor (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    C ⥤ _root_.CategoryTheory.Mod C (X ⊗ Y) where
  obj Z := { X := X ⊗ Z }
  map {Z W} f := _root_.CategoryTheory.Mod.Hom.mk' (X ◁ f) <| by
    change ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫
        X ◁ f =
      (X ⊗ Y) ◁ (X ◁ f) ≫
        ((α_ (X ⊗ Y) X W).inv ≫ (α_ X Y X).hom ▷ W ≫ (X ◁ ε_ X Y) ▷ W ≫ (ρ_ X).hom ▷ W)
    calc
      ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫ X ◁ f
        = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ Z ≫ (𝟙_ C) ◁ f) ⊗≫ 𝟙 (X ⊗ W) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ f ≫ ε_ X Y ▷ W) ⊗≫ 𝟙 (X ⊗ W) := by
          rw [← whisker_exchange]
      _ = (X ⊗ Y) ◁ (X ◁ f) ≫
          ((α_ (X ⊗ Y) X W).inv ≫ (α_ X Y X).hom ▷ W ≫ (X ◁ ε_ X Y) ▷ W ≫ (ρ_ X).hom ▷ W) := by
          monoidal
  map_id Z := by
    ext
    simp
  map_comp f g := by
    ext
    simp

/-- Whenever the evaluation `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` is a split epimorphism, the Morita tensor
functor `ExactPairing.endTensorFunctor X Y : C ⥤ Mod C (X ⊗ Y)` is fully faithful. -/
@[expose, simps]
noncomputable def ExactPairing.endTensorFunctorFullyFaithful (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] [IsSplitEpi (ε_ X Y)] :
    (ExactPairing.endTensorFunctor X Y).FullyFaithful where
  preimage {Z W} h :=
    (λ_ Z).inv ≫ section_ (ε_ X Y) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ h.hom ≫
      (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom
  map_preimage {Z W} h := by
    ext
    let s : 𝟙_ C ⟶ Y ⊗ X := section_ (ε_ X Y)
    let hhom : X ⊗ Z ⟶ X ⊗ W := h.hom
    let Ξ : X ⊗ Z ⟶ (X ⊗ Y) ⊗ (X ⊗ Z) :=
      (ρ_ X).inv ▷ Z ≫ (X ◁ s) ▷ Z ≫ (α_ X Y X).inv ▷ Z ≫ (α_ (X ⊗ Y) X Z).hom
    have hcoh :
        X ◁ ((λ_ Z).inv ≫ s ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ hhom ≫
            (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom) =
          Ξ ≫ (X ⊗ Y) ◁ hhom ≫ (ExactPairing.endTensorModObj X Y W).smul := by
      dsimp only [Ξ]
      rw [ExactPairing.endTensorModObj_smul]
      monoidal
    have hsec : Ξ ≫ (ExactPairing.endTensorModObj X Y Z).smul = 𝟙 (X ⊗ Z) := by
      dsimp only [Ξ, s]
      simp only [ExactPairing.endTensorModObj_smul, Category.assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsSplitEpi.id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, id_whiskerRight]
    have hlin : (ExactPairing.endTensorModObj X Y Z).smul ≫ hhom =
        (X ⊗ Y) ◁ hhom ≫ (ExactPairing.endTensorModObj X Y W).smul :=
      IsModHom.smul_hom (A := X ⊗ Y) (f := h.hom)
    change X ◁ ((λ_ Z).inv ≫ s ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ hhom ≫
        (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom) = hhom
    rw [hcoh, ← hlin, ← Category.assoc, hsec, Category.id_comp]
  preimage_map {Z W} f := by
    change (λ_ Z).inv ≫ section_ (ε_ X Y) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (X ◁ f) ≫
        (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom = f
    calc
      (λ_ Z).inv ≫ section_ (ε_ X Y) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (X ◁ f) ≫
          (α_ Y X W).inv ≫ ε_ X Y ▷ W ≫ (λ_ W).hom
        = 𝟙 Z ⊗≫ (section_ (ε_ X Y) ▷ Z ≫ ((Y ⊗ X) ◁ f ≫ ε_ X Y ▷ W)) ⊗≫ 𝟙 W := by monoidal
      _ = 𝟙 Z ⊗≫ (section_ (ε_ X Y) ▷ Z ≫ ε_ X Y ▷ Z ≫ (𝟙_ C) ◁ f) ⊗≫ 𝟙 W := by
          rw [whisker_exchange]
      _ = 𝟙 Z ⊗≫ (𝟙_ C) ◁ f ⊗≫ 𝟙 W := by
          rw [← comp_whiskerRight_assoc, IsSplitEpi.id, id_whiskerRight, Category.id_comp]
      _ = f := by monoidal

namespace ExactPairing

/-- Whenever `ε_ X Y` is a split epimorphism, `ExactPairing.endTensorFunctor X Y` is full. -/
instance endTensorFunctor_full (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    [IsSplitEpi (ε_ X Y)] : (endTensorFunctor X Y).Full :=
  (endTensorFunctorFullyFaithful X Y).full

/-- Whenever `ε_ X Y` is a split epimorphism, `ExactPairing.endTensorFunctor X Y` is faithful. -/
instance endTensorFunctor_faithful (X Y : C) [_root_.CategoryTheory.ExactPairing X Y]
    [IsSplitEpi (ε_ X Y)] : (endTensorFunctor X Y).Faithful :=
  (endTensorFunctorFullyFaithful X Y).faithful

end ExactPairing

end Functor

end MoritaTensorFunctor

section ZeroExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Any pair of zero objects `(X, Y)` in a monoidal category with zero morphisms forms an exact
pairing via zero coevaluation and evaluation morphisms. -/
@[expose, instance_reducible]
def ExactPairing.ofIsZero {X Y : C} [HasZeroMorphisms C]
    (hX : IsZero X) (hY : IsZero Y) : _root_.CategoryTheory.ExactPairing X Y where
  coevaluation' := 0
  evaluation' := 0
  coevaluation_evaluation' := (hY.of_iso (λ_ Y)).eq_of_tgt _ _
  evaluation_coevaluation' := (hX.of_iso (ρ_ X)).eq_of_tgt _ _

/-- The coevaluation of `ExactPairing.ofIsZero hX hY` is `0`. -/
lemma ExactPairing.ofIsZero_coevaluation {X Y : C} [HasZeroMorphisms C]
    (hX : IsZero X) (hY : IsZero Y) :
    @_root_.CategoryTheory.ExactPairing.coevaluation C _ _ X Y (ExactPairing.ofIsZero hX hY) = 0 :=
  rfl

/-- The evaluation of `ExactPairing.ofIsZero hX hY` is `0`. -/
lemma ExactPairing.ofIsZero_evaluation {X Y : C} [HasZeroMorphisms C]
    (hX : IsZero X) (hY : IsZero Y) :
    @_root_.CategoryTheory.ExactPairing.evaluation C _ _ X Y (ExactPairing.ofIsZero hX hY) = 0 :=
  rfl

/-- In a monoidal category with a zero object and zero morphisms, `(0, 0)` is canonically an exact
pairing via zero maps. -/
noncomputable scoped instance exactPairingZero [HasZeroObject C] [HasZeroMorphisms C] :
    _root_.CategoryTheory.ExactPairing (0 : C) (0 : C) :=
  ExactPairing.ofIsZero (isZero_zero C) (isZero_zero C)

/-- The coevaluation of the canonical zero exact pairing `(0, 0)` is `0`. -/
@[simp, grind =]
theorem exactPairingZero_coevaluation [HasZeroObject C] [HasZeroMorphisms C] :
    η_ (0 : C) (0 : C) = 0 :=
  rfl

/-- The evaluation of the canonical zero exact pairing `(0, 0)` is `0`. -/
@[simp, grind =]
theorem exactPairingZero_evaluation [HasZeroObject C] [HasZeroMorphisms C] :
    ε_ (0 : C) (0 : C) = 0 :=
  rfl

end ZeroExactPairing

section SeparationWitnesses

/-- Sharpness witness: in `FGModuleCat ℚ`, the evaluation `ε_ 0 0` of the exact pairing `(0, 0)` is
not a split epimorphism because `𝟙_ (FGModuleCat ℚ)` is nontrivial (`0 ≠ 𝟙`). -/
theorem not_isSplitEpi_evaluation_zero_fgModuleCat_rat :
    ¬ IsSplitEpi (ε_ (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)) := by
  intro h
  let s := @section_ _ _ _ _ (ε_ (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)) h
  have hid : s ≫ ε_ (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ) = 𝟙 (𝟙_ (FGModuleCat ℚ)) :=
    @IsSplitEpi.id _ _ _ _ (ε_ (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)) h
  rw [exactPairingZero_evaluation, comp_zero] at hid
  obtain ⟨f, g, hfg⟩ := nontrivial_end_unit_fgModuleCat_rat
  exact hfg (by rw [← Category.comp_id f, ← Category.comp_id g, ← hid, comp_zero, comp_zero])

attribute [local instance] ExactPairing.endMonObj in
/-- Sharpness witness for Morita full faithfulness: in `FGModuleCat ℚ`, the Morita tensor functor
`ExactPairing.endTensorFunctor (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)` is not faithful, collapsing
`0` and `𝟙 (𝟙_ (FGModuleCat ℚ))` to the same morphism. -/
theorem not_faithful_endTensorFunctor_zero_fgModuleCat_rat :
    ¬ (ExactPairing.endTensorFunctor (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)).Faithful := by
  intro hF
  have h0id : 𝟙 (0 : FGModuleCat ℚ) = 0 := (isZero_zero (FGModuleCat ℚ)).eq_of_src _ _
  have hmap :
      (ExactPairing.endTensorFunctor (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)).map
          (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) =
        (ExactPairing.endTensorFunctor (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)).map
          (𝟙 (𝟙_ (FGModuleCat ℚ))) := by
    apply _root_.CategoryTheory.Mod.hom_ext
    change (0 : FGModuleCat ℚ) ◁ (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) =
      (0 : FGModuleCat ℚ) ◁ 𝟙 (𝟙_ (FGModuleCat ℚ))
    rw [← id_tensorHom (0 : FGModuleCat ℚ), ← id_tensorHom (0 : FGModuleCat ℚ),
      h0id, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.zero_tensor]
  have heq : (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) = 𝟙 (𝟙_ (FGModuleCat ℚ)) :=
    hF.map_injective hmap
  obtain ⟨f, g, hfg⟩ := nontrivial_end_unit_fgModuleCat_rat
  exact hfg (by rw [← Category.comp_id f, ← Category.comp_id g, ← heq, comp_zero, comp_zero])

/-- In `FGModuleCat ℚ`, the 2-dimensional vector space `FGModuleCat.of ℚ (ℚ × ℚ)` has invertible
pivotal left dimension `2 • 𝟙 (𝟙_ (FGModuleCat ℚ))`. -/
theorem isIso_leftDim_ratProd_fgModuleCat :
    IsIso (TauCeti.leftDim (FGModuleCat.of ℚ (ℚ × ℚ))) := by
  let V : FGModuleCat ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
  have hdim : TauCeti.leftDim V = (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)) := by
    rw [← TauCeti.quantumDim_eq_leftDim V, FGModuleCat.quantumDim_eq_smul V]
    have hrank : Module.finrank ℚ ↥V = 2 := by
      change Module.finrank ℚ (ℚ × ℚ) = 2
      rw [Module.finrank_prod, Module.finrank_self]
    rw [hrank]
    norm_num
  rw [hdim]
  refine ⟨⟨(2⁻¹ : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)), ?_, ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    norm_num
  · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    norm_num

/-- Positive witness: in `FGModuleCat ℚ`, the evaluation of `FGModuleCat.of ℚ (ℚ × ℚ)` is a split
epimorphism. -/
theorem isSplitEpi_evaluation_ratProd_fgModuleCat :
    IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
  have : IsIso (TauCeti.leftDim (FGModuleCat.of ℚ (ℚ × ℚ))) := isIso_leftDim_ratProd_fgModuleCat
  isSplitEpi_evaluation_of_isIso_leftDim (FGModuleCat.of ℚ (ℚ × ℚ))

/-- Positive carrier non-vacuity witness: the internal endomorphism algebra
`FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ` in `FGModuleCat ℚ` has a nontrivial
underlying module. -/
theorem nontrivial_pivotalEnd_ratProd_fgModuleCat :
    Nontrivial ↥(FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) := by
  let V : FGModuleCat ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
  have hnotzero : ¬ IsZero V := by
    rw [FGModuleCat.isZero_iff_subsingleton]
    intro hsub
    exact one_ne_zero (Prod.ext_iff.mp (@Subsingleton.elim (ℚ × ℚ) hsub (1, 0) (0, 0))).1
  have hη : η_ V (Vᘁ) ≠ 0 := TauCeti.coevaluation_ne_zero hnotzero
  refine ⟨(η_ V (Vᘁ)).hom.hom (1 : ℚ), 0, fun h ↦ hη ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact h

/-- Positive Frobenius witness: `FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ` is a
Frobenius monoid object in `FGModuleCat ℚ`. -/
theorem isFrobeniusMonObj_pivotalEnd_ratProd_fgModuleCat :
    @IsFrobeniusMonObj (FGModuleCat ℚ) _ _
      (FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)
      (ExactPairing.endMonObj (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ))
      (@ExactPairing.coendComonObj (FGModuleCat ℚ) _ _
        ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) (FGModuleCat.of ℚ (ℚ × ℚ))
        (TauCeti.pivotalExactPairing (FGModuleCat.of ℚ (ℚ × ℚ)))) :=
  pivotalEndIsFrobeniusMonObj (FGModuleCat.of ℚ (ℚ × ℚ))

/-- Positive separability witness: `FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ` is a
separable monoid object in `FGModuleCat ℚ`. -/
theorem isSeparableMonObj_pivotalEnd_ratProd_fgModuleCat :
    @IsSeparableMonObj (FGModuleCat ℚ) _ _
      (FGModuleCat.of ℚ (ℚ × ℚ) ⊗ (FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)
      (ExactPairing.endMonObj (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
  have : IsIso (TauCeti.leftDim (FGModuleCat.of ℚ (ℚ × ℚ))) := isIso_leftDim_ratProd_fgModuleCat
  isSeparableMonObj_pivotalEnd_of_isIso_leftDim (FGModuleCat.of ℚ (ℚ × ℚ))

/-- Positive Morita fullness witness: the Morita tensor functor of `FGModuleCat.of ℚ (ℚ × ℚ)` is
full. -/
theorem full_endTensorFunctor_ratProd_fgModuleCat :
    (ExactPairing.endTensorFunctor (FGModuleCat.of ℚ (ℚ × ℚ))
      ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)).Full :=
  have : IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
    isSplitEpi_evaluation_ratProd_fgModuleCat
  ExactPairing.endTensorFunctor_full (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)

/-- Positive Morita faithfulness witness: the Morita tensor functor of `FGModuleCat.of ℚ (ℚ × ℚ)`
is faithful. -/
theorem faithful_endTensorFunctor_ratProd_fgModuleCat :
    (ExactPairing.endTensorFunctor (FGModuleCat.of ℚ (ℚ × ℚ))
      ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)).Faithful :=
  have : IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
    isSplitEpi_evaluation_ratProd_fgModuleCat
  ExactPairing.endTensorFunctor_faithful (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)

end SeparationWitnesses

end PaperLib.CategoryTheory
