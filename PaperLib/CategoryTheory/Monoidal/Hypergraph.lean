module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.HandleOperator
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Hypergraph Categories and Hypergraph Functors

This module formalizes hypergraph categories (`CategoryTheory.HypergraphCategory`) and hypergraph
functors (`CategoryTheory.Functor.IsHypergraph`), following Fong and Spivak:

- `HypergraphCategory C`: symmetric monoidal category `C` where every object carries a special
  commutative Frobenius monoid (`IsCommFrobeniusMonObj`, `IsSpecialFrobeniusMonObj` from
  `PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.HandleOperator`) compatible with
  `𝟙_ C` and `X ⊗ Y`. Wrapper operations (`frobOne`, `frobMul`, `frobCounit`, `frobComul`) avoid
  global `MonObj`/`ComonObj` instances and instance diamonds.
- `tensorPow`, `frobComulPow`, `frobMulPow`: iterated tensor powers and $n$-ary spider morphisms
  satisfying $(n+1)$-fold specialness (`frobComulPow_comp_frobMulPow_succ`).
- `Functor.IsHypergraph`: braided strong monoidal functors preserving Frobenius structures,
  closed under `id`, `comp`, $n$-ary spiders (`map_frobComulPow`, `map_frobMulPow`), and
  realized by `tensorSquare`.
- Universe-polymorphic witnesses via `RelCat` and `Type` (`exists_nontrivial_hypergraphCategory`,
  `exists_nontrivial_hypergraphFunctor`, `exists_symmetricCategory_not_hypergraphCategory`).

## Main declarations

- `HypergraphCategory`, `frobOne`, `frobMul`, `frobCounit`, `frobComul`, `tensorPow`,
  `frobComulPow`, `frobMulPow`, `frobComulPow_comp_frobMulPow_succ`
- `Functor.IsHypergraph`, `isHypergraph_iff`, `IsHypergraph.id`, `IsHypergraph.comp`,
  `tensorPowIso`, `IsHypergraph.map_frobComulPow`, `IsHypergraph.map_frobMulPow`,
  `tensorSquare`
- `exists_nontrivial_hypergraphCategory`, `exists_nontrivial_hypergraphFunctor`,
  `exists_symmetricCategory_not_hypergraphCategory`
-/

public section

universe v u v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open PaperLib.CategoryTheory

/-! ### Hypergraph categories -/

/-- A **hypergraph category** is a symmetric monoidal category `C` in which every object `X`
carries a chosen special commutative Frobenius monoid structure compatible with the monoidal unit
and tensor products. -/
class HypergraphCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The chosen internal monoid structure on each object `X`. -/
  monObj (X : C) : MonObj X
  /-- The chosen internal comonoid structure on each object `X`. -/
  comonObj (X : C) : ComonObj X
  /-- Each object `X` is a commutative Frobenius monoid object. -/
  isCommFrob (X : C) : @IsCommFrobeniusMonObj C _ _ _ X (monObj X) (comonObj X)
  /-- Each object `X` is a special Frobenius monoid object. -/
  isSpecialFrob (X : C) : @IsSpecialFrobeniusMonObj C _ _ X (monObj X) (comonObj X)
  /-- Compatibility of the unit morphism with the monoidal unit `𝟙_ C`. -/
  one_tensorUnit : (monObj (𝟙_ C)).one = 𝟙 (𝟙_ C) := by cat_disch
  /-- Compatibility of the multiplication morphism with the monoidal unit `𝟙_ C`. -/
  mul_tensorUnit : (monObj (𝟙_ C)).mul = (λ_ (𝟙_ C)).hom := by cat_disch
  /-- Compatibility of the counit morphism with the monoidal unit `𝟙_ C`. -/
  counit_tensorUnit : (comonObj (𝟙_ C)).counit = 𝟙 (𝟙_ C) := by cat_disch
  /-- Compatibility of the comultiplication morphism with the monoidal unit `𝟙_ C`. -/
  comul_tensorUnit : (comonObj (𝟙_ C)).comul = (λ_ (𝟙_ C)).inv := by cat_disch
  /-- Compatibility of the unit morphism with tensor products `X ⊗ Y`. -/
  one_tensorObj (X Y : C) :
    (monObj (X ⊗ Y)).one = (λ_ (𝟙_ C)).inv ≫ ((monObj X).one ⊗ₘ (monObj Y).one) := by cat_disch
  /-- Compatibility of the multiplication morphism with tensor products `X ⊗ Y`. -/
  mul_tensorObj (X Y : C) :
    (monObj (X ⊗ Y)).mul = tensorμ X Y X Y ≫ ((monObj X).mul ⊗ₘ (monObj Y).mul) := by cat_disch
  /-- Compatibility of the counit morphism with tensor products `X ⊗ Y`. -/
  counit_tensorObj (X Y : C) :
    (comonObj (X ⊗ Y)).counit =
      ((comonObj X).counit ⊗ₘ (comonObj Y).counit) ≫ (λ_ (𝟙_ C)).hom := by cat_disch
  /-- Compatibility of the comultiplication morphism with tensor products `X ⊗ Y`. -/
  comul_tensorObj (X Y : C) :
    (comonObj (X ⊗ Y)).comul =
      ((comonObj X).comul ⊗ₘ (comonObj Y).comul) ≫ tensorμ X X Y Y := by cat_disch

namespace HypergraphCategory

section Operations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable [HypergraphCategory C]

/-- The Frobenius unit morphism `𝟙_ C ⟶ X` of an object `X` in a hypergraph category. -/
def frobOne (X : C) : 𝟙_ C ⟶ X := (monObj X).one

/-- Definitional unfolding of `HypergraphCategory.frobOne`. -/
theorem frobOne_def (X : C) : frobOne X = (monObj X).one := by rfl

/-- The Frobenius multiplication morphism `X ⊗ X ⟶ X` of an object `X` in a hypergraph
category. -/
def frobMul (X : C) : X ⊗ X ⟶ X := (monObj X).mul

/-- Definitional unfolding of `HypergraphCategory.frobMul`. -/
theorem frobMul_def (X : C) : frobMul X = (monObj X).mul := by rfl

/-- The Frobenius counit morphism `X ⟶ 𝟙_ C` of an object `X` in a hypergraph category. -/
def frobCounit (X : C) : X ⟶ 𝟙_ C := (comonObj X).counit

/-- Definitional unfolding of `HypergraphCategory.frobCounit`. -/
theorem frobCounit_def (X : C) : frobCounit X = (comonObj X).counit := by rfl

/-- The Frobenius comultiplication morphism `X ⟶ X ⊗ X` of an object `X` in a hypergraph
category. -/
def frobComul (X : C) : X ⟶ X ⊗ X := (comonObj X).comul

/-- Definitional unfolding of `HypergraphCategory.frobComul`. -/
theorem frobComul_def (X : C) : frobComul X = (comonObj X).comul := by rfl

@[reassoc (attr := simp)]
theorem frobOne_mul (X : C) : frobOne X ▷ X ≫ frobMul X = (λ_ X).hom := by
  let _ := monObj X; simp [frobOne_def, frobMul_def]

@[reassoc (attr := simp)]
theorem frobMul_one (X : C) : X ◁ frobOne X ≫ frobMul X = (ρ_ X).hom := by
  let _ := monObj X; simp [frobOne_def, frobMul_def]

@[reassoc (attr := simp)]
theorem frobOne_mul_hom {X Z : C} (f : Z ⟶ X) :
    (frobOne X ⊗ₘ f) ≫ frobMul X = (λ_ Z).hom ≫ f := by
  let _ := monObj X; simp [frobOne_def, frobMul_def]

@[reassoc (attr := simp)]
theorem frobMul_one_hom {X Z : C} (f : Z ⟶ X) :
    (f ⊗ₘ frobOne X) ≫ frobMul X = (ρ_ Z).hom ≫ f := by
  let _ := monObj X; simp [frobOne_def, frobMul_def]

@[reassoc (attr := simp)]
theorem frobMul_assoc (X : C) :
    frobMul X ▷ X ≫ frobMul X = (α_ X X X).hom ≫ X ◁ frobMul X ≫ frobMul X := by
  let _ := monObj X; simp [frobMul_def]

@[reassoc]
theorem frobMul_assoc_flip (X : C) :
    X ◁ frobMul X ≫ frobMul X = (α_ X X X).inv ≫ frobMul X ▷ X ≫ frobMul X := by
  let _ := monObj X; rw [frobMul_def, MonObj.mul_assoc_flip]

@[reassoc (attr := simp)]
theorem frobMul_comm (X : C) : (β_ X X).hom ≫ frobMul X = frobMul X := by
  let _ := monObj X; let _ := (isCommFrob X).toIsCommMonObj; simp [frobMul_def]

@[reassoc (attr := simp)]
theorem frobMul_comm' (X : C) : (β_ X X).inv ≫ frobMul X = frobMul X := by
  let _ := monObj X; let _ := (isCommFrob X).toIsCommMonObj; simp [frobMul_def]

@[reassoc (attr := simp)]
theorem frobCounit_comul (X : C) : frobComul X ≫ frobCounit X ▷ X = (λ_ X).inv := by
  let _ := comonObj X; simp [frobCounit_def, frobComul_def]

@[reassoc (attr := simp)]
theorem frobComul_counit (X : C) : frobComul X ≫ X ◁ frobCounit X = (ρ_ X).inv := by
  let _ := comonObj X; simp [frobCounit_def, frobComul_def]

@[reassoc (attr := simp)]
theorem frobCounit_comul_hom {X Z : C} (f : X ⟶ Z) :
    frobComul X ≫ (frobCounit X ⊗ₘ f) = f ≫ (λ_ Z).inv := by
  let _ := comonObj X; simp [frobCounit_def, frobComul_def]

@[reassoc (attr := simp)]
theorem frobComul_counit_hom {X Z : C} (f : X ⟶ Z) :
    frobComul X ≫ (f ⊗ₘ frobCounit X) = f ≫ (ρ_ Z).inv := by
  let _ := comonObj X; simp [frobCounit_def, frobComul_def]

@[reassoc (attr := simp)]
theorem frobComul_assoc (X : C) :
    frobComul X ≫ X ◁ frobComul X = frobComul X ≫ frobComul X ▷ X ≫ (α_ X X X).hom := by
  let _ := comonObj X; simp [frobComul_def]

@[reassoc]
theorem frobComul_assoc_flip (X : C) :
    frobComul X ≫ frobComul X ▷ X = frobComul X ≫ X ◁ frobComul X ≫ (α_ X X X).inv := by
  let _ := comonObj X; rw [frobComul_def, ComonObj.comul_assoc_flip]

@[reassoc (attr := simp)]
theorem frobComul_comm (X : C) : frobComul X ≫ (β_ X X).hom = frobComul X := by
  let _ := monObj X; let _ := comonObj X; let _ := isCommFrob X
  let _ : IsCommComonObj X := isCommComonObj_of_isCommFrobeniusMonObj X
  simp [frobComul_def]

@[reassoc (attr := simp)]
theorem frobComul_comm' (X : C) : frobComul X ≫ (β_ X X).inv = frobComul X := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, frobComul_comm]

/-- Left Frobenius law in a hypergraph category. -/
@[reassoc]
theorem frobenius_left (X : C) :
    frobComul X ▷ X ≫ (α_ X X X).hom ≫ X ◁ frobMul X = frobMul X ≫ frobComul X := by
  let _ := monObj X; let _ := comonObj X; let _ := (isCommFrob X).toIsFrobeniusMonObj
  simpa [frobComul_def, frobMul_def, FrobeniusMonObj.left_def] using
    FrobeniusMonObj.left_eq_mul_comp_comul X

/-- Right Frobenius law in a hypergraph category. -/
@[reassoc]
theorem frobenius_right (X : C) :
    X ◁ frobComul X ≫ (α_ X X X).inv ≫ frobMul X ▷ X = frobMul X ≫ frobComul X := by
  let _ := monObj X; let _ := comonObj X; let _ := (isCommFrob X).toIsFrobeniusMonObj
  simpa [frobComul_def, frobMul_def, FrobeniusMonObj.right_def] using
    FrobeniusMonObj.right_eq_mul_comp_comul X

/-- Specialness law `Δ_X ≫ μ_X = 𝟙 X` in a hypergraph category. -/
@[reassoc (attr := simp)]
theorem frobComul_mul (X : C) : frobComul X ≫ frobMul X = 𝟙 X := by
  let _ := monObj X; let _ := comonObj X; let _ := isSpecialFrob X
  simpa [frobComul_def, frobMul_def, handleOp_def] using IsSpecialFrobeniusMonObj.handleOp_eq_id

/-- Symmetry of the Frobenius evaluation pairing `μ_X ≫ ε_X`. -/
@[reassoc] theorem frobBraiding_mul_counit (X : C) :
    (β_ X X).hom ≫ frobMul X ≫ frobCounit X = frobMul X ≫ frobCounit X := by
  rw [frobMul_comm_assoc]

/-- Symmetry of the Frobenius coevaluation pairing `η_X ≫ Δ_X`. -/
@[reassoc] theorem frobOne_comul_braiding (X : C) :
    frobOne X ≫ frobComul X ≫ (β_ X X).hom = frobOne X ≫ frobComul X := by
  rw [frobComul_comm]

@[simp] theorem frobOne_tensorUnit : frobOne (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa [frobOne_def] using (one_tensorUnit (C := C))

@[simp] theorem frobMul_tensorUnit : frobMul (𝟙_ C) = (λ_ (𝟙_ C)).hom := by
  simpa [frobMul_def] using (mul_tensorUnit (C := C))

@[simp] theorem frobCounit_tensorUnit : frobCounit (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa [frobCounit_def] using (counit_tensorUnit (C := C))

@[simp] theorem frobComul_tensorUnit : frobComul (𝟙_ C) = (λ_ (𝟙_ C)).inv := by
  simpa [frobComul_def] using (comul_tensorUnit (C := C))

/-- Coherence of `frobOne` with tensor products `X ⊗ Y`. -/
@[simp, reassoc] theorem frobOne_tensorObj (X Y : C) :
    frobOne (X ⊗ Y) = (λ_ (𝟙_ C)).inv ≫ (frobOne X ⊗ₘ frobOne Y) := by
  simpa [frobOne_def] using one_tensorObj X Y

/-- Coherence of `frobMul` with tensor products `X ⊗ Y`. -/
@[simp, reassoc] theorem frobMul_tensorObj (X Y : C) :
    frobMul (X ⊗ Y) = tensorμ X Y X Y ≫ (frobMul X ⊗ₘ frobMul Y) := by
  simpa [frobMul_def] using mul_tensorObj X Y

/-- Coherence of `frobCounit` with tensor products `X ⊗ Y`. -/
@[simp, reassoc] theorem frobCounit_tensorObj (X Y : C) :
    frobCounit (X ⊗ Y) = (frobCounit X ⊗ₘ frobCounit Y) ≫ (λ_ (𝟙_ C)).hom := by
  simpa [frobCounit_def] using counit_tensorObj X Y

/-- Coherence of `frobComul` with tensor products `X ⊗ Y`. -/
@[simp, reassoc] theorem frobComul_tensorObj (X Y : C) :
    frobComul (X ⊗ Y) = (frobComul X ⊗ₘ frobComul Y) ≫ tensorμ X X Y Y := by
  simpa [frobComul_def] using comul_tensorObj X Y

end Operations

/-! ### Iterated tensor powers and `n`-ary Frobenius spider morphisms -/

section TensorPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right-associated `n`-fold tensor power `X^{\otimes n}` of an object `X` in a monoidal
category, defined by `tensorPow X 0 = 𝟙_ C` and `tensorPow X (n + 1) = X ⊗ tensorPow X n`. -/
@[expose]
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPow X n

@[simp] theorem tensorPow_zero (X : C) : tensorPow X 0 = 𝟙_ C := rfl

@[simp] theorem tensorPow_succ (X : C) (n : ℕ) : tensorPow X (n + 1) = X ⊗ tensorPow X n := rfl

theorem tensorPow_one (X : C) : tensorPow X 1 = X ⊗ 𝟙_ C := rfl

variable [SymmetricCategory C] [HypergraphCategory C]

/-- The `n`-ary Frobenius comultiplication (spider co-leg map) `X ⟶ tensorPow X n`. -/
def frobComulPow (X : C) : (n : ℕ) → (X ⟶ tensorPow X n)
  | 0 => frobCounit X
  | n + 1 => frobComul X ≫ (X ◁ frobComulPow X n)

@[simp] theorem frobComulPow_zero (X : C) : frobComulPow X 0 = frobCounit X := by rfl

@[simp] theorem frobComulPow_succ (X : C) (n : ℕ) :
    frobComulPow X (n + 1) = frobComul X ≫ (X ◁ frobComulPow X n) := by rfl

/-- The `1`-ary Frobenius comultiplication agrees with the inverse right unitor `(ρ_ X).inv`. -/
theorem frobComulPow_one (X : C) : frobComulPow X 1 = (ρ_ X).inv := by
  change frobComul X ≫ X ◁ frobCounit X = (ρ_ X).inv; exact frobComul_counit X

/-- Projecting out the trailing tensor unit from the `2`-ary Frobenius comultiplication recovers
`frobComul X`. -/
theorem frobComulPow_two_comp (X : C) :
    frobComulPow X 2 ≫ (X ◁ (ρ_ X).hom) = frobComul X := by
  change (frobComul X ≫ X ◁ (frobComul X ≫ X ◁ frobCounit X)) ≫ (X ◁ (ρ_ X).hom) =
    frobComul X
  rw [frobComul_counit, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The `n`-ary Frobenius multiplication (spider leg map) `tensorPow X n ⟶ X`. -/
def frobMulPow (X : C) : (n : ℕ) → (tensorPow X n ⟶ X)
  | 0 => frobOne X
  | n + 1 => (X ◁ frobMulPow X n) ≫ frobMul X

@[simp] theorem frobMulPow_zero (X : C) : frobMulPow X 0 = frobOne X := by rfl

@[simp] theorem frobMulPow_succ (X : C) (n : ℕ) :
    frobMulPow X (n + 1) = (X ◁ frobMulPow X n) ≫ frobMul X := by rfl

/-- The `1`-ary Frobenius multiplication agrees with the right unitor `(ρ_ X).hom`. -/
theorem frobMulPow_one (X : C) : frobMulPow X 1 = (ρ_ X).hom := by
  change (X ◁ frobOne X) ≫ frobMul X = (ρ_ X).hom; exact frobMul_one X

/-- Pre-composing `frobMulPow X 2` with `X ◁ (ρ_ X).inv` recovers `frobMul X`. -/
theorem whiskerLeft_rightUnitor_inv_comp_frobMulPow_two (X : C) :
    (X ◁ (ρ_ X).inv) ≫ frobMulPow X 2 = frobMul X := by
  change (X ◁ (ρ_ X).inv) ≫ ((X ◁ ((X ◁ frobOne X) ≫ frobMul X)) ≫ frobMul X) = frobMul X
  rw [frobMul_one, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Generalized specialness (bubble elimination) for `(n + 1)`-ary Frobenius spider operations:
`frobComulPow X (n + 1) ≫ frobMulPow X (n + 1) = 𝟙 X`. -/
@[reassoc]
theorem frobComulPow_comp_frobMulPow_succ (X : C) (n : ℕ) :
    frobComulPow X (n + 1) ≫ frobMulPow X (n + 1) = 𝟙 X := by
  induction n with
  | zero =>
    change (frobComul X ≫ X ◁ frobCounit X) ≫ ((X ◁ frobOne X) ≫ frobMul X) = 𝟙 X
    rw [frobComul_counit, frobMul_one, Iso.inv_hom_id]
  | succ n ih =>
    change (frobComul X ≫ (X ◁ frobComulPow X (n + 1))) ≫
      ((X ◁ frobMulPow X (n + 1)) ≫ frobMul X) = 𝟙 X
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, frobComul_mul]

end TensorPower

end HypergraphCategory

/-! ### Hypergraph functors -/

namespace Functor

section TensorPowerCoherence

open HypergraphCategory

variable {C : Type u₁} {D : Type u₂}
variable [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]

/-- The canonical monoidal coherence isomorphism
`tensorPow (F.obj X) n ≅ F.obj (tensorPow X n)` for a strong monoidal functor `F : C ⥤ D`. -/
def tensorPowIso (F : C ⥤ D) [F.Monoidal] (X : C) :
    (n : ℕ) → (tensorPow (F.obj X) n ≅ F.obj (tensorPow X n))
  | 0 => Monoidal.εIso F
  | n + 1 =>
    whiskerLeftIso (F.obj X) (tensorPowIso F X n) ≪≫ Monoidal.μIso F X (tensorPow X n)

@[simp] theorem tensorPowIso_zero_hom (F : C ⥤ D) [F.Monoidal] (X : C) :
    (tensorPowIso F X 0).hom = ε F := by rfl

@[simp] theorem tensorPowIso_zero_inv (F : C ⥤ D) [F.Monoidal] (X : C) :
    (tensorPowIso F X 0).inv = η F := by rfl

@[simp] theorem tensorPowIso_succ_hom (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    (tensorPowIso F X (n + 1)).hom =
      (F.obj X ◁ (tensorPowIso F X n).hom) ≫ μ F X (tensorPow X n) := by rfl

@[simp] theorem tensorPowIso_succ_inv (F : C ⥤ D) [F.Monoidal] (X : C) (n : ℕ) :
    (tensorPowIso F X (n + 1)).inv =
      δ F X (tensorPow X n) ≫ (F.obj X ◁ (tensorPowIso F X n).inv) := by rfl

end TensorPowerCoherence

section IsHypergraph

open HypergraphCategory

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
variable [SymmetricCategory C] [SymmetricCategory D] [SymmetricCategory E]
variable [HypergraphCategory C] [HypergraphCategory D] [HypergraphCategory E]

/-- A **hypergraph functor** is a braided strong monoidal functor `F : C ⥤ D` between hypergraph
categories that preserves the chosen special commutative Frobenius structures on every object. -/
class IsHypergraph (F : C ⥤ D) [F.Braided] : Prop where
  /-- Preservation of the Frobenius unit `frobOne`. -/
  map_frobOne (X : C) : ε F ≫ F.map (frobOne X) = frobOne (F.obj X)
  /-- Preservation of the Frobenius multiplication `frobMul`. -/
  map_frobMul (X : C) : μ F X X ≫ F.map (frobMul X) = frobMul (F.obj X)
  /-- Preservation of the Frobenius counit `frobCounit`. -/
  map_frobCounit (X : C) : F.map (frobCounit X) ≫ η F = frobCounit (F.obj X)
  /-- Preservation of the Frobenius comultiplication `frobComul`. -/
  map_frobComul (X : C) : F.map (frobComul X) ≫ δ F X X = frobComul (F.obj X)

attribute [reassoc (attr := simp)] IsHypergraph.map_frobOne IsHypergraph.map_frobMul
  IsHypergraph.map_frobCounit IsHypergraph.map_frobComul

/-- Unfolding characterization of `Functor.IsHypergraph`. -/
@[grind =]
theorem isHypergraph_iff (F : C ⥤ D) [F.Braided] :
    F.IsHypergraph ↔
      (∀ X : C, ε F ≫ F.map (frobOne X) = frobOne (F.obj X)) ∧
      (∀ X : C, μ F X X ≫ F.map (frobMul X) = frobMul (F.obj X)) ∧
      (∀ X : C, F.map (frobCounit X) ≫ η F = frobCounit (F.obj X)) ∧
      (∀ X : C, F.map (frobComul X) ≫ δ F X X = frobComul (F.obj X)) :=
  ⟨fun h ↦ ⟨h.map_frobOne, h.map_frobMul, h.map_frobCounit, h.map_frobComul⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace IsHypergraph

section InverseForms

variable (F : C ⥤ D) [F.Braided] [F.IsHypergraph]

@[reassoc] theorem map_frobOne' (X : C) : F.map (frobOne X) = η F ≫ frobOne (F.obj X) := by
  rw [← map_frobOne, Monoidal.η_ε_assoc]

@[reassoc] theorem map_frobMul' (X : C) : F.map (frobMul X) = δ F X X ≫ frobMul (F.obj X) := by
  rw [← map_frobMul, Monoidal.δ_μ_assoc]

@[reassoc] theorem map_frobCounit' (X : C) :
    F.map (frobCounit X) = frobCounit (F.obj X) ≫ ε F := by
  rw [← map_frobCounit, Category.assoc, Monoidal.η_ε, Category.comp_id]

@[reassoc] theorem map_frobComul' (X : C) :
    F.map (frobComul X) = frobComul (F.obj X) ≫ μ F X X := by
  rw [← map_frobComul, Category.assoc, Monoidal.δ_μ, Category.comp_id]

end InverseForms

/-- The identity functor on a hypergraph category is a hypergraph functor. -/
instance id : (𝟭 C).IsHypergraph where
  map_frobOne X := by simp
  map_frobMul X := by simp
  map_frobCounit X := by simp
  map_frobComul X := by simp

/-- The composition of two hypergraph functors is a hypergraph functor. -/
instance comp (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [G.Braided]
    [F.IsHypergraph] [G.IsHypergraph] : (F ⋙ G).IsHypergraph where
  map_frobOne X := by
    change (ε G ≫ G.map (ε F)) ≫ G.map (F.map (frobOne X)) = frobOne (G.obj (F.obj X))
    rw [Category.assoc, ← G.map_comp, map_frobOne, map_frobOne]
  map_frobMul X := by
    change (μ G (F.obj X) (F.obj X) ≫ G.map (μ F X X)) ≫ G.map (F.map (frobMul X)) =
      frobMul (G.obj (F.obj X))
    rw [Category.assoc, ← G.map_comp, map_frobMul, map_frobMul]
  map_frobCounit X := by
    change G.map (F.map (frobCounit X)) ≫ G.map (η F) ≫ η G = frobCounit (G.obj (F.obj X))
    rw [← G.map_comp_assoc, map_frobCounit, map_frobCounit]
  map_frobComul X := by
    change G.map (F.map (frobComul X)) ≫ G.map (δ F X X) ≫ δ G (F.obj X) (F.obj X) =
      frobComul (G.obj (F.obj X))
    rw [← G.map_comp_assoc, map_frobComul, map_frobComul]

/-- Any hypergraph functor intertwines the `n`-ary Frobenius comultiplication `frobComulPow` with
the canonical tensor-power coherence isomorphism `tensorPowIso`. -/
@[reassoc]
theorem map_frobComulPow (F : C ⥤ D) [F.Braided] [F.IsHypergraph] (X : C) (n : ℕ) :
    F.map (frobComulPow X n) ≫ (tensorPowIso F X n).inv = frobComulPow (F.obj X) n := by
  induction n with
  | zero => change F.map (frobCounit X) ≫ η F = frobCounit (F.obj X); exact map_frobCounit X
  | succ n ih =>
    change F.map (frobComul X ≫ (X ◁ frobComulPow X n)) ≫
      (δ F X (tensorPow X n) ≫ (F.obj X ◁ (tensorPowIso F X n).inv)) =
      frobComul (F.obj X) ≫ (F.obj X ◁ frobComulPow (F.obj X) n)
    rw [F.map_comp, Category.assoc, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ih, map_frobComul_assoc]

/-- Equivalent forward-isomorphism form of `IsHypergraph.map_frobComulPow`. -/
@[reassoc]
theorem frobComulPow_comp_tensorPowIso_hom (F : C ⥤ D) [F.Braided] [F.IsHypergraph]
    (X : C) (n : ℕ) :
    frobComulPow (F.obj X) n ≫ (tensorPowIso F X n).hom = F.map (frobComulPow X n) := by
  rw [← map_frobComulPow, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Any hypergraph functor intertwines the `n`-ary Frobenius multiplication `frobMulPow` with the
canonical tensor-power coherence isomorphism `tensorPowIso`. -/
@[reassoc]
theorem map_frobMulPow (F : C ⥤ D) [F.Braided] [F.IsHypergraph] (X : C) (n : ℕ) :
    (tensorPowIso F X n).hom ≫ F.map (frobMulPow X n) = frobMulPow (F.obj X) n := by
  induction n with
  | zero => change ε F ≫ F.map (frobOne X) = frobOne (F.obj X); exact map_frobOne X
  | succ n ih =>
    change ((F.obj X ◁ (tensorPowIso F X n).hom) ≫ μ F X (tensorPow X n)) ≫
      F.map ((X ◁ frobMulPow X n) ≫ frobMul X) =
      (F.obj X ◁ frobMulPow (F.obj X) n) ≫ frobMul (F.obj X)
    rw [F.map_comp, Category.assoc, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih, map_frobMul]

/-- Equivalent inverse-isomorphism form of `IsHypergraph.map_frobMulPow`. -/
@[reassoc]
theorem tensorPowIso_inv_comp_map_frobMulPow (F : C ⥤ D) [F.Braided] [F.IsHypergraph]
    (X : C) (n : ℕ) :
    F.map (frobMulPow X n) = (tensorPowIso F X n).inv ≫ frobMulPow (F.obj X) n := by
  rw [← map_frobMulPow, Iso.inv_hom_id_assoc]

end IsHypergraph

end IsHypergraph

/-! ### The tensor-square hypergraph endofunctor -/

section TensorSquare

/-- The tensor-square endofunctor `X ↦ X ⊗ X` on a monoidal category `C`. -/
@[expose]
def tensorSquare (C : Type u) [Category.{v} C] [MonoidalCategory C] : C ⥤ C where
  obj X := X ⊗ X
  map f := f ⊗ₘ f

/-- Strong monoidal structure on `tensorSquare C` in a braided monoidal category. -/
instance instMonoidalTensorSquare {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : (tensorSquare C).Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := (λ_ (𝟙_ C)).symm
      μIso := fun X Y ↦
        { hom := tensorμ X X Y Y
          inv := tensorδ X X Y Y
          hom_inv_id := tensorμ_tensorδ X X Y Y
          inv_hom_id := tensorδ_tensorμ X X Y Y }
      μIso_hom_natural_left := fun f Z ↦ tensorμ_natural_left f f Z Z
      μIso_hom_natural_right := fun Z f ↦ tensorμ_natural_right Z Z f f
      associativity := fun X Y Z ↦ tensor_associativity X X Y Y Z Z
      left_unitality := fun X ↦ tensor_left_unitality X X
      right_unitality := fun X ↦ tensor_right_unitality X X }

@[simp] theorem tensorSquare_ε {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : ε (tensorSquare C) = (λ_ (𝟙_ C)).inv := rfl

@[simp] theorem tensorSquare_η {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : η (tensorSquare C) = (λ_ (𝟙_ C)).hom := rfl

@[simp] theorem tensorSquare_μ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) : μ (tensorSquare C) X Y = tensorμ X X Y Y := rfl

@[simp] theorem tensorSquare_δ {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) : δ (tensorSquare C) X Y = tensorδ X X Y Y := rfl

/-- Braided monoidal structure on `tensorSquare C` in a symmetric monoidal category. -/
instance instBraidedTensorSquare {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (tensorSquare C).Braided where
  braided X Y := by
    have hmid :
        (X ◁ (β_ X Y).hom ▷ Y) =
          (α_ X (X ⊗ Y) Y).inv ≫ (X ◁ (β_ X Y).hom) ▷ Y ≫ (α_ X (Y ⊗ X) Y).hom := by
      rw [associator_naturality_middle, Iso.inv_hom_id_assoc]
    have hcancel :
        Y ◁ (β_ X Y).hom ▷ X ≫ Y ◁ (β_ Y X).hom ▷ X = 𝟙 (Y ⊗ (X ⊗ Y) ⊗ X) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
        MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
    change tensorμ X X Y Y ≫ ((β_ X Y).hom ⊗ₘ (β_ X Y).hom) =
      (β_ (X ⊗ X) (Y ⊗ Y)).hom ≫ tensorμ Y Y X X
    calc
      tensorμ X X Y Y ≫ ((β_ X Y).hom ⊗ₘ (β_ X Y).hom)
        = 𝟙 _ ⊗≫ ((X ◁ (β_ X Y).hom) ▷ Y) ⊗≫ (((β_ X Y).hom ▷ X) ▷ Y) ⊗≫
            (Y ◁ X ◁ (β_ X Y).hom) ⊗≫ 𝟙 _ := by
            dsimp only [tensorμ]
            rw [hmid, tensorHom_def, whiskerRight_tensor, tensor_whiskerLeft]; monoidal
      _ = 𝟙 _ ⊗≫ ((X ◁ (β_ X Y).hom) ▷ Y) ⊗≫ (((β_ X Y).hom ▷ X) ▷ Y) ⊗≫
            (Y ◁ X ◁ (β_ X Y).hom) ⊗≫
            (Y ◁ (β_ X Y).hom ▷ X ≫ Y ◁ (β_ Y X).hom ▷ X) ⊗≫ 𝟙 _ := by
            rw [hcancel]; monoidal
      _ = (β_ (X ⊗ X) (Y ⊗ Y)).hom ≫ tensorμ Y Y X X := by
            dsimp only [tensorμ]
            rw [braiding_tensor_right_hom (X ⊗ X) Y Y, braiding_tensor_left_hom X X Y]
            simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- For every hypergraph category `C`, the tensor-square functor `X ↦ X ⊗ X` is a hypergraph
functor. -/
instance instIsHypergraphTensorSquare {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [HypergraphCategory C] : (tensorSquare C).IsHypergraph where
  map_frobOne X := by
    rw [tensorSquare_ε]; dsimp only [tensorSquare]; rw [HypergraphCategory.frobOne_tensorObj]
  map_frobMul X := by
    rw [tensorSquare_μ]; dsimp only [tensorSquare]; rw [HypergraphCategory.frobMul_tensorObj]
  map_frobCounit X := by
    rw [tensorSquare_η]; dsimp only [tensorSquare]; rw [HypergraphCategory.frobCounit_tensorObj]
  map_frobComul X := by
    have hδ : tensorδ X X X X = tensorμ X X X X := by
      simp only [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding]
    rw [tensorSquare_δ, hδ]; dsimp only [tensorSquare]
    rw [HypergraphCategory.frobComul_tensorObj]

end TensorSquare

end Functor

end CategoryTheory

end

/-! ### Positive and negative witnesses via `RelCat` and `Type` -/

namespace CategoryTheory

section Witnesses

universe u

open MonoidalCategory BraidedCategory

section RelCatWitness

private abbrev relProd (X Y : RelCat.{u}) : RelCat.{u} := (X × Y : Type u)

private abbrev relUnit : RelCat.{u} := (PUnit.{u + 1} : Type u)

private lemma rel_prod_inj {A B : Type u} {a₁ a₂ : A} {b₁ b₂ : B}
    (h : (a₁, b₁) = (a₂, b₂)) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun p : A × B ↦ p.1) h, congrArg (fun p : A × B ↦ p.2) h⟩

private lemma rel_prod3r_inj {A B C : Type u} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C}
    (h : (a₁, (b₁, c₁)) = (a₂, (b₂, c₂))) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  let ⟨h₁, h₂⟩ := rel_prod_inj h; ⟨h₁, rel_prod_inj h₂⟩

private lemma rel_prod3l_inj {A B C : Type u} {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C}
    (h : ((a₁, b₁), c₁) = ((a₂, b₂), c₂)) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  let ⟨h₁, h₂⟩ := rel_prod_inj h; let ⟨h₁₁, h₁₂⟩ := rel_prod_inj h₁; ⟨h₁₁, h₁₂, h₂⟩

noncomputable local instance instRelMonoidalStruct : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := relProd X Y
  whiskerLeft _ {_ _} f := RelCat.Hom.ofRel { (p, q) | p.1 = q.1 ∧ (p.2, q.2) ∈ f.rel }
  whiskerRight f _ := RelCat.Hom.ofRel { (p, q) | (p.1, q.1) ∈ f.rel ∧ p.2 = q.2 }
  tensorHom f g := RelCat.Hom.ofRel { (p, q) | (p.1, q.1) ∈ f.rel ∧ (p.2, q.2) ∈ g.rel }
  tensorUnit := relUnit
  associator X Y Z := RelCat.graphFunctor.mapIso (Equiv.prodAssoc X Y Z).toIso
  leftUnitor X := RelCat.graphFunctor.mapIso (Equiv.punitProd X).toIso
  rightUnitor X := RelCat.graphFunctor.mapIso (Equiv.prodPUnit X).toIso

noncomputable local instance instRelMonoidal : MonoidalCategory RelCat.{u} where
  tensorHom_def f g := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    exact ⟨fun ⟨hp, hq⟩ ↦ ⟨(y₁, x₂), ⟨hp, rfl⟩, ⟨rfl, hq⟩⟩,
      fun ⟨⟨_, _⟩, ⟨hp, h₁⟩, h₂, hq⟩ ↦ by dsimp only at *; subst_vars; exact ⟨hp, hq⟩⟩
  id_tensorHom_id X₁ X₂ := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext ((RelCat.Hom.rel_id_apply₂ x₁ y₁).mp h₁)
        ((RelCat.Hom.rel_id_apply₂ x₂ y₂).mp h₂),
      fun h ↦ let hp := rel_prod_inj ((RelCat.Hom.rel_id_apply₂ (X := X₁ ⊗ X₂) _ _).mp h)
        ⟨(RelCat.Hom.rel_id_apply₂ _ _).mpr hp.1, (RelCat.Hom.rel_id_apply₂ _ _).mpr hp.2⟩⟩
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩⟩
    exact ⟨fun ⟨⟨y₁, y₂⟩, ⟨h₁, h₂⟩, ⟨k₁, k₂⟩⟩ ↦ ⟨⟨y₁, h₁, k₁⟩, ⟨y₂, h₂, k₂⟩⟩,
      fun ⟨⟨y₁, h₁, k₁⟩, ⟨y₂, h₂, k₂⟩⟩ ↦ ⟨(y₁, y₂), ⟨h₁, h₂⟩, ⟨k₁, k₂⟩⟩⟩
  whiskerLeft_id X Y := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ ((RelCat.Hom.rel_id_apply₂ y₁ y₂).mp h₂),
      fun h ↦ let hp := rel_prod_inj ((RelCat.Hom.rel_id_apply₂ (X := X ⊗ Y) _ _).mp h)
        ⟨hp.1, (RelCat.Hom.rel_id_apply₂ _ _).mpr hp.2⟩⟩
  id_whiskerRight X Y := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Prod.ext ((RelCat.Hom.rel_id_apply₂ x₁ x₂).mp h₁) h₂,
      fun h ↦ let hp := rel_prod_inj ((RelCat.Hom.rel_id_apply₂ (X := X ⊗ Y) _ _).mp h)
        ⟨(RelCat.Hom.rel_id_apply₂ _ _).mpr hp.1, hp.2⟩⟩
  associator_naturality f₁ f₂ f₃ := by
    ext ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨y₁, ⟨y₂, y₃⟩⟩⟩
    exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨h₁, h₂⟩, h₃⟩, hα⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj hα; exact ⟨(x₁, (x₂, x₃)), rfl, ⟨h₁, h₂, h₃⟩⟩,
      fun ⟨⟨_, ⟨_, _⟩⟩, hα, ⟨h₁, h₂, h₃⟩⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj hα; exact ⟨((y₁, y₂), y₃), ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩⟩
  leftUnitor_naturality f := by
    ext ⟨⟨u, x⟩, y⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, h₂⟩, hl⟩ ↦ by change _ = y at hl; cases hl; exact ⟨x, rfl, h₂⟩,
      fun ⟨_, h₁, h₂⟩ ↦ by change x = _ at h₁; subst h₁; exact ⟨(u, y), ⟨rfl, h₂⟩, rfl⟩⟩
  rightUnitor_naturality f := by
    ext ⟨⟨x, u⟩, y⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, _⟩, hr⟩ ↦ by change _ = y at hr; cases hr; exact ⟨x, rfl, h₁⟩,
      fun ⟨_, h₁, h₂⟩ ↦ by change x = _ at h₁; subst h₁; exact ⟨(y, u), ⟨h₂, rfl⟩, rfl⟩⟩
  pentagon W X Y Z := by
    ext ⟨⟨⟨⟨w, x⟩, y⟩, z⟩, ⟨w', ⟨x', ⟨y', z'⟩⟩⟩⟩
    constructor
    · rintro ⟨⟨⟨a₁, a₂⟩, z₁⟩, ⟨h₁, rfl⟩, ⟨b₁, ⟨b₂, b₃⟩⟩, h₂, rfl, h₃⟩
      change (w, (x, y)) = (a₁, a₂) at h₁; change (a₁, (a₂, z)) = (b₁, (b₂, b₃)) at h₂
      change (b₂.1, (b₂.2, b₃)) = (x', (y', z')) at h₃
      cases h₁; cases h₂; cases h₃; exact ⟨((w, x), (y, z)), rfl, rfl⟩
    · rintro ⟨⟨a₁, ⟨a₂, a₃⟩⟩, h₁, h₂⟩
      change ((w, x), (y, z)) = (a₁, (a₂, a₃)) at h₁
      change (a₁.1, (a₁.2, (a₂, a₃))) = (w', (x', (y', z'))) at h₂
      cases h₁; cases h₂; exact ⟨((w, (x, y)), z), ⟨rfl, rfl⟩, (w, ((x, y), z)), rfl, rfl, rfl⟩
  triangle X Y := by
    ext ⟨⟨⟨x, u⟩, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨⟨_, ⟨_, _⟩⟩, h₁, h₀, h₂⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj h₁; dsimp only at h₀; subst h₀
        change y = y' at h₂; subst h₂; exact ⟨rfl, rfl⟩,
      fun ⟨h₁, h₂⟩ ↦ by
        change x = x' at h₁; subst h₁; dsimp only at h₂; subst h₂
        exact ⟨(x, (u, y)), rfl, rfl, rfl⟩⟩

noncomputable local instance instRelSymmetric : SymmetricCategory RelCat.{u} where
  braiding X Y := RelCat.graphFunctor.mapIso (Equiv.prodComm X Y).toIso
  braiding_naturality_right X {_ _} f := by
    ext ⟨⟨x, y⟩, ⟨y', x'⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, h⟩, hβ⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj hβ; dsimp only at h₁; subst h₁
        exact ⟨(y, x), rfl, h, rfl⟩,
      fun ⟨⟨_, _⟩, hβ, h, h₁⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj hβ; dsimp only at h₁; subst h₁
        exact ⟨(x, y'), ⟨rfl, h⟩, rfl⟩⟩
  braiding_naturality_left {_ _} f Z := by
    ext ⟨⟨x, z⟩, ⟨z', y⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h, h₁⟩, hβ⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj hβ; dsimp only at h₁; subst h₁
        exact ⟨(z, x), rfl, rfl, h⟩,
      fun ⟨⟨_, _⟩, hβ, h₁, h⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj hβ; dsimp only at h₁; subst h₁
        exact ⟨(y, z), ⟨h, rfl⟩, rfl⟩⟩
  hexagon_forward X Y Z := by
    ext ⟨⟨⟨x, y⟩, z⟩, ⟨y', ⟨z', x'⟩⟩⟩
    exact ⟨fun ⟨⟨_, ⟨_, _⟩⟩, h₁, ⟨_, _⟩, h₂, h₃⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj h₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₂
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj h₃
        exact ⟨((y, x), z), ⟨rfl, rfl⟩, (y, (x, z)), rfl, rfl, rfl⟩,
      fun ⟨⟨⟨_, _⟩, _⟩, ⟨h₁, h₀⟩, ⟨_, ⟨_, _⟩⟩, h₂, h₄, h₃⟩ ↦ by
        dsimp only at h₀ h₄; subst h₀ h₄; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₁
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj h₂; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₃
        exact ⟨(x, (y, z)), rfl, ((y, z), x), rfl, rfl⟩⟩
  hexagon_reverse X Y Z := by
    ext ⟨⟨x, ⟨y, z⟩⟩, ⟨⟨z', x'⟩, y'⟩⟩
    exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, h₁, ⟨_, _⟩, h₂, h₃⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3l_inj h₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₂
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3l_inj h₃
        exact ⟨(x, (z, y)), ⟨rfl, rfl⟩, ((x, z), y), rfl, rfl, rfl⟩,
      fun ⟨⟨_, ⟨_, _⟩⟩, ⟨h₀, h₁⟩, ⟨⟨_, _⟩, _⟩, h₂, h₃, h₄⟩ ↦ by
        dsimp only at h₀ h₄; subst h₀ h₄; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₁
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3l_inj h₂; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₃
        exact ⟨((x, y), z), rfl, (z, (x, y)), rfl, rfl⟩⟩
  symmetry X Y := by
    ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj h₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₂; rfl,
      fun h ↦ by
        obtain ⟨rfl, rfl⟩ := rel_prod_inj ((RelCat.Hom.rel_id_apply₂ (X := X ⊗ Y) _ _).mp h)
        exact ⟨(y, x), rfl, rfl⟩⟩

private lemma rel_tensorμ_mem {X₁ X₂ Y₁ Y₂ : RelCat.{u}}
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) (a : X₁) (b : Y₁) (c : X₂) (d : Y₂) :
    (((x₁, x₂), (y₁, y₂)), ((a, b), (c, d))) ∈ (tensorμ X₁ X₂ Y₁ Y₂).rel ↔
      x₁ = a ∧ y₁ = b ∧ x₂ = c ∧ y₂ = d :=
  ⟨fun ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, h₁, ⟨_, ⟨⟨_, _⟩, _⟩⟩, ⟨h₂a, h₂⟩,
      ⟨_, ⟨⟨_, _⟩, _⟩⟩, ⟨h₃a, h₃, h₃b⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩, ⟨h₄a, h₄⟩, h₅⟩ ↦ by
      dsimp only at h₂a h₃a h₃b h₄a; subst h₂a h₃a h₃b h₄a
      cases h₁; cases h₂; cases h₃; cases h₄
      obtain ⟨h₅₁, h₅₂⟩ := rel_prod_inj h₅
      obtain ⟨rfl, rfl⟩ := rel_prod_inj h₅₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₅₂
      exact ⟨rfl, rfl, rfl, rfl⟩,
    fun ⟨rfl, rfl, rfl, rfl⟩ ↦ ⟨(x₁, (x₂, (y₁, y₂))), rfl, (x₁, ((x₂, y₁), y₂)), ⟨rfl, rfl⟩,
      (x₁, ((y₁, x₂), y₂)), ⟨rfl, rfl, rfl⟩, (x₁, (y₁, (x₂, y₂))), ⟨rfl, rfl⟩, rfl⟩⟩

@[instance_reducible]
private noncomputable def relMonObj (X : RelCat.{u}) : MonObj X where
  one := RelCat.Hom.ofRel Set.univ
  mul := RelCat.Hom.ofRel { (p, x) | p.1 = x ∧ p.2 = x }
  one_mul := by
    ext ⟨⟨_, x⟩, y⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, h₀⟩, h₁, h₂⟩ ↦ by dsimp only at *; subst_vars; rfl,
      fun h ↦ by cases h; exact ⟨(x, x), ⟨trivial, rfl⟩, rfl, rfl⟩⟩
  mul_one := by
    ext ⟨⟨x, _⟩, y⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₀, _⟩, h₁, h₂⟩ ↦ by dsimp only at *; subst_vars; rfl,
      fun h ↦ by cases h; exact ⟨(x, x), ⟨rfl, trivial⟩, rfl, rfl⟩⟩
  mul_assoc := by
    ext ⟨⟨⟨x₁, x₂⟩, x₃⟩, y⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨⟨h₁, h₂⟩, h₃⟩, h₄, h₅⟩ ↦ by
        dsimp only at *; subst_vars; exact ⟨(_, (_, _)), rfl, (_, _), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩,
      fun ⟨⟨_, ⟨_, _⟩⟩, hα, ⟨_, _⟩, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj hα; dsimp only at *; subst_vars
        exact ⟨(_, _), ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩⟩

@[instance_reducible]
private noncomputable def relComonObj (X : RelCat.{u}) : ComonObj X where
  counit := RelCat.Hom.ofRel Set.univ
  comul := RelCat.Hom.ofRel { (x, p) | x = p.1 ∧ x = p.2 }
  counit_comul := by
    ext ⟨x, ⟨u, y⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, _, h₃⟩ ↦ by
        dsimp only at *; subst_vars; exact Prod.ext (Subsingleton.elim PUnit.unit u) rfl,
      fun h ↦ by obtain ⟨_, rfl⟩ := rel_prod_inj h; exact ⟨(x, x), ⟨rfl, rfl⟩, trivial, rfl⟩⟩
  comul_counit := by
    ext ⟨x, ⟨y, u⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, h₃, _⟩ ↦ by
        dsimp only at *; subst_vars; exact Prod.ext rfl (Subsingleton.elim PUnit.unit u),
      fun h ↦ by obtain ⟨rfl, _⟩ := rel_prod_inj h; exact ⟨(x, x), ⟨rfl, rfl⟩, rfl, trivial⟩⟩
  comul_assoc := by
    ext ⟨x, ⟨y₁, ⟨y₂, y₃⟩⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, h₃, h₄, h₅⟩ ↦ by
        dsimp only at *; subst_vars
        exact ⟨(_, _), ⟨rfl, rfl⟩, ((_, _), _), ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, ⟨⟨_, _⟩, _⟩, ⟨⟨h₃, h₄⟩, h₅⟩, hα⟩ ↦ by
        obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj hα; dsimp only at *; subst_vars
        exact ⟨(_, _), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩

private lemma rel_frob_left_eq_right (X : RelCat.{u}) :
    @PaperLib.CategoryTheory.FrobeniusMonObj.left _ _ _ X (relMonObj X) (relComonObj X) =
      @PaperLib.CategoryTheory.FrobeniusMonObj.right _ _ _ X (relMonObj X)
        (relComonObj X) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨h₁, h₂⟩, h₃⟩, ⟨_, ⟨_, _⟩⟩, hα, h₄, h₅, h₆⟩ ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := rel_prod3r_inj hα; dsimp only at *; subst_vars
      exact ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, ((_, _), _), rfl, ⟨rfl, rfl⟩, rfl⟩,
    fun ⟨⟨_, ⟨_, _⟩⟩, ⟨h₁, h₂, h₃⟩, ⟨⟨_, _⟩, _⟩, hα, ⟨h₄, h₅⟩, h₆⟩ ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := rel_prod3l_inj hα; dsimp only at *; subst_vars
      exact ⟨((_, _), _), ⟨⟨rfl, rfl⟩, rfl⟩, (_, (_, _)), rfl, rfl, rfl, rfl⟩⟩

noncomputable local instance instRelHypergraph : HypergraphCategory RelCat.{u} where
  monObj := relMonObj
  comonObj := relComonObj
  isCommFrob X :=
    let _ := relMonObj X; let _ := relComonObj X
    { toIsFrobeniusMonObj := { left_eq_right := rel_frob_left_eq_right X }
      toIsCommMonObj :=
        { mul_comm := by
            ext ⟨⟨x₁, x₂⟩, y⟩
            exact ⟨fun ⟨⟨_, _⟩, hβ, h₁, h₂⟩ ↦ by
                obtain ⟨rfl, rfl⟩ := rel_prod_inj hβ
                dsimp only at *; subst_vars; exact ⟨rfl, rfl⟩,
              fun ⟨h₁, h₂⟩ ↦ by dsimp only at *; subst_vars; exact ⟨(_, _), rfl, rfl, rfl⟩⟩ } }
  isSpecialFrob X :=
    let _ := relMonObj X; let _ := relComonObj X
    { left_eq_right := rel_frob_left_eq_right X
      handleOp_eq_id := by
        ext ⟨x, y⟩
        exact ⟨fun ⟨⟨_, _⟩, ⟨h₁, h₂⟩, h₃, h₄⟩ ↦ by dsimp only at *; subst_vars; rfl,
          fun h ↦ by
            rw [RelCat.Hom.rel_id_apply₂] at h; subst h; exact ⟨(x, x), ⟨rfl, rfl⟩, rfl, rfl⟩⟩ }
  one_tensorUnit := by ext ⟨u, v⟩; exact iff_of_true trivial (Subsingleton.elim u v)
  mul_tensorUnit := by
    ext ⟨⟨u₁, u₂⟩, v⟩
    exact iff_of_true ⟨Subsingleton.elim u₁ v, Subsingleton.elim u₂ v⟩ (Subsingleton.elim u₂ v)
  counit_tensorUnit := by ext ⟨u, v⟩; exact iff_of_true trivial (Subsingleton.elim u v)
  comul_tensorUnit := by
    ext ⟨u, ⟨v₁, v₂⟩⟩
    exact iff_of_true ⟨Subsingleton.elim u v₁, Subsingleton.elim u v₂⟩
      (Prod.ext (Subsingleton.elim PUnit.unit v₁) (Subsingleton.elim u v₂))
  one_tensorObj X Y := by
    ext ⟨u, ⟨x, y⟩⟩; exact iff_of_true trivial ⟨(PUnit.unit, PUnit.unit), rfl, trivial, trivial⟩
  mul_tensorObj X Y := by
    ext ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by
        dsimp only at h₁ h₂
        obtain ⟨rfl, rfl⟩ := rel_prod_inj h₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₂
        exact ⟨((_, _), (_, _)), (rel_tensorμ_mem _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hμ, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ ↦ by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := (rel_tensorμ_mem _ _ _ _ _ _ _ _).mp hμ
        dsimp only at *; subst_vars; exact ⟨rfl, rfl⟩⟩
  counit_tensorObj X Y := by
    ext ⟨⟨x, y⟩, u⟩; exact iff_of_true trivial ⟨(PUnit.unit, PUnit.unit), ⟨trivial, trivial⟩, rfl⟩
  comul_tensorObj X Y := by
    ext ⟨⟨x, y⟩, ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩⟩
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by
        dsimp only at h₁ h₂
        obtain ⟨rfl, rfl⟩ := rel_prod_inj h₁; obtain ⟨rfl, rfl⟩ := rel_prod_inj h₂
        exact ⟨((x, x), (y, y)), ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
          (rel_tensorμ_mem _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩,
      fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, hμ⟩ ↦ by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := (rel_tensorμ_mem _ _ _ _ _ _ _ _).mp hμ
        dsimp only at *; subst_vars; exact ⟨rfl, rfl⟩⟩

/-- Positive non-vacuity and nontriviality witness for `HypergraphCategory`: at every universe
level `u`, the category `RelCat.{u}` of types and binary relations carries a hypergraph category
structure on which the two-element object `ULift Bool` has nontrivial endomorphism set,
non-invertible `frobOne` and `frobCounit`, and `frobCounit X ≫ frobOne X ≠ 𝟙 X`. -/
public theorem exists_nontrivial_hypergraphCategory :
    ∃ (C : Type (u + 1)) (instC : Category.{u} C) (instM : MonoidalCategory C)
      (instS : SymmetricCategory C) (instH : HypergraphCategory C) (X : C),
      Nontrivial (X ⟶ X) ∧
      ¬ IsIso (@HypergraphCategory.frobOne C instC instM instS instH X) ∧
      ¬ IsIso (@HypergraphCategory.frobCounit C instC instM instS instH X) ∧
      @HypergraphCategory.frobCounit C instC instM instS instH X ≫
        @HypergraphCategory.frobOne C instC instM instS instH X ≠ 𝟙 X := by
  let X : RelCat.{u} := ULift.{u} Bool
  let _ := instRelMonoidal.{u}; let _ := instRelSymmetric.{u}; let _ := instRelHypergraph.{u}
  refine ⟨RelCat.{u}, inferInstance, instRelMonoidal, instRelSymmetric, instRelHypergraph,
    X, ⟨⟨𝟙 X, RelCat.Hom.ofRel ∅, fun h ↦ by
      have hmem : (ULift.up true, ULift.up true) ∈ RelCat.Hom.rel (𝟙 X) := rfl
      rw [h] at hmem; exact hmem⟩⟩, ?_, ?_, ?_⟩
  · intro h; obtain ⟨e, _⟩ := (RelCat.rel_iso_iff _).mp h
    exact (by decide : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false)
      ((asIso e.inv).toEquiv.injective (Subsingleton.elim _ _))
  · intro h; obtain ⟨e, _⟩ := (RelCat.rel_iso_iff _).mp h
    exact (by decide : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false)
      (e.toEquiv.injective (Subsingleton.elim _ _))
  · intro h; have hmem : (ULift.up true, ULift.up false) ∈ RelCat.Hom.rel
        (HypergraphCategory.frobCounit X ≫ HypergraphCategory.frobOne X) :=
      ⟨PUnit.unit, trivial, trivial⟩
    rw [h, RelCat.Hom.rel_id_apply₂] at hmem; exact absurd hmem (by decide)

/-- Positive nontriviality witness for `Functor.IsHypergraph`: at every universe level `u`, the
tensor-square endofunctor on `RelCat.{u}` is a hypergraph functor that is not naturally isomorphic
to the identity functor. -/
public theorem exists_nontrivial_hypergraphFunctor :
    ∃ (C : Type (u + 1)) (instC : Category.{u} C) (instM : MonoidalCategory C)
      (instS : SymmetricCategory C) (instH : HypergraphCategory C)
      (F : C ⥤ C) (instB : F.Braided),
      @Functor.IsHypergraph C C instC instC instM instM instS instS instH instH F instB ∧
        ¬ Nonempty (F ≅ 𝟭 C) := by
  let X : RelCat.{u} := ULift.{u} Bool
  refine ⟨RelCat.{u}, inferInstance, instRelMonoidal, instRelSymmetric, instRelHypergraph,
    Functor.tensorSquare RelCat.{u}, Functor.instBraidedTensorSquare,
    Functor.instIsHypergraphTensorSquare, ?_⟩
  rintro ⟨e⟩
  obtain ⟨f, _⟩ := (RelCat.rel_iso_iff _).mp (inferInstance : IsIso (e.app X).hom)
  have hcard := Fintype.card_congr
    (Iso.toEquiv f : (ULift.{u} Bool × ULift.{u} Bool) ≃ ULift.{u} Bool)
  simp at hcard

end RelCatWitness

/-- Negative separation witness: for every universe `u`, the symmetric Cartesian monoidal
category `Type u` admits no `HypergraphCategory` structure (because `PEmpty.{u + 1}` has no
morphism from `PUnit.{u + 1}`). -/
public theorem exists_symmetricCategory_not_hypergraphCategory :
    ∃ (C : Type (u + 1)) (instC : Category.{u} C) (instM : MonoidalCategory C)
      (instS : SymmetricCategory C), IsEmpty (@HypergraphCategory C instC instM instS) :=
  ⟨Type u, inferInstance, inferInstance, inferInstance,
    ⟨fun h ↦ ((h.monObj PEmpty.{u + 1}).one PUnit.unit).elim⟩⟩

end Witnesses

end CategoryTheory
