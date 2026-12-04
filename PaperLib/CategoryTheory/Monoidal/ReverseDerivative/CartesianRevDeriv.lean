module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Cartesian Left-Additive and Cartesian Reverse Derivative Categories

This module formalizes Cartesian left-additive categories and Cartesian reverse derivative
categories (Cockett, Cruttwell, Gallagher, Lemay, MacAdam, Plotkin, and Pronk), together with the
induced forward Cartesian derivative combinator and its foundational calculus rules. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Mathlib's diagrammatic composition order (`f ≫ g : X ⟶ Z` for `f : X ⟶ Y` and `g : Y ⟶ Z`),
left-additivity means that precomposition on the left of `≫` distributes over addition and zero on
the right (`h ≫ (f + g) = h ≫ f + h ≫ g` and `h ≫ 0 = 0`), while postcomposition with Cartesian
product projections `fst` and `snd` preserves addition and zero
(`(f + g) ≫ fst = f ≫ fst + g ≫ fst` and `(f + g) ≫ snd = f ≫ snd + g ≫ snd`). Equipping such a
category with a reverse derivative combinator `revDeriv f : X ⊗ Y ⟶ X` satisfying axioms
**RD.1**--**RD.7** defines a Cartesian reverse derivative category
(`PaperLib.CategoryTheory.CartesianRevDerivCategory`), from which the forward Cartesian derivative
`PaperLib.CategoryTheory.fwdDeriv f : X ⊗ X ⟶ Y` is extracted by differentiating `revDeriv f` a
second time.

## Main definitions

- `PaperLib.CategoryTheory.CartesianLeftAdditive`: Cartesian monoidal categories whose hom-types
  carry `AddCommMonoid` structures satisfying axioms **LA.1** and **LA.2**.
- `PaperLib.CategoryTheory.CartesianLeftAdditive.ofPreadditive`: canonical
  `CartesianLeftAdditive` structure on any preadditive Cartesian monoidal category.
- `PaperLib.CategoryTheory.CartesianLeftAdditive.inl`,
  `PaperLib.CategoryTheory.CartesianLeftAdditive.inr`: canonical coproduct-like injections
  `X ⟶ X ⊗ Y` and `Y ⟶ X ⊗ Y` into a binary product.
- `PaperLib.CategoryTheory.CartesianRevDerivCategory`: Cartesian reverse derivative categories
  equipped with `revDeriv` and axioms **RD.1**--**RD.7**.
- `PaperLib.CategoryTheory.fwdDeriv`: the induced forward Cartesian derivative combinator
  `X ⊗ X ⟶ Y`.

## Main results

- `PaperLib.CategoryTheory.CartesianLeftAdditive.toUnit_eq_zero`,
  `PaperLib.CategoryTheory.CartesianLeftAdditive.lift_add`,
  `PaperLib.CategoryTheory.CartesianLeftAdditive.lift_zero`,
  `PaperLib.CategoryTheory.CartesianLeftAdditive.tensorHom_add`,
  `PaperLib.CategoryTheory.CartesianLeftAdditive.tensorHom_zero`,
  `PaperLib.CategoryTheory.fst_inl_add_snd_inr`,
  `PaperLib.CategoryTheory.comp_fst_inl_add_comp_snd_inr`: algebraic laws and biproduct-like
  resolution of morphisms in a Cartesian left-additive category.
- `PaperLib.CategoryTheory.revDeriv_inl`, `PaperLib.CategoryTheory.revDeriv_inr`,
  `PaperLib.CategoryTheory.inl_revDeriv`,
  `PaperLib.CategoryTheory.revDeriv_whiskerLeft_comp_snd`,
  `PaperLib.CategoryTheory.revDeriv_revDeriv_snd`: reverse derivative injection identities,
  whiskering formula, and cotangent-point independence.
- `PaperLib.CategoryTheory.fwdDeriv_zero`, `PaperLib.CategoryTheory.fwdDeriv_add`,
  `PaperLib.CategoryTheory.fwdDeriv_id`, `PaperLib.CategoryTheory.fwdDeriv_fst`,
  `PaperLib.CategoryTheory.fwdDeriv_snd`, `PaperLib.CategoryTheory.fwdDeriv_toUnit`,
  `PaperLib.CategoryTheory.fwdDeriv_lift`: algebraic and Cartesian calculus rules for `fwdDeriv`.

## References

- R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Cartesian Differential Categories*, Theory
  and Applications of Categories **22** (2009), no. 23, 622--672. DOI: `10.70930/tac/y9rglypb`.
- J. R. B. Cockett, G. S. H. Cruttwell, J. Gallagher, J.-S. P. Lemay, B. MacAdam, G. D. Plotkin,
  and D. Pronk, *Reverse Derivative Categories*, 28th EACSL Annual Conference on Computer Science
  Logic (CSL 2020), LIPIcs **152** (2020), 18:1--18:16. DOI: `10.4230/lipics.csl.2020.18`.
-/

public section

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

universe v u

/-- A Cartesian monoidal category `C` is *Cartesian left-additive* if each hom-type `X ⟶ Y` is a
commutative monoid such that diagrammatic precomposition distributes over addition and zero on the
right (**LA.1**: `h ≫ (f + g) = h ≫ f + h ≫ g`, `h ≫ 0 = 0`) and postcomposition with binary
product projections `fst` and `snd` preserves addition and zero (**LA.2**). -/
class CartesianLeftAdditive (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- Commutative additive monoid structure on each hom-type `X ⟶ Y`. -/
  homAddCommMonoid : ∀ X Y : C, AddCommMonoid (X ⟶ Y) := by infer_instance
  /-- **LA.1**: Diagrammatic precomposition distributes over morphism addition. -/
  comp_add : ∀ {X Y Z : C} (h : X ⟶ Y) (f g : Y ⟶ Z), h ≫ (f + g) = h ≫ f + h ≫ g := by
    cat_disch
  /-- **LA.1**: Diagrammatic precomposition with a zero morphism is zero. -/
  comp_zero : ∀ {X Y Z : C} (h : X ⟶ Y), h ≫ (0 : Y ⟶ Z) = 0 := by
    cat_disch
  /-- **LA.2**: First projection preserves morphism addition. -/
  add_fst : ∀ {X Y₁ Y₂ : C} (f g : X ⟶ Y₁ ⊗ Y₂),
      (f + g) ≫ fst Y₁ Y₂ = f ≫ fst Y₁ Y₂ + g ≫ fst Y₁ Y₂ := by
    cat_disch
  /-- **LA.2**: First projection preserves the zero morphism. -/
  zero_fst : ∀ {X Y₁ Y₂ : C}, (0 : X ⟶ Y₁ ⊗ Y₂) ≫ fst Y₁ Y₂ = 0 := by
    cat_disch
  /-- **LA.2**: Second projection preserves morphism addition. -/
  add_snd : ∀ {X Y₁ Y₂ : C} (f g : X ⟶ Y₁ ⊗ Y₂),
      (f + g) ≫ snd Y₁ Y₂ = f ≫ snd Y₁ Y₂ + g ≫ snd Y₁ Y₂ := by
    cat_disch
  /-- **LA.2**: Second projection preserves the zero morphism. -/
  zero_snd : ∀ {X Y₁ Y₂ : C}, (0 : X ⟶ Y₁ ⊗ Y₂) ≫ snd Y₁ Y₂ = 0 := by
    cat_disch

attribute [instance_reducible] CartesianLeftAdditive.homAddCommMonoid

scoped[PaperLib.CategoryTheory.CartesianLeftAdditive]
  attribute [instance] CartesianLeftAdditive.homAddCommMonoid

open scoped PaperLib.CategoryTheory.CartesianLeftAdditive

attribute [reassoc, simp]
  CartesianLeftAdditive.comp_add
  CartesianLeftAdditive.comp_zero
  CartesianLeftAdditive.add_fst
  CartesianLeftAdditive.zero_fst
  CartesianLeftAdditive.add_snd
  CartesianLeftAdditive.zero_snd

namespace CartesianLeftAdditive

/-- Every preadditive Cartesian monoidal category is canonically Cartesian left-additive. -/
@[expose, instance_reducible]
def ofPreadditive (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [Preadditive C] :
    CartesianLeftAdditive C where
  homAddCommMonoid _ _ := inferInstance
  comp_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  comp_zero _ := Limits.comp_zero
  add_fst _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_fst := Limits.zero_comp
  add_snd _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_snd := Limits.zero_comp

section Injections

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [CartesianLeftAdditive C]

/-- Canonical first injection `⟨𝟙 X, 0⟩ : X ⟶ X ⊗ Y` in a Cartesian left-additive category. -/
@[expose]
def inl (X Y : C) : X ⟶ X ⊗ Y :=
  lift (𝟙 X) 0

/-- Unfolding equation for `CartesianLeftAdditive.inl`. -/
theorem inl_def (X Y : C) : inl X Y = lift (𝟙 X) 0 :=
  rfl

/-- Canonical second injection `⟨0, 𝟙 Y⟩ : Y ⟶ X ⊗ Y` in a Cartesian left-additive category. -/
@[expose]
def inr (X Y : C) : Y ⟶ X ⊗ Y :=
  lift 0 (𝟙 Y)

/-- Unfolding equation for `CartesianLeftAdditive.inr`. -/
theorem inr_def (X Y : C) : inr X Y = lift 0 (𝟙 Y) :=
  rfl

@[reassoc (attr := simp)]
theorem inl_fst (X Y : C) : inl X Y ≫ fst X Y = 𝟙 X :=
  lift_fst _ _

@[reassoc, simp]
theorem inl_snd (X Y : C) : inl X Y ≫ snd X Y = 0 :=
  lift_snd _ _

@[reassoc, simp]
theorem inr_fst (X Y : C) : inr X Y ≫ fst X Y = 0 :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem inr_snd (X Y : C) : inr X Y ≫ snd X Y = 𝟙 Y :=
  lift_snd _ _

/-- Precomposing a morphism `f : W ⟶ X` with `inl X Y` gives `lift f 0`. -/
@[reassoc]
theorem comp_inl {W X : C} (f : W ⟶ X) (Y : C) : f ≫ inl X Y = lift f 0 := by
  rw [inl_def, comp_lift, Category.comp_id, comp_zero]

/-- Precomposing a morphism `g : W ⟶ Y` with `inr X Y` gives `lift 0 g`. -/
@[reassoc]
theorem comp_inr (X : C) {W Y : C} (g : W ⟶ Y) : g ≫ inr X Y = lift 0 g := by
  rw [inr_def, comp_lift, comp_zero, Category.comp_id]

end Injections

end CartesianLeftAdditive

section LeftAdditiveLaws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [CartesianLeftAdditive C]

namespace CartesianLeftAdditive

/-- In a Cartesian left-additive category, the unique terminal morphism `toUnit X` equals `0`. -/
theorem toUnit_eq_zero (X : C) : toUnit X = (0 : X ⟶ 𝟙_ C) :=
  toUnit_unique _ _

/-- Every morphism into the terminal object `𝟙_ C` equals `0`. -/
theorem eq_zero_of_toUnit {X : C} (f : X ⟶ 𝟙_ C) : f = 0 :=
  toUnit_unique _ _

/-- Binary product pairing distributes over morphism addition in both components. -/
theorem lift_add {W X Y : C} (f₁ f₂ : W ⟶ X) (g₁ g₂ : W ⟶ Y) :
    lift (f₁ + f₂) (g₁ + g₂) = lift f₁ g₁ + lift f₂ g₂ := by
  ext <;> simp

/-- Pairing two zero morphisms yields the zero morphism into the binary product. -/
@[simp]
theorem lift_zero (W X Y : C) : lift (0 : W ⟶ X) (0 : W ⟶ Y) = (0 : W ⟶ X ⊗ Y) := by
  ext <;> simp

/-- Cartesian monoidal product of morphisms distributes componentwise over addition. -/
theorem tensorHom_add {X₁ Y₁ X₂ Y₂ : C} (f₁ f₂ : X₁ ⟶ Y₁) (g₁ g₂ : X₂ ⟶ Y₂) :
    (f₁ + f₂) ⊗ₘ (g₁ + g₂) = (f₁ ⊗ₘ g₁) + (f₂ ⊗ₘ g₂) := by
  ext <;> simp

/-- Left-component addition formula for `⊗ₘ` in a Cartesian left-additive category. -/
theorem tensorHom_add_left {X₁ Y₁ X₂ Y₂ : C} (f₁ f₂ : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f₁ + f₂) ⊗ₘ g = (f₁ ⊗ₘ g) + (f₂ ⊗ₘ 0) := by
  simpa using tensorHom_add f₁ f₂ g 0

/-- Right-component addition formula for `⊗ₘ` in a Cartesian left-additive category. -/
theorem tensorHom_add_right {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g₁ g₂ : X₂ ⟶ Y₂) :
    f ⊗ₘ (g₁ + g₂) = (f ⊗ₘ g₁) + (0 ⊗ₘ g₂) := by
  simpa using tensorHom_add f 0 g₁ g₂

/-- The Cartesian monoidal product of two zero morphisms is zero. -/
@[simp]
theorem tensorHom_zero (X₁ Y₁ X₂ Y₂ : C) :
    (0 : X₁ ⟶ Y₁) ⊗ₘ (0 : X₂ ⟶ Y₂) = (0 : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) := by
  ext <;> simp

/-- First injection `inl` preserves addition under postcomposition. -/
@[reassoc, simp]
theorem add_inl {W X Y : C} (f₁ f₂ : W ⟶ X) :
    (f₁ + f₂) ≫ inl X Y = f₁ ≫ inl X Y + f₂ ≫ inl X Y := by
  ext <;> simp

/-- First injection `inl` preserves zero under postcomposition. -/
@[reassoc, simp]
theorem zero_inl (W X Y : C) : (0 : W ⟶ X) ≫ inl X Y = 0 := by
  ext <;> simp

/-- Second injection `inr` preserves addition under postcomposition. -/
@[reassoc, simp]
theorem add_inr {W X Y : C} (g₁ g₂ : W ⟶ Y) :
    (g₁ + g₂) ≫ inr X Y = g₁ ≫ inr X Y + g₂ ≫ inr X Y := by
  ext <;> simp

/-- Second injection `inr` preserves zero under postcomposition. -/
@[reassoc, simp]
theorem zero_inr (W X Y : C) : (0 : W ⟶ Y) ≫ inr X Y = 0 := by
  ext <;> simp

end CartesianLeftAdditive

/-- Pairing `lift f g` decomposes additively via the canonical injections `inl` and `inr`. -/
theorem lift_eq_comp_inl_add_comp_inr {Z X Y : C} (f : Z ⟶ X) (g : Z ⟶ Y) :
    lift f g = f ≫ CartesianLeftAdditive.inl X Y + g ≫ CartesianLeftAdditive.inr X Y := by
  ext <;> simp

/-- Biproduct-like resolution of the identity on `X ⊗ Y` in a Cartesian left-additive category. -/
theorem fst_inl_add_snd_inr (X Y : C) :
    fst X Y ≫ CartesianLeftAdditive.inl X Y + snd X Y ≫ CartesianLeftAdditive.inr X Y =
      𝟙 (X ⊗ Y) := by
  rw [← lift_eq_comp_inl_add_comp_inr, lift_fst_snd]

/-- Every morphism `f : Z ⟶ X ⊗ Y` decomposes as
`(f ≫ fst X Y) ≫ inl X Y + (f ≫ snd X Y) ≫ inr X Y`. -/
theorem comp_fst_inl_add_comp_snd_inr {Z X Y : C} (f : Z ⟶ X ⊗ Y) :
    (f ≫ fst X Y) ≫ CartesianLeftAdditive.inl X Y +
        (f ≫ snd X Y) ≫ CartesianLeftAdditive.inr X Y =
      f := by
  rw [← lift_eq_comp_inl_add_comp_inr, lift_comp_fst_snd]

end LeftAdditiveLaws

/-- A *Cartesian reverse derivative category* (CRDC) is a Cartesian left-additive category `C`
equipped with a reverse derivative combinator `revDeriv {X Y : C} (f : X ⟶ Y) : X ⊗ Y ⟶ X`
satisfying axioms **RD.1**--**RD.7** (Cockett et al., *Reverse derivative categories*,
Definition 13) in diagrammatic composition order. -/
class CartesianRevDerivCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] extends
    CartesianLeftAdditive C where
  /-- Reverse derivative combinator sending `f : X ⟶ Y` to `revDeriv f : X ⊗ Y ⟶ X`. -/
  revDeriv {X Y : C} (f : X ⟶ Y) : X ⊗ Y ⟶ X
  /-- **RD.1**: The reverse derivative of a zero morphism is zero. -/
  revDeriv_zero (X Y : C) : revDeriv (0 : X ⟶ Y) = 0 := by cat_disch
  /-- **RD.1**: The reverse derivative combinator is additive on parallel morphisms. -/
  revDeriv_add {X Y : C} (f g : X ⟶ Y) : revDeriv (f + g) = revDeriv f + revDeriv g := by
    cat_disch
  /-- **RD.2**: `revDeriv f` is additive in its second (cotangent) argument. -/
  lift_add_revDeriv {W X Y : C} (f : X ⟶ Y) (a : W ⟶ X) (b c : W ⟶ Y) :
      lift a (b + c) ≫ revDeriv f = lift a b ≫ revDeriv f + lift a c ≫ revDeriv f := by
    cat_disch
  /-- **RD.2**: `revDeriv f` vanishes when its second (cotangent) argument is zero. -/
  lift_zero_revDeriv {W X Y : C} (f : X ⟶ Y) (a : W ⟶ X) :
      lift a 0 ≫ revDeriv f = 0 := by
    cat_disch
  /-- **RD.3**: Reverse derivative of the identity morphism is the second projection. -/
  revDeriv_id (X : C) : revDeriv (𝟙 X) = snd X X := by cat_disch
  /-- **RD.3**: Reverse derivative of the first projection `fst X Y`. -/
  revDeriv_fst (X Y : C) :
      revDeriv (fst X Y) = snd (X ⊗ Y) X ≫ CartesianLeftAdditive.inl X Y := by
    cat_disch
  /-- **RD.3**: Reverse derivative of the second projection `snd X Y`. -/
  revDeriv_snd (X Y : C) :
      revDeriv (snd X Y) = snd (X ⊗ Y) Y ≫ CartesianLeftAdditive.inr X Y := by
    cat_disch
  /-- **RD.4**: Reverse derivative of a binary product pairing `lift f g`. -/
  revDeriv_lift {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
      revDeriv (lift f g) =
        lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ fst Y Z) ≫ revDeriv f +
          lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ snd Y Z) ≫ revDeriv g := by
    cat_disch
  /-- **RD.4**: Reverse derivative of the terminal morphism `toUnit X : X ⟶ 𝟙_ C` vanishes. -/
  revDeriv_toUnit (X : C) : revDeriv (toUnit X) = 0 := by cat_disch
  /-- **RD.5**: Reverse-mode chain rule for diagrammatic composition `f ≫ g`. -/
  revDeriv_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      revDeriv (f ≫ g) =
        lift (fst X Z) (lift (fst X Z ≫ f) (snd X Z)) ≫ (X ◁ revDeriv g) ≫ revDeriv f := by
    cat_disch
  /-- **RD.6**: Differential linearity of `revDeriv f` in its second argument. -/
  revDeriv_revDeriv_revDeriv_snd {X Y : C} (f : X ⟶ Y) :
      (CartesianLeftAdditive.inl (X ⊗ Y) X ⊗ₘ CartesianLeftAdditive.inr X Y) ≫
          revDeriv (revDeriv (revDeriv f)) ≫ snd (X ⊗ Y) X =
        (fst X Y ⊗ₘ 𝟙 Y) ≫ revDeriv f := by
    cat_disch
  /-- **RD.7**: Symmetry of mixed second partial derivatives in the first component of
  `revDeriv (revDeriv f)`. -/
  revDeriv_revDeriv_fst_symm {X Y : C} (f : X ⟶ Y) :
      lift (fst (X ⊗ Y) X ≫ CartesianLeftAdditive.inl (X ⊗ Y) X) (snd (X ⊗ Y) X) ≫
          revDeriv (revDeriv (revDeriv f) ≫ fst X Y) ≫ snd (X ⊗ Y) X =
        revDeriv (revDeriv f) ≫ fst X Y := by
    cat_disch

export CartesianRevDerivCategory (revDeriv revDeriv_zero revDeriv_add lift_add_revDeriv
  lift_zero_revDeriv revDeriv_id revDeriv_fst revDeriv_snd revDeriv_lift revDeriv_toUnit
  revDeriv_comp revDeriv_revDeriv_revDeriv_snd revDeriv_revDeriv_fst_symm)

attribute [simp]
  CartesianRevDerivCategory.revDeriv_zero
  CartesianRevDerivCategory.lift_zero_revDeriv
  CartesianRevDerivCategory.revDeriv_id
  CartesianRevDerivCategory.revDeriv_fst
  CartesianRevDerivCategory.revDeriv_snd
  CartesianRevDerivCategory.revDeriv_toUnit

section ForwardDeriv

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianRevDerivCategory C]

/-- Reverse derivative of the canonical first injection `inl X Y : X ⟶ X ⊗ Y`. -/
@[simp]
theorem revDeriv_inl (X Y : C) :
    revDeriv (CartesianLeftAdditive.inl X Y) = snd X (X ⊗ Y) ≫ fst X Y := by
  rw [CartesianLeftAdditive.inl_def, revDeriv_lift, revDeriv_id, revDeriv_zero,
    CartesianLeftAdditive.comp_zero, add_zero, lift_snd]

/-- Reverse derivative of the canonical second injection `inr X Y : Y ⟶ X ⊗ Y`. -/
@[simp]
theorem revDeriv_inr (X Y : C) :
    revDeriv (CartesianLeftAdditive.inr X Y) = snd Y (X ⊗ Y) ≫ snd X Y := by
  rw [CartesianLeftAdditive.inr_def, revDeriv_lift, revDeriv_zero, revDeriv_id,
    CartesianLeftAdditive.comp_zero, zero_add, lift_snd]

/-- Precomposing `revDeriv f` with `inl X Y` vanishes because the cotangent argument is zero. -/
@[reassoc, simp]
theorem inl_revDeriv {X Y : C} (f : X ⟶ Y) :
    CartesianLeftAdditive.inl X Y ≫ revDeriv f = 0 := by
  rw [CartesianLeftAdditive.inl_def, lift_zero_revDeriv]

/-- Second-component formula for the reverse derivative of `(X ◁ h) ≫ k`. -/
theorem revDeriv_whiskerLeft_comp_snd {X W Y Z : C} (h : W ⟶ Y) (k : X ⊗ Y ⟶ Z) :
    revDeriv ((X ◁ h) ≫ k) ≫ snd X W =
      lift (fst (X ⊗ W) Z ≫ snd X W) (((X ◁ h) ⊗ₘ 𝟙 Z) ≫ revDeriv k ≫ snd X Y) ≫
        revDeriv h := by
  have hwh : X ◁ h = lift (fst X W) (snd X W ≫ h) := by
    ext <;> simp
  have hrev_wh :
      revDeriv (X ◁ h) ≫ snd X W = (snd X W ⊗ₘ snd X Y) ≫ revDeriv h := by
    rw [hwh, revDeriv_lift, CartesianLeftAdditive.add_snd, revDeriv_fst, revDeriv_comp,
      revDeriv_snd]
    simp only [Category.assoc, CartesianLeftAdditive.inl_snd, CartesianLeftAdditive.comp_zero,
      zero_add, lift_whiskerLeft_assoc, CartesianLeftAdditive.inr_snd, Category.comp_id,
      comp_lift_assoc, lift_fst_assoc, lift_snd, lift_snd_assoc, lift_fst_comp_snd_comp]
  have hpre :
      lift (fst (X ⊗ W) Z) (lift (fst (X ⊗ W) Z ≫ (X ◁ h)) (snd (X ⊗ W) Z) ≫ revDeriv k) ≫
          (snd X W ⊗ₘ snd X Y) =
        lift (fst (X ⊗ W) Z ≫ snd X W) (((X ◁ h) ⊗ₘ 𝟙 Z) ≫ revDeriv k ≫ snd X Y) := by
    rw [lift_map, Category.assoc, ← Category.comp_id (snd (X ⊗ W) Z), lift_fst_comp_snd_comp]
  rw [revDeriv_comp, lift_whiskerLeft_assoc, Category.assoc, hrev_wh, ← Category.assoc, hpre]

/-- Induced forward Cartesian derivative combinator `D[f] : X ⊗ X ⟶ Y` in a Cartesian reverse
derivative category, sending `(x, v)` to the second component of `R[R[f]]((x, 0), v)`. -/
@[expose]
def fwdDeriv {X Y : C} (f : X ⟶ Y) : X ⊗ X ⟶ Y :=
  (CartesianLeftAdditive.inl X Y ⊗ₘ 𝟙 X) ≫ revDeriv (revDeriv f) ≫ snd X Y

/-- Unfolding equation for `PaperLib.CategoryTheory.fwdDeriv`. -/
theorem fwdDeriv_def {X Y : C} (f : X ⟶ Y) :
    fwdDeriv f = (CartesianLeftAdditive.inl X Y ⊗ₘ 𝟙 X) ≫ revDeriv (revDeriv f) ≫ snd X Y :=
  rfl

/-- Lemma 15 of Cockett et al.: the second component `revDeriv (revDeriv f) ≫ snd X Y` is
independent of the cotangent coordinate `Y` and factors through `fwdDeriv f`. -/
theorem revDeriv_revDeriv_snd {X Y : C} (f : X ⟶ Y) :
    revDeriv (revDeriv f) ≫ snd X Y = (fst X Y ⊗ₘ 𝟙 X) ≫ fwdDeriv f := by
  let μ : Y ⊗ Y ⟶ Y := fst Y Y + snd Y Y
  have hμ_rev : revDeriv μ ≫ fst Y Y = snd (Y ⊗ Y) Y := by
    simp [μ, revDeriv_add]
  have h_add :
      (X ◁ μ) ≫ revDeriv f = (X ◁ fst Y Y) ≫ revDeriv f + (X ◁ snd Y Y) ≫ revDeriv f := by
    have h₁ : X ◁ μ = lift (fst X (Y ⊗ Y)) (snd X (Y ⊗ Y) ≫ fst Y Y + snd X (Y ⊗ Y) ≫ snd Y Y) := by
      ext <;> simp [μ]
    have h₂ : X ◁ fst Y Y = lift (fst X (Y ⊗ Y)) (snd X (Y ⊗ Y) ≫ fst Y Y) := by
      ext <;> simp
    have h₃ : X ◁ snd Y Y = lift (fst X (Y ⊗ Y)) (snd X (Y ⊗ Y) ≫ snd Y Y) := by
      ext <;> simp
    rw [h₁, h₂, h₃, lift_add_revDeriv]
  have h_diff := congrArg (fun m ↦ revDeriv m ≫ snd X (Y ⊗ Y) ≫ fst Y Y) h_add
  rw [revDeriv_add, CartesianLeftAdditive.add_snd_assoc, CartesianLeftAdditive.add_fst,
    ← Category.assoc (revDeriv ((X ◁ μ) ≫ revDeriv f)), revDeriv_whiskerLeft_comp_snd,
    Category.assoc, hμ_rev, lift_snd,
    revDeriv_whiskerLeft_comp_snd, revDeriv_whiskerLeft_comp_snd] at h_diff
  simp only [revDeriv_fst, revDeriv_snd, Category.assoc, CartesianLeftAdditive.inl_fst,
    Category.comp_id, CartesianLeftAdditive.inr_fst, CartesianLeftAdditive.comp_zero, add_zero,
    lift_snd] at h_diff
  have h_eval :=
    congrArg (fun m ↦ ((X ◁ CartesianLeftAdditive.inr Y Y) ⊗ₘ 𝟙 X) ≫ m) h_diff
  have hinr_μ : (X ◁ CartesianLeftAdditive.inr Y Y) ≫ (X ◁ μ) = 𝟙 (X ⊗ Y) := by
    ext <;> simp [μ]
  have hinr_fst :
      (X ◁ CartesianLeftAdditive.inr Y Y) ≫ (X ◁ fst Y Y) =
        fst X Y ≫ CartesianLeftAdditive.inl X Y := by
    ext <;> simp
  rw [tensorHom_comp_tensorHom_assoc, hinr_μ, Category.comp_id, id_tensorHom_id, Category.id_comp,
    tensorHom_comp_tensorHom_assoc, hinr_fst, Category.comp_id] at h_eval
  have h_split :
      (fst X Y ≫ CartesianLeftAdditive.inl X Y) ⊗ₘ 𝟙 X =
        (fst X Y ⊗ₘ 𝟙 X) ≫ (CartesianLeftAdditive.inl X Y ⊗ₘ 𝟙 X) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [h_split, Category.assoc] at h_eval
  exact h_eval

/-- Forward Cartesian derivative of the zero morphism is zero. -/
@[simp]
theorem fwdDeriv_zero (X Y : C) : fwdDeriv (0 : X ⟶ Y) = 0 := by
  simp [fwdDeriv_def]

/-- Forward Cartesian derivative distributes over morphism addition. -/
theorem fwdDeriv_add {X Y : C} (f g : X ⟶ Y) :
    fwdDeriv (f + g) = fwdDeriv f + fwdDeriv g := by
  simp [fwdDeriv_def, revDeriv_add]

/-- Forward Cartesian derivative of the identity morphism is the second projection `snd X X`. -/
@[simp]
theorem fwdDeriv_id (X : C) : fwdDeriv (𝟙 X) = snd X X := by
  simp [fwdDeriv_def]

/-- Forward Cartesian derivative of the first projection `fst X Y`. -/
@[simp]
theorem fwdDeriv_fst (X Y : C) :
    fwdDeriv (fst X Y) = snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y := by
  simp [fwdDeriv_def, revDeriv_comp]

/-- Forward Cartesian derivative of the second projection `snd X Y`. -/
@[simp]
theorem fwdDeriv_snd (X Y : C) :
    fwdDeriv (snd X Y) = snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y := by
  simp [fwdDeriv_def, revDeriv_comp]

/-- Forward Cartesian derivative of the terminal morphism `toUnit X` is zero. -/
@[simp]
theorem fwdDeriv_toUnit (X : C) : fwdDeriv (toUnit X) = 0 := by
  simp [fwdDeriv_def]

/-- Forward Cartesian derivative commutes with binary product pairing `lift f g`. -/
theorem fwdDeriv_lift {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    fwdDeriv (lift f g) = lift (fwdDeriv f) (fwdDeriv g) := by
  have hp₁ :
      lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ fst Y Z) = X ◁ fst Y Z := by
    ext <;> simp
  have hp₂ :
      lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ snd Y Z) = X ◁ snd Y Z := by
    ext <;> simp
  have hinl₁ :
      CartesianLeftAdditive.inl X (Y ⊗ Z) ≫ (X ◁ fst Y Z) = CartesianLeftAdditive.inl X Y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [CartesianLeftAdditive.inl_snd_assoc]
  have hinl₂ :
      CartesianLeftAdditive.inl X (Y ⊗ Z) ≫ (X ◁ snd Y Z) = CartesianLeftAdditive.inl X Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [CartesianLeftAdditive.inl_snd_assoc]
  rw [fwdDeriv_def, revDeriv_lift, hp₁, hp₂, revDeriv_add, CartesianLeftAdditive.add_snd,
    revDeriv_whiskerLeft_comp_snd, revDeriv_whiskerLeft_comp_snd, CartesianLeftAdditive.comp_add]
  simp only [revDeriv_fst, revDeriv_snd, lift_snd_assoc, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, hinl₁, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, hinl₂, Category.comp_id,
    ← Category.assoc _ _ (CartesianLeftAdditive.inl Y Z),
    ← Category.assoc (CartesianLeftAdditive.inl X Y ⊗ₘ 𝟙 X), ← fwdDeriv_def,
    ← Category.assoc _ _ (CartesianLeftAdditive.inr Y Z),
    ← Category.assoc (CartesianLeftAdditive.inl X Z ⊗ₘ 𝟙 X), ← fwdDeriv_def,
    ← lift_eq_comp_inl_add_comp_inr]

end ForwardDeriv

end PaperLib.CategoryTheory
