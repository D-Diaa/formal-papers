module

public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Coalgebra.IsFrobenius


/-!
# Frobenius Monoid Objects in Monoidal Categories

This module develops the theory of internal Frobenius monoid objects in monoidal and braided
monoidal categories, their canonical self-duality pairings, triviality of Frobenius bimonoid
objects, and the bridge to classical Frobenius algebras and coalgebras in module categories:

- Left and right Frobenius composites (`PaperLib.CategoryTheory.FrobeniusMonObj.left`,
  `PaperLib.CategoryTheory.FrobeniusMonObj.right`), the Frobenius compatibility class
  (`PaperLib.CategoryTheory.IsFrobeniusMonObj`), unit Frobenius structure
  (`PaperLib.CategoryTheory.isFrobeniusMonObj_unit`), and invariance under monoid-comonoid
  isomorphisms (`PaperLib.CategoryTheory.IsFrobeniusMonObj.of_iso`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_iff_of_iso`).
- The three-way Frobenius law (`PaperLib.CategoryTheory.FrobeniusMonObj.left_eq_mul_comp_comul`,
  `PaperLib.CategoryTheory.FrobeniusMonObj.right_eq_mul_comp_comul`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_iff_mul_comp_comul`) equating both Frobenius
  composites with `μ[A] ≫ Δ[A]`.
- Canonical self-duality (`PaperLib.CategoryTheory.exactPairingOfIsFrobeniusMonObj`,
  `PaperLib.CategoryTheory.hasLeftDualOfIsFrobeniusMonObj`,
  `PaperLib.CategoryTheory.hasRightDualOfIsFrobeniusMonObj`) and converse reconstruction of a
  Frobenius comonoid structure from an associative self-duality pairing
  (`PaperLib.CategoryTheory.comonObjOfExactPairingMul`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_of_exactPairing_mul`).
- Triviality of Frobenius bimonoid objects in braided monoidal categories
  (`PaperLib.CategoryTheory.frobeniusBimonUnitIso`,
  `PaperLib.CategoryTheory.isIso_one_of_bimonObj_isFrobeniusMonObj`,
  `PaperLib.CategoryTheory.isIso_counit_of_bimonObj_isFrobeniusMonObj`), equivalence with
  `Coalgebra.IsFrobenius` in `ModuleCat R`
  (`PaperLib.ModuleCat.isFrobeniusMonObj_iff_coalgebraIsFrobenius`), and nontrivial positive and
  negative separation witnesses over `ℚ` (`PaperLib.CategoryTheory.isFrobeniusMonObj_ratProd`,
  `PaperLib.CategoryTheory.not_isIso_one_ratProd`,
  `PaperLib.CategoryTheory.not_isFrobeniusMonObj_monoidAlgebra_zmodTwo`).

## Main declarations

- `PaperLib.CategoryTheory.FrobeniusMonObj.left`,
  `PaperLib.CategoryTheory.FrobeniusMonObj.right`, `PaperLib.CategoryTheory.IsFrobeniusMonObj`:
  left/right Frobenius morphisms on `A ⊗ A` and the Frobenius monoid compatibility law.
- `PaperLib.CategoryTheory.FrobeniusMonObj.left_eq_mul_comp_comul`,
  `PaperLib.CategoryTheory.FrobeniusMonObj.right_eq_mul_comp_comul`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_iff_mul_comp_comul`: the three-way Frobenius
  identity.
- `PaperLib.CategoryTheory.exactPairingOfIsFrobeniusMonObj`,
  `PaperLib.CategoryTheory.hasLeftDualOfIsFrobeniusMonObj`,
  `PaperLib.CategoryTheory.hasRightDualOfIsFrobeniusMonObj`,
  `PaperLib.CategoryTheory.comonObjOfExactPairingMul`,
  `PaperLib.CategoryTheory.isFrobeniusMonObj_of_exactPairing_mul`: equivalence between Frobenius
  monoid objects and associative self-duality pairings.
- `PaperLib.CategoryTheory.frobeniusBimonUnitIso`,
  `PaperLib.ModuleCat.isFrobeniusMonObj_iff_coalgebraIsFrobenius`: triviality of Frobenius
  bimonoid objects and module-category correspondence with `Coalgebra.IsFrobenius`.
- `PaperLib.CategoryTheory.isFrobeniusMonObj_ratProd`,
  `PaperLib.CategoryTheory.not_isIso_one_ratProd`,
  `PaperLib.CategoryTheory.not_isFrobeniusMonObj_monoidAlgebra_zmodTwo`,
  `PaperLib.CategoryTheory.exists_nontrivial_isFrobeniusMonObj`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isFrobeniusMonObj`: nontrivial separation
  witnesses in `ModuleCat ℚ`.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open MonoidalCategory
open scoped MonObj ComonObj

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left Frobenius composite
$(\Delta_A \triangleright A) \circ \alpha_{A,A,A} \circ (A \triangleleft \mu_A) :
A \otimes A \to A \otimes A$ of an object $A$ equipped with monoid and comonoid structures. -/
@[expose]
def FrobeniusMonObj.left (A : C) [MonObj A] [ComonObj A] : A ⊗ A ⟶ A ⊗ A :=
  Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

/-- Definitional unfolding of `FrobeniusMonObj.left`. -/
lemma FrobeniusMonObj.left_def (A : C) [MonObj A] [ComonObj A] :
    FrobeniusMonObj.left A = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] :=
  rfl

/-- The right Frobenius composite
$(A \triangleleft \Delta_A) \circ \alpha_{A,A,A}^{-1} \circ (\mu_A \triangleright A) :
A \otimes A \to A \otimes A$ of an object $A$ equipped with monoid and comonoid structures. -/
@[expose]
def FrobeniusMonObj.right (A : C) [MonObj A] [ComonObj A] : A ⊗ A ⟶ A ⊗ A :=
  A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A

/-- Definitional unfolding of `FrobeniusMonObj.right`. -/
lemma FrobeniusMonObj.right_def (A : C) [MonObj A] [ComonObj A] :
    FrobeniusMonObj.right A = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A :=
  rfl

/-- An object $A$ equipped with both a monoid structure and a comonoid structure in a monoidal
category is a Frobenius monoid object when its left and right Frobenius composites on
$A \otimes A$ coincide. -/
class IsFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] : Prop where
  /-- Equality of the left and right Frobenius composites on $A \otimes A$. -/
  left_eq_right : FrobeniusMonObj.left A = FrobeniusMonObj.right A

/-- Unfolding equivalence characterizing `IsFrobeniusMonObj A` by equality of its left and right
Frobenius composites. -/
@[grind =]
lemma isFrobeniusMonObj_iff {A : C} [MonObj A] [ComonObj A] :
    IsFrobeniusMonObj A ↔ FrobeniusMonObj.left A = FrobeniusMonObj.right A :=
  ⟨fun h ↦ h.left_eq_right, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsFrobeniusMonObj`. -/
lemma isFrobeniusMonObj_def (A : C) [MonObj A] [ComonObj A] :
    IsFrobeniusMonObj A = (FrobeniusMonObj.left A = FrobeniusMonObj.right A) :=
  propext isFrobeniusMonObj_iff

attribute [local instance] ComonObj.instTensorUnit in
/-- The monoidal unit $\mathbf{1}_C$, equipped with its canonical monoid and comonoid structures,
is a Frobenius monoid object. -/
theorem isFrobeniusMonObj_unit : IsFrobeniusMonObj (𝟙_ C) where
  left_eq_right := by
    dsimp [FrobeniusMonObj.left, FrobeniusMonObj.right]
    monoidal_coherence

private lemma tensorHom_comp_left {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (f : A ⟶ B) [IsMonHom f] [IsComonHom f] :
    (f ⊗ₘ f) ≫ FrobeniusMonObj.left B = FrobeniusMonObj.left A ≫ (f ⊗ₘ f) := by
  calc
    (f ⊗ₘ f) ≫ (Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B])
      = ((f ≫ Δ[B]) ⊗ₘ f) ≫ (α_ B B B).hom ≫ (𝟙 B ⊗ₘ μ[B]) := by
          rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((Δ[A] ≫ (f ⊗ₘ f)) ⊗ₘ f) ≫ (α_ B B B).hom ≫ (𝟙 B ⊗ₘ μ[B]) := by
          rw [IsComonHom.hom_comul]
    _ = (Δ[A] ⊗ₘ 𝟙 A) ≫ ((f ⊗ₘ f) ⊗ₘ f) ≫ (α_ B B B).hom ≫ (𝟙 B ⊗ₘ μ[B]) := by
          simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (Δ[A] ⊗ₘ 𝟙 A) ≫ (α_ A A A).hom ≫ (f ⊗ₘ (f ⊗ₘ f)) ≫ (𝟙 B ⊗ₘ μ[B]) := by
          rw [associator_naturality_assoc]
    _ = (Δ[A] ⊗ₘ 𝟙 A) ≫ (α_ A A A).hom ≫ (f ⊗ₘ ((f ⊗ₘ f) ≫ μ[B])) := by
          rw [tensorHom_comp_tensorHom, Category.comp_id]
    _ = (Δ[A] ⊗ₘ 𝟙 A) ≫ (α_ A A A).hom ≫ (f ⊗ₘ (μ[A] ≫ f)) := by
          rw [← IsMonHom.mul_hom]
    _ = FrobeniusMonObj.left A ≫ (f ⊗ₘ f) := by
          simp [FrobeniusMonObj.left, ← id_tensorHom, ← tensorHom_id]

private lemma tensorHom_comp_right {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (f : A ⟶ B) [IsMonHom f] [IsComonHom f] :
    (f ⊗ₘ f) ≫ FrobeniusMonObj.right B = FrobeniusMonObj.right A ≫ (f ⊗ₘ f) := by
  calc
    (f ⊗ₘ f) ≫ (B ◁ Δ[B] ≫ (α_ B B B).inv ≫ μ[B] ▷ B)
      = (f ⊗ₘ (f ≫ Δ[B])) ≫ (α_ B B B).inv ≫ (μ[B] ⊗ₘ 𝟙 B) := by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (f ⊗ₘ (Δ[A] ≫ (f ⊗ₘ f))) ≫ (α_ B B B).inv ≫ (μ[B] ⊗ₘ 𝟙 B) := by
          rw [IsComonHom.hom_comul]
    _ = (𝟙 A ⊗ₘ Δ[A]) ≫ (f ⊗ₘ (f ⊗ₘ f)) ≫ (α_ B B B).inv ≫ (μ[B] ⊗ₘ 𝟙 B) := by
          simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (𝟙 A ⊗ₘ Δ[A]) ≫ (α_ A A A).inv ≫ ((f ⊗ₘ f) ⊗ₘ f) ≫ (μ[B] ⊗ₘ 𝟙 B) := by
          rw [associator_inv_naturality_assoc]
    _ = (𝟙 A ⊗ₘ Δ[A]) ≫ (α_ A A A).inv ≫ (((f ⊗ₘ f) ≫ μ[B]) ⊗ₘ f) := by
          rw [tensorHom_comp_tensorHom, Category.comp_id]
    _ = (𝟙 A ⊗ₘ Δ[A]) ≫ (α_ A A A).inv ≫ ((μ[A] ≫ f) ⊗ₘ f) := by
          rw [← IsMonHom.mul_hom]
    _ = FrobeniusMonObj.right A ≫ (f ⊗ₘ f) := by
          simp [FrobeniusMonObj.right, ← id_tensorHom, ← tensorHom_id]

/-- Transport `IsFrobeniusMonObj` along an isomorphism whose forward map is both a monoid and a
comonoid morphism. -/
theorem IsFrobeniusMonObj.of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    [IsFrobeniusMonObj A] (e : A ≅ B) [IsMonHom e.hom] [IsComonHom e.hom] :
    IsFrobeniusMonObj B where
  left_eq_right := by
    rw [← cancel_epi (e.hom ⊗ₘ e.hom), tensorHom_comp_left, IsFrobeniusMonObj.left_eq_right,
      ← tensorHom_comp_right]

/-- Isomorphism invariance of `IsFrobeniusMonObj` along an isomorphism compatible with the monoid
and comonoid structures. -/
theorem isFrobeniusMonObj_iff_of_iso {A B : C} [MonObj A] [ComonObj A] [MonObj B] [ComonObj B]
    (e : A ≅ B) [IsMonHom e.hom] [IsComonHom e.hom] :
    IsFrobeniusMonObj A ↔ IsFrobeniusMonObj B :=
  ⟨fun h ↦ @IsFrobeniusMonObj.of_iso C _ _ A B _ _ _ _ h e _ _,
    fun h ↦
      have hMon : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
      have hComon : IsComonHom e.symm.hom := inferInstanceAs (IsComonHom e.inv)
      @IsFrobeniusMonObj.of_iso C _ _ B A _ _ _ _ h e.symm hMon hComon⟩

/-! ### Three-way Frobenius law -/

/-- Contracting the left output of `FrobeniusMonObj.left A` with the counit $\varepsilon_A$
recovers the multiplication $\mu_A$. -/
lemma FrobeniusMonObj.left_comp_counit_whiskerRight (A : C) [MonObj A] [ComonObj A] :
    FrobeniusMonObj.left A ≫ ε[A] ▷ A ≫ (λ_ A).hom = μ[A] := by
  calc
    (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom
      = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ (A ◁ μ[A] ≫ ε[A] ▷ A) ≫ (λ_ A).hom := by
          simp only [Category.assoc]
    _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ (ε[A] ▷ (A ⊗ A) ≫ (𝟙_ C) ◁ μ[A]) ≫ (λ_ A).hom := by
          rw [whisker_exchange]
    _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom ≫ μ[A] := by
          simp only [Category.assoc, leftUnitor_naturality]
    _ = ((Δ[A] ≫ ε[A] ▷ A) ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ (λ_ (A ⊗ A)).hom) ≫ μ[A] := by
          monoidal
    _ = ((λ_ A).inv ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ (λ_ (A ⊗ A)).hom) ≫ μ[A] := by
          rw [ComonObj.counit_comul]
    _ = μ[A] := by
          monoidal

/-- For a Frobenius monoid object $A$, the left Frobenius composite equals
$\mu_A \circ \Delta_A$. -/
theorem FrobeniusMonObj.left_eq_mul_comp_comul (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] :
    FrobeniusMonObj.left A = μ[A] ≫ Δ[A] := by
  have hW₁ :
      FrobeniusMonObj.left A ≫ A ◁ Δ[A] ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom = μ[A] ≫ Δ[A] := by
    calc
      (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ A ◁ Δ[A] ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom
        = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ (A ◁ (μ[A] ≫ Δ[A]) ≫ ε[A] ▷ (A ⊗ A)) ≫
            (λ_ (A ⊗ A)).hom := by
            simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ ε[A] ▷ (A ⊗ A) ≫
            ((𝟙_ C) ◁ (μ[A] ≫ Δ[A]) ≫ (λ_ (A ⊗ A)).hom) := by
            rw [whisker_exchange]; simp only [Category.assoc]
      _ = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom ≫ (μ[A] ≫ Δ[A]) := by
            rw [leftUnitor_naturality]
      _ = ((Δ[A] ≫ ε[A] ▷ A) ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ (λ_ (A ⊗ A)).hom) ≫
            (μ[A] ≫ Δ[A]) := by
            monoidal
      _ = ((λ_ A).inv ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ (λ_ (A ⊗ A)).hom) ≫ (μ[A] ≫ Δ[A]) := by
            rw [ComonObj.counit_comul]
      _ = μ[A] ≫ Δ[A] := by
            monoidal
  have hW₂ :
      FrobeniusMonObj.left A ≫ A ◁ Δ[A] ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom =
        FrobeniusMonObj.left A := by
    calc
      FrobeniusMonObj.left A ≫ A ◁ Δ[A] ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom
        = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ▷ A ≫ A ◁ Δ[A]) ≫
            ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            rw [IsFrobeniusMonObj.left_eq_right, FrobeniusMonObj.right_def]
            simp only [Category.assoc]
      _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ ((A ⊗ A) ◁ Δ[A] ≫ μ[A] ▷ (A ⊗ A)) ≫
            ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            rw [← whisker_exchange]
      _ = (A ◁ (Δ[A] ≫ A ◁ Δ[A])) ≫ (α_ A A (A ⊗ A)).inv ≫ μ[A] ▷ (A ⊗ A) ≫
            ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            monoidal
      _ = (A ◁ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom)) ≫ (α_ A A (A ⊗ A)).inv ≫ μ[A] ▷ (A ⊗ A) ≫
            ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            rw [ComonObj.comul_assoc]
      _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (FrobeniusMonObj.right A) ▷ A ≫
            (α_ A A A).hom ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            dsimp only [FrobeniusMonObj.right]; monoidal
      _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (FrobeniusMonObj.left A) ▷ A ≫
            (α_ A A A).hom ≫ ε[A] ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom := by
            rw [← IsFrobeniusMonObj.left_eq_right]
      _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫
            (FrobeniusMonObj.left A ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ A := by
            monoidal
      _ = FrobeniusMonObj.right A := by
            rw [FrobeniusMonObj.left_comp_counit_whiskerRight, FrobeniusMonObj.right_def]
      _ = FrobeniusMonObj.left A := IsFrobeniusMonObj.left_eq_right.symm
  exact hW₂.symm.trans hW₁

/-- For a Frobenius monoid object $A$, the right Frobenius composite equals
$\mu_A \circ \Delta_A$. -/
theorem FrobeniusMonObj.right_eq_mul_comp_comul (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] :
    FrobeniusMonObj.right A = μ[A] ≫ Δ[A] := by
  rw [← IsFrobeniusMonObj.left_eq_right, FrobeniusMonObj.left_eq_mul_comp_comul]

/-- Three-way characterization of `IsFrobeniusMonObj A`: the left and right Frobenius composites
coincide if and only if both equal $\mu_A \circ \Delta_A$. -/
theorem isFrobeniusMonObj_iff_mul_comp_comul (A : C) [MonObj A] [ComonObj A] :
    IsFrobeniusMonObj A ↔
      FrobeniusMonObj.left A = μ[A] ≫ Δ[A] ∧ FrobeniusMonObj.right A = μ[A] ≫ Δ[A] :=
  ⟨fun h ↦ ⟨@FrobeniusMonObj.left_eq_mul_comp_comul C _ _ A _ _ h,
      @FrobeniusMonObj.right_eq_mul_comp_comul C _ _ A _ _ h⟩,
    fun ⟨hl, hr⟩ ↦ ⟨hl.trans hr.symm⟩⟩

/-! ### Self-duality of Frobenius monoid objects -/

/-- A Frobenius monoid object $A$ carries a canonical self-duality `ExactPairing A A` with
coevaluation $\eta_A \circ \Delta_A$ and evaluation $\mu_A \circ \varepsilon_A$. -/
@[expose, instance_reducible]
def exactPairingOfIsFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    ExactPairing A A where
  coevaluation' := η[A] ≫ Δ[A]
  evaluation' := μ[A] ≫ ε[A]
  coevaluation_evaluation' := by
    calc
      A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A
        = A ◁ η[A] ≫ FrobeniusMonObj.right A ≫ ε[A] ▷ A := by
            simp [FrobeniusMonObj.right]
      _ = (A ◁ η[A] ≫ μ[A]) ≫ (Δ[A] ≫ ε[A] ▷ A) := by
            rw [FrobeniusMonObj.right_eq_mul_comp_comul]; simp only [Category.assoc]
      _ = (ρ_ A).hom ≫ (λ_ A).inv := by
            rw [MonObj.mul_one, ComonObj.counit_comul]
  evaluation_coevaluation' := by
    calc
      (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])
        = η[A] ▷ A ≫ FrobeniusMonObj.left A ≫ A ◁ ε[A] := by
            simp [FrobeniusMonObj.left]
      _ = (η[A] ▷ A ≫ μ[A]) ≫ (Δ[A] ≫ A ◁ ε[A]) := by
            rw [FrobeniusMonObj.left_eq_mul_comp_comul]; simp only [Category.assoc]
      _ = (λ_ A).hom ≫ (ρ_ A).inv := by
            rw [MonObj.one_mul, ComonObj.comul_counit]

section SelfDualOfFrobenius

attribute [local instance] exactPairingOfIsFrobeniusMonObj

/-- The coevaluation of the canonical self-duality pairing `exactPairingOfIsFrobeniusMonObj A` is
`η[A] ≫ Δ[A]`. -/
@[simp]
lemma exactPairingOfIsFrobeniusMonObj_coevaluation (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] :
    η_ A A = η[A] ≫ Δ[A] :=
  rfl

/-- The evaluation of the canonical self-duality pairing `exactPairingOfIsFrobeniusMonObj A` is
`μ[A] ≫ ε[A]`. -/
@[simp]
lemma exactPairingOfIsFrobeniusMonObj_evaluation (A : C) [MonObj A] [ComonObj A]
    [IsFrobeniusMonObj A] :
    ε_ A A = μ[A] ≫ ε[A] :=
  rfl

/-- A Frobenius monoid object $A$ has itself as a left dual via
`exactPairingOfIsFrobeniusMonObj`. -/
@[expose, instance_reducible]
def hasLeftDualOfIsFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    HasLeftDual A where
  leftDual := A

/-- A Frobenius monoid object $A$ has itself as a right dual via
`exactPairingOfIsFrobeniusMonObj`. -/
@[expose, instance_reducible]
def hasRightDualOfIsFrobeniusMonObj (A : C) [MonObj A] [ComonObj A] [IsFrobeniusMonObj A] :
    HasRightDual A where
  rightDual := A

end SelfDualOfFrobenius

/-! ### Converse reconstruction from an associative self-duality pairing -/

private lemma exactPairing_left_snake_id {A X B : C} [ExactPairing A A] (f : X ⟶ A ⊗ B) :
    (λ_ X).inv ≫ η_ A A ▷ X ≫ (α_ A A X).hom ≫
      A ◁ (A ◁ f ≫ (α_ A A B).inv ≫ ε_ A A ▷ B ≫ (λ_ B).hom) = f := by
  calc
    (λ_ X).inv ≫ η_ A A ▷ X ≫ (α_ A A X).hom ≫
        A ◁ (A ◁ f ≫ (α_ A A B).inv ≫ ε_ A A ▷ B ≫ (λ_ B).hom)
      = (λ_ X).inv ≫ (η_ A A ▷ X ≫ (A ⊗ A) ◁ f) ≫
          (α_ A A (A ⊗ B)).hom ≫ A ◁ (α_ A A B).inv ≫ A ◁ (ε_ A A ▷ B) ≫ A ◁ (λ_ B).hom := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            associator_naturality_right_assoc]
    _ = ((λ_ X).inv ≫ (𝟙_ C) ◁ f) ≫ η_ A A ▷ (A ⊗ B) ≫
          (α_ A A (A ⊗ B)).hom ≫ A ◁ (α_ A A B).inv ≫ A ◁ (ε_ A A ▷ B) ≫ A ◁ (λ_ B).hom := by
          rw [← whisker_exchange]; simp only [Category.assoc]
    _ = f ≫ (λ_ (A ⊗ B)).inv ≫ η_ A A ▷ (A ⊗ B) ≫
          (α_ A A (A ⊗ B)).hom ≫ A ◁ (α_ A A B).inv ≫ A ◁ (ε_ A A ▷ B) ≫ A ◁ (λ_ B).hom := by
          rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]
    _ = f ≫ (λ_ A).inv ▷ B ≫
          ((η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A) ▷ B) ≫
          (α_ A (𝟙_ C) B).hom ≫ A ◁ (λ_ B).hom := by
          rw [leftUnitor_tensor_inv]; monoidal
    _ = f ≫ (λ_ A).inv ▷ B ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ B) ≫
          (α_ A (𝟙_ C) B).hom ≫ A ◁ (λ_ B).hom := by
          rw [ExactPairing.evaluation_coevaluation]
    _ = f := by
          simp only [comp_whiskerRight, Category.assoc]
          monoidal

private lemma exactPairing_comul_left_eq_right {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) :
    (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  let Δ' : A ⟶ A ⊗ A := (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  have hmul : A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := by simp
  have hinner : A ◁ Δ' ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom = μ[A] := by
    calc
      A ◁ Δ' ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom
        = A ◁ (ρ_ A).inv ≫ A ◁ (A ◁ η_ A A) ≫ A ◁ (α_ A A A).inv ≫ (α_ A (A ⊗ A) A).inv ≫
            ((A ◁ μ[A] ≫ μ[A]) ≫ φ) ▷ A ≫ (λ_ A).hom := by
            dsimp only [Δ']
            rw [heval]
            simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
            monoidal
      _ = A ◁ (ρ_ A).inv ≫ A ◁ (A ◁ η_ A A) ≫ A ◁ (α_ A A A).inv ≫ (α_ A (A ⊗ A) A).inv ≫
            ((α_ A A A).inv ≫ μ[A] ▷ A ≫ ε_ A A) ▷ A ≫ (λ_ A).hom := by
            rw [hmul]; simp only [Category.assoc, ← heval]
      _ = (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ η_ A A ≫ μ[A] ▷ (A ⊗ A)) ≫
            (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom := by
            rw [rightUnitor_tensor_inv]
            simp only [comp_whiskerRight, Category.assoc]
            monoidal
      _ = ((ρ_ (A ⊗ A)).inv ≫ μ[A] ▷ (𝟙_ C)) ≫
            (A ◁ η_ A A ≫ (α_ A A A).inv ≫ ε_ A A ▷ A) ≫ (λ_ A).hom := by
            rw [whisker_exchange]; simp only [Category.assoc]
      _ = μ[A] ≫ (ρ_ A).inv ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (λ_ A).hom := by
            rw [← rightUnitor_inv_naturality, ExactPairing.coevaluation_evaluation]
            simp only [Category.assoc]
      _ = μ[A] := by simp
  calc
    (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
      = (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (A ◁ Δ' ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom) := by
          rw [hinner]
    _ = Δ' := exactPairing_left_snake_id Δ'

private lemma mul_comp_exactPairing_comul_left (A : C) [MonObj A] [ExactPairing A A] :
    μ[A] ≫ ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) =
      ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A ≫
        (α_ A A A).hom ≫ A ◁ μ[A] := by
  have hmul : A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := by simp
  calc
    μ[A] ≫ ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A])
      = (λ_ (A ⊗ A)).inv ≫ ((𝟙_ C) ◁ μ[A] ≫ η_ A A ▷ A) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
          rw [← Category.assoc (μ[A]), leftUnitor_inv_naturality]; simp only [Category.assoc]
    _ = (λ_ (A ⊗ A)).inv ≫ η_ A A ▷ (A ⊗ A) ≫ ((A ⊗ A) ◁ μ[A] ≫ (α_ A A A).hom ≫ A ◁ μ[A]) := by
          rw [whisker_exchange]; simp only [Category.assoc]
    _ = (λ_ (A ⊗ A)).inv ≫ η_ A A ▷ (A ⊗ A) ≫ (α_ A A (A ⊗ A)).hom ≫
          A ◁ ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) := by
          rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hmul]
    _ = ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A ≫
          (α_ A A A).hom ≫ A ◁ μ[A] := by
          rw [leftUnitor_tensor_inv]
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          monoidal

private lemma mul_comp_exactPairing_comul_right (A : C) [MonObj A] [ExactPairing A A] :
    μ[A] ≫ ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) =
      A ◁ ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫
        (α_ A A A).inv ≫ μ[A] ▷ A := by
  calc
    μ[A] ≫ ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
      = (ρ_ (A ⊗ A)).inv ≫ (μ[A] ▷ (𝟙_ C) ≫ A ◁ η_ A A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
          rw [← Category.assoc (μ[A]), rightUnitor_inv_naturality]; simp only [Category.assoc]
    _ = (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ A A ≫ (μ[A] ▷ (A ⊗ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
          rw [← whisker_exchange]; simp only [Category.assoc]
    _ = (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ A A ≫ (α_ (A ⊗ A) A A).inv ≫
          (((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ▷ A) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    _ = A ◁ ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫
          (α_ A A A).inv ≫ μ[A] ▷ A := by
          rw [rightUnitor_tensor_inv]
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          monoidal

/-- Reconstruct a comonoid structure on a monoid object $A$ from a self-duality `ExactPairing A A`
whose evaluation factors through multiplication as $\varepsilon_{A,A} = \mu_A \circ \varphi$. -/
@[expose, instance_reducible]
def comonObjOfExactPairingMul {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) : ComonObj A where
  counit := φ
  comul := (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
  counit_comul := by
    rw [exactPairing_comul_left_eq_right φ heval]
    calc
      ((ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ φ ▷ A
        = (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ (μ[A] ≫ φ) ▷ A := by
            simp only [Category.assoc, comp_whiskerRight]
      _ = (ρ_ A).inv ≫ (A ◁ η_ A A ≫ (α_ A A A).inv ≫ ε_ A A ▷ A) := by
            rw [← heval]
      _ = (ρ_ A).inv ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
            rw [ExactPairing.coevaluation_evaluation]
      _ = (λ_ A).inv := by simp
  comul_counit := by
    calc
      ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ A ◁ φ
        = (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ φ) := by
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (λ_ A).inv ≫ (η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A) := by
            rw [← heval]
      _ = (λ_ A).inv ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
            rw [ExactPairing.evaluation_coevaluation]
      _ = (ρ_ A).inv := by simp
  comul_assoc := by
    let ΔL : A ⟶ A ⊗ A := (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
    let ΔR : A ⟶ A ⊗ A := (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A
    have hLR : ΔL = ΔR := exactPairing_comul_left_eq_right φ heval
    change ΔL ≫ A ◁ ΔL = ΔL ≫ ΔL ▷ A ≫ (α_ A A A).hom
    calc
      ΔL ≫ A ◁ ΔL
        = (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ΔR) := by
            nth_rw 2 [hLR]
            simp only [ΔL, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫
            A ◁ (A ◁ ΔR ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
            rw [mul_comp_exactPairing_comul_right]
      _ = (λ_ A).inv ≫ (η_ A A ▷ A ≫ (A ⊗ A) ◁ ΔR) ≫
            (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (μ[A] ▷ A) := by
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              associator_naturality_right_assoc]
      _ = ((λ_ A).inv ≫ (𝟙_ C) ◁ ΔR) ≫ η_ A A ▷ (A ⊗ A) ≫
            (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (μ[A] ▷ A) := by
            rw [← whisker_exchange]; simp only [Category.assoc]
      _ = ΔR ≫ (λ_ (A ⊗ A)).inv ≫ η_ A A ▷ (A ⊗ A) ≫
            (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ (μ[A] ▷ A) := by
            rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]
      _ = ΔL ≫ ΔL ▷ A ≫ (α_ A A A).hom := by
            rw [← hLR, leftUnitor_tensor_inv]
            simp only [ΔL, comp_whiskerRight, Category.assoc]
            monoidal

section ConverseSelfDual

/-- The counit of `comonObjOfExactPairingMul φ heval` is `φ`. -/
lemma comonObjOfExactPairingMul_counit {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) :
    (comonObjOfExactPairingMul φ heval).counit = φ :=
  rfl

/-- The comultiplication of `comonObjOfExactPairingMul φ heval` is
$(\lambda_A)^{-1} \circ (\eta_{A,A} \triangleright A) \circ \alpha_{A,A,A} \circ
(A \triangleleft \mu_A)$. -/
lemma comonObjOfExactPairingMul_comul {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) :
    (comonObjOfExactPairingMul φ heval).comul =
      (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] :=
  rfl

/-- Composing the monoid unit $\eta_A$ with the reconstructed comultiplication of
`comonObjOfExactPairingMul φ heval` recovers the coevaluation $\eta_{A,A}$. -/
theorem one_comp_comonObjOfExactPairingMul_comul {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) :
    η[A] ≫ (comonObjOfExactPairingMul φ heval).comul = η_ A A := by
  rw [comonObjOfExactPairingMul_comul]
  calc
    η[A] ≫ (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
      = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C) ◁ η[A] ≫ η_ A A ▷ A) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
          rw [leftUnitor_inv_naturality_assoc]; simp only [Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (η_ A A ▷ (𝟙_ C) ≫ (A ⊗ A) ◁ η[A]) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
          rw [← whisker_exchange]
    _ = η_ A A ≫ A ◁ ((ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A])) := by
          monoidal
    _ = η_ A A := by
          rw [MonObj.mul_one]; simp

/-- Equipping a monoid object $A$ with `comonObjOfExactPairingMul φ heval` yields a Frobenius
monoid object. -/
theorem isFrobeniusMonObj_of_exactPairing_mul {A : C} [MonObj A] [ExactPairing A A]
    (φ : A ⟶ 𝟙_ C) (heval : ε_ A A = μ[A] ≫ φ) :
    @IsFrobeniusMonObj C _ _ A _ (comonObjOfExactPairingMul φ heval) := by
  refine @IsFrobeniusMonObj.mk C _ _ A _ (comonObjOfExactPairingMul φ heval) ?_
  change
    ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      A ◁ ((λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  rw [← mul_comp_exactPairing_comul_left, exactPairing_comul_left_eq_right φ heval,
    mul_comp_exactPairing_comul_right]

end ConverseSelfDual

end Monoidal

/-! ### Frobenius bimonoid objects in braided monoidal categories -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Any Frobenius bimonoid object $A$ in a braided monoidal category is canonically isomorphic to
the monoidal unit $\mathbf{1}_C$ via $\eta_A : \mathbf{1}_C \to A$ and
$\varepsilon_A : A \to \mathbf{1}_C$. -/
@[expose, simps]
def frobeniusBimonUnitIso (A : C) [BimonObj A] [IsFrobeniusMonObj A] : 𝟙_ C ≅ A where
  hom := η[A]
  inv := ε[A]
  hom_inv_id := BimonObj.one_counit A
  inv_hom_id := by
    have hcomul : Δ[A] = (ρ_ A).inv ≫ A ◁ η[A] := by
      calc
        Δ[A] = (ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A]) ≫ Δ[A] := by
          rw [MonObj.mul_one, Iso.inv_hom_id_assoc]
        _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ FrobeniusMonObj.right A := by
          rw [Category.assoc, FrobeniusMonObj.right_eq_mul_comp_comul]
        _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
          simp only [FrobeniusMonObj.right_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = (ρ_ A).inv ≫ A ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])) ≫
              (α_ A A A).inv ≫ μ[A] ▷ A := by
          rw [Bimon.one_comul]
        _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ η[A] ≫ μ[A] ▷ A) := by
          rw [tensorHom_def, rightUnitor_tensor_inv]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
        _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ ((ρ_ (A ⊗ A)).inv ≫ μ[A] ▷ (𝟙_ C)) ≫ A ◁ η[A] := by
          rw [whisker_exchange]; simp only [Category.assoc]
        _ = ((ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A])) ≫ (ρ_ A).inv ≫ A ◁ η[A] := by
          rw [← rightUnitor_inv_naturality]; simp only [Category.assoc]
        _ = (ρ_ A).inv ≫ A ◁ η[A] := by
          rw [MonObj.mul_one, Iso.inv_hom_id, Category.id_comp]
    calc
      ε[A] ≫ η[A]
        = (ρ_ A).inv ≫ (ε[A] ▷ (𝟙_ C) ≫ (𝟙_ C) ◁ η[A]) ≫ (λ_ A).hom := by
            monoidal
      _ = ((ρ_ A).inv ≫ A ◁ η[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom := by
            rw [← whisker_exchange]; simp only [Category.assoc]
      _ = (Δ[A] ≫ ε[A] ▷ A) ≫ (λ_ A).hom := by
            rw [← hcomul, Category.assoc]
      _ = 𝟙 A := by
            rw [ComonObj.counit_comul, Iso.inv_hom_id]

/-- For a Frobenius bimonoid object $A$ in a braided monoidal category, the unit morphism
$\eta_A : \mathbf{1}_C \to A$ is an isomorphism. -/
theorem isIso_one_of_bimonObj_isFrobeniusMonObj (A : C) [BimonObj A] [IsFrobeniusMonObj A] :
    IsIso η[A] :=
  (frobeniusBimonUnitIso A).isIso_hom

/-- For a Frobenius bimonoid object $A$ in a braided monoidal category, the counit morphism
$\varepsilon_A : A \to \mathbf{1}_C$ is an isomorphism. -/
theorem isIso_counit_of_bimonObj_isFrobeniusMonObj (A : C) [BimonObj A] [IsFrobeniusMonObj A] :
    IsIso ε[A] :=
  (frobeniusBimonUnitIso A).isIso_inv

end Braided

end PaperLib.CategoryTheory

/-! ### Module-category bridge and nontrivial separation witnesses -/

namespace PaperLib.ModuleCat

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory PaperLib.CategoryTheory
open scoped MonObj ComonObj TensorProduct

/-- Canonical `MonObj` structure on `ModuleCat.of R A` induced by an $R$-algebra structure on $A$
via `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj`. -/
noncomputable abbrev monObjOfAlgebra {R : Type u} [CommRing R] (A : Type u)
    [Ring A] [Algebra R A] : MonObj (_root_.ModuleCat.of R A) :=
  _root_.ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)

/-- Canonical `ComonObj` structure on `ModuleCat.of R A` induced by an $R$-coalgebra structure on
$A$ via `CoalgCat.of R A`. -/
noncomputable abbrev comonObjOfCoalgebra {R : Type u} [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] [Coalgebra R A] : ComonObj (_root_.ModuleCat.of R A) :=
  (fun X : CoalgCat R ↦ (inferInstance : ComonObj (_root_.ModuleCat.of R X))) (CoalgCat.of R A)

attribute [local instance] monObjOfAlgebra comonObjOfCoalgebra

/-- For a commutative ring $R$ and an $R$-algebra and $R$-coalgebra $A$, `ModuleCat.of R A` is a
Frobenius monoid object in `ModuleCat R` if and only if $A$ satisfies
`Coalgebra.IsFrobenius R A`. -/
theorem isFrobeniusMonObj_iff_coalgebraIsFrobenius {R : Type u} [CommRing R]
    (A : Type u) [Ring A] [Algebra R A] [Coalgebra R A] :
    IsFrobeniusMonObj (_root_.ModuleCat.of R A) ↔ Coalgebra.IsFrobenius R A := by
  rw [isFrobeniusMonObj_iff, _root_.ModuleCat.hom_ext_iff]
  have hL :
      (FrobeniusMonObj.left (_root_.ModuleCat.of R A)).hom = Coalgebra.IsFrobenius.left R A :=
    TensorProduct.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl
  have hR :
      (FrobeniusMonObj.right (_root_.ModuleCat.of R A)).hom = Coalgebra.IsFrobenius.right R A :=
    TensorProduct.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl
  rw [hL, hR]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.left_eq_right⟩

end PaperLib.ModuleCat

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open MonoidalCategory
open scoped MonObj ComonObj TensorProduct

section ModuleCatBridge

attribute [local instance] PaperLib.ModuleCat.monObjOfAlgebra PaperLib.ModuleCat.comonObjOfCoalgebra

/-- Explicit comultiplication formula
$\Delta(a, b) = (a, 0) \otimes (1, 0) + (0, b) \otimes (0, 1)$ for the product
$\mathbb{Q}$-coalgebra $\mathbb{Q} \times \mathbb{Q}$. -/
lemma ratProd_comul_apply (a b : ℚ) :
    Coalgebra.comul (R := ℚ) (a, b) =
      (a, (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), b) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by
  have ha : ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (a, (0 : ℚ)) = (a, (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by
    calc
      ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (a, (0 : ℚ))
        = ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] (a • ((1 : ℚ), (0 : ℚ))) := by simp
      _ = (a • ((1 : ℚ), (0 : ℚ))) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) :=
          (TensorProduct.smul_tmul a ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (0 : ℚ))).symm
      _ = (a, (0 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by simp
  have hb : ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), b) = ((0 : ℚ), b) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by
    calc
      ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), b)
        = ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℚ] (b • ((0 : ℚ), (1 : ℚ))) := by simp
      _ = (b • ((0 : ℚ), (1 : ℚ))) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) :=
          (TensorProduct.smul_tmul b ((0 : ℚ), (1 : ℚ)) ((0 : ℚ), (1 : ℚ))).symm
      _ = ((0 : ℚ), b) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by simp
  simp [Prod.comul_apply, ha, hb]

/-- Positive separation witness: the rank-$2$ product algebra-coalgebra
$\mathbb{Q} \times \mathbb{Q}$ defines a Frobenius monoid object in
$\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem isFrobeniusMonObj_ratProd : IsFrobeniusMonObj (_root_.ModuleCat.of ℚ (ℚ × ℚ)) := by
  rw [PaperLib.ModuleCat.isFrobeniusMonObj_iff_coalgebraIsFrobenius]
  refine ⟨?_⟩
  ext <;> simp [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, Prod.mk_zero_zero]

/-- The Frobenius monoid object $\mathbb{Q} \times \mathbb{Q}$ in $\mathrm{ModuleCat}\, \mathbb{Q}$
is non-isomorphic to the monoidal unit: its unit morphism
$\eta_{\mathbb{Q} \times \mathbb{Q}} : \mathbb{Q} \to \mathbb{Q} \times \mathbb{Q}$ is not an
isomorphism. -/
theorem not_isIso_one_ratProd : ¬ IsIso η[_root_.ModuleCat.of ℚ (ℚ × ℚ)] := by
  intro hIso
  let q : ℚ := (inv η[_root_.ModuleCat.of ℚ (ℚ × ℚ)]).hom ((1 : ℚ), (0 : ℚ))
  have h := congr($(_root_.ModuleCat.hom_ext_iff.mp
    (IsIso.inv_hom_id η[_root_.ModuleCat.of ℚ (ℚ × ℚ)])) ((1 : ℚ), (0 : ℚ)))
  simp only [_root_.ModuleCat.hom_comp, _root_.ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_apply] at h
  change (q, q) = ((1 : ℚ), (0 : ℚ)) at h
  have h1 : q = 1 := congrArg _root_.Prod.fst h
  have h0 : q = 0 := congrArg _root_.Prod.snd h
  exact one_ne_zero (h1.symm.trans h0)

/-- Existential witness of a nontrivial Frobenius monoid object in $\mathrm{ModuleCat}\, \mathbb{Q}$
whose unit morphism from the monoidal unit is not an isomorphism. -/
theorem exists_nontrivial_isFrobeniusMonObj :
    ∃ (X : _root_.ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ @IsFrobeniusMonObj _ _ _ X instMon instComon ∧
        ¬ IsIso (@MonObj.one _ _ _ X instMon) :=
  ⟨_root_.ModuleCat.of ℚ (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    isFrobeniusMonObj_ratProd, not_isIso_one_ratProd⟩

/-- Negative separation witness: the group algebra $\mathbb{Q}[C_2]$ with its standard group-like
bialgebra structure is not a Frobenius monoid object in $\mathrm{ModuleCat}\, \mathbb{Q}$. -/
theorem not_isFrobeniusMonObj_monoidAlgebra_zmodTwo :
    ¬ IsFrobeniusMonObj (_root_.ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) := by
  rw [PaperLib.ModuleCat.isFrobeniusMonObj_iff_coalgebraIsFrobenius]
  intro hFrob
  have hbij :=
    Bialgebra.algebraOfId_bijective_of_isFrobenius (R := ℚ)
      (A := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨q, hq⟩ := hbij.2 (MonoidAlgebra.single g (1 : ℚ))
  have hcoeff := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff g) hq
  have hg : (1 : Multiplicative (ZMod 2)) ≠ g := by
    intro h1
    have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h1
    exact absurd h01 (by decide)
  simp [Algebra.ofId_apply, hg] at hcoeff

/-- Existential witness of a nontrivial object equipped with both monoid and comonoid structures in
$\mathrm{ModuleCat}\, \mathbb{Q}$ that is not a Frobenius monoid object. -/
theorem exists_nontrivial_not_isFrobeniusMonObj :
    ∃ (X : _root_.ModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ ¬ @IsFrobeniusMonObj _ _ _ X instMon instComon :=
  ⟨_root_.ModuleCat.of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))), inferInstance, inferInstance,
    inferInstance, not_isFrobeniusMonObj_monoidAlgebra_zmodTwo⟩

end ModuleCatBridge

end PaperLib.CategoryTheory
