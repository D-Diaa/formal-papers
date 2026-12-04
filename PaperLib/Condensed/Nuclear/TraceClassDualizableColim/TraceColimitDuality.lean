/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Retract
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Trace-Class Morphisms, Nuclear Objects, Sequential Colimits, and Fréchet–Smith Duality

Categorical theory of Clausen–Scholze trace-class morphisms, nuclear objects, sequential
trace-class colimit closure, and nuclear Fréchet–Smith duality reflexivity in a closed symmetric
monoidal category `C`, proved under standard Lean axioms.

## Main definitions

* `dualObj`, `dualMap`, `dualFunctor`: internal dual `M^\vee = \underline{\mathrm{Hom}}(M, 1)`.
* `traceEvalMap`, `traceClassEval`, `IsTraceClassMorphism`: canonical evaluation comparison
  `M^\vee \otimes N \to \underline{\mathrm{Hom}}(M, N)` and trace-class morphisms.
* `IsTraceClassNuclear`, `IsStrongNuclearObj`, `IsTraceClassSeqSystem`, `IsSeqCompactGenerator`:
  nuclearity relative to compact generators and sequential trace-class systems.
* `bidualEval`, `NuclearFrechetSmithDualPair`: canonical bidual evaluation and dual pairs.

## Main results

* Ideal, tensor, dualizable, and preadditive closure of `IsTraceClassMorphism`.
* `condensedNuclear_compactEval_colimitClosed`: closure of nuclear objects under sequential
  trace-class colimits, retracts, dualizable tensors, countable products, biproducts, and
  extensions.
* `nuclearFrechetSmith_dualReflexive_iso`: canonical reflexivity `F \cong (F^\vee)^\vee` and
  `S \cong (S^\vee)^\vee` for any `NuclearFrechetSmithDualPair`.
* Positive (`Fin 2 → K`) and negative (`ℕ →₀ K`) sharpness witnesses in `ModuleCat.{u} K`.

## References

* P. Scholze, *Lectures on Condensed Mathematics* (2019), Appendix to Lecture 7.
* P. Scholze, *Lectures on Analytic Geometry* (2026), arXiv:2605.03655, §10.
-/

public section

namespace PaperLib.Condensed.NuclearPyknoticSixFunc

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory
  CategoryTheory.MonoidalClosed Opposite

universe u v w

/-! ### Section 1: Internal Dual, Evaluation Comparison, and Trace-Class Morphisms -/

section InternalDualBasic

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MonoidalClosed C]

/-- The internal dual `M^\vee = \underline{\mathrm{Hom}}(M, \mathbf{1})` of an object `M`. -/
abbrev dualObj (M : C) : C := (ihom M).obj (𝟙_ C)

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def (M : C) : dualObj M = (ihom M).obj (𝟙_ C) := rfl

/-- The contravariant action of internal duality on morphisms. -/
def dualMap {M N : C} (f : M ⟶ N) : dualObj N ⟶ dualObj M := (MonoidalClosed.pre f).app (𝟙_ C)

/-- Definitional unfolding of `dualMap`. -/
theorem dualMap_def {M N : C} (f : M ⟶ N) :
    dualMap f = (MonoidalClosed.pre f).app (𝟙_ C) := by rfl

/-- Internal duality preserves identity morphisms. -/
@[simp] theorem dualMap_id (M : C) : dualMap (𝟙 M) = 𝟙 (dualObj M) := by simp [dualMap_def]

/-- Internal duality reverses composition of morphisms. -/
@[simp] theorem dualMap_comp {L M N : C} (f : L ⟶ M) (g : M ⟶ N) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by simp [dualMap_def]

end InternalDualBasic

/-- The contravariant internal dual functor `Cᵒᵖ ⥤ C`. -/
@[expose]
def dualFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [MonoidalClosed C] :
    Cᵒᵖ ⥤ C where
  obj M := dualObj M.unop
  map f := dualMap f.unop
  map_id M := dualMap_id M.unop
  map_comp f g := dualMap_comp g.unop f.unop

section InternalDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MonoidalClosed C]

/-- Object action of `dualFunctor`. -/
@[simp] theorem dualFunctor_obj (M : Cᵒᵖ) : (dualFunctor C).obj M = dualObj M.unop := rfl

/-- Morphism action of `dualFunctor`. -/
@[simp] theorem dualFunctor_map {M N : Cᵒᵖ} (f : M ⟶ N) :
    (dualFunctor C).map f = dualMap f.unop := rfl

private theorem uncurry_comp_pre {A B Y X : C} (f : B ⟶ A) (g : Y ⟶ (ihom A).obj X) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre f).app X) =
      (f ▷ Y) ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, MonoidalClosed.uncurry_eq]

private theorem whiskerLeft_dualMap_comp_ev {M' M : C} (k : M' ⟶ M) :
    (M' ◁ dualMap k) ≫ (ihom.ev M').app (𝟙_ C) =
      (k ▷ dualObj M) ≫ (ihom.ev M).app (𝟙_ C) := by simp [dualMap_def]

/-- The canonical Clausen–Scholze evaluation comparison morphism
`M^\vee ⊗ N ⟶ \underline{\mathrm{Hom}}(M, N)`. -/
def traceEvalMap (M N : C) : dualObj M ⊗ N ⟶ (ihom M).obj N :=
  MonoidalClosed.curry <|
    (α_ M (dualObj M) N).inv ≫ ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom

/-- Definitional unfolding of `traceEvalMap`. -/
theorem traceEvalMap_def (M N : C) :
    traceEvalMap M N = MonoidalClosed.curry
      ((α_ M (dualObj M) N).inv ≫ ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom) := by rfl

/-- Uncurried formula for `traceEvalMap`. -/
@[simp] theorem uncurry_traceEvalMap (M N : C) :
    MonoidalClosed.uncurry (traceEvalMap M N) =
      (α_ M (dualObj M) N).inv ≫ ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom := by
  simp [traceEvalMap_def]

/-- Naturality of `traceEvalMap M N` in the second argument `N`. -/
theorem traceEvalMap_natural_right (M : C) {N N' : C} (h : N ⟶ N') :
    (dualObj M ◁ h) ≫ traceEvalMap M N' = traceEvalMap M N ≫ (ihom M).map h := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [uncurry_traceEvalMap, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]; simp

/-- Naturality of `traceEvalMap M N` in the first argument `M`. -/
theorem traceEvalMap_natural_left {M' M : C} (k : M' ⟶ M) (N : C) :
    (dualMap k ▷ N) ≫ traceEvalMap M' N =
      traceEvalMap M N ≫ (MonoidalClosed.pre k).app N := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_comp_pre]
  simp only [uncurry_traceEvalMap]
  rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerLeft_dualMap_comp_ev]

/-- The natural transformation `tensorLeft (dualObj M) ⟶ ihom M` given by `traceEvalMap M`. -/
@[expose]
def traceEvalNatTrans (M : C) : tensorLeft (dualObj M) ⟶ ihom M where
  app N := traceEvalMap M N
  naturality _ _ h := traceEvalMap_natural_right M h

/-- Component formula for `traceEvalNatTrans`. -/
@[simp] theorem traceEvalNatTrans_app (M N : C) :
    (traceEvalNatTrans M).app N = traceEvalMap M N := rfl

/-- Evaluation of a global section `g : \mathbf{1} ⟶ M^\vee ⊗ N` to a morphism `M ⟶ N`. -/
def traceClassEval {M N : C} (g : 𝟙_ C ⟶ dualObj M ⊗ N) : M ⟶ N :=
  (ρ_ M).inv ≫ (M ◁ g) ≫ (α_ M (dualObj M) N).inv ≫
    ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom

/-- Definitional unfolding of `traceClassEval`. -/
theorem traceClassEval_def {M N : C} (g : 𝟙_ C ⟶ dualObj M ⊗ N) :
    traceClassEval g = (ρ_ M).inv ≫ (M ◁ g) ≫ (α_ M (dualObj M) N).inv ≫
      ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom := by rfl

/-- Expressing `traceClassEval g` via uncurrying `g ≫ traceEvalMap M N`. -/
theorem traceClassEval_eq_uncurry {M N : C} (g : 𝟙_ C ⟶ dualObj M ⊗ N) :
    traceClassEval g = (ρ_ M).inv ≫ MonoidalClosed.uncurry (g ≫ traceEvalMap M N) := by
  rw [traceClassEval_def, MonoidalClosed.uncurry_natural_left, uncurry_traceEvalMap]

/-- Equivalence between `traceClassEval g = f` and curried factorization through
`traceEvalMap M N`. -/
theorem traceClassEval_eq_iff_curry {M N : C} (g : 𝟙_ C ⟶ dualObj M ⊗ N) (f : M ⟶ N) :
    traceClassEval g = f ↔ g ≫ traceEvalMap M N = MonoidalClosed.curry ((ρ_ M).hom ≫ f) := by
  rw [traceClassEval_eq_uncurry]
  refine ⟨fun h => MonoidalClosed.uncurry_injective ?_, fun h => by rw [h]; simp⟩
  rw [MonoidalClosed.uncurry_curry, ← h]; simp

/-- A morphism `f : M ⟶ N` is trace-class if it arises as `traceClassEval g` for some
global section `g : \mathbf{1} ⟶ M^\vee ⊗ N`. -/
def IsTraceClassMorphism {M N : C} (f : M ⟶ N) : Prop :=
  ∃ g : 𝟙_ C ⟶ dualObj M ⊗ N, traceClassEval g = f

/-- Definitional unfolding of `IsTraceClassMorphism`. -/
theorem isTraceClassMorphism_def {M N : C} (f : M ⟶ N) :
    IsTraceClassMorphism f = ∃ g : 𝟙_ C ⟶ dualObj M ⊗ N, traceClassEval g = f := by rfl

/-- Characterization of `IsTraceClassMorphism` via global sections. -/
theorem isTraceClassMorphism_iff {M N : C} (f : M ⟶ N) :
    IsTraceClassMorphism f ↔ ∃ g : 𝟙_ C ⟶ dualObj M ⊗ N, traceClassEval g = f := by rfl

/-- Curried characterization of `IsTraceClassMorphism`. -/
theorem isTraceClassMorphism_iff_curry {M N : C} (f : M ⟶ N) :
    IsTraceClassMorphism f ↔
      ∃ g : 𝟙_ C ⟶ dualObj M ⊗ N,
        g ≫ traceEvalMap M N = MonoidalClosed.curry ((ρ_ M).hom ≫ f) := by
  simp only [isTraceClassMorphism_iff, traceClassEval_eq_iff_curry]

/-- Trace-class morphisms are closed under post-composition. -/
theorem IsTraceClassMorphism.comp_left {M N P : C} {f : M ⟶ N}
    (hf : IsTraceClassMorphism f) (h : N ⟶ P) : IsTraceClassMorphism (f ≫ h) := by
  rw [isTraceClassMorphism_iff_curry] at hf ⊢
  rcases hf with ⟨g, hg⟩
  refine ⟨g ≫ (dualObj M ◁ h), MonoidalClosed.uncurry_injective ?_⟩
  rw [Category.assoc, traceEvalMap_natural_right, ← Category.assoc, hg,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, Category.assoc]

/-- Trace-class morphisms are closed under pre-composition. -/
theorem IsTraceClassMorphism.comp_right {L M N : C} (k : L ⟶ M) {f : M ⟶ N}
    (hf : IsTraceClassMorphism f) : IsTraceClassMorphism (k ≫ f) := by
  rw [isTraceClassMorphism_iff_curry] at hf ⊢
  rcases hf with ⟨g, hg⟩
  refine ⟨g ≫ (dualMap k ▷ N), MonoidalClosed.uncurry_injective ?_⟩
  rw [Category.assoc, traceEvalMap_natural_left, ← Category.assoc, hg,
    uncurry_comp_pre, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    rightUnitor_naturality_assoc]

/-- The identity morphism on the monoidal unit `\mathbf{1}` is trace-class. -/
theorem isTraceClassMorphism_id_unit : IsTraceClassMorphism (𝟙 (𝟙_ C)) := by
  rw [isTraceClassMorphism_iff_curry]
  refine ⟨(ρ_ (𝟙_ C)).inv ≫ (MonoidalClosed.curry (λ_ (𝟙_ C)).hom ▷ 𝟙_ C),
    MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left, uncurry_traceEvalMap, MonoidalClosed.uncurry_curry]
  simp only [Category.comp_id, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  have hev : (𝟙_ C ◁ MonoidalClosed.curry (λ_ (𝟙_ C)).hom) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) =
      (λ_ (𝟙_ C)).hom := by
    simpa [MonoidalClosed.uncurry_eq] using MonoidalClosed.uncurry_curry (λ_ (𝟙_ C)).hom
  rw [hev]; monoidal

end InternalDual

/-! ### Section 2: Monoidal Tensor Closure of Trace-Class Morphisms -/

section TensorClosure

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

private theorem tensor_rightUnitor_inv_compat (A₁ A₂ : C) :
    (ρ_ (A₁ ⊗ A₂)).inv ≫ ((A₁ ⊗ A₂) ◁ (λ_ (𝟙_ C)).inv) =
      ((ρ_ A₁).inv ⊗ₘ (ρ_ A₂).inv) ≫ tensorδ A₁ A₂ (𝟙_ C) (𝟙_ C) := by
  have h1 : (ρ_ (A₁ ⊗ A₂)).inv ≫ ((A₁ ⊗ A₂) ◁ (λ_ (𝟙_ C)).inv) ≫
      tensorμ A₁ A₂ (𝟙_ C) (𝟙_ C) ≫ ((ρ_ A₁).hom ⊗ₘ (ρ_ A₂).hom) = 𝟙 (A₁ ⊗ A₂) := by
    rw [← tensor_right_unitality A₁ A₂, Iso.inv_hom_id]
  simpa [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorμ_tensorδ_assoc] using
    congrArg (· ≫ ((ρ_ A₁).inv ⊗ₘ (ρ_ A₂).inv) ≫ tensorδ A₁ A₂ (𝟙_ C) (𝟙_ C)) h1

private theorem tensor_leftUnitor_hom_compat (C₁ C₂ : C) :
    tensorδ (𝟙_ C) (𝟙_ C) C₁ C₂ ≫ ((λ_ (𝟙_ C)).hom ▷ (C₁ ⊗ C₂)) ≫ (λ_ (C₁ ⊗ C₂)).hom =
      (λ_ C₁).hom ⊗ₘ (λ_ C₂).hom := by
  rw [tensor_left_unitality C₁ C₂]
  simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    tensorδ_tensorμ_assoc]

private theorem tensor_associator_inv_compat (A₁ B₁ C₁ A₂ B₂ C₂ : C) :
    tensorδ A₁ A₂ (B₁ ⊗ C₁) (B₂ ⊗ C₂) ≫ ((A₁ ⊗ A₂) ◁ tensorμ B₁ C₁ B₂ C₂) ≫
      (α_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) (C₁ ⊗ C₂)).inv ≫ (tensorμ A₁ A₂ B₁ B₂ ▷ (C₁ ⊗ C₂)) =
      ((α_ A₁ B₁ C₁).inv ⊗ₘ (α_ A₂ B₂ C₂).inv) ≫ tensorδ (A₁ ⊗ B₁) (A₂ ⊗ B₂) C₁ C₂ := by
  have ha' : (α_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) (C₁ ⊗ C₂)).inv ≫ (tensorμ A₁ A₂ B₁ B₂ ▷ (C₁ ⊗ C₂)) ≫
      tensorμ (A₁ ⊗ B₁) (A₂ ⊗ B₂) C₁ C₂ ≫ ((α_ A₁ B₁ C₁).hom ⊗ₘ (α_ A₂ B₂ C₂).hom) =
      ((A₁ ⊗ A₂) ◁ tensorμ B₁ B₂ C₁ C₂) ≫ tensorμ A₁ A₂ (B₁ ⊗ C₁) (B₂ ⊗ C₂) := by
    rw [Iso.inv_comp_eq, ← tensor_associativity A₁ A₂ B₁ B₂ C₁ C₂]
  have hsymm : tensorμ B₁ C₁ B₂ C₂ = tensorδ B₁ B₂ C₁ C₂ := by
    simp only [tensorμ, tensorδ, braiding_swap_eq_inv_braiding]
  rw [hsymm]
  have h := congrArg
    (fun m => tensorδ A₁ A₂ (B₁ ⊗ C₁) (B₂ ⊗ C₂) ≫ ((A₁ ⊗ A₂) ◁ tensorδ B₁ B₂ C₁ C₂) ≫ m ≫
      ((α_ A₁ B₁ C₁).inv ⊗ₘ (α_ A₂ B₂ C₂).inv) ≫ tensorδ (A₁ ⊗ B₁) (A₂ ⊗ B₂) C₁ C₂) ha'
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, tensorHom_id,
    id_whiskerRight, Category.id_comp, tensorμ_tensorδ, Category.comp_id] at h
  rw [← whiskerLeft_comp_assoc, tensorδ_tensorμ, whiskerLeft_id, Category.id_comp,
    tensorδ_tensorμ_assoc] at h
  exact h

variable [MonoidalClosed C]

/-- Canonical comparison morphism `M₁^\vee ⊗ M₂^\vee ⟶ (M₁ ⊗ M₂)^\vee`. -/
def dualTensorHom (M₁ M₂ : C) : dualObj M₁ ⊗ dualObj M₂ ⟶ dualObj (M₁ ⊗ M₂) :=
  MonoidalClosed.curry <| tensorμ M₁ M₂ (dualObj M₁) (dualObj M₂) ≫
    (((ihom.ev M₁).app (𝟙_ C)) ⊗ₘ ((ihom.ev M₂).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom

/-- Uncurried characterization of `dualTensorHom`. -/
theorem uncurry_dualTensorHom (M₁ M₂ : C) :
    MonoidalClosed.uncurry (dualTensorHom M₁ M₂) =
      tensorμ M₁ M₂ (dualObj M₁) (dualObj M₂) ≫
        (((ihom.ev M₁).app (𝟙_ C)) ⊗ₘ ((ihom.ev M₂).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom := by
  simp [dualTensorHom]

private theorem traceClassEval_tensor_compat (M₁ N₁ M₂ N₂ : C)
    (g₁ : 𝟙_ C ⟶ dualObj M₁ ⊗ N₁) (g₂ : 𝟙_ C ⟶ dualObj M₂ ⊗ N₂) :
    traceClassEval ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ g₂) ≫
        tensorμ (dualObj M₁) N₁ (dualObj M₂) N₂ ≫ (dualTensorHom M₁ M₂ ▷ (N₁ ⊗ N₂))) =
      traceClassEval g₁ ⊗ₘ traceClassEval g₂ := by
  let e₁ : M₁ ⊗ dualObj M₁ ⟶ 𝟙_ C := (ihom.ev M₁).app (𝟙_ C)
  let e₂ : M₂ ⊗ dualObj M₂ ⟶ 𝟙_ C := (ihom.ev M₂).app (𝟙_ C)
  rw [traceClassEval_def, traceClassEval_def, traceClassEval_def]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  have hev : ((M₁ ⊗ M₂) ◁ dualTensorHom M₁ M₂) ≫ (ihom.ev (M₁ ⊗ M₂)).app (𝟙_ C) =
      tensorμ M₁ M₂ (dualObj M₁) (dualObj M₂) ≫ (e₁ ⊗ₘ e₂) ≫ (λ_ (𝟙_ C)).hom := by
    simpa [MonoidalClosed.uncurry_eq, e₁, e₂] using uncurry_dualTensorHom M₁ M₂
  rw [hev]
  simp only [comp_whiskerRight, Category.assoc]
  have hstep2 : tensorδ M₁ M₂ (𝟙_ C) (𝟙_ C) ≫ ((M₁ ⊗ M₂) ◁ (g₁ ⊗ₘ g₂)) =
      ((M₁ ◁ g₁) ⊗ₘ (M₂ ◁ g₂)) ≫ tensorδ M₁ M₂ (dualObj M₁ ⊗ N₁) (dualObj M₂ ⊗ N₂) := by
    simpa [Category.assoc, tensorμ_tensorδ, tensorδ_tensorμ_assoc] using congrArg
      (fun m => tensorδ M₁ M₂ (𝟙_ C) (𝟙_ C) ≫ m ≫
        tensorδ M₁ M₂ (dualObj M₁ ⊗ N₁) (dualObj M₂ ⊗ N₂)) (tensorμ_natural_right M₁ M₂ g₁ g₂)
  have hstep4 : tensorδ (M₁ ⊗ dualObj M₁) (M₂ ⊗ dualObj M₂) N₁ N₂ ≫ ((e₁ ⊗ₘ e₂) ▷ (N₁ ⊗ N₂)) =
      ((e₁ ▷ N₁) ⊗ₘ (e₂ ▷ N₂)) ≫ tensorδ (𝟙_ C) (𝟙_ C) N₁ N₂ := by
    simpa [Category.assoc, tensorμ_tensorδ, tensorδ_tensorμ_assoc] using congrArg
      (fun m => tensorδ (M₁ ⊗ dualObj M₁) (M₂ ⊗ dualObj M₂) N₁ N₂ ≫ m ≫
        tensorδ (𝟙_ C) (𝟙_ C) N₁ N₂) (tensorμ_natural_left e₁ e₂ N₁ N₂)
  have hstep3 := congrArg (· ≫ ((e₁ ⊗ₘ e₂) ▷ (N₁ ⊗ N₂)) ≫ ((λ_ (𝟙_ C)).hom ▷ (N₁ ⊗ N₂)) ≫
      (λ_ (N₁ ⊗ N₂)).hom) (tensor_associator_inv_compat M₁ (dualObj M₁) N₁ M₂ (dualObj M₂) N₂)
  simp only [Category.assoc] at hstep3
  rw [← Category.assoc (ρ_ _).inv, tensor_rightUnitor_inv_compat]
  simp only [Category.assoc]
  rw [← Category.assoc (tensorδ M₁ M₂ _ _), hstep2]
  simp only [Category.assoc, hstep3]
  rw [← Category.assoc (tensorδ (M₁ ⊗ dualObj M₁) _ _ _), hstep4]
  simp only [Category.assoc, tensor_leftUnitor_hom_compat, e₁, e₂, tensorHom_comp_tensorHom]

/-- Trace-class morphisms are closed under monoidal tensor product. -/
theorem IsTraceClassMorphism.tensorHom {M₁ N₁ M₂ N₂ : C} {f₁ : M₁ ⟶ N₁} {f₂ : M₂ ⟶ N₂}
    (hf₁ : IsTraceClassMorphism f₁) (hf₂ : IsTraceClassMorphism f₂) :
    IsTraceClassMorphism (f₁ ⊗ₘ f₂) := by
  rcases hf₁ with ⟨g₁, rfl⟩; rcases hf₂ with ⟨g₂, rfl⟩
  exact ⟨_, traceClassEval_tensor_compat M₁ N₁ M₂ N₂ g₁ g₂⟩

end TensorClosure

/-! ### Section 3: Dualizable Objects and Trace Evaluation Isomorphism -/

section Dualizable

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private theorem coeval_eval_whiskerRight (M X : C) [HasLeftDual M] :
    (M ◁ (λ_ X).inv) ≫ (M ◁ (η_ (ᘁM) M ▷ X)) ≫ (M ◁ (α_ (ᘁM) M X).hom) ≫
      (α_ M (ᘁM) (M ⊗ X)).inv ≫ (ε_ (ᘁM) M ▷ (M ⊗ X)) ≫ (λ_ (M ⊗ X)).hom = 𝟙 (M ⊗ X) := by
  calc _ = (M ◁ (λ_ X).inv) ≫ (α_ M (𝟙_ C) X).inv ≫
            (((M ◁ η_ (ᘁM) M) ≫ (α_ M (ᘁM) M).inv ≫ (ε_ (ᘁM) M ▷ M)) ▷ X) ≫
            (α_ (𝟙_ C) M X).hom ≫ (λ_ (M ⊗ X)).hom := by monoidal
    _ = (M ◁ (λ_ X).inv) ≫ (α_ M (𝟙_ C) X).inv ≫
          (((ρ_ M).hom ≫ (λ_ M).inv) ▷ X) ≫ (α_ (𝟙_ C) M X).hom ≫ (λ_ (M ⊗ X)).hom := by
        rw [ExactPairing.coevaluation_evaluation (ᘁM) M]
    _ = 𝟙 (M ⊗ X) := by monoidal

variable [MonoidalClosed C]

/-- Canonical map from a left dual `ᘁM` to the internal dual `dualObj M`. -/
def leftDualToDualObj (M : C) [HasLeftDual M] : (ᘁM) ⟶ dualObj M :=
  MonoidalClosed.curry (ε_ (ᘁM) M)

/-- Uncurried formula for `leftDualToDualObj`. -/
@[simp] theorem uncurry_leftDualToDualObj (M : C) [HasLeftDual M] :
    MonoidalClosed.uncurry (leftDualToDualObj M) = ε_ (ᘁM) M := by simp [leftDualToDualObj]

/-- Canonical isomorphism `ᘁM ≅ dualObj M` for any object with a left dual. -/
def leftDualIsoDualObj (M : C) [HasLeftDual M] : (ᘁM) ≅ dualObj M where
  hom := leftDualToDualObj M
  inv := (λ_ (dualObj M)).inv ≫ (η_ (ᘁM) M ▷ dualObj M) ≫
    (α_ (ᘁM) M (dualObj M)).hom ≫ ((ᘁM) ◁ (ihom.ev M).app (𝟙_ C)) ≫ (ρ_ (ᘁM)).hom
  hom_inv_id := by
    have hev : (M ◁ leftDualToDualObj M) ≫ (ihom.ev M).app (𝟙_ C) = ε_ (ᘁM) M := by
      simpa [MonoidalClosed.uncurry_eq] using uncurry_leftDualToDualObj M
    have htri := congrArg (· ≫ (ρ_ (ᘁM)).hom) (ExactPairing.evaluation_coevaluation (ᘁM) M)
    simp only [Category.assoc] at htri
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hev, htri]; monoidal
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_leftDualToDualObj,
      MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]
    let evM : M ⊗ dualObj M ⟶ 𝟙_ C := (ihom.ev M).app (𝟙_ C)
    have hswap : (M ◁ ((ᘁM) ◁ evM)) ≫ (M ◁ (ρ_ (ᘁM)).hom) ≫ ε_ (ᘁM) M =
        (α_ M (ᘁM) (M ⊗ dualObj M)).inv ≫ (ε_ (ᘁM) M ▷ (M ⊗ dualObj M)) ≫
          (λ_ (M ⊗ dualObj M)).hom ≫ evM := by
      calc _ = (α_ M (ᘁM) (M ⊗ dualObj M)).inv ≫
                (((M ⊗ ᘁM) ◁ evM) ≫ (ε_ (ᘁM) M ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by monoidal
        _ = (α_ M (ᘁM) (M ⊗ dualObj M)).inv ≫
              ((ε_ (ᘁM) M ▷ (M ⊗ dualObj M)) ≫ (𝟙_ C ◁ evM)) ≫ (λ_ (𝟙_ C)).hom := by
            rw [whisker_exchange]
        _ = _ := by simp
    simp only [whiskerLeft_comp, Category.assoc]; rw [hswap]
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (· ≫ evM) (coeval_eval_whiskerRight M (dualObj M))

private def traceEvalInvOfHasLeftDual (M N : C) [HasLeftDual M] :
    (ihom M).obj N ⟶ dualObj M ⊗ N :=
  (λ_ ((ihom M).obj N)).inv ≫ ((η_ (ᘁM) M ≫ (leftDualToDualObj M ▷ M)) ▷ (ihom M).obj N) ≫
    (α_ (dualObj M) M ((ihom M).obj N)).hom ≫ (dualObj M ◁ (ihom.ev M).app N)

/-- If `M` has a left dual, then `traceEvalMap M N` is an isomorphism for every `N`. -/
theorem isIso_traceEvalMap_of_hasLeftDual (M N : C) [HasLeftDual M] :
    IsIso (traceEvalMap M N) := by
  refine ⟨⟨traceEvalInvOfHasLeftDual M N, ?_, ?_⟩⟩
  · have hev : (M ◁ traceEvalMap M N) ≫ (ihom.ev M).app N =
        (α_ M (dualObj M) N).inv ≫ ((ihom.ev M).app (𝟙_ C) ▷ N) ≫ (λ_ N).hom := by
      simpa [MonoidalClosed.uncurry_eq] using uncurry_traceEvalMap M N
    have hinv : ((leftDualIsoDualObj M).inv ≫ leftDualToDualObj M) ▷ N = 𝟙 (dualObj M ⊗ N) := by
      rw [show leftDualToDualObj M = (leftDualIsoDualObj M).hom from rfl,
        Iso.inv_hom_id, id_whiskerRight]
    dsimp [traceEvalInvOfHasLeftDual]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp, hev]
    let evM : M ⊗ dualObj M ⟶ 𝟙_ C := (ihom.ev M).app (𝟙_ C)
    calc _ = (λ_ (dualObj M ⊗ N)).inv ≫ (η_ (ᘁM) M ▷ (dualObj M ⊗ N)) ≫
              (α_ (ᘁM) M (dualObj M ⊗ N)).hom ≫
              ((ᘁM) ◁ ((α_ M (dualObj M) N).inv ≫ (evM ▷ N) ≫ (λ_ N).hom)) ≫
              (leftDualToDualObj M ▷ N) := by
          rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, whisker_exchange]
      _ = ((leftDualIsoDualObj M).inv ≫ leftDualToDualObj M) ▷ N := by
          dsimp [leftDualIsoDualObj, evM]; monoidal
      _ = 𝟙 (dualObj M ⊗ N) := hinv
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_traceEvalMap,
      MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]
    let H : C := (ihom M).obj N
    let evM : M ⊗ dualObj M ⟶ 𝟙_ C := (ihom.ev M).app (𝟙_ C)
    let evN : M ⊗ H ⟶ N := (ihom.ev M).app N
    have hev : (M ◁ leftDualToDualObj M) ≫ evM = ε_ (ᘁM) M := by
      simpa [MonoidalClosed.uncurry_eq, evM] using uncurry_leftDualToDualObj M
    have hswap : (M ◁ (dualObj M ◁ evN)) ≫ (α_ M (dualObj M) N).inv ≫ (evM ▷ N) ≫ (λ_ N).hom =
        (α_ M (dualObj M) (M ⊗ H)).inv ≫ (evM ▷ (M ⊗ H)) ≫ (λ_ (M ⊗ H)).hom ≫ evN := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]; simp
    have hce := congrArg (· ≫ evN) (coeval_eval_whiskerRight M H)
    simp only [Category.assoc, Category.id_comp] at hce
    calc M ◁ traceEvalInvOfHasLeftDual M N ≫ (α_ M (dualObj M) N).inv ≫ (evM ▷ N) ≫ (λ_ N).hom
        = (M ◁ (λ_ H).inv) ≫ (M ◁ (η_ (ᘁM) M ▷ H)) ≫ (M ◁ ((leftDualToDualObj M ▷ M) ▷ H)) ≫
            (M ◁ (α_ (dualObj M) M H).hom) ≫
            ((M ◁ (dualObj M ◁ evN)) ≫ (α_ M (dualObj M) N).inv ≫ (evM ▷ N) ≫ (λ_ N).hom) := by
          dsimp [traceEvalInvOfHasLeftDual, evN, H]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      _ = (M ◁ (λ_ H).inv) ≫ (M ◁ (η_ (ᘁM) M ▷ H)) ≫ (M ◁ (α_ (ᘁM) M H).hom) ≫
            (α_ M (ᘁM) (M ⊗ H)).inv ≫ (((M ◁ leftDualToDualObj M) ≫ evM) ▷ (M ⊗ H)) ≫
            (λ_ (M ⊗ H)).hom ≫ evN := by rw [hswap]; monoidal
      _ = evN := by rw [hev, hce]

/-- Every morphism out of an object with a left dual is trace-class. -/
theorem isTraceClassMorphism_of_hasLeftDual {M N : C} [HasLeftDual M] (f : M ⟶ N) :
    IsTraceClassMorphism f := by
  have : IsIso (traceEvalMap M N) := isIso_traceEvalMap_of_hasLeftDual M N
  rw [isTraceClassMorphism_iff_curry]
  exact ⟨MonoidalClosed.curry ((ρ_ M).hom ≫ f) ≫ inv (traceEvalMap M N), by simp⟩

/-- The identity morphism on an object with a left dual is trace-class. -/
theorem isTraceClassMorphism_id_of_hasLeftDual (M : C) [HasLeftDual M] :
    IsTraceClassMorphism (𝟙 M) := isTraceClassMorphism_of_hasLeftDual (𝟙 M)

/-- When `traceEvalMap M N` is an isomorphism, `traceClassEval` is bijective. -/
theorem traceClassEval_bijective_of_isIso {M N : C} [IsIso (traceEvalMap M N)] :
    Function.Bijective (traceClassEval (M := M) (N := N)) := by
  refine ⟨fun g₁ g₂ h => (cancel_mono (traceEvalMap M N)).mp ?_, fun f =>
    ⟨MonoidalClosed.curry ((ρ_ M).hom ≫ f) ≫ inv (traceEvalMap M N), by
      rw [traceClassEval_eq_iff_curry]; simp⟩⟩
  exact ((traceClassEval_eq_iff_curry g₁ (traceClassEval g₂)).mp h).trans
    ((traceClassEval_eq_iff_curry g₂ (traceClassEval g₂)).mp rfl).symm

end Dualizable

/-! ### Section 4: Additive Closure of Trace-Class Morphisms -/

section PreadditiveTraceClass

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [MonoidalClosed C] [Preadditive C] [MonoidalPreadditive C]

/-- `traceClassEval` preserves the zero morphism. -/
@[simp] theorem traceClassEval_zero (M N : C) :
    traceClassEval (0 : 𝟙_ C ⟶ dualObj M ⊗ N) = 0 := by simp [traceClassEval_def]

/-- `traceClassEval` is additive. -/
@[simp] theorem traceClassEval_add {M N : C} (g₁ g₂ : 𝟙_ C ⟶ dualObj M ⊗ N) :
    traceClassEval (g₁ + g₂) = traceClassEval g₁ + traceClassEval g₂ := by
  simp [traceClassEval_def, Preadditive.comp_add, Preadditive.add_comp]

/-- `traceClassEval` preserves negation. -/
@[simp] theorem traceClassEval_neg {M N : C} (g : 𝟙_ C ⟶ dualObj M ⊗ N) :
    traceClassEval (-g) = -traceClassEval g := by
  rw [traceClassEval_def, traceClassEval_def, show M ◁ (-g) = -(M ◁ g) from (tensorLeft M).map_neg]
  simp

/-- `traceClassEval` preserves subtraction. -/
@[simp] theorem traceClassEval_sub {M N : C} (g₁ g₂ : 𝟙_ C ⟶ dualObj M ⊗ N) :
    traceClassEval (g₁ - g₂) = traceClassEval g₁ - traceClassEval g₂ := by simp [sub_eq_add_neg]

/-- Zero morphisms are trace-class. -/
theorem isTraceClassMorphism_zero (M N : C) : IsTraceClassMorphism (0 : M ⟶ N) :=
  ⟨0, traceClassEval_zero M N⟩

/-- Trace-class morphisms are closed under addition. -/
theorem IsTraceClassMorphism.add {M N : C} {f₁ f₂ : M ⟶ N}
    (hf₁ : IsTraceClassMorphism f₁) (hf₂ : IsTraceClassMorphism f₂) :
    IsTraceClassMorphism (f₁ + f₂) := by
  rcases hf₁ with ⟨g₁, rfl⟩; rcases hf₂ with ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, traceClassEval_add g₁ g₂⟩

/-- Trace-class morphisms are closed under negation. -/
theorem IsTraceClassMorphism.neg {M N : C} {f : M ⟶ N}
    (hf : IsTraceClassMorphism f) : IsTraceClassMorphism (-f) := by
  rcases hf with ⟨g, rfl⟩; exact ⟨-g, traceClassEval_neg g⟩

/-- Trace-class morphisms are closed under subtraction. -/
theorem IsTraceClassMorphism.sub {M N : C} {f₁ f₂ : M ⟶ N}
    (hf₁ : IsTraceClassMorphism f₁) (hf₂ : IsTraceClassMorphism f₂) :
    IsTraceClassMorphism (f₁ - f₂) := by
  rcases hf₁ with ⟨g₁, rfl⟩; rcases hf₂ with ⟨g₂, rfl⟩; exact ⟨g₁ - g₂, traceClassEval_sub g₁ g₂⟩

end PreadditiveTraceClass

/-! ### Section 5: Nuclear Objects and Closure Properties -/

section NuclearObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private theorem whisker_coeval_eval_right (X W : C) [HasLeftDual W] :
    (ρ_ (X ⊗ W)).inv ≫ ((X ⊗ W) ◁ η_ (ᘁW) W) ≫ (α_ (X ⊗ W) (ᘁW) W).inv ≫
      ((α_ X W (ᘁW)).hom ▷ W) ≫ ((X ◁ ε_ (ᘁW) W) ▷ W) ≫ ((ρ_ X).hom ▷ W) = 𝟙 (X ⊗ W) := by
  calc _ = (ρ_ (X ⊗ W)).inv ≫ (α_ X W (𝟙_ C)).hom ≫
            (X ◁ ((W ◁ η_ (ᘁW) W) ≫ (α_ W (ᘁW) W).inv ≫ (ε_ (ᘁW) W ▷ W))) ≫
            (α_ X (𝟙_ C) W).inv ≫ ((ρ_ X).hom ▷ W) := by monoidal
    _ = (ρ_ (X ⊗ W)).inv ≫ (α_ X W (𝟙_ C)).hom ≫
          (X ◁ ((ρ_ W).hom ≫ (λ_ W).inv)) ≫ (α_ X (𝟙_ C) W).inv ≫ ((ρ_ X).hom ▷ W) := by
        rw [ExactPairing.coevaluation_evaluation (ᘁW) W]
    _ = 𝟙 (X ⊗ W) := by monoidal

variable [MonoidalClosed C]

/-- An object `V` is trace-class nuclear relative to a class of compact generators `𝒢` if
every morphism `P ⟶ V` from `P ∈ 𝒢` is trace-class. -/
def IsTraceClassNuclear (𝒢 : ObjectProperty C) (V : C) : Prop :=
  ∀ P, 𝒢 P → ∀ f : P ⟶ V, IsTraceClassMorphism f

/-- Definitional unfolding of `IsTraceClassNuclear`. -/
theorem isTraceClassNuclear_def (𝒢 : ObjectProperty C) (V : C) :
    IsTraceClassNuclear 𝒢 V = ∀ P, 𝒢 P → ∀ f : P ⟶ V, IsTraceClassMorphism f := by rfl

/-- Characterization of `IsTraceClassNuclear`. -/
theorem isTraceClassNuclear_iff (𝒢 : ObjectProperty C) (V : C) :
    IsTraceClassNuclear 𝒢 V ↔ ∀ P, 𝒢 P → ∀ f : P ⟶ V, IsTraceClassMorphism f := by rfl

/-- Antitonicity of `IsTraceClassNuclear` in the generator class `𝒢`. -/
theorem IsTraceClassNuclear.antitone {𝒢₁ 𝒢₂ : ObjectProperty C} {V : C}
    (h : 𝒢₁ ≤ 𝒢₂) (hV : IsTraceClassNuclear 𝒢₂ V) : IsTraceClassNuclear 𝒢₁ V :=
  fun P hP => hV P (h P hP)

/-- An object `V` is strongly nuclear relative to `𝒢` if the evaluation comparison morphism
`traceEvalMap P V : P^\vee ⊗ V ⟶ \underline{\mathrm{Hom}}(P, V)` is an isomorphism for every
`P ∈ 𝒢`. -/
def IsStrongNuclearObj (𝒢 : ObjectProperty C) (V : C) : Prop :=
  ∀ P, 𝒢 P → IsIso (traceEvalMap P V)

/-- Definitional unfolding of `IsStrongNuclearObj`. -/
theorem isStrongNuclearObj_def (𝒢 : ObjectProperty C) (V : C) :
    IsStrongNuclearObj 𝒢 V = ∀ P, 𝒢 P → IsIso (traceEvalMap P V) := by rfl

/-- Characterization of `IsStrongNuclearObj`. -/
theorem isStrongNuclearObj_iff (𝒢 : ObjectProperty C) (V : C) :
    IsStrongNuclearObj 𝒢 V ↔ ∀ P, 𝒢 P → IsIso (traceEvalMap P V) := by rfl

/-- Antitonicity of `IsStrongNuclearObj` in the generator class `𝒢`. -/
theorem IsStrongNuclearObj.antitone {𝒢₁ 𝒢₂ : ObjectProperty C} {V : C}
    (h : 𝒢₁ ≤ 𝒢₂) (hV : IsStrongNuclearObj 𝒢₂ V) : IsStrongNuclearObj 𝒢₁ V :=
  fun P hP => hV P (h P hP)

/-- Every strongly nuclear object is trace-class nuclear. -/
theorem IsStrongNuclearObj.isTraceClassNuclear {𝒢 : ObjectProperty C} {V : C}
    (hV : IsStrongNuclearObj 𝒢 V) : IsTraceClassNuclear 𝒢 V := fun P hP f => by
  have : IsIso (traceEvalMap P V) := hV P hP
  exact (traceClassEval_bijective_of_isIso (M := P) (N := V)).2 f

/-- For a strongly nuclear object, `traceClassEval` is bijective on generators. -/
theorem IsStrongNuclearObj.traceClassEval_bijective {𝒢 : ObjectProperty C} {V : C}
    (hV : IsStrongNuclearObj 𝒢 V) {P : C} (hP : 𝒢 P) :
    Function.Bijective (traceClassEval (M := P) (N := V)) := by
  have : IsIso (traceEvalMap P V) := hV P hP; exact traceClassEval_bijective_of_isIso

/-- Trace-class nuclear objects are closed under retracts. -/
theorem IsTraceClassNuclear.of_retract {𝒢 : ObjectProperty C} {V W : C}
    (hV : IsTraceClassNuclear 𝒢 V) (r : Retract W V) : IsTraceClassNuclear 𝒢 W := fun P hP f => by
  simpa [Category.assoc, r.retract] using (hV P hP (f ≫ r.i)).comp_left r.r

/-- Trace-class nuclear objects are closed under isomorphisms. -/
theorem IsTraceClassNuclear.of_iso {𝒢 : ObjectProperty C} {V W : C}
    (hV : IsTraceClassNuclear 𝒢 V) (e : V ≅ W) : IsTraceClassNuclear 𝒢 W :=
  hV.of_retract e.symm.retract

/-- Bidirectional transport of `IsTraceClassNuclear` along isomorphisms. -/
theorem isTraceClassNuclear_iff_of_iso {𝒢 : ObjectProperty C} {V W : C} (e : V ≅ W) :
    IsTraceClassNuclear 𝒢 V ↔ IsTraceClassNuclear 𝒢 W :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- Strongly nuclear objects are closed under retracts. -/
theorem IsStrongNuclearObj.of_retract {𝒢 : ObjectProperty C} {V W : C}
    (hV : IsStrongNuclearObj 𝒢 V) (r : Retract W V) : IsStrongNuclearObj 𝒢 W := fun P hP => by
  have : IsIso (traceEvalMap P V) := hV P hP
  refine ⟨⟨(ihom P).map r.i ≫ inv (traceEvalMap P V) ≫ (dualObj P ◁ r.r), ?_, ?_⟩⟩
  · rw [← Category.assoc, ← traceEvalMap_natural_right, Category.assoc,
      IsIso.hom_inv_id_assoc, ← whiskerLeft_comp, r.retract, whiskerLeft_id]
  · simp only [Category.assoc, traceEvalMap_natural_right, IsIso.inv_hom_id_assoc,
      ← CategoryTheory.Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]

/-- Strongly nuclear objects are closed under isomorphisms. -/
theorem IsStrongNuclearObj.of_iso {𝒢 : ObjectProperty C} {V W : C}
    (hV : IsStrongNuclearObj 𝒢 V) (e : V ≅ W) : IsStrongNuclearObj 𝒢 W :=
  hV.of_retract e.symm.retract

/-- Bidirectional transport of `IsStrongNuclearObj` along isomorphisms. -/
theorem isStrongNuclearObj_iff_of_iso {𝒢 : ObjectProperty C} {V W : C} (e : V ≅ W) :
    IsStrongNuclearObj 𝒢 V ↔ IsStrongNuclearObj 𝒢 W :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- A sequential diagram `F : ℕ ⥤ C` is a trace-class sequential system if every step
transition morphism `F.map (homOfLE (Nat.le_succ n))` is trace-class. -/
def IsTraceClassSeqSystem (F : ℕ ⥤ C) : Prop :=
  ∀ n : ℕ, IsTraceClassMorphism (F.map (homOfLE (Nat.le_succ n)))

/-- Characterization of `IsTraceClassSeqSystem`. -/
theorem isTraceClassSeqSystem_iff (F : ℕ ⥤ C) :
    IsTraceClassSeqSystem F ↔
      ∀ n : ℕ, IsTraceClassMorphism (F.map (homOfLE (Nat.le_succ n))) := by rfl

/-- An object `P` is sequentially compact for a cocone `c` over `F : ℕ ⥤ C` if every
morphism `P ⟶ c.pt` factors through some stage `c.ι.app n`. -/
def IsSeqCompactGenerator (P : C) (F : ℕ ⥤ C) (c : Cocone F) : Prop :=
  ∀ f : P ⟶ c.pt, ∃ (n : ℕ) (g : P ⟶ F.obj n), g ≫ c.ι.app n = f

omit [MonoidalCategory C] [MonoidalClosed C] in
/-- Characterization of `IsSeqCompactGenerator`. -/
theorem isSeqCompactGenerator_iff (P : C) (F : ℕ ⥤ C) (c : Cocone F) :
    IsSeqCompactGenerator P F c ↔
      ∀ f : P ⟶ c.pt, ∃ (n : ℕ) (g : P ⟶ F.obj n), g ≫ c.ι.app n = f := by rfl

/-- Sequential colimit closure: the colimit of a trace-class sequential system is trace-class
nuclear relative to sequentially compact generators. -/
theorem isTraceClassNuclear_of_seqColimit {𝒢 : ObjectProperty C} {F : ℕ ⥤ C}
    (hF : IsTraceClassSeqSystem F) (c : Cocone F)
    (hcomp : ∀ P, 𝒢 P → IsSeqCompactGenerator P F c) : IsTraceClassNuclear 𝒢 c.pt := by
  intro P hP f; rcases hcomp P hP f with ⟨n, g, rfl⟩
  rw [← c.w (homOfLE (Nat.le_succ n)), ← Category.assoc]
  exact ((hF n).comp_right g).comp_left (c.ι.app (n + 1))

/-- Pointwise monoidal tensor product of two sequential diagrams `ℕ ⥤ C`. -/
@[expose]
def seqTensorDiagram (F G : ℕ ⥤ C) : ℕ ⥤ C where
  obj n := F.obj n ⊗ G.obj n
  map h := F.map h ⊗ₘ G.map h
  map_id n := by simp
  map_comp h₁ h₂ := by simp [tensorHom_comp_tensorHom]

/-- The tensor product of two trace-class sequential systems is a trace-class sequential
system. -/
theorem IsTraceClassSeqSystem.tensor [SymmetricCategory C] {F G : ℕ ⥤ C}
    (hF : IsTraceClassSeqSystem F) (hG : IsTraceClassSeqSystem G) :
    IsTraceClassSeqSystem (seqTensorDiagram F G) := fun n => (hF n).tensorHom (hG n)

/-- Canonical comparison morphism `(ihom P).obj V ⊗ W ⟶ (ihom P).obj (V ⊗ W)`. -/
def ihomTensorMap (P V W : C) : (ihom P).obj V ⊗ W ⟶ (ihom P).obj (V ⊗ W) :=
  MonoidalClosed.curry ((α_ P ((ihom P).obj V) W).inv ≫ ((ihom.ev P).app V ▷ W))

/-- Uncurried formula for `ihomTensorMap`. -/
@[simp] theorem uncurry_ihomTensorMap (P V W : C) :
    MonoidalClosed.uncurry (ihomTensorMap P V W) =
      (α_ P ((ihom P).obj V) W).inv ≫ ((ihom.ev P).app V ▷ W) := by simp [ihomTensorMap]

/-- Factorization of `traceEvalMap P (V ⊗ W)` through `ihomTensorMap P V W`. -/
theorem traceEvalMap_tensor_eq (P V W : C) :
    (α_ (dualObj P) V W).inv ≫ (traceEvalMap P V ▷ W) ≫ ihomTensorMap P V W =
      traceEvalMap P (V ⊗ W) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    uncurry_ihomTensorMap, uncurry_traceEvalMap]
  have hev : (P ◁ traceEvalMap P V) ≫ (ihom.ev P).app V =
      (α_ P (dualObj P) V).inv ≫ ((ihom.ev P).app (𝟙_ C) ▷ V) ≫ (λ_ V).hom := by
    simpa [MonoidalClosed.uncurry_eq] using uncurry_traceEvalMap P V
  calc _ = P ◁ (α_ (dualObj P) V W).inv ≫ (α_ P (dualObj P ⊗ V) W).inv ≫
            (((P ◁ traceEvalMap P V) ≫ (ihom.ev P).app V) ▷ W) := by monoidal
    _ = P ◁ (α_ (dualObj P) V W).inv ≫ (α_ P (dualObj P ⊗ V) W).inv ≫
          (((α_ P (dualObj P) V).inv ≫ ((ihom.ev P).app (𝟙_ C) ▷ V) ≫ (λ_ V).hom) ▷ W) := by
        rw [hev]
    _ = _ := by monoidal

private def ihomTensorContract (P V W : C) [HasLeftDual W] :
    (ihom P).obj (V ⊗ W) ⊗ (ᘁW) ⟶ (ihom P).obj V :=
  MonoidalClosed.curry <| (α_ P ((ihom P).obj (V ⊗ W)) (ᘁW)).inv ≫
    ((ihom.ev P).app (V ⊗ W) ▷ (ᘁW : C)) ≫ (α_ V W (ᘁW)).hom ≫ (V ◁ ε_ (ᘁW) W) ≫ (ρ_ V).hom

private def ihomTensorInvOfHasLeftDual (P V W : C) [HasLeftDual W] :
    (ihom P).obj (V ⊗ W) ⟶ (ihom P).obj V ⊗ W :=
  (ρ_ ((ihom P).obj (V ⊗ W))).inv ≫ ((ihom P).obj (V ⊗ W) ◁ η_ (ᘁW) W) ≫
    (α_ ((ihom P).obj (V ⊗ W)) (ᘁW) W).inv ≫ (ihomTensorContract P V W ▷ W)

private theorem ihomTensorMap_whiskerRight_comp_contract (P V W : C) [HasLeftDual W] :
    (ihomTensorMap P V W ▷ (ᘁW : C)) ≫ ihomTensorContract P V W =
      (α_ ((ihom P).obj V) W (ᘁW)).hom ≫ ((ihom P).obj V ◁ ε_ (ᘁW) W) ≫
        (ρ_ ((ihom P).obj V)).hom := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, ihomTensorContract, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq]
  let evV : P ⊗ (ihom P).obj V ⟶ V := (ihom.ev P).app V
  have hev : (P ◁ ihomTensorMap P V W) ≫ (ihom.ev P).app (V ⊗ W) =
      (α_ P ((ihom P).obj V) W).inv ≫ (evV ▷ W) := by
    simpa [MonoidalClosed.uncurry_eq, evV] using uncurry_ihomTensorMap P V W
  have hswap : ((evV ▷ W) ▷ (ᘁW : C)) ≫ (α_ V W (ᘁW)).hom ≫ (V ◁ ε_ (ᘁW) W) ≫ (ρ_ V).hom =
      (α_ (P ⊗ (ihom P).obj V) W (ᘁW)).hom ≫ ((P ⊗ (ihom P).obj V) ◁ ε_ (ᘁW) W) ≫
        (ρ_ (P ⊗ (ihom P).obj V)).hom ≫ evV := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  calc _ = (α_ P ((ihom P).obj V ⊗ W) (ᘁW)).inv ≫
            (((P ◁ ihomTensorMap P V W) ≫ (ihom.ev P).app (V ⊗ W)) ▷ (ᘁW : C)) ≫
            (α_ V W (ᘁW)).hom ≫ (V ◁ ε_ (ᘁW) W) ≫ (ρ_ V).hom := by monoidal
    _ = (α_ P ((ihom P).obj V ⊗ W) (ᘁW)).inv ≫ ((α_ P ((ihom P).obj V) W).inv ▷ (ᘁW : C)) ≫
          (((evV ▷ W) ▷ (ᘁW : C)) ≫ (α_ V W (ᘁW)).hom ≫ (V ◁ ε_ (ᘁW) W) ≫ (ρ_ V).hom) := by
        rw [hev]; simp only [comp_whiskerRight, Category.assoc]
    _ = (α_ P ((ihom P).obj V ⊗ W) (ᘁW)).inv ≫ ((α_ P ((ihom P).obj V) W).inv ▷ (ᘁW : C)) ≫
          (α_ (P ⊗ (ihom P).obj V) W (ᘁW)).hom ≫ ((P ⊗ (ihom P).obj V) ◁ ε_ (ᘁW) W) ≫
          (ρ_ (P ⊗ (ihom P).obj V)).hom ≫ evV := by rw [hswap]
    _ = _ := by monoidal

/-- If `W` has a left dual, then `ihomTensorMap P V W` is an isomorphism. -/
theorem isIso_ihomTensorMap_of_hasLeftDual (P V W : C) [HasLeftDual W] :
    IsIso (ihomTensorMap P V W) := by
  refine ⟨⟨ihomTensorInvOfHasLeftDual P V W, ?_, ?_⟩⟩
  · dsimp [ihomTensorInvOfHasLeftDual]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      ihomTensorMap_whiskerRight_comp_contract]
    simpa only [comp_whiskerRight, Category.assoc] using
      whisker_coeval_eval_right ((ihom P).obj V) W
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_ihomTensorMap,
      MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]
    have hev : (P ◁ ihomTensorContract P V W) ≫ (ihom.ev P).app V =
        (α_ P ((ihom P).obj (V ⊗ W)) (ᘁW)).inv ≫ ((ihom.ev P).app (V ⊗ W) ▷ (ᘁW : C)) ≫
          (α_ V W (ᘁW)).hom ≫ (V ◁ ε_ (ᘁW) W) ≫ (ρ_ V).hom := by
      simp [ihomTensorContract]
    let evVW : P ⊗ (ihom P).obj (V ⊗ W) ⟶ V ⊗ W := (ihom.ev P).app (V ⊗ W)
    have hswap : (ρ_ (P ⊗ (ihom P).obj (V ⊗ W))).inv ≫ ((P ⊗ (ihom P).obj (V ⊗ W)) ◁ η_ (ᘁW) W) ≫
        (α_ (P ⊗ (ihom P).obj (V ⊗ W)) (ᘁW) W).inv ≫ ((evVW ▷ (ᘁW : C)) ▷ W) =
        evVW ≫ (ρ_ (V ⊗ W)).inv ≫ ((V ⊗ W) ◁ η_ (ᘁW) W) ≫ (α_ (V ⊗ W) (ᘁW) W).inv := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
    calc _ = (P ◁ (ρ_ ((ihom P).obj (V ⊗ W))).inv) ≫ (P ◁ ((ihom P).obj (V ⊗ W) ◁ η_ (ᘁW) W)) ≫
              (P ◁ (α_ ((ihom P).obj (V ⊗ W)) (ᘁW) W).inv) ≫
              (α_ P ((ihom P).obj (V ⊗ W) ⊗ (ᘁW)) W).inv ≫
              (((P ◁ ihomTensorContract P V W) ≫ (ihom.ev P).app V) ▷ W) := by
            dsimp [ihomTensorInvOfHasLeftDual]; monoidal
      _ = ((ρ_ (P ⊗ (ihom P).obj (V ⊗ W))).inv ≫ ((P ⊗ (ihom P).obj (V ⊗ W)) ◁ η_ (ᘁW) W) ≫
            (α_ (P ⊗ (ihom P).obj (V ⊗ W)) (ᘁW) W).inv ≫ ((evVW ▷ (ᘁW : C)) ▷ W)) ≫
            ((α_ V W (ᘁW)).hom ▷ W) ≫ ((V ◁ ε_ (ᘁW) W) ▷ W) ≫ ((ρ_ V).hom ▷ W) := by
          rw [hev]; monoidal
      _ = evVW ≫ ((ρ_ (V ⊗ W)).inv ≫ ((V ⊗ W) ◁ η_ (ᘁW) W) ≫ (α_ (V ⊗ W) (ᘁW) W).inv ≫
            ((α_ V W (ᘁW)).hom ▷ W) ≫ ((V ◁ ε_ (ᘁW) W) ▷ W) ≫ ((ρ_ V).hom ▷ W)) := by
          rw [hswap]; simp only [Category.assoc]
      _ = evVW := by simp only [whisker_coeval_eval_right V W, Category.comp_id]

/-- Strongly nuclear objects are closed under tensoring with dualizable objects. -/
theorem IsStrongNuclearObj.tensor_of_hasLeftDual {𝒢 : ObjectProperty C} {V W : C}
    (hV : IsStrongNuclearObj 𝒢 V) [HasLeftDual W] : IsStrongNuclearObj 𝒢 (V ⊗ W) := fun P hP => by
  have : IsIso (traceEvalMap P V) := hV P hP
  have : IsIso (ihomTensorMap P V W) := isIso_ihomTensorMap_of_hasLeftDual P V W
  rw [← traceEvalMap_tensor_eq]; infer_instance

/-- Strongly nuclear objects are closed under arbitrary products preserved by
`tensorLeft (dualObj P)` for `P ∈ 𝒢`. -/
theorem IsStrongNuclearObj.pi {𝒢 : ObjectProperty C} {J : Type w}
    [HasProductsOfShape J C] {V : J → C}
    (hPres : ∀ P, 𝒢 P → PreservesLimit (Discrete.functor V) (tensorLeft (dualObj P)))
    (hV : ∀ j, IsStrongNuclearObj 𝒢 (V j)) : IsStrongNuclearObj 𝒢 (∏ᶜ V) := fun P hP => by
  have : PreservesLimit (Discrete.functor V) (tensorLeft (dualObj P)) := hPres P hP
  have : PreservesLimitsOfSize.{0, w} (ihom P) := (ihom.adjunction P).rightAdjoint_preservesLimits
  have : ∀ j, IsIso (traceEvalMap P (V j)) := fun j => hV j P hP
  have hcomm : traceEvalMap P (∏ᶜ V) ≫ piComparison (ihom P) V =
      piComparison (tensorLeft (dualObj P)) V ≫ Limits.Pi.map (fun j => traceEvalMap P (V j)) := by
    apply Limits.Pi.hom_ext; intro j
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π]
    rw [← traceEvalMap_natural_right, piComparison_comp_π_assoc]; rfl
  have : IsIso (Limits.Pi.map (fun j => traceEvalMap P (V j))) := by
    change IsIso (Limits.Pi.mapIso (fun j => asIso (traceEvalMap P (V j)))).hom; infer_instance
  rw [show traceEvalMap P (∏ᶜ V) = piComparison (tensorLeft (dualObj P)) V ≫
      Limits.Pi.map (fun j => traceEvalMap P (V j)) ≫ inv (piComparison (ihom P) V) by
    rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
  infer_instance

/-- Strongly nuclear objects are closed under countable products preserved by
`tensorLeft (dualObj P)` for `P ∈ 𝒢`. -/
theorem IsStrongNuclearObj.countablePi {𝒢 : ObjectProperty C}
    [HasProductsOfShape ℕ C] {V : ℕ → C}
    (hPres : ∀ P, 𝒢 P → PreservesLimit (Discrete.functor V) (tensorLeft (dualObj P)))
    (hV : ∀ n, IsStrongNuclearObj 𝒢 (V n)) : IsStrongNuclearObj 𝒢 (∏ᶜ V) :=
  IsStrongNuclearObj.pi hPres hV

end NuclearObjects

/-! ### Section 6: Preadditive Extensions, Biproducts, and Headline Closure Theorem -/

section Extensions

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [MonoidalClosed C] [Preadditive C] [MonoidalPreadditive C]

private theorem ihom_map_add (P : C) {X Y : C} (f g : X ⟶ Y) :
    (ihom P).map (f + g) = (ihom P).map f + (ihom P).map g := by
  apply MonoidalClosed.uncurry_injective
  have hu : ∀ h : X ⟶ Y, MonoidalClosed.uncurry ((ihom P).map h) = (ihom.ev P).app X ≫ h :=
    fun h => by simp [MonoidalClosed.uncurry_eq]
  rw [hu, Preadditive.comp_add, ← hu f, ← hu g, MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

private theorem ihom_map_zero (P : C) (X Y : C) : (ihom P).map (0 : X ⟶ Y) = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.id_comp ((ihom P).map 0), MonoidalClosed.uncurry_natural_right]
  simp [MonoidalClosed.uncurry_eq]

/-- Trace-class nuclear objects are closed under binary biproducts. -/
theorem IsTraceClassNuclear.biprod {𝒢 : ObjectProperty C} {V W : C} [HasBinaryBiproduct V W]
    (hV : IsTraceClassNuclear 𝒢 V) (hW : IsTraceClassNuclear 𝒢 W) :
    IsTraceClassNuclear 𝒢 (V ⊞ W) := fun P hP f => by
  rw [show f = (f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr by
    simp only [Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]]
  exact ((hV P hP (f ≫ biprod.fst)).comp_left biprod.inl).add
    ((hW P hP (f ≫ biprod.snd)).comp_left biprod.inr)

/-- Strongly nuclear objects are closed under binary biproducts. -/
theorem IsStrongNuclearObj.biprod {𝒢 : ObjectProperty C} {V W : C} [HasBinaryBiproduct V W]
    (hV : IsStrongNuclearObj 𝒢 V) (hW : IsStrongNuclearObj 𝒢 W) :
    IsStrongNuclearObj 𝒢 (V ⊞ W) := fun P hP => by
  have : IsIso (traceEvalMap P V) := hV P hP
  have : IsIso (traceEvalMap P W) := hW P hP
  refine ⟨⟨(ihom P).map (biprod.fst : V ⊞ W ⟶ V) ≫ inv (traceEvalMap P V) ≫
      (dualObj P ◁ (biprod.inl : V ⟶ V ⊞ W)) + (ihom P).map (biprod.snd : V ⊞ W ⟶ W) ≫
      inv (traceEvalMap P W) ≫ (dualObj P ◁ (biprod.inr : W ⟶ V ⊞ W)), ?_, ?_⟩⟩
  · rw [Preadditive.comp_add]
    have hstep : ∀ {U : C} [IsIso (traceEvalMap P U)] (p : V ⊞ W ⟶ U) (i : U ⟶ V ⊞ W),
        traceEvalMap P (V ⊞ W) ≫ (ihom P).map p ≫ inv (traceEvalMap P U) ≫ (dualObj P ◁ i) =
          dualObj P ◁ (p ≫ i) := fun p i => by
      rw [← Category.assoc, ← traceEvalMap_natural_right, Category.assoc,
        IsIso.hom_inv_id_assoc, ← whiskerLeft_comp]
    rw [hstep biprod.fst biprod.inl, hstep biprod.snd biprod.inr,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, whiskerLeft_id]
  · rw [Preadditive.add_comp]
    have hstep : ∀ {U : C} [IsIso (traceEvalMap P U)] (p : V ⊞ W ⟶ U) (i : U ⟶ V ⊞ W),
        ((ihom P).map p ≫ inv (traceEvalMap P U) ≫ (dualObj P ◁ i)) ≫ traceEvalMap P (V ⊞ W) =
          (ihom P).map (p ≫ i) := fun p i => by
      simp only [Category.assoc, traceEvalMap_natural_right, IsIso.inv_hom_id_assoc,
        ← CategoryTheory.Functor.map_comp]
    rw [hstep biprod.fst biprod.inl, hstep biprod.snd biprod.inr,
      ← ihom_map_add, biprod.total, CategoryTheory.Functor.map_id]

/-- Strongly nuclear objects are closed under split short exact sequences. -/
theorem IsStrongNuclearObj.of_splitting {𝒢 : ObjectProperty C} {S : ShortComplex C}
    [HasBinaryBiproduct S.X₁ S.X₃] (s : S.Splitting)
    (h₁ : IsStrongNuclearObj 𝒢 S.X₁) (h₃ : IsStrongNuclearObj 𝒢 S.X₃) :
    IsStrongNuclearObj 𝒢 S.X₂ := (h₁.biprod h₃).of_iso s.isoBinaryBiproduct.symm

/-- Trace-class nuclear objects are closed under split short exact sequences. -/
theorem IsTraceClassNuclear.of_splitting {𝒢 : ObjectProperty C} {S : ShortComplex C}
    [HasBinaryBiproduct S.X₁ S.X₃] (s : S.Splitting)
    (h₁ : IsTraceClassNuclear 𝒢 S.X₁) (h₃ : IsTraceClassNuclear 𝒢 S.X₃) :
    IsTraceClassNuclear 𝒢 S.X₂ := (h₁.biprod h₃).of_iso s.isoBinaryBiproduct.symm

/-- Strongly nuclear objects are closed under exact extensions when `dualObj P ⊗ -` and
`ihom P` preserve exactness of the short complex. -/
theorem IsStrongNuclearObj.of_shortExact [Balanced C] {𝒢 : ObjectProperty C} {S : ShortComplex C}
    (h₁ : IsStrongNuclearObj 𝒢 S.X₁) (h₃ : IsStrongNuclearObj 𝒢 S.X₃)
    (hTen : ∀ P, 𝒢 P → (S.map (tensorLeft (dualObj P))).ShortExact)
    (hHom : ∀ P, 𝒢 P → (S.map (ihom P)).ShortExact) : IsStrongNuclearObj 𝒢 S.X₂ := fun P hP => by
  have : (ihom P).PreservesZeroMorphisms := ⟨fun X Y => ihom_map_zero P X Y⟩
  let φ : S.map (tensorLeft (dualObj P)) ⟶ S.map (ihom P) := S.mapNatTrans (traceEvalNatTrans P)
  have : IsIso φ.τ₁ := h₁ P hP; have : IsIso φ.τ₃ := h₃ P hP
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ (hTen P hP) (hHom P hP)

/-- Headline Clausen–Scholze closure theorem for nuclear objects: bundles closure under
sequential trace-class colimits, retracts, dualizable tensor products, countable products,
binary biproducts, and exact extensions. -/
theorem condensedNuclear_compactEval_colimitClosed [Balanced C] (𝒢 : ObjectProperty C) :
    (∀ (F : ℕ ⥤ C), IsTraceClassSeqSystem F → ∀ (c : Cocone F),
      (∀ P, 𝒢 P → IsSeqCompactGenerator P F c) → IsTraceClassNuclear 𝒢 c.pt) ∧
    (∀ {V W : C}, IsStrongNuclearObj 𝒢 V → Retract W V → IsStrongNuclearObj 𝒢 W) ∧
    (∀ {V W : C}, IsStrongNuclearObj 𝒢 V → [HasLeftDual W] → IsStrongNuclearObj 𝒢 (V ⊗ W)) ∧
    (∀ [HasProductsOfShape ℕ C] (V : ℕ → C),
      (∀ P, 𝒢 P → PreservesLimit (Discrete.functor V) (tensorLeft (dualObj P))) →
      (∀ n, IsStrongNuclearObj 𝒢 (V n)) → IsStrongNuclearObj 𝒢 (∏ᶜ V)) ∧
    (∀ {V W : C} [HasBinaryBiproduct V W],
      IsStrongNuclearObj 𝒢 V → IsStrongNuclearObj 𝒢 W → IsStrongNuclearObj 𝒢 (V ⊞ W)) ∧
    (∀ (S : ShortComplex C),
      IsStrongNuclearObj 𝒢 S.X₁ → IsStrongNuclearObj 𝒢 S.X₃ →
      (∀ P, 𝒢 P → (S.map (tensorLeft (dualObj P))).ShortExact) →
      (∀ P, 𝒢 P → (S.map (ihom P)).ShortExact) →
      IsStrongNuclearObj 𝒢 S.X₂) :=
  ⟨fun _ hF c hcomp => isTraceClassNuclear_of_seqColimit hF c hcomp,
   fun hV r => hV.of_retract r, fun hV _ => hV.tensor_of_hasLeftDual,
   fun {_} _ hPres hV => IsStrongNuclearObj.countablePi hPres hV,
   fun hV hW => hV.biprod hW,
     fun _ h₁ h₃ hTen hHom => IsStrongNuclearObj.of_shortExact h₁ h₃ hTen hHom⟩

end Extensions

/-! ### Section 7: Bidual Evaluation, Self-Adjunction, and Fréchet–Smith Duality Reflexivity -/

section BidualBasic

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [SymmetricCategory C] [MonoidalClosed C]

/-- The canonical evaluation morphism `M ⟶ (M^\vee)^\vee` into the internal bidual. -/
def bidualEval (M : C) : M ⟶ dualObj (dualObj M) :=
  MonoidalClosed.curry ((β_ (dualObj M) M).hom ≫ (ihom.ev M).app (𝟙_ C))

/-- Definitional unfolding of `bidualEval`. -/
theorem bidualEval_def (M : C) :
    bidualEval M = MonoidalClosed.curry ((β_ (dualObj M) M).hom ≫ (ihom.ev M).app (𝟙_ C)) := by rfl

/-- Uncurried formula for `bidualEval`. -/
@[simp] theorem uncurry_bidualEval (M : C) :
    MonoidalClosed.uncurry (bidualEval M) = (β_ (dualObj M) M).hom ≫ (ihom.ev M).app (𝟙_ C) := by
  simp [bidualEval_def]

/-- Naturality of `bidualEval`. -/
theorem bidualEval_natural {M N : C} (f : M ⟶ N) :
    f ≫ bidualEval N = bidualEval M ≫ dualMap (dualMap f) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, dualMap_def (dualMap f),
    uncurry_comp_pre, uncurry_bidualEval, uncurry_bidualEval,
    braiding_naturality_right_assoc, braiding_naturality_left_assoc,
    whiskerLeft_dualMap_comp_ev]

/-- Triangle identity: `bidualEval (dualObj M) ≫ dualMap (bidualEval M) = 𝟙 (dualObj M)`. -/
theorem bidualEval_comp_dualMap_bidualEval (M : C) :
    bidualEval (dualObj M) ≫ dualMap (bidualEval M) = 𝟙 (dualObj M) := by
  apply MonoidalClosed.uncurry_injective
  rw [dualMap_def, uncurry_comp_pre, uncurry_bidualEval, braiding_naturality_left_assoc]
  have hev : (dualObj M ◁ bidualEval M) ≫ (ihom.ev (dualObj M)).app (𝟙_ C) =
      (β_ (dualObj M) M).hom ≫ (ihom.ev M).app (𝟙_ C) := by
    simpa [MonoidalClosed.uncurry_eq] using uncurry_bidualEval M
  rw [hev, symmetry_assoc, MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]

end BidualBasic

/-- The internal dual functor is self-adjoint: `(dualFunctor C).rightOp ⊣ dualFunctor C`. -/
def dualFunctorAdjunction (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory C] [MonoidalClosed C] :
    (dualFunctor C).rightOp ⊣ dualFunctor C :=
  Adjunction.mkOfUnitCounit
    { unit := { app := bidualEval, naturality := fun _ _ f => bidualEval_natural f }
      counit :=
        { app := fun M => (bidualEval M.unop).op
          naturality := fun _ _ f => by
            dsimp [dualFunctor]
            simpa [op_comp] using (congrArg Quiver.Hom.op (bidualEval_natural f.unop)).symm }
      left_triangle := by ext M; dsimp [dualFunctor]; simp [bidualEval_comp_dualMap_bidualEval]
      right_triangle := by ext M; dsimp [dualFunctor]; simp [bidualEval_comp_dualMap_bidualEval] }

/-- A nuclear Fréchet–Smith dual pair consists of a sequential inverse system `A : ℕᵒᵖ ⥤ C`
of dualizable objects with limit cone `cone` (point `F`), its dual direct system
`A.rightOp ⋙ dualFunctor C` with colimit cocone `cocone` (point `S`), and a compatible
Fréchet–Smith duality isomorphism `dualIso : dualObj F ≅ S`. -/
structure NuclearFrechetSmithDualPair (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory C] [MonoidalClosed C] where
  /-- Sequential inverse system `ℕᵒᵖ ⥤ C`. -/
  diagram : ℕᵒᵖ ⥤ C
  /-- Every stage of the inverse system is dualizable (has a left dual). -/
  dualizable : ∀ n : ℕᵒᵖ, HasLeftDual (diagram.obj n)
  /-- Limit cone for the inverse system (Fréchet object `cone.pt`). -/
  cone : Cone diagram
  /-- Witness that `cone` is a limit cone. -/
  isLimit : IsLimit cone
  /-- Colimit cocone for the dual direct system (Smith object `cocone.pt`). -/
  cocone : Cocone (diagram.rightOp ⋙ dualFunctor C)
  /-- Witness that `cocone` is a colimit cocone. -/
  isColimit : IsColimit cocone
  /-- The Fréchet–Smith duality isomorphism `dualObj F ≅ S`. -/
  dualIso : dualObj cone.pt ≅ cocone.pt
  /-- Compatibility of `dualIso` with the cone projections and cocone injections. -/
  dualIso_compat : ∀ n : ℕ, dualMap (cone.π.app (op n)) ≫ dualIso.hom = cocone.ι.app n

section FrechetSmithDuality

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [SymmetricCategory C] [MonoidalClosed C]

/-- As a right adjoint, `dualFunctor C` preserves all limits (sending colimits in `C` to
limits in `C`). -/
theorem dualFunctor_preservesLimits : PreservesLimitsOfSize.{w, w} (dualFunctor C) :=
  (dualFunctorAdjunction C).rightAdjoint_preservesLimits

/-- Applying `dualFunctor C` to a colimit cocone in `C` produces a limit cone in `C`. -/
noncomputable def isLimitDualFunctorMapCone {J : Type w} [Category.{w} J]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) : IsLimit ((dualFunctor C).mapCone c.op) := by
  have : PreservesLimitsOfSize.{w, w} (dualFunctor C) := dualFunctor_preservesLimits
  exact (PreservesLimit.preserves hc.op).some

private def bidualEvalInvOfHasLeftDual (M : C) [HasLeftDual M] : dualObj (dualObj M) ⟶ M :=
  (λ_ (dualObj (dualObj M))).inv ≫ ((η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom) ▷ dualObj (dualObj M)) ≫
    (α_ M (ᘁM) (dualObj (dualObj M))).hom ≫ (M ◁ ((leftDualToDualObj M ▷ dualObj (dualObj M)) ≫
      (ihom.ev (dualObj M)).app (𝟙_ C))) ≫ (ρ_ M).hom

/-- If `M` has a left dual, then `bidualEval M : M ⟶ (M^\vee)^\vee` is an isomorphism. -/
theorem isIso_bidualEval_of_hasLeftDual (M : C) [HasLeftDual M] : IsIso (bidualEval M) := by
  let pSwap : ExactPairing M (ᘁM) := BraidedCategory.exactPairing_swap (ᘁM) M
  have hSwapEv : @ExactPairing.evaluation C _ _ M (ᘁM) pSwap = (β_ (ᘁM) M).hom ≫ ε_ (ᘁM) M := rfl
  have hSwapCoev : @ExactPairing.coevaluation C _ _ M (ᘁM) pSwap =
      η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom := by
    change η_ (ᘁM) M ≫ (β_ M (ᘁM)).inv = _; rw [braiding_swap_eq_inv_braiding]
  have hevSwap : (leftDualToDualObj M ▷ M) ≫ (dualObj M ◁ bidualEval M) ≫
      (ihom.ev (dualObj M)).app (𝟙_ C) = (β_ (ᘁM) M).hom ≫ ε_ (ᘁM) M := by
    have h1 : (dualObj M ◁ bidualEval M) ≫ (ihom.ev (dualObj M)).app (𝟙_ C) =
        (β_ (dualObj M) M).hom ≫ (ihom.ev M).app (𝟙_ C) := by
      simpa [MonoidalClosed.uncurry_eq] using uncurry_bidualEval M
    have h2 : (M ◁ leftDualToDualObj M) ≫ (ihom.ev M).app (𝟙_ C) = ε_ (ᘁM) M := by
      simpa [MonoidalClosed.uncurry_eq] using uncurry_leftDualToDualObj M
    rw [h1, braiding_naturality_left_assoc, h2]
  refine ⟨⟨bidualEvalInvOfHasLeftDual M, ?_, ?_⟩⟩
  · have htri : ((η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom) ▷ M) ≫ (α_ M (ᘁM) M).hom ≫
        (M ◁ ((β_ (ᘁM) M).hom ≫ ε_ (ᘁM) M)) = (λ_ M).hom ≫ (ρ_ M).inv := by
      rw [← hSwapCoev, ← hSwapEv]; exact @ExactPairing.evaluation_coevaluation C _ _ M (ᘁM) pSwap
    have htri' := congrArg (· ≫ (ρ_ M).hom) htri; simp only [Category.assoc] at htri'
    dsimp [bidualEvalInvOfHasLeftDual]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whisker_exchange_assoc,
      hevSwap, htri']; monoidal
  · apply MonoidalClosed.uncurry_injective
    let D2 : C := dualObj (dualObj M)
    have : IsIso (leftDualToDualObj M) := by change IsIso (leftDualIsoDualObj M).hom; infer_instance
    rw [← cancel_epi (leftDualToDualObj M ▷ D2), MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, whiskerLeft_id, Category.id_comp]
    have htri : ((ᘁM) ◁ (η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom)) ≫ (α_ (ᘁM) M (ᘁM)).inv ≫
        (((β_ (ᘁM) M).hom ≫ ε_ (ᘁM) M) ▷ (ᘁM : C)) = (ρ_ (ᘁM)).hom ≫ (λ_ (ᘁM)).inv := by
      rw [← hSwapCoev, ← hSwapEv]; exact @ExactPairing.coevaluation_evaluation C _ _ M (ᘁM) pSwap
    let fEval : (ᘁM) ⊗ D2 ⟶ 𝟙_ C := (leftDualToDualObj M ▷ D2) ≫ (ihom.ev (dualObj M)).app (𝟙_ C)
    let evSwap : (ᘁM) ⊗ M ⟶ 𝟙_ C := (β_ (ᘁM) M).hom ≫ ε_ (ᘁM) M
    have hswap1 : (leftDualToDualObj M ▷ D2) ≫ (dualObj M ◁ bidualEvalInvOfHasLeftDual M) ≫
        (dualObj M ◁ bidualEval M) ≫ (ihom.ev (dualObj M)).app (𝟙_ C) =
        ((ᘁM) ◁ bidualEvalInvOfHasLeftDual M) ≫ evSwap := by rw [← whisker_exchange_assoc, hevSwap]
    have hswap2 : ((ᘁM) ◁ (M ◁ fEval)) ≫ ((ᘁM) ◁ (ρ_ M).hom) ≫ evSwap =
        (α_ (ᘁM) M ((ᘁM) ⊗ D2)).inv ≫ (evSwap ▷ ((ᘁM) ⊗ D2)) ≫ (λ_ ((ᘁM) ⊗ D2)).hom ≫ fEval := by
      calc _ = (α_ (ᘁM) M ((ᘁM) ⊗ D2)).inv ≫
                ((((ᘁM) ⊗ M) ◁ fEval) ≫ (evSwap ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by monoidal
        _ = (α_ (ᘁM) M ((ᘁM) ⊗ D2)).inv ≫
              ((evSwap ▷ ((ᘁM) ⊗ D2)) ≫ (𝟙_ C ◁ fEval)) ≫ (λ_ (𝟙_ C)).hom := by
                rw [whisker_exchange]
        _ = _ := by simp
    calc (leftDualToDualObj M ▷ D2) ≫ (dualObj M ◁ bidualEvalInvOfHasLeftDual M) ≫
          (dualObj M ◁ bidualEval M) ≫ (ihom.ev (dualObj M)).app (𝟙_ C)
        = ((ᘁM) ◁ (λ_ D2).inv) ≫ ((ᘁM) ◁ ((η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom) ▷ D2)) ≫
            ((ᘁM) ◁ (α_ M (ᘁM) D2).hom) ≫ (((ᘁM) ◁ (M ◁ fEval)) ≫ ((ᘁM) ◁ (ρ_ M).hom) ≫ evSwap)
              := by
          rw [hswap1]; dsimp [bidualEvalInvOfHasLeftDual, fEval, D2]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ((ᘁM) ◁ (λ_ D2).inv) ≫ (α_ (ᘁM) (𝟙_ C) D2).inv ≫
            ((((ᘁM) ◁ (η_ (ᘁM) M ≫ (β_ (ᘁM) M).hom)) ≫ (α_ (ᘁM) M (ᘁM)).inv ≫
              (evSwap ▷ (ᘁM : C))) ▷ D2) ≫
            (α_ (𝟙_ C) (ᘁM) D2).hom ≫ (λ_ ((ᘁM) ⊗ D2)).hom ≫ fEval := by rw [hswap2]; monoidal
      _ = ((ᘁM) ◁ (λ_ D2).inv) ≫ (α_ (ᘁM) (𝟙_ C) D2).inv ≫
            (((ρ_ (ᘁM)).hom ≫ (λ_ (ᘁM)).inv) ▷ D2) ≫
            (α_ (𝟙_ C) (ᘁM) D2).hom ≫ (λ_ ((ᘁM) ⊗ D2)).hom ≫ fEval := by rw [htri]
      _ = fEval := by monoidal

/-- Canonical bidual isomorphism `M ≅ (M^\vee)^\vee` for an object with a left dual. -/
noncomputable def bidualIsoOfHasLeftDual (M : C) [HasLeftDual M] : M ≅ dualObj (dualObj M) := by
  have : IsIso (bidualEval M) := isIso_bidualEval_of_hasLeftDual M; exact asIso (bidualEval M)

/-- For a nuclear Fréchet–Smith dual pair, `bidualEval P.cone.pt` is an isomorphism. -/
theorem isIso_bidualEval_of_nuclearFrechetSmith (P : NuclearFrechetSmithDualPair C) :
    IsIso (bidualEval P.cone.pt) := by
  let η : P.diagram ≅ (P.diagram.rightOp ⋙ dualFunctor C).op ⋙ dualFunctor C :=
    NatIso.ofComponents (fun n =>
      let _ : HasLeftDual (P.diagram.obj n) := P.dualizable n
      bidualIsoOfHasLeftDual (P.diagram.obj n)) (fun f => bidualEval_natural (P.diagram.map f))
  let cPost := (Cone.postcompose η.hom).obj P.cone
  have hcPost : IsLimit cPost := (IsLimit.postcomposeHomEquiv η P.cone).symm P.isLimit
  let cLim := (dualFunctor C).mapCone P.cocone.op
  have hcLim : IsLimit cLim := isLimitDualFunctorMapCone P.isColimit
  have hcomp : (bidualEval P.cone.pt ≫ dualMap P.dualIso.inv : cPost.pt ⟶ cLim.pt) =
      (hcPost.conePointUniqueUpToIso hcLim).hom := by
    apply hcLim.hom_ext; rintro ⟨k⟩
    rw [hcPost.conePointUniqueUpToIso_hom_comp hcLim (op k)]
    change (bidualEval P.cone.pt ≫ dualMap P.dualIso.inv) ≫ dualMap (P.cocone.ι.app k) =
      P.cone.π.app (op k) ≫ bidualEval (P.diagram.obj (op k))
    let d : dualObj (P.diagram.obj (op k)) ⟶ dualObj P.cone.pt := dualMap (P.cone.π.app (op k))
    have hcompat : P.cocone.ι.app k ≫ P.dualIso.inv = d :=
      (congrArg (· ≫ P.dualIso.inv) (P.dualIso_compat k).symm).trans
        ((Category.assoc d P.dualIso.hom P.dualIso.inv).trans
          (by rw [Iso.hom_inv_id, Category.comp_id]))
    rw [Category.assoc, ← dualMap_comp, hcompat]
    exact (bidualEval_natural (P.cone.π.app (op k))).symm
  have : IsIso (dualMap P.dualIso.inv) := by
    change IsIso ((dualFunctor C).map P.dualIso.inv.op); infer_instance
  have : IsIso (bidualEval P.cone.pt ≫ dualMap P.dualIso.inv) := by
    change IsIso (bidualEval P.cone.pt ≫ dualMap P.dualIso.inv : cPost.pt ⟶ cLim.pt)
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right (bidualEval P.cone.pt) (dualMap P.dualIso.inv)

/-- For a nuclear Fréchet–Smith dual pair, `bidualEval P.cocone.pt` is an isomorphism. -/
theorem isIso_bidualEval_smith_of_nuclearFrechetSmith (P : NuclearFrechetSmithDualPair C) :
    IsIso (bidualEval P.cocone.pt) := by
  have : IsIso (bidualEval P.cone.pt) := isIso_bidualEval_of_nuclearFrechetSmith P
  have : IsIso (dualMap (bidualEval P.cone.pt)) := by
    change IsIso ((dualFunctor C).map (bidualEval P.cone.pt).op); infer_instance
  have : IsIso (bidualEval (dualObj P.cone.pt) ≫ dualMap (bidualEval P.cone.pt)) := by
    rw [bidualEval_comp_dualMap_bidualEval]; infer_instance
  have : IsIso (bidualEval (dualObj P.cone.pt)) :=
    IsIso.of_isIso_comp_right (bidualEval (dualObj P.cone.pt)) (dualMap (bidualEval P.cone.pt))
  have : IsIso (dualMap (dualMap P.dualIso.hom)) := by
    change IsIso ((dualFunctor C).map ((dualFunctor C).map P.dualIso.hom.op).op); infer_instance
  rw [show bidualEval P.cocone.pt =
      P.dualIso.inv ≫ bidualEval (dualObj P.cone.pt) ≫ dualMap (dualMap P.dualIso.hom) by
    rw [← bidualEval_natural, Iso.inv_hom_id_assoc]]
  infer_instance

/-- Canonical reflexivity isomorphism `P.cone.pt ≅ (P.cone.pt^\vee)^\vee` for the Fréchet
object of a `NuclearFrechetSmithDualPair`. -/
noncomputable def nuclearFrechetSmithDualReflexiveIso (P : NuclearFrechetSmithDualPair C) :
    P.cone.pt ≅ dualObj (dualObj P.cone.pt) := by
  have : IsIso (bidualEval P.cone.pt) := isIso_bidualEval_of_nuclearFrechetSmith P
  exact asIso (bidualEval P.cone.pt)

/-- Forward morphism of `nuclearFrechetSmithDualReflexiveIso`. -/
@[simp] theorem nuclearFrechetSmithDualReflexiveIso_hom (P : NuclearFrechetSmithDualPair C) :
    (nuclearFrechetSmithDualReflexiveIso P).hom = bidualEval P.cone.pt := by rfl

/-- Canonical reflexivity isomorphism `P.cocone.pt ≅ (P.cocone.pt^\vee)^\vee` for the dual
Smith object of a `NuclearFrechetSmithDualPair`. -/
noncomputable def nuclearFrechetSmithSmithDualReflexiveIso (P : NuclearFrechetSmithDualPair C) :
    P.cocone.pt ≅ dualObj (dualObj P.cocone.pt) := by
  have : IsIso (bidualEval P.cocone.pt) := isIso_bidualEval_smith_of_nuclearFrechetSmith P
  exact asIso (bidualEval P.cocone.pt)

/-- Forward morphism of `nuclearFrechetSmithSmithDualReflexiveIso`. -/
@[simp] theorem nuclearFrechetSmithSmithDualReflexiveIso_hom (P : NuclearFrechetSmithDualPair C) :
    (nuclearFrechetSmithSmithDualReflexiveIso P).hom = bidualEval P.cocone.pt := by rfl

/-- Nuclear Fréchet–Smith duality reflexivity theorem: for any `NuclearFrechetSmithDualPair P`,
both the Fréchet object `P.cone.pt` and the Smith object `P.cocone.pt` are canonically
reflexive via `bidualEval`. -/
theorem nuclearFrechetSmith_dualReflexive_iso (P : NuclearFrechetSmithDualPair C) :
    IsIso (bidualEval P.cone.pt) ∧ IsIso (bidualEval P.cocone.pt) ∧
    (∃ e : P.cone.pt ≅ dualObj (dualObj P.cone.pt), e.hom = bidualEval P.cone.pt) ∧
    (∃ e : P.cocone.pt ≅ dualObj (dualObj P.cocone.pt), e.hom = bidualEval P.cocone.pt) :=
  ⟨isIso_bidualEval_of_nuclearFrechetSmith P, isIso_bidualEval_smith_of_nuclearFrechetSmith P,
   ⟨nuclearFrechetSmithDualReflexiveIso P, rfl⟩,
   ⟨nuclearFrechetSmithSmithDualReflexiveIso P, rfl⟩⟩

end FrechetSmithDuality

/-! ### Section 8: Concrete Non-Vacuity and Negative Sharpness Witnesses in `ModuleCat` -/

section ModuleCatWitnesses

open scoped TensorProduct

/-- The standard 2-dimensional vector space `Fin 2 → K` in `ModuleCat.{u} K` has a left dual. -/
@[instance_reducible]
noncomputable def hasLeftDualModuleCatFinTwo (K : Type u) [Field K] :
    HasLeftDual (ModuleCat.of K (Fin 2 → K)) := by
  let M : ModuleCat.{u} K := ModuleCat.of K (Fin 2 → K)
  let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
  let evBil : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun v w => v 0 * w 0 + v 1 * w 1)
      (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp [mul_assoc, mul_add])
      (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp [mul_left_comm, mul_add])
  let coev : 𝟙_ (ModuleCat.{u} K) ⟶ M ⊗ M := ModuleCat.ofHom <|
    LinearMap.toSpanSingleton K (TensorProduct K (Fin 2 → K) (Fin 2 → K))
      (e0 ⊗ₜ[K] e0 + e1 ⊗ₜ[K] e1)
  let ev : M ⊗ M ⟶ 𝟙_ (ModuleCat.{u} K) := ModuleCat.ofHom (TensorProduct.lift evBil)
  refine { leftDual := M, exact :=
    { coevaluation' := coev, evaluation' := ev
      coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ } }
  · apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro v a
    change (ev ▷ M) ((α_ M M M).inv ((M ◁ coev) (v ⊗ₜ[K] a))) = (λ_ M).inv ((ρ_ M).hom (v ⊗ₜ[K] a))
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
    change (ev ▷ M) ((α_ M M M).inv (v ⊗ₜ[K] (a • (e0 ⊗ₜ[K] e0 + e1 ⊗ₜ[K] e1)))) =
      (1 : K) ⊗ₜ[K] (a • v)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_add, map_smul, map_smul, map_add, map_add,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerRight_apply]
    have hev : ∀ i : Fin 2, ev (v ⊗ₜ[K] Pi.single i 1) = v i := fun i => by
      change (TensorProduct.lift evBil) (v ⊗ₜ[K] Pi.single i 1) = v i
      rw [TensorProduct.lift.tmul]; fin_cases i <;> simp [evBil]
    rw [show ev (v ⊗ₜ[K] e0) = v 0 from hev 0, show ev (v ⊗ₜ[K] e1) = v 1 from hev 1,
      show (v 0 : K) ⊗ₜ[K] e0 = (1 : K) ⊗ₜ[K] (v 0 • e0) by
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one],
      show (v 1 : K) ⊗ₜ[K] e1 = (1 : K) ⊗ₜ[K] (v 1 • e1) by
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one],
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_smul]
    congr 1; ext i; fin_cases i <;> simp [e0, e1]
  · apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro a v
    change (M ◁ ev) ((α_ M M M).hom ((coev ▷ M) (a ⊗ₜ[K] v))) = (ρ_ M).inv ((λ_ M).hom (a ⊗ₜ[K] v))
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
    let a' : K := a
    change (M ◁ ev) ((α_ M M M).hom ((a' • (e0 ⊗ₜ[K] e0 + e1 ⊗ₜ[K] e1)) ⊗ₜ[K] v)) =
      (a' • v) ⊗ₜ[K] (1 : K)
    rw [← TensorProduct.smul_tmul', TensorProduct.add_tmul, map_smul, map_smul, map_add, map_add,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]
    have hev : ∀ i : Fin 2, ev (Pi.single i 1 ⊗ₜ[K] v) = v i := fun i => by
      change (TensorProduct.lift evBil) (Pi.single i 1 ⊗ₜ[K] v) = v i
      rw [TensorProduct.lift.tmul]; fin_cases i <;> simp [evBil]
    rw [show ev (e0 ⊗ₜ[K] v) = v 0 from hev 0, show ev (e1 ⊗ₜ[K] v) = v 1 from hev 1,
      show e0 ⊗ₜ[K] (v 0 : K) = (v 0 • e0) ⊗ₜ[K] (1 : K) by
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one],
      show e1 ⊗ₜ[K] (v 1 : K) = (v 1 • e1) ⊗ₜ[K] (1 : K) by
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one],
      ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
    congr 1; ext i; fin_cases i <;> (simp [e0, e1]; rfl)

/-- Positive witness: `𝟙 (ModuleCat.of K (Fin 2 → K))` is a trace-class morphism. -/
theorem isTraceClassMorphism_id_moduleCat_finTwo (K : Type u) [Field K] :
    IsTraceClassMorphism (𝟙 (ModuleCat.of K (Fin 2 → K))) := by
  let _ : HasLeftDual (ModuleCat.of K (Fin 2 → K)) := hasLeftDualModuleCatFinTwo K
  exact isTraceClassMorphism_id_of_hasLeftDual (ModuleCat.of K (Fin 2 → K))

/-- Positive witness: every `K`-module is strongly nuclear with respect to the singleton
generator `{ModuleCat.of K (Fin 2 → K)}`. -/
theorem isStrongNuclearObj_moduleCat_finTwo (K : Type u) [Field K] (V : ModuleCat.{u} K) :
    IsStrongNuclearObj (fun P => P = ModuleCat.of K (Fin 2 → K)) V := fun P hP => by
  subst hP
  let _ : HasLeftDual (ModuleCat.of K (Fin 2 → K)) := hasLeftDualModuleCatFinTwo K
  exact isIso_traceEvalMap_of_hasLeftDual (ModuleCat.of K (Fin 2 → K)) V

/-- Positive non-vacuity witness for `NuclearFrechetSmithDualPair` using the constant
sequential system on `ModuleCat.of K (Fin 2 → K)`. -/
noncomputable def nuclearFrechetSmithDualPairModuleCatFinTwo (K : Type u) [Field K] :
    NuclearFrechetSmithDualPair (ModuleCat.{u} K) := by
  let M : ModuleCat.{u} K := ModuleCat.of K (Fin 2 → K)
  let A : ℕᵒᵖ ⥤ ModuleCat.{u} K := (CategoryTheory.Functor.const ℕᵒᵖ).obj M
  let cF : Cone A := { pt := M, π := { app := fun _ => 𝟙 M } }
  let cS : Cocone (A.rightOp ⋙ dualFunctor (ModuleCat.{u} K)) :=
    { pt := dualObj M
      ι := { app := fun _ => 𝟙 (dualObj M), naturality := fun _ _ _ => by simp [A, dualFunctor] } }
  exact
    { diagram := A, dualizable := fun _ => hasLeftDualModuleCatFinTwo K, cone := cF
      isLimit :=
        { lift := fun s => s.π.app (op 0)
          fac := fun s n => by simpa [A, cF] using (s.w (homOfLE (Nat.zero_le n.unop)).op).symm
          uniq := fun s m hm => by simpa [cF] using hm (op 0) }
      cocone := cS
      isColimit :=
        { desc := fun s => s.ι.app 0
          fac := fun s n => by
            simpa [A, cS, dualFunctor] using (s.w (homOfLE (Nat.zero_le n))).symm
          uniq := fun s m hm => by simpa [A, cS, dualFunctor] using hm 0 }
      dualIso := Iso.refl (dualObj M), dualIso_compat := fun _ => by simp [cF, cS] }

/-- Unconditional non-degenerate positive witness for `IsTraceClassSeqSystem`,
`IsSeqCompactGenerator`, and `isTraceClassNuclear_of_seqColimit` in `ModuleCat.{u} K`:
the sequential system transitioning from `K²` to `K` via first-coordinate projection
`proj₀ ≠ 0` and identity maps thereafter has colimit `K`, trace-class transitions,
sequentially compact generator `K²`, and trace-class nuclear colimit. -/
private theorem moduleCatFinTwo_traceClassSeqColimit_witness (K : Type u) [Field K] :
    ∃ (F : ℕ ⥤ ModuleCat.{u} K) (c : Cocone F), Nonempty (IsColimit c) ∧
      F.map (homOfLE (Nat.le_succ 0)) ≠ 0 ∧ IsTraceClassSeqSystem F ∧
      IsSeqCompactGenerator (ModuleCat.of K (Fin 2 → K)) F c ∧
      IsTraceClassNuclear (fun P => P = ModuleCat.of K (Fin 2 → K)) c.pt := by
  let M : ModuleCat.{u} K := ModuleCat.of K (Fin 2 → K)
  let U : ModuleCat.{u} K := 𝟙_ (ModuleCat.{u} K)
  let proj₀ : M ⟶ U := ModuleCat.ofHom (LinearMap.proj (R := K) (0 : Fin 2))
  let F : ℕ ⥤ ModuleCat.{u} K :=
    { obj := fun | 0 => M | _ + 1 => U
      map := fun {i j} hij => match i, j, hij with
        | 0, 0, _ => 𝟙 M | 0, _ + 1, _ => proj₀ | _ + 1, _ + 1, _ => 𝟙 U
        | _ + 1, 0, h => absurd h.down.down (Nat.not_succ_le_zero _)
      map_id := fun n => by cases n <;> rfl
      map_comp := fun {i j k} hij hjk => by
        cases i <;> cases j <;> cases k <;>
          first
          | exact absurd hij.down.down (Nat.not_succ_le_zero _)
          | exact absurd hjk.down.down (Nat.not_succ_le_zero _)
          | exact (Category.id_comp _).symm }
  let c : Cocone F :=
    { pt := U
      ι :=
        { app := fun | 0 => proj₀ | _ + 1 => 𝟙 U
          naturality := fun {i j} hij => by
            cases i <;> cases j <;>
              first | exact absurd hij.down.down (Nat.not_succ_le_zero _) | simp [F] } }
  have hc : IsColimit c :=
    { desc := fun s => s.ι.app 1
      fac := fun s n => by
        cases n with
        | zero => simpa [F, c] using s.w (homOfLE (Nat.zero_le 1))
        | succ n => simpa [F, c] using (s.w (homOfLE (Nat.succ_le_succ (Nat.zero_le n)))).symm
      uniq := fun s m hm => by simpa [F, c] using hm 1 }
  have hne : F.map (homOfLE (Nat.le_succ 0)) ≠ 0 := fun h0 => by
    have hev := congrArg (fun f : M ⟶ U => f.hom (fun _ => (1 : K))) h0
    change (1 : K) = 0 at hev
    exact one_ne_zero hev
  have hF : IsTraceClassSeqSystem F := fun
    | 0 => by simpa [F] using (isTraceClassMorphism_id_moduleCat_finTwo K).comp_left proj₀
    | _ + 1 => isTraceClassMorphism_id_unit
  have hcomp : IsSeqCompactGenerator M F c := fun f => ⟨1, f, Category.comp_id f⟩
  exact ⟨F, c, ⟨hc⟩, hne, hF, hcomp,
    isTraceClassNuclear_of_seqColimit hF c fun P hP => by subst hP; exact hcomp⟩

/-- Every trace-class morphism in `ModuleCat.{u} R` has range contained in the span of a
finite subset of the codomain. -/
theorem exists_finset_range_le_span_of_isTraceClassMorphism {R : Type u} [CommRing R]
    {M N : ModuleCat.{u} R} {f : M ⟶ N} (hf : IsTraceClassMorphism f) :
    ∃ s : Finset N, LinearMap.range f.hom ≤ Submodule.span R (s : Set N) := by
  rcases hf with ⟨g, rfl⟩
  let D : ModuleCat.{u} R := dualObj M
  let evalMap : TensorProduct R M (TensorProduct R D N) →ₗ[R] N :=
    ((λ_ N).hom.hom.comp (((ihom.ev M).app (𝟙_ (ModuleCat.{u} R)) ▷ N).hom)).comp
      (α_ M D N).inv.hom
  let evalOfTensor (t : TensorProduct R D N) : M →ₗ[R] N := (TensorProduct.curry evalMap).flip t
  rw [show (traceClassEval g).hom = evalOfTensor (g.hom (1 : R)) by
    ext x; simp [traceClassEval_def, evalOfTensor, evalMap, D]]
  refine TensorProduct.inductionOn (g.hom (1 : R)) ?_ ?_
  · intro φ y; refine ⟨{y}, ?_⟩; rintro _ ⟨x, rfl⟩
    have hval : evalOfTensor (φ ⊗ₜ[R] y) x = (φ.hom x) • y := by
      dsimp only [evalOfTensor, evalMap, D]
      rw [LinearMap.flip_apply, TensorProduct.curry_apply, LinearMap.comp_apply,
        LinearMap.comp_apply]
      change (λ_ N).hom ((((ihom.ev M).app (𝟙_ (ModuleCat.{u} R)) ▷ N))
        ((α_ M (dualObj M) N).inv (x ⊗ₜ[R] (φ ⊗ₜ[R] y)))) = (φ.hom x) • y
      rw [ModuleCat.MonoidalCategory.associator_inv_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      simp only [ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom]; rw [TensorProduct.uncurry_apply]; rfl
    rw [hval]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (by simp)))
  · intro t₁ t₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    classical
    refine ⟨s₁ ∪ s₂, ?_⟩; rintro _ ⟨x, rfl⟩
    rw [show evalOfTensor (t₁ + t₂) x = evalOfTensor t₁ x + evalOfTensor t₂ x by
      simp [evalOfTensor]]
    exact Submodule.add_mem _
      (Submodule.span_mono (fun _ h => Finset.mem_coe.mpr (Finset.mem_union_left s₂ h))
        (hs₁ ⟨x, rfl⟩))
      (Submodule.span_mono (fun _ h => Finset.mem_coe.mpr (Finset.mem_union_right s₁ h))
        (hs₂ ⟨x, rfl⟩))

/-- Every trace-class morphism in `ModuleCat.{u} K` over a field `K` has finite-dimensional
range. -/
theorem finiteDimensional_range_of_isTraceClassMorphism {K : Type u} [Field K]
    {M N : ModuleCat.{u} K} {f : M ⟶ N} (hf : IsTraceClassMorphism f) :
    FiniteDimensional K (LinearMap.range f.hom) := by
  rcases exists_finset_range_le_span_of_isTraceClassMorphism hf with ⟨s, hs⟩
  have := FiniteDimensional.span_of_finite K s.finite_toSet
  exact Submodule.finiteDimensional_of_le hs

/-- Negative sharpness witness: `𝟙 (ModuleCat.of K (ℕ →₀ K))` is NOT trace-class. -/
theorem not_isTraceClassMorphism_id_finsupp_nat (K : Type u) [Field K] :
    ¬ IsTraceClassMorphism (𝟙 (ModuleCat.of K (ℕ →₀ K))) := by
  intro h; rcases exists_finset_range_le_span_of_isTraceClassMorphism h with ⟨s, hs⟩
  let supp : Finset ℕ := s.biUnion fun v => v.support
  let n : ℕ := supp.sup id + 1
  have hker : Submodule.span K (s : Set (ℕ →₀ K)) ≤ LinearMap.ker (Finsupp.lapply (R := K) n) := by
    refine Submodule.span_le.mpr fun v hv => ?_
    change v n = 0; by_contra hvn
    have hle : n ≤ supp.sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hvn⟩)
    omega
  have hmem := hker (hs ⟨Finsupp.single n (1 : K), rfl⟩)
  simp [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at hmem

/-- Negative sharpness witness: `ModuleCat.of K (ℕ →₀ K)` is not strongly nuclear for itself. -/
theorem not_isStrongNuclearObj_finsupp_nat (K : Type u) [Field K] :
    ¬ IsStrongNuclearObj (fun P => P = ModuleCat.of K (ℕ →₀ K)) (ModuleCat.of K (ℕ →₀ K)) :=
  fun h => not_isTraceClassMorphism_id_finsupp_nat K
    (h.isTraceClassNuclear _ rfl (𝟙 (ModuleCat.of K (ℕ →₀ K))))

end ModuleCatWitnesses

end PaperLib.Condensed.NuclearPyknoticSixFunc
