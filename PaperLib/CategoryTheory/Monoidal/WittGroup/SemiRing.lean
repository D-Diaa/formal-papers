/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.Ring
public import Mathlib.Algebra.Field.ZMod

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Rigid
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The Characteristic-Free Witt Semi-Ring and Skew-Symmetric Bilinear Forms

This module develops the characteristic-free Witt semi-ring `QuadraticIsoClass C` of isometry
classes of non-singular symmetric bilinear forms in a right-rigid symmetric preadditive monoidal
category `C` (without quotienting by hyperbolic objects), together with skew-symmetric bilinear
forms, parity rules under orthogonal sum and tensor product, and the unconditional unit-braiding
identity.

## Main declarations

* `CategoryTheory.MonoidalCategory.braiding_tensorUnit_tensorUnit`,
  `CategoryTheory.MonoidalCategory.braiding_inv_tensorUnit_tensorUnit`: in any braided monoidal
  category `C`, `(β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C)` unconditionally.
* `CategoryTheory.MonoidalCategory.AreEquivalentForms`,
  `CategoryTheory.MonoidalCategory.braiding_tensorForm_comp`,
  `CategoryTheory.MonoidalCategory.areEquivalentForms_tensorForm_comm`,
  `CategoryTheory.MonoidalCategory.areEquivalentForms_tensorForm_assoc`,
  `CategoryTheory.MonoidalCategory.areEquivalentForms_unit_tensorForm`,
  `CategoryTheory.MonoidalCategory.areEquivalentForms_tensorForm_unit`: isometry equivalence of
  arbitrary bilinear forms and monoidal coherence for general `tensorForm`.
* `CategoryTheory.MonoidalCategory.IsSkewSymmetricForm`,
  `CategoryTheory.MonoidalCategory.orthSumForm`,
  `CategoryTheory.MonoidalCategory.IsSymmetricForm.orthSum`,
  `CategoryTheory.MonoidalCategory.IsSkewSymmetricForm.orthSum`,
  `CategoryTheory.MonoidalCategory.IsNonsingularForm.orthSum`,
  `CategoryTheory.MonoidalCategory.IsSkewSymmetricForm.tensor_symm_of_skew`,
  `CategoryTheory.MonoidalCategory.IsSymmetricForm.tensor_skew`,
  `CategoryTheory.MonoidalCategory.IsSkewSymmetricForm.tensor_symm`,
  `CategoryTheory.MonoidalCategory.isSkewSymmetricForm_iff_isSymmetricForm`: skew-symmetric
  bilinear forms, orthogonal sums, tensor-product parity rules, and characteristic-2 coincidence.
* `CategoryTheory.MonoidalCategory.instCommSemiringQuadraticIsoClass`,
  `CategoryTheory.MonoidalCategory.QuadraticIsoClass.toWittGroupRingHom`,
  `CategoryTheory.MonoidalCategory.QuadraticIsoClass.toWittGroupRingHom_surjective`,
  `CategoryTheory.MonoidalCategory.QuadraticIsoClass.mapRingHom`,
  `CategoryTheory.MonoidalCategory.QuadraticIsoClass.ringEquivOfSymmetricEquivalence`: the
  commutative semi-ring structure on `QuadraticIsoClass C`, its canonical projection to
  `WittGroup C`, and symmetric monoidal functoriality.
* `CategoryTheory.MonoidalCategory.QuadraticIsoClass.finrankHom`,
  `CategoryTheory.MonoidalCategory.instNontrivialQuadraticIsoClassFGModuleCat`,
  `CategoryTheory.MonoidalCategory.not_exists_one_add_eq_zero_fgModuleCat`,
  `CategoryTheory.MonoidalCategory.symplecticForm`,
  `CategoryTheory.MonoidalCategory.not_isSymmetricForm_symplecticForm_rat`,
  `CategoryTheory.MonoidalCategory.isSymmetricForm_symplecticForm_zmodTwo`: concrete non-vacuity,
  strict semi-ring non-invertibility, and characteristic-dependent symmetry separation on
  `FGModuleCat`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped ZeroObject TensorProduct

namespace CategoryTheory.MonoidalCategory

universe w v u v₂ u₂ v₃ u₃

/-! ### Unit-braiding identity and equivalence of bilinear forms -/

section UnitBraiding
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In any braided monoidal category, the self-braiding of the tensor unit `𝟙_ C` equals the
identity morphism `(β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C)`. -/
theorem braiding_tensorUnit_tensorUnit :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- In any braided monoidal category, the inverse self-braiding of the tensor unit `𝟙_ C` equals
the identity morphism `(β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C)`. -/
theorem braiding_inv_tensorUnit_tensorUnit :
    (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_inv_tensorUnit_left, unitors_inv_equal, Iso.hom_inv_id]

end UnitBraiding

section EquivalenceOfForms
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two bilinear forms `b₁ : V ⊗ V ⟶ 𝟙_ C` and `b₂ : W ⊗ W ⟶ 𝟙_ C` are *equivalent*
(isometric) if there exists an isomorphism `φ : V ≅ W` with `(φ.hom ⊗ₘ φ.hom) ≫ b₂ = b₁`. -/
def AreEquivalentForms {V W : C} (b₁ : V ⊗ V ⟶ 𝟙_ C) (b₂ : W ⊗ W ⟶ 𝟙_ C) : Prop :=
  ∃ φ : V ≅ W, (φ.hom ⊗ₘ φ.hom) ≫ b₂ = b₁

/-- Definitional equality for `AreEquivalentForms`. -/
theorem areEquivalentForms_def {V W : C} (b₁ : V ⊗ V ⟶ 𝟙_ C) (b₂ : W ⊗ W ⟶ 𝟙_ C) :
    AreEquivalentForms b₁ b₂ = (∃ φ : V ≅ W, (φ.hom ⊗ₘ φ.hom) ≫ b₂ = b₁) := rfl

@[simp, grind =] theorem areEquivalentForms_iff {V W : C} (b₁ : V ⊗ V ⟶ 𝟙_ C)
    (b₂ : W ⊗ W ⟶ 𝟙_ C) :
    AreEquivalentForms b₁ b₂ ↔ ∃ φ : V ≅ W, (φ.hom ⊗ₘ φ.hom) ≫ b₂ = b₁ := Iff.rfl

/-- Equivalence of bilinear forms is reflexive. -/
theorem AreEquivalentForms.refl {V : C} (b : V ⊗ V ⟶ 𝟙_ C) : AreEquivalentForms b b :=
  ⟨Iso.refl V, by simp⟩

/-- Equivalence of bilinear forms is symmetric. -/
theorem AreEquivalentForms.symm {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C}
    (h : AreEquivalentForms b₁ b₂) : AreEquivalentForms b₂ b₁ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, ?_⟩
  rw [← hφ, Iso.symm_hom, tensorHom_comp_tensorHom_assoc, φ.inv_hom_id, id_tensorHom_id,
    Category.id_comp]

/-- Equivalence of bilinear forms is transitive. -/
theorem AreEquivalentForms.trans {U V W : C} {b₁ : U ⊗ U ⟶ 𝟙_ C} {b₂ : V ⊗ V ⟶ 𝟙_ C}
    {b₃ : W ⊗ W ⟶ 𝟙_ C} (h₁ : AreEquivalentForms b₁ b₂) (h₂ : AreEquivalentForms b₂ b₃) :
    AreEquivalentForms b₁ b₃ := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨φ ≪≫ ψ, ?_⟩
  rw [Iso.trans_hom, ← tensorHom_comp_tensorHom_assoc, hψ, hφ]

/-- Equivalence of bilinear forms preserves non-singularity. -/
theorem AreEquivalentForms.isNonsingularForm {V W : C} [HasRightDual V] [HasRightDual W]
    {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C}
    (h : AreEquivalentForms b₁ b₂) (hb₂ : IsNonsingularForm b₂) :
    IsNonsingularForm b₁ := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ]
  exact hb₂.pullback_of_isIso φ.hom

/-- Equivalent bilinear forms are simultaneously non-singular. -/
theorem AreEquivalentForms.isNonsingularForm_iff {V W : C} [HasRightDual V] [HasRightDual W]
    {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C} (h : AreEquivalentForms b₁ b₂) :
    IsNonsingularForm b₁ ↔ IsNonsingularForm b₂ :=
  ⟨h.symm.isNonsingularForm, h.isNonsingularForm⟩

section Braided
variable [BraidedCategory C]

/-- Equivalence of bilinear forms preserves symmetry. -/
theorem AreEquivalentForms.isSymmetricForm {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C}
    (h : AreEquivalentForms b₁ b₂) (hb₂ : IsSymmetricForm b₂) :
    IsSymmetricForm b₁ := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ]
  exact hb₂.pullback φ.hom

/-- Equivalent bilinear forms are simultaneously symmetric. -/
theorem AreEquivalentForms.isSymmetricForm_iff {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C}
    (h : AreEquivalentForms b₁ b₂) : IsSymmetricForm b₁ ↔ IsSymmetricForm b₂ :=
  ⟨h.symm.isSymmetricForm, h.isSymmetricForm⟩

/-- Two quadratic objects are isometric if and only if their underlying forms are equivalent. -/
theorem QuadraticObj.nonempty_iso_iff_areEquivalentForms [RightRigidCategory C]
    {Q₁ Q₂ : QuadraticObj C} :
    Nonempty (Q₁.Iso Q₂) ↔ AreEquivalentForms Q₁.form Q₂.form :=
  ⟨fun ⟨e⟩ ↦ ⟨e.iso, e.map_form⟩, fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩⟩

end Braided
end EquivalenceOfForms

section TensorFormEquivalences
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private theorem tensorHom_braiding_comp_tensorμ (V W : C) :
    ((β_ V W).hom ⊗ₘ (β_ V W).hom) ≫ tensorμ W V W V =
      tensorμ V W V W ≫ (β_ (V ⊗ V) (W ⊗ W)).hom := by
  have hsym : (V ◁ (β_ W V).hom ▷ W) ≫ (V ◁ (β_ V W).hom ▷ W) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, whiskerLeft_id]
  symm
  dsimp only [tensorμ]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((V ◁ (β_ W V).hom ▷ W) ≫ (V ◁ (β_ V W).hom ▷ W)) ⊗≫
          (V ⊗ W) ◁ (β_ V W).hom ⊗≫ (β_ V W).hom ▷ (W ⊗ V) ⊗≫
          W ◁ (β_ V W).hom ▷ V ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ W) ◁ (β_ V W).hom ⊗≫ (β_ V W).hom ▷ (W ⊗ V) ⊗≫
          W ◁ (β_ V W).hom ▷ V ⊗≫ 𝟙 _ := by
        rw [hsym]; monoidal
    _ = ((β_ V W).hom ⊗ₘ (β_ V W).hom) ≫
          (α_ W V (W ⊗ V)).hom ≫ W ◁ (α_ V W V).inv ≫ W ◁ (β_ V W).hom ▷ V ≫
          W ◁ (α_ W V V).hom ≫ (α_ W W (V ⊗ V)).inv := by
        rw [tensorHom_def']
        monoidal

/-- Pulling back `tensorForm b₂ b₁` along the braiding `β_ V W` yields `tensorForm b₁ b₂` for any
two bilinear forms `b₁, b₂` (without symmetry or non-singularity assumptions). -/
theorem braiding_tensorForm_comp {V W : C} (b₁ : V ⊗ V ⟶ 𝟙_ C) (b₂ : W ⊗ W ⟶ 𝟙_ C) :
    ((β_ V W).hom ⊗ₘ (β_ V W).hom) ≫ tensorForm b₂ b₁ = tensorForm b₁ b₂ := by
  rw [tensorForm_def, tensorForm_def, ← Category.assoc, tensorHom_braiding_comp_tensorμ,
    Category.assoc, ← braiding_naturality_assoc, braiding_tensorUnit_tensorUnit, Category.id_comp]

/-- Commutativity of `tensorForm` up to equivalence holds for arbitrary bilinear forms
`b₁, b₂`. -/
theorem areEquivalentForms_tensorForm_comm {V W : C} (b₁ : V ⊗ V ⟶ 𝟙_ C) (b₂ : W ⊗ W ⟶ 𝟙_ C) :
    AreEquivalentForms (tensorForm b₁ b₂) (tensorForm b₂ b₁) :=
  ⟨β_ V W, braiding_tensorForm_comp b₁ b₂⟩

/-- Pulling back `tensorForm b₁ (tensorForm b₂ b₃)` along the associator `α_ U V W` yields
`tensorForm (tensorForm b₁ b₂) b₃` for arbitrary bilinear forms `b₁, b₂, b₃`. -/
theorem associator_tensorForm_comp {U V W : C} (b₁ : U ⊗ U ⟶ 𝟙_ C) (b₂ : V ⊗ V ⟶ 𝟙_ C)
    (b₃ : W ⊗ W ⟶ 𝟙_ C) :
    ((α_ U V W).hom ⊗ₘ (α_ U V W).hom) ≫ tensorForm b₁ (tensorForm b₂ b₃) =
      tensorForm (tensorForm b₁ b₂) b₃ := by
  rw [tensorForm_def, tensorForm_def, tensorForm_def, tensorForm_def]
  have hsplitL : (b₁ ⊗ₘ
        (tensorμ V W V W ≫ (b₂ ⊗ₘ b₃) ≫ (λ_ (𝟙_ C)).hom)) =
      (U ⊗ U) ◁ tensorμ V W V W ≫ (b₁ ⊗ₘ ((b₂ ⊗ₘ b₃) ≫ (λ_ (𝟙_ C)).hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hsplitR : ((tensorμ U V U V ≫ (b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ b₃) =
      tensorμ U V U V ▷ (W ⊗ W) ≫ (((b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ b₃) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hsplitL, hsplitR, Category.assoc, Category.assoc, ← associator_monoidal_assoc]
  congr 2
  rw [tensorHom_def, tensorHom_def, tensorHom_def, tensorHom_def]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_left_assoc]
  have h1 : (α_ (𝟙_ C) (V ⊗ V) (W ⊗ W)).hom ≫ 𝟙_ C ◁ (b₂ ▷ (W ⊗ W)) =
      (𝟙_ C ◁ b₂) ▷ (W ⊗ W) ≫ (α_ (𝟙_ C) (𝟙_ C) (W ⊗ W)).hom :=
    (associator_naturality_middle (𝟙_ C) b₂ (W ⊗ W)).symm
  have h2 : (α_ (𝟙_ C) (𝟙_ C) (W ⊗ W)).hom ≫ 𝟙_ C ◁ (𝟙_ C ◁ b₃) =
      (𝟙_ C ⊗ 𝟙_ C) ◁ b₃ ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom :=
    (associator_naturality_right (𝟙_ C) (𝟙_ C) b₃).symm
  rw [reassoc_of% h1, reassoc_of% h2]
  congr 2
  rw [← whisker_exchange_assoc]
  congr 1
  monoidal

/-- Associativity of `tensorForm` up to equivalence holds for arbitrary bilinear forms. -/
theorem areEquivalentForms_tensorForm_assoc {U V W : C} (b₁ : U ⊗ U ⟶ 𝟙_ C)
    (b₂ : V ⊗ V ⟶ 𝟙_ C) (b₃ : W ⊗ W ⟶ 𝟙_ C) :
    AreEquivalentForms (tensorForm (tensorForm b₁ b₂) b₃) (tensorForm b₁ (tensorForm b₂ b₃)) :=
  ⟨α_ U V W, associator_tensorForm_comp b₁ b₂ b₃⟩

/-- Pulling back `b` along `λ_ V` yields `tensorForm (λ_ (𝟙_ C)).hom b`. -/
theorem leftUnitor_tensorForm_comp {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    ((λ_ V).hom ⊗ₘ (λ_ V).hom) ≫ b = tensorForm (λ_ (𝟙_ C)).hom b := by
  rw [tensorForm_def, leftUnitor_monoidal_assoc, tensorHom_def, Category.assoc]
  congr 2
  exact (leftUnitor_naturality b).symm

/-- Left unitality of `tensorForm` up to equivalence holds for any bilinear form. -/
theorem areEquivalentForms_unit_tensorForm {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    AreEquivalentForms (tensorForm (λ_ (𝟙_ C)).hom b) b :=
  ⟨λ_ V, leftUnitor_tensorForm_comp b⟩

/-- Pulling back `b` along `ρ_ V` yields `tensorForm b (λ_ (𝟙_ C)).hom`. -/
theorem rightUnitor_tensorForm_comp {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    ((ρ_ V).hom ⊗ₘ (ρ_ V).hom) ≫ b = tensorForm b (λ_ (𝟙_ C)).hom := by
  rw [tensorForm_def, rightUnitor_monoidal_assoc, tensorHom_def, Category.assoc]
  congr 1
  rw [← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]

/-- Right unitality of `tensorForm` up to equivalence holds for any bilinear form. -/
theorem areEquivalentForms_tensorForm_unit {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    AreEquivalentForms (tensorForm b (λ_ (𝟙_ C)).hom) b :=
  ⟨ρ_ V, rightUnitor_tensorForm_comp b⟩

/-- Equivalence of bilinear forms is compatible with `tensorForm`. -/
theorem AreEquivalentForms.tensor {V V' W W' : C} {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₁' : V' ⊗ V' ⟶ 𝟙_ C}
    {b₂ : W ⊗ W ⟶ 𝟙_ C} {b₂' : W' ⊗ W' ⟶ 𝟙_ C}
    (h₁ : AreEquivalentForms b₁ b₁') (h₂ : AreEquivalentForms b₂ b₂') :
    AreEquivalentForms (tensorForm b₁ b₂) (tensorForm b₁' b₂') := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨tensorIso φ ψ, ?_⟩
  rw [tensorForm_def, tensorForm_def, tensorIso_hom, tensorμ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, hφ, hψ]

end TensorFormEquivalences

/-! ### Skew-symmetric bilinear forms, orthogonal sums, and tensor-product parity -/

section SkewSymmetricForms
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]

/-- A bilinear form `b : M ⊗ M ⟶ 𝟙_ C` in a braided preadditive monoidal category is
*skew-symmetric* if `(β_ M M).hom ≫ b = -b`. -/
def IsSkewSymmetricForm {M : C} (b : M ⊗ M ⟶ 𝟙_ C) : Prop := (β_ M M).hom ≫ b = -b

/-- Definitional equality for `IsSkewSymmetricForm`. -/
theorem isSkewSymmetricForm_def {M : C} (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSkewSymmetricForm b = ((β_ M M).hom ≫ b = -b) := rfl

@[simp, grind =]
theorem isSkewSymmetricForm_iff {M : C} (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSkewSymmetricForm b ↔ (β_ M M).hom ≫ b = -b := Iff.rfl

/-- The zero bilinear form is skew-symmetric. -/
theorem isSkewSymmetricForm_zero {M : C} : IsSkewSymmetricForm (0 : M ⊗ M ⟶ 𝟙_ C) := by
  rw [isSkewSymmetricForm_iff, comp_zero, neg_zero]

/-- Skew-symmetric bilinear forms are closed under addition. -/
theorem IsSkewSymmetricForm.add {M : C} {b₁ b₂ : M ⊗ M ⟶ 𝟙_ C}
    (h₁ : IsSkewSymmetricForm b₁) (h₂ : IsSkewSymmetricForm b₂) :
    IsSkewSymmetricForm (b₁ + b₂) := by
  rw [isSkewSymmetricForm_iff, Preadditive.comp_add, h₁, h₂, neg_add]

/-- Skew-symmetric bilinear forms are closed under negation. -/
theorem IsSkewSymmetricForm.neg {M : C} {b : M ⊗ M ⟶ 𝟙_ C}
    (hb : IsSkewSymmetricForm b) : IsSkewSymmetricForm (-b) := by
  rw [isSkewSymmetricForm_iff, Preadditive.comp_neg, hb]

/-- Skew-symmetric bilinear forms are closed under subtraction. -/
theorem IsSkewSymmetricForm.sub {M : C} {b₁ b₂ : M ⊗ M ⟶ 𝟙_ C}
    (h₁ : IsSkewSymmetricForm b₁) (h₂ : IsSkewSymmetricForm b₂) :
    IsSkewSymmetricForm (b₁ - b₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Skew-symmetric bilinear forms are closed under scalar multiplication. -/
theorem IsSkewSymmetricForm.smul {k : Type w} [Semiring k] [Linear k C] {M : C}
    {b : M ⊗ M ⟶ 𝟙_ C} (r : k) (hb : IsSkewSymmetricForm b) :
    IsSkewSymmetricForm (r • b) := by
  rw [isSkewSymmetricForm_iff, Linear.comp_smul, hb, smul_neg]

/-- Pulling back a skew-symmetric form along any morphism yields a skew-symmetric form. -/
theorem IsSkewSymmetricForm.pullback {M N : C} {b : M ⊗ M ⟶ 𝟙_ C}
    (hb : IsSkewSymmetricForm b) (f : N ⟶ M) :
    IsSkewSymmetricForm ((f ⊗ₘ f) ≫ b) := by
  rw [isSkewSymmetricForm_iff, ← braiding_naturality_assoc, hb, Preadditive.comp_neg]

/-- Equivalence of bilinear forms preserves skew-symmetry. -/
theorem AreEquivalentForms.isSkewSymmetricForm {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C}
    {b₂ : W ⊗ W ⟶ 𝟙_ C} (h : AreEquivalentForms b₁ b₂) (hb₂ : IsSkewSymmetricForm b₂) :
    IsSkewSymmetricForm b₁ := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ]
  exact hb₂.pullback φ.hom

/-- Equivalent bilinear forms are simultaneously skew-symmetric. -/
theorem AreEquivalentForms.isSkewSymmetricForm_iff {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C}
    {b₂ : W ⊗ W ⟶ 𝟙_ C} (h : AreEquivalentForms b₁ b₂) :
    IsSkewSymmetricForm b₁ ↔ IsSkewSymmetricForm b₂ :=
  ⟨h.symm.isSkewSymmetricForm, h.isSkewSymmetricForm⟩

/-- A bilinear form `b : M ⊗ M ⟶ 𝟙_ C` is skew-symmetric if and only if its right-dual
transpose satisfies `(TauCeti.drinfeldIso M).hom ≫ (formToRightDual b)ᘁ = -formToRightDual b`. -/
theorem isSkewSymmetricForm_iff_drinfeldIso_comp_mate [MonoidalPreadditive C]
    {M : C} [HasRightDual M] [HasRightDual Mᘁ] (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSkewSymmetricForm b ↔
      (TauCeti.drinfeldIso M).hom ≫ (formToRightDual b)ᘁ = -formToRightDual b := by
  rw [← formToRightDual_braiding_comp, ← formToRightDual_neg, isSkewSymmetricForm_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    rw [← formToRightDual_whiskerRight_comp_evaluation ((β_ M M).hom ≫ b), h,
      formToRightDual_whiskerRight_comp_evaluation]⟩

/-- Whenever a bilinear form satisfies `b + b = 0`, skew-symmetry coincides with symmetry. -/
theorem isSkewSymmetricForm_iff_isSymmetricForm_of_add_self {M : C} {b : M ⊗ M ⟶ 𝟙_ C}
    (hb : b + b = 0) : IsSkewSymmetricForm b ↔ IsSymmetricForm b := by
  have hneg : -b = b := (eq_neg_of_add_eq_zero_left hb).symm
  rw [isSkewSymmetricForm_iff, isSymmetricForm_def, hneg]

/-- In characteristic `2`, skew-symmetric bilinear forms coincide with symmetric bilinear forms. -/
theorem isSkewSymmetricForm_iff_isSymmetricForm (k : Type w) [Semiring k] [CharP k 2]
    [Linear k C] {M : C} (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSkewSymmetricForm b ↔ IsSymmetricForm b := by
  apply isSkewSymmetricForm_iff_isSymmetricForm_of_add_self
  have h2 : (2 : k) = 0 := by simpa using (CharP.cast_eq_zero k 2)
  calc
    b + b = (1 : k) • b + (1 : k) • b := by rw [one_smul]
    _ = ((1 : k) + 1) • b := (add_smul 1 1 b).symm
    _ = (2 : k) • b := by rw [one_add_one_eq_two]
    _ = (0 : k) • b := by rw [h2]
    _ = 0 := zero_smul k b

end SkewSymmetricForms

section OrthSumForms
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The orthogonal sum `b₁ ⊥ b₂` of two bilinear forms `b₁ : M ⊗ M ⟶ 𝟙_ C` and
`b₂ : N ⊗ N ⟶ 𝟙_ C` on `M ⊞ N`. -/
noncomputable def orthSumForm {M N : C} [HasBinaryBiproduct M N]
    (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) : (M ⊞ N) ⊗ (M ⊞ N) ⟶ 𝟙_ C :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ b₁ + (biprod.snd ⊗ₘ biprod.snd) ≫ b₂

/-- Definitional unfolding of `orthSumForm`. -/
theorem orthSumForm_def {M N : C} [HasBinaryBiproduct M N]
    (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    orthSumForm b₁ b₂ = (biprod.fst ⊗ₘ biprod.fst) ≫ b₁ + (biprod.snd ⊗ₘ biprod.snd) ≫ b₂ := rfl

/-- The form of `Q₁.orthSum Q₂` agrees with `orthSumForm Q₁.form Q₂.form`. -/
theorem QuadraticObj.orthSum_form_eq_orthSumForm [BraidedCategory C] [RightRigidCategory C]
    [MonoidalPreadditive C] [HasBinaryBiproducts C] (Q₁ Q₂ : QuadraticObj C) :
    (Q₁.orthSum Q₂).form = orthSumForm Q₁.form Q₂.form := by
  rw [QuadraticObj.orthSum_form, orthSumForm_def]

/-- The orthogonal sum of two symmetric bilinear forms is symmetric. -/
theorem IsSymmetricForm.orthSum [BraidedCategory C] {M N : C} [HasBinaryBiproduct M N]
    {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (h₁ : IsSymmetricForm b₁) (h₂ : IsSymmetricForm b₂) :
    IsSymmetricForm (orthSumForm b₁ b₂) := by
  rw [orthSumForm_def]
  exact (h₁.pullback biprod.fst).add (h₂.pullback biprod.snd)

/-- The orthogonal sum of two skew-symmetric bilinear forms is skew-symmetric. -/
theorem IsSkewSymmetricForm.orthSum [BraidedCategory C] {M N : C} [HasBinaryBiproduct M N]
    {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (h₁ : IsSkewSymmetricForm b₁) (h₂ : IsSkewSymmetricForm b₂) :
    IsSkewSymmetricForm (orthSumForm b₁ b₂) := by
  rw [orthSumForm_def]
  exact (h₁.pullback biprod.fst).add (h₂.pullback biprod.snd)

/-- The orthogonal sum of two non-singular bilinear forms is non-singular. -/
theorem IsNonsingularForm.orthSum [MonoidalPreadditive C] {M N : C} [HasRightDual M]
    [HasRightDual N] [HasBinaryBiproduct M N] [HasBinaryBiproduct Mᘁ Nᘁ]
    [HasRightDual (M ⊞ N)] {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (h₁ : IsNonsingularForm b₁) (h₂ : IsNonsingularForm b₂) :
    IsNonsingularForm (orthSumForm b₁ b₂) := by
  rw [isNonsingularForm_def, orthSumForm_def]
  have hmap : formToRightDual ((biprod.fst ⊗ₘ biprod.fst) ≫ b₁ +
        (biprod.snd ⊗ₘ biprod.snd) ≫ b₂) ≫ (TauCeti.rightDualBiprodIso M N).hom =
      biprod.map (formToRightDual b₁) (formToRightDual b₂) := by
    rw [formToRightDual_add, formToRightDual_pullback, formToRightDual_pullback]
    apply biprod.hom_ext
    · simp only [Preadditive.add_comp, Category.assoc, TauCeti.rightDualBiprodIso_hom_fst,
        ← comp_rightAdjointMate, biprod.inl_fst, biprod.inl_snd, rightAdjointMate_id,
        TauCeti.rightAdjointMate_zero, Category.comp_id, comp_zero, add_zero, biprod.map_fst]
    · simp only [Preadditive.add_comp, Category.assoc, TauCeti.rightDualBiprodIso_hom_snd,
        ← comp_rightAdjointMate, biprod.inr_fst, biprod.inr_snd, rightAdjointMate_id,
        TauCeti.rightAdjointMate_zero, Category.comp_id, comp_zero, zero_add, biprod.map_snd]
  have : IsIso (formToRightDual b₁) := h₁
  have : IsIso (formToRightDual b₂) := h₂
  have hbip : IsIso (biprod.map (formToRightDual b₁) (formToRightDual b₂)) :=
    (biprod.mapIso (asIso (formToRightDual b₁)) (asIso (formToRightDual b₂))).isIso_hom
  rw [← hmap] at hbip
  exact IsIso.of_isIso_comp_right _ (TauCeti.rightDualBiprodIso M N).hom

/-- Equivalence of bilinear forms is compatible with `orthSumForm`. -/
theorem AreEquivalentForms.orthSum {M M' N N' : C} [HasBinaryBiproduct M N]
    [HasBinaryBiproduct M' N'] {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₁' : M' ⊗ M' ⟶ 𝟙_ C}
    {b₂ : N ⊗ N ⟶ 𝟙_ C} {b₂' : N' ⊗ N' ⟶ 𝟙_ C}
    (h₁ : AreEquivalentForms b₁ b₁') (h₂ : AreEquivalentForms b₂ b₂') :
    AreEquivalentForms (orthSumForm b₁ b₂) (orthSumForm b₁' b₂') := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨biprod.mapIso φ ψ, ?_⟩
  rw [orthSumForm_def, orthSumForm_def, biprod.mapIso_hom, Preadditive.comp_add,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, biprod.map_fst,
    biprod.map_snd, ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, hφ, hψ]

end OrthSumForms

section TensorFormParity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Precomposing `tensorForm b₁ b₂` with the braiding of `M ⊗ N` applies the self-braidings to
both `b₁` and `b₂`. -/
theorem braiding_comp_tensorForm {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    (β_ (M ⊗ N) (M ⊗ N)).hom ≫ tensorForm b₁ b₂ =
      tensorForm ((β_ M M).hom ≫ b₁) ((β_ N N).hom ≫ b₂) := by
  rw [tensorForm_def, tensorForm_def, braiding_comp_tensorμ_assoc, tensorHom_comp_tensorHom_assoc]

section Preadditive
variable [Preadditive C] [MonoidalPreadditive C]

omit [SymmetricCategory C] in
private theorem neg_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) : (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
  rw [← neg_one_smul ℤ f, zsmul_tensorHom, neg_one_smul]

omit [SymmetricCategory C] in
private theorem tensorHom_neg {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (-g) = -(f ⊗ₘ g) := by
  rw [← neg_one_smul ℤ g, tensorHom_zsmul, neg_one_smul]

@[simp] theorem tensorForm_zero_left {M N : C} (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm (0 : M ⊗ M ⟶ 𝟙_ C) b₂ = 0 := by
  rw [tensorForm_def, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]

@[simp] theorem tensorForm_zero_right {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) :
    tensorForm b₁ (0 : N ⊗ N ⟶ 𝟙_ C) = 0 := by
  rw [tensorForm_def, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero]

@[simp] theorem tensorForm_neg_left {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm (-b₁) b₂ = -tensorForm b₁ b₂ := by
  rw [tensorForm_def, tensorForm_def, neg_tensorHom, Preadditive.neg_comp, Preadditive.comp_neg]

@[simp] theorem tensorForm_neg_right {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm b₁ (-b₂) = -tensorForm b₁ b₂ := by
  rw [tensorForm_def, tensorForm_def, tensorHom_neg, Preadditive.neg_comp, Preadditive.comp_neg]

theorem tensorForm_add_left {M N : C} (b₁ b₁' : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm (b₁ + b₁') b₂ = tensorForm b₁ b₂ + tensorForm b₁' b₂ := by
  rw [tensorForm_def, tensorForm_def, tensorForm_def, MonoidalPreadditive.add_tensor,
    Preadditive.add_comp, Preadditive.comp_add]

theorem tensorForm_add_right {M N : C} (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ b₂' : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm b₁ (b₂ + b₂') = tensorForm b₁ b₂ + tensorForm b₁ b₂' := by
  rw [tensorForm_def, tensorForm_def, tensorForm_def, MonoidalPreadditive.tensor_add,
    Preadditive.add_comp, Preadditive.comp_add]

@[simp] theorem tensorForm_smul_left {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {M N : C} (r : k) (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm (r • b₁) b₂ = r • tensorForm b₁ b₂ := by
  rw [tensorForm_def, tensorForm_def, smul_tensorHom, Linear.smul_comp, Linear.comp_smul]

@[simp] theorem tensorForm_smul_right {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {M N : C} (r : k) (b₁ : M ⊗ M ⟶ 𝟙_ C) (b₂ : N ⊗ N ⟶ 𝟙_ C) :
    tensorForm b₁ (r • b₂) = r • tensorForm b₁ b₂ := by
  rw [tensorForm_def, tensorForm_def, tensorHom_smul, Linear.smul_comp, Linear.comp_smul]

/-- The tensor product of two skew-symmetric bilinear forms is symmetric. -/
theorem IsSkewSymmetricForm.tensor_symm_of_skew {M N : C} {b₁ : M ⊗ M ⟶ 𝟙_ C}
    {b₂ : N ⊗ N ⟶ 𝟙_ C} (hb₁ : IsSkewSymmetricForm b₁) (hb₂ : IsSkewSymmetricForm b₂) :
    IsSymmetricForm (tensorForm b₁ b₂) := by
  rw [isSymmetricForm_def, braiding_comp_tensorForm, hb₁, hb₂,
    tensorForm_neg_left, tensorForm_neg_right, neg_neg]

/-- The tensor product of a symmetric form and a skew-symmetric form is skew-symmetric. -/
theorem IsSymmetricForm.tensor_skew {M N : C} {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (hb₁ : IsSymmetricForm b₁) (hb₂ : IsSkewSymmetricForm b₂) :
    IsSkewSymmetricForm (tensorForm b₁ b₂) := by
  rw [isSkewSymmetricForm_iff, braiding_comp_tensorForm, hb₁, hb₂, tensorForm_neg_right]

/-- The tensor product of a skew-symmetric form and a symmetric form is skew-symmetric. -/
theorem IsSkewSymmetricForm.tensor_symm {M N : C} {b₁ : M ⊗ M ⟶ 𝟙_ C} {b₂ : N ⊗ N ⟶ 𝟙_ C}
    (hb₁ : IsSkewSymmetricForm b₁) (hb₂ : IsSymmetricForm b₂) :
    IsSkewSymmetricForm (tensorForm b₁ b₂) := by
  rw [isSkewSymmetricForm_iff, braiding_comp_tensorForm, hb₁, hb₂, tensorForm_neg_left]

end Preadditive
end TensorFormParity

/-! ### The characteristic-free Witt semi-ring `QuadraticIsoClass C` -/

section WittSemiRing

section QuadraticZeroTensor
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C]

/-- Left annihilation isometry `0 ⊗ Q ≅ 0`. -/
noncomputable def QuadraticObj.zeroTensorIso (Q : QuadraticObj C) :
    (QuadraticObj.zero.tensor Q).Iso QuadraticObj.zero := by
  have h0 : IsZero ((0 : C) ⊗ Q.obj) := Functor.map_isZero (tensorRight Q.obj) (isZero_zero C)
  exact ⟨h0.isoZero, (Functor.map_isZero (tensorLeft _) h0).eq_of_src _ _⟩

/-- Right annihilation isometry `Q ⊗ 0 ≅ 0`. -/
noncomputable def QuadraticObj.tensorZeroIso (Q : QuadraticObj C) :
    (Q.tensor QuadraticObj.zero).Iso QuadraticObj.zero := by
  have h0 : IsZero (Q.obj ⊗ (0 : C)) := Functor.map_isZero (tensorLeft Q.obj) (isZero_zero C)
  exact ⟨h0.isoZero, (Functor.map_isZero (tensorLeft _) h0).eq_of_src _ _⟩

end QuadraticZeroTensor

section QuadraticMapZero
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Preadditive D] [MonoidalPreadditive D] [HasZeroObject D]

/-- A braided additive strong monoidal functor preserves the zero quadratic object up to
isometry. -/
noncomputable def QuadraticObj.mapZeroIso (F : C ⥤ D) [F.Braided] [F.Additive] :
    (QuadraticObj.zero.map F).Iso QuadraticObj.zero := by
  have h0 : IsZero (F.obj (0 : C)) := Functor.map_isZero F (isZero_zero C)
  exact ⟨h0.isoZero, (Functor.map_isZero (tensorLeft _) h0).eq_of_src _ _⟩

end QuadraticMapZero

section SemiringInstances
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- Multiplicative unit instance on `QuadraticIsoClass C`. -/
noncomputable instance instOneQuadraticIsoClass : One (QuadraticIsoClass C) :=
  ⟨QuadraticIsoClass.mk QuadraticObj.one⟩

/-- Multiplication instance on `QuadraticIsoClass C` induced by the symmetric tensor product of
quadratic objects. -/
noncomputable instance instMulQuadraticIsoClass : Mul (QuadraticIsoClass C) :=
  ⟨Quotient.lift₂ (fun Q₁ Q₂ ↦ QuadraticIsoClass.mk (Q₁.tensor Q₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ Quotient.sound ⟨e₁.tensor e₂⟩)⟩

/-- Symmetric tensor product equips `QuadraticIsoClass C` with a `CommMonoid` structure. -/
noncomputable instance instCommMonoidQuadraticIsoClass : CommMonoid (QuadraticIsoClass C) where
  one_mul x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.oneTensorIso⟩
  mul_one x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.tensorOneIso⟩
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun Q₁ Q₂ Q₃ ↦
    Quotient.sound ⟨QuadraticObj.tensorAssocIso Q₁ Q₂ Q₃⟩
  mul_comm x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦
    Quotient.sound ⟨Q₁.tensorCommIso Q₂⟩
  npow := npowRec

/-- Characteristic-free Witt semi-ring: orthogonal sum and symmetric tensor product equip
`QuadraticIsoClass C` with a `CommSemiring` structure without quotienting by hyperbolic
objects. -/
noncomputable instance instCommSemiringQuadraticIsoClass
    [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C] [HasBinaryBiproducts C] :
    CommSemiring (QuadraticIsoClass C) where
  __ := instAddCommMonoidQuadraticIsoClass C
  __ := instCommMonoidQuadraticIsoClass C
  zero_mul x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨QuadraticObj.zeroTensorIso Q⟩
  mul_zero x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨QuadraticObj.tensorZeroIso Q⟩
  left_distrib x y z := Quotient.inductionOn₃ x y z fun Q₁ Q₂ Q₃ ↦
    Quotient.sound ⟨QuadraticObj.tensorOrthSumIso Q₁ Q₂ Q₃⟩
  right_distrib x y z := Quotient.inductionOn₃ x y z fun Q₁ Q₂ Q₃ ↦
    Quotient.sound ⟨QuadraticObj.orthSumTensorIso Q₁ Q₂ Q₃⟩

end SemiringInstances

namespace QuadraticIsoClass

section BasicAPI
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Isometric quadratic objects define the same class in `QuadraticIsoClass C`. -/
theorem mk_eq_of_iso {Q₁ Q₂ : QuadraticObj C} (e : Q₁.Iso Q₂) : mk Q₁ = mk Q₂ := Quotient.sound ⟨e⟩

@[simp] theorem mk_eq_mk_iff {Q₁ Q₂ : QuadraticObj C} : mk Q₁ = mk Q₂ ↔ Nonempty (Q₁.Iso Q₂) :=
  Quotient.eq (r := QuadraticObj.isoSetoid C)

/-- `QuadraticIsoClass.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (C := C)) := Quotient.exists_rep

/-- Induction principle on `QuadraticIsoClass C`. -/
@[elab_as_elim]
theorem induction_on {P : QuadraticIsoClass C → Prop} (x : QuadraticIsoClass C)
    (h : ∀ Q : QuadraticObj C, P (mk Q)) : P x := Quotient.inductionOn x h

section ZeroLemma
variable [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C]

@[simp] theorem mk_zero : mk (QuadraticObj.zero (C := C)) = 0 := rfl

end ZeroLemma

section OrthSumLemma
variable [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

@[simp] theorem mk_orthSum (Q₁ Q₂ : QuadraticObj C) : mk (Q₁.orthSum Q₂) = mk Q₁ + mk Q₂ := rfl

end OrthSumLemma
end BasicAPI

section MulLemmas
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

@[simp] theorem mk_one : mk (QuadraticObj.one (C := C)) = 1 := rfl

@[simp] theorem mk_tensor (Q₁ Q₂ : QuadraticObj C) : mk (Q₁.tensor Q₂) = mk Q₁ * mk Q₂ := rfl

end MulLemmas

section SemiringMaps
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

@[ext] theorem ringHom_ext {S : Type*} [NonAssocSemiring S] {f g : QuadraticIsoClass C →+* S}
    (h : ∀ Q : QuadraticObj C, f (mk Q) = g (mk Q)) : f = g := by
  ext x; exact Quotient.inductionOn x h

/-- The canonical quotient ring homomorphism `QuadraticIsoClass C →+* WittGroup C` sending an
isometry class `[Q]` to its Witt class `[Q]`. -/
noncomputable def toWittGroupRingHom : QuadraticIsoClass C →+* WittGroup C where
  toFun := Quotient.lift WittGroup.mk fun _ _ ⟨e⟩ ↦ WittGroup.mk_eq_of_iso e
  map_one' := WittGroup.mk_one
  map_mul' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ by
    change WittGroup.mk (Q₁.tensor Q₂) = WittGroup.mk Q₁ * WittGroup.mk Q₂
    exact WittGroup.mk_tensor Q₁ Q₂
  map_zero' := WittGroup.mk_zero
  map_add' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ by
    change WittGroup.mk (Q₁.orthSum Q₂) = WittGroup.mk Q₁ + WittGroup.mk Q₂
    exact WittGroup.mk_orthSum Q₁ Q₂

@[simp] theorem toWittGroupRingHom_mk (Q : QuadraticObj C) :
    toWittGroupRingHom (mk Q) = WittGroup.mk Q := rfl

/-- When `2` is invertible in `k`, the canonical projection
`toWittGroupRingHom : QuadraticIsoClass C →+* WittGroup C` is surjective. -/
theorem toWittGroupRingHom_surjective (k : Type w) [CommRing k] [Invertible (2 : k)]
    [Linear k C] [MonoidalLinear k C] :
    Function.Surjective (toWittGroupRingHom (C := C)) := fun x ↦ by
  obtain ⟨Q, rfl⟩ := WittGroup.mk_surjective k x
  exact ⟨mk Q, toWittGroupRingHom_mk Q⟩

section Functoriality
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [RightRigidCategory D] [Preadditive D] [MonoidalPreadditive D]
  [HasZeroObject D] [HasBinaryBiproducts D]

/-- The semi-ring homomorphism `QuadraticIsoClass C →+* QuadraticIsoClass D` induced by a braided
(symmetric) additive strong monoidal functor `F : C ⥤ D`. -/
noncomputable def mapRingHom (F : C ⥤ D) [F.Braided] [F.Additive] :
    QuadraticIsoClass C →+* QuadraticIsoClass D where
  toFun := Quotient.lift (fun Q ↦ mk (Q.map F)) fun _ _ ⟨e⟩ ↦ mk_eq_of_iso (e.map F)
  map_one' := mk_eq_of_iso (QuadraticObj.mapOneIso F)
  map_mul' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦
    mk_eq_of_iso (QuadraticObj.mapTensorIso F Q₁ Q₂)
  map_zero' := mk_eq_of_iso (QuadraticObj.mapZeroIso F)
  map_add' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦
    mk_eq_of_iso (QuadraticObj.mapOrthSumIso F Q₁ Q₂)

@[simp] theorem mapRingHom_mk (F : C ⥤ D) [F.Braided] [F.Additive] (Q : QuadraticObj C) :
    mapRingHom F (mk Q) = mk (Q.map F) := rfl

@[simp] theorem mapRingHom_id : mapRingHom (𝟭 C) = RingHom.id (QuadraticIsoClass C) := by
  ext Q; simp [mk_eq_of_iso Q.mapIdIso]

/-- Functorial composition law for `QuadraticIsoClass.mapRingHom`. -/
theorem mapRingHom_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [SymmetricCategory E] [RightRigidCategory E] [Preadditive E] [MonoidalPreadditive E]
    [HasZeroObject E] [HasBinaryBiproducts E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [F.Additive] [G.Braided] [G.Additive] :
    mapRingHom (F ⋙ G) = (mapRingHom G).comp (mapRingHom F) := by
  ext Q; simp [mk_eq_of_iso (Q.mapCompIso F G)]

/-- Monoidally naturally isomorphic braided additive functors induce the same semi-ring
homomorphism on `QuadraticIsoClass`. -/
theorem mapRingHom_congr {F G : C ⥤ D} [F.Braided] [F.Additive] [G.Braided] [G.Additive]
    (α : F ≅ G) [α.hom.IsMonoidal] : mapRingHom F = mapRingHom G := by
  ext Q; simp [mk_eq_of_iso (QuadraticObj.mapCongrIso α Q)]

/-- `toWittGroupRingHom` commutes naturally with `mapRingHom`. -/
theorem toWittGroupRingHom_comp_mapRingHom (F : C ⥤ D) [F.Braided] [F.Additive] :
    (WittGroup.mapRingHom F).comp (toWittGroupRingHom (C := C)) =
      (toWittGroupRingHom (C := D)).comp (mapRingHom F) := by
  ext Q; simp

@[simp] theorem toWittGroupRingHom_mapRingHom (F : C ⥤ D) [F.Braided] [F.Additive]
    (x : QuadraticIsoClass C) :
    toWittGroupRingHom (mapRingHom F x) = WittGroup.mapRingHom F (toWittGroupRingHom x) :=
  (DFunLike.congr_fun (toWittGroupRingHom_comp_mapRingHom F) x).symm

/-- A symmetric additive monoidal equivalence `e : C ≌ D` induces a semi-ring isomorphism
`QuadraticIsoClass C ≃+* QuadraticIsoClass D`. -/
noncomputable def ringEquivOfSymmetricEquivalence (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] :
    QuadraticIsoClass C ≃+* QuadraticIsoClass D where
  toFun := mapRingHom e.functor
  invFun := mapRingHom e.inverse
  left_inv x := by
    have h : (mapRingHom e.inverse).comp (mapRingHom e.functor) =
        RingHom.id (QuadraticIsoClass C) := by
      rw [← mapRingHom_comp, ← mapRingHom_congr e.unitIso, mapRingHom_id]
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h : (mapRingHom e.functor).comp (mapRingHom e.inverse) =
        RingHom.id (QuadraticIsoClass D) := by
      rw [← mapRingHom_comp, mapRingHom_congr e.counitIso, mapRingHom_id]
    exact DFunLike.congr_fun h y
  map_mul' := (mapRingHom e.functor).map_mul
  map_add' := (mapRingHom e.functor).map_add

@[simp] theorem ringEquivOfSymmetricEquivalence_apply (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] (x : QuadraticIsoClass C) :
    ringEquivOfSymmetricEquivalence e x = mapRingHom e.functor x := rfl

@[simp] theorem ringEquivOfSymmetricEquivalence_symm_apply (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] (y : QuadraticIsoClass D) :
    (ringEquivOfSymmetricEquivalence e).symm y = mapRingHom e.inverse y := rfl

/-- `toWittGroupRingHom` intertwines `QuadraticIsoClass.ringEquivOfSymmetricEquivalence` with
`WittGroup.ringEquivOfSymmetricEquivalence`. -/
theorem toWittGroupRingHom_ringEquivOfSymmetricEquivalence (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive]
    [e.inverse.Braided] [e.inverse.Additive] [e.IsMonoidal] (x : QuadraticIsoClass C) :
    toWittGroupRingHom (ringEquivOfSymmetricEquivalence e x) =
      WittGroup.ringEquivOfSymmetricEquivalence e (toWittGroupRingHom x) := by simp

end Functoriality
end SemiringMaps
end QuadraticIsoClass
end WittSemiRing

/-! ### Non-vacuity, strict semi-ring witnesses, and symmetry separation on `FGModuleCat` -/

section ConcreteWitnesses
namespace QuadraticIsoClass

/-- Over any field `K`, vector-space dimension induces a unital semi-ring homomorphism
`QuadraticIsoClass (FGModuleCat K) →+* ℕ`. -/
noncomputable def finrankHom (K : Type u) [Field K] :
    QuadraticIsoClass (FGModuleCat K) →+* ℕ where
  toFun := Quotient.lift (fun Q ↦ Module.finrank K Q.obj)
    fun _ _ ⟨e⟩ ↦ (FGModuleCat.isoToLinearEquiv e.iso).finrank_eq
  map_one' := by
    change Module.finrank K (QuadraticObj.one (C := FGModuleCat K)).obj = 1
    rw [QuadraticObj.one_obj]
    exact Module.finrank_self K
  map_mul' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ by
    change Module.finrank K ((Q₁.tensor Q₂).obj : FGModuleCat K) =
      Module.finrank K Q₁.obj * Module.finrank K Q₂.obj
    rw [QuadraticObj.tensor_obj]
    exact Module.finrank_tensorProduct
  map_zero' := by
    change Module.finrank K ((QuadraticObj.zero (C := FGModuleCat K)).obj : FGModuleCat K) = 0
    rw [QuadraticObj.zero_obj]
    have : Subsingleton ((0 : FGModuleCat K) : Type u) :=
      FGModuleCat.isZero_iff_subsingleton.mp (isZero_zero (FGModuleCat K))
    exact Module.finrank_zero_of_subsingleton
  map_add' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ by
    change Module.finrank K ((Q₁.orthSum Q₂).obj : FGModuleCat K) =
      Module.finrank K Q₁.obj + Module.finrank K Q₂.obj
    rw [QuadraticObj.orthSum_obj]
    exact FGModuleCat.finrank_biprod K Q₁.obj Q₂.obj

@[simp] theorem finrankHom_mk (K : Type u) [Field K] (Q : QuadraticObj (FGModuleCat K)) :
    finrankHom K (mk Q) = Module.finrank K Q.obj := rfl

/-- Concrete non-vacuity witness: `QuadraticIsoClass (FGModuleCat K)` is nontrivial for every
field `K`. -/
instance instNontrivialQuadraticIsoClassFGModuleCat (K : Type u) [Field K] :
    Nontrivial (QuadraticIsoClass (FGModuleCat K)) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (finrankHom K) h; simp at h1

/-- For every field `K` (including characteristic `2`), `1 : QuadraticIsoClass (FGModuleCat K)`
has no additive inverse, so `QuadraticIsoClass (FGModuleCat K)` is a strict semi-ring. -/
theorem not_exists_one_add_eq_zero_fgModuleCat (K : Type u) [Field K] :
    ¬ ∃ x : QuadraticIsoClass (FGModuleCat K),
      (1 : QuadraticIsoClass (FGModuleCat K)) + x = 0 := by
  rintro ⟨x, hx⟩
  have h1 := congrArg (finrankHom K) hx; simp at h1

end QuadraticIsoClass

/-- The canonical symplectic bilinear form `ω(u, v) = u 0 * v 1 - u 1 * v 0` on
`FGModuleCat.of K (Fin 2 → K)`. -/
noncomputable def symplecticForm (K : Type u) [Field K] :
    FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K) ⟶ 𝟙_ (FGModuleCat K) :=
  ConcreteCategory.ofHom
    (X := FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K))
    (Y := 𝟙_ (FGModuleCat K)) <|
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ u 0 * v 1 - u 1 * v 0
            map_add' := fun v w ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          change (u₁ 0 + u₂ 0) * v 1 - (u₁ 1 + u₂ 1) * v 0 =
            (u₁ 0 * v 1 - u₁ 1 * v 0) + (u₂ 0 * v 1 - u₂ 1 * v 0); ring
        map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
          change (c * u 0) * v 1 - (c * u 1) * v 0 = c * (u 0 * v 1 - u 1 * v 0); ring }

private theorem symplecticForm_apply (K : Type u) [Field K] (u v : Fin 2 → K) :
    (symplecticForm K).hom.hom (u ⊗ₜ[K] v) = u 0 * v 1 - u 1 * v 0 := rfl

/-- Over any field `K`, `symplecticForm K` is skew-symmetric. -/
theorem isSkewSymmetricForm_symplecticForm (K : Type u) [Field K] :
    IsSkewSymmetricForm (symplecticForm K) := by
  rw [isSkewSymmetricForm_iff]
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u v
  have hbr : (β_ (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 2 → K))).hom.hom.hom
      (u ⊗ₜ[K] v) = v ⊗ₜ[K] u := by rw [FGModuleCat.braiding_hom_hom_hom]; rfl
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hbr, symplecticForm_apply]
  change v 0 * u 1 - v 1 * u 0 = -(symplecticForm K).hom.hom (u ⊗ₜ[K] v)
  rw [symplecticForm_apply]; ring

/-- Over any field `K`, `symplecticForm K` is non-singular. -/
theorem isNonsingularForm_symplecticForm (K : Type u) [Field K] :
    IsNonsingularForm (symplecticForm K) := by
  rw [isNonsingularForm_def]
  let V : FGModuleCat K := FGModuleCat.of K (Fin 2 → K)
  let f : V ⟶ Vᘁ := formToRightDual (symplecticForm K)
  let f_lin : (Fin 2 → K) →ₗ[K] Module.Dual K (Fin 2 → K) := f.hom.hom
  have hf_eval : ∀ u v : Fin 2 → K, (f_lin u) v = u 0 * v 1 - u 1 * v 0 := by
    intro u v
    have hev := congrArg
      (fun g : (V ⊗ V : FGModuleCat K) ⟶ 𝟙_ (FGModuleCat K) ↦ g.hom.hom (u ⊗ₜ[K] v))
      (formToRightDual_whiskerRight_comp_evaluation (symplecticForm K))
    have hlhs : ((f ▷ V) ≫ ε_ V Vᘁ).hom.hom (u ⊗ₜ[K] v) = (f_lin u) v :=
      FGModuleCat.FGModuleCatEvaluation_apply K V (f_lin u) v
    exact hlhs.symm.trans (hev.trans (symplecticForm_apply K u v))
  let e0 : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  let g_lin : Module.Dual K (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun φ i ↦ if i = 0 then φ e1 else -φ e0
      map_add' := fun φ₁ φ₂ ↦ by ext i; by_cases hi : i = 0 <;> simp [hi, add_comm]
      map_smul' := fun c φ ↦ by ext i; by_cases hi : i = 0 <;> simp [hi] }
  let g : Vᘁ ⟶ V := FGModuleCat.ofHom g_lin
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro u
    rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FGModuleCat.hom_hom_id, LinearMap.id_apply]
    ext i; fin_cases i
    · change g_lin (f_lin u) 0 = u 0; simp [g_lin, hf_eval, e1]
    · change g_lin (f_lin u) 1 = u 1; simp [g_lin, hf_eval, e0]
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro φ
    let ψ : Module.Dual K (Fin 2 → K) := φ
    apply LinearMap.ext; intro v
    change (f_lin (g_lin ψ)) v = ψ v
    have hfg : (f_lin (g_lin ψ)) v = (g_lin ψ 0) * v 1 - (g_lin ψ 1) * v 0 := hf_eval _ _
    have hg0 : g_lin ψ 0 = ψ e1 := by simp [g_lin]
    have hg1 : g_lin ψ 1 = -ψ e0 := by simp [g_lin]
    rw [hfg, hg0, hg1, neg_mul, sub_neg_eq_add]
    have hv : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    conv_rhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- Over `ℚ`, `symplecticForm ℚ` is NOT symmetric, separating `IsSkewSymmetricForm` from
`IsSymmetricForm`. -/
theorem not_isSymmetricForm_symplecticForm_rat : ¬ IsSymmetricForm (symplecticForm ℚ) := by
  rw [isSymmetricForm_def]; intro h
  let e0 : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
  have hev := congrArg
    (fun g : FGModuleCat.of ℚ (Fin 2 → ℚ) ⊗ FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶
      𝟙_ (FGModuleCat.{0} ℚ) ↦ g.hom.hom (e0 ⊗ₜ[ℚ] e1)) h
  have hbr : (β_ (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ (Fin 2 → ℚ))).hom.hom.hom
      (e0 ⊗ₜ[ℚ] e1) = e1 ⊗ₜ[ℚ] e0 := by rw [FGModuleCat.braiding_hom_hom_hom]; rfl
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hbr, symplecticForm_apply,
    symplecticForm_apply] at hev
  norm_num [e0, e1] at hev

/-- Active parity witness on `FGModuleCat ℚ`: the tensor product of two skew-symmetric forms
`symplecticForm ℚ` is symmetric. -/
theorem isSymmetricForm_tensorForm_symplecticForm_rat :
    IsSymmetricForm (tensorForm (symplecticForm ℚ) (symplecticForm ℚ)) :=
  (isSkewSymmetricForm_symplecticForm ℚ).tensor_symm_of_skew
    (isSkewSymmetricForm_symplecticForm ℚ)

/-- Active parity witness on `FGModuleCat ℚ`: the tensor product of the symmetric unit form and
the skew-symmetric `symplecticForm ℚ` is skew-symmetric. -/
theorem isSkewSymmetricForm_tensorForm_unit_symplecticForm_rat :
    IsSkewSymmetricForm
      (tensorForm (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom (symplecticForm ℚ)) :=
  (QuadraticObj.one (C := FGModuleCat.{0} ℚ)).symm.tensor_skew
    (isSkewSymmetricForm_symplecticForm ℚ)

/-- Over `ZMod 2`, `symplecticForm (ZMod 2)` IS symmetric, illustrating coincidence of symmetry
and skew-symmetry in characteristic `2`. -/
theorem isSymmetricForm_symplecticForm_zmodTwo :
    IsSymmetricForm (symplecticForm (ZMod 2)) :=
  (isSkewSymmetricForm_iff_isSymmetricForm (ZMod 2) (symplecticForm (ZMod 2))).mp
    (isSkewSymmetricForm_symplecticForm (ZMod 2))

/-- The non-singular symmetric quadratic object `(Fin 2 → ZMod 2, symplecticForm (ZMod 2))` in
`FGModuleCat.{0} (ZMod 2)`. -/
noncomputable def symplecticQuadraticObjZModTwo : QuadraticObj (FGModuleCat.{0} (ZMod 2)) where
  obj := FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)
  form := symplecticForm (ZMod 2)
  symm := isSymmetricForm_symplecticForm_zmodTwo
  nonsingular := isNonsingularForm_symplecticForm (ZMod 2)

end ConcreteWitnesses

end CategoryTheory.MonoidalCategory
