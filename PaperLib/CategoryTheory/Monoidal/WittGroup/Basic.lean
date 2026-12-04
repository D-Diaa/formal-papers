/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The Witt Group of a Rigid Braided Monoidal Category

This module formalizes quadratic objects, weakly symmetric objects, the hyperbolic construction,
and the Witt group `WittGroup C` of a right-rigid braided preadditive monoidal category `C`.

## Main declarations

* `CategoryTheory.MonoidalCategory.formToRightDual`,
  `CategoryTheory.MonoidalCategory.formToRightDualLinearEquiv`,
  `CategoryTheory.MonoidalCategory.IsSymmetricForm`,
  `CategoryTheory.MonoidalCategory.IsNonsingularForm`: bilinear forms, symmetry, non-singularity,
  and right-dual transposes.
* `CategoryTheory.MonoidalCategory.formToRightDual_braiding_comp`,
  `CategoryTheory.MonoidalCategory.isSymmetricForm_iff_drinfeldIso_comp_mate`: symmetry via the
  Drinfeld isomorphism `TauCeti.drinfeldIso` and right adjoint mates.
* `CategoryTheory.MonoidalCategory.IsWeaklySymmetricObj`,
  `CategoryTheory.MonoidalCategory.isWeaklySymmetricObj_iff_drinfeldIso_rightDual`,
  `CategoryTheory.MonoidalCategory.isWeaklySymmetricObj_rightDual_iff`: weakly symmetric objects
  and closure under isomorphisms, right duals, biproducts, and braided strong monoidal functors.
* `CategoryTheory.MonoidalCategory.QuadraticObj`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.Iso`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.isWeaklySymmetric`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.zero`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.neg`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.orthSum`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.hyperbolic`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.orthSumNegIsoHyperbolic`: non-singular quadratic
  objects, isometries, orthogonal sums, hyperbolic objects, and `Q ⊥ (-Q) ≅ H(Q.obj)` when `2` is
  invertible.
* `CategoryTheory.MonoidalCategory.WittGroup`,
  `CategoryTheory.MonoidalCategory.WittGroup.mk`,
  `CategoryTheory.MonoidalCategory.WittGroup.lift`,
  `CategoryTheory.MonoidalCategory.WittGroup.mk_eq_mk_iff`,
  `CategoryTheory.MonoidalCategory.WittGroup.mk_eq_zero_iff`,
  `CategoryTheory.MonoidalCategory.WittGroup.mapAddMonoidHom`,
  `CategoryTheory.MonoidalCategory.WittGroup.addEquivOfBraidedEquivalence`,
  `CategoryTheory.MonoidalCategory.WittGroup.nsmul_two_eq_zero_of_sq_eq_neg_one`,
  `CategoryTheory.MonoidalCategory.WittGroup.nsmul_two_eq_zero_of_isPrimitiveRoot_four`: the Witt
  group, universal property, Witt equivalence, braided functoriality, and 2-torsion.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped ZeroObject

namespace CategoryTheory.MonoidalCategory

universe w v u v₂ u₂ v₃ u₃

/-! ### Bilinear forms, symmetry, and right-dual transposes -/

section BilinearForms

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right-dual transpose `h_M(b) : M ⟶ Mᘁ` of a bilinear form `b : M ⊗ M ⟶ 𝟙_ C`,
characterized by `formToRightDual b ▷ M ≫ ε_ M Mᘁ = b`. -/
noncomputable def formToRightDual {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) : M ⟶ Mᘁ :=
  tensorRightHomEquiv M M Mᘁ (𝟙_ C) b ≫ (λ_ Mᘁ).hom

/-- Definitional expansion of `formToRightDual`. -/
theorem formToRightDual_def {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual b = tensorRightHomEquiv M M Mᘁ (𝟙_ C) b ≫ (λ_ Mᘁ).hom :=
  rfl

/-- Evaluating `formToRightDual b` against `M` recovers the bilinear form `b`. -/
@[reassoc (attr := simp)]
theorem formToRightDual_whiskerRight_comp_evaluation {M : C} [HasRightDual M]
    (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual b ▷ M ≫ ε_ M Mᘁ = b := by
  have h := (tensorRightHomEquiv M M Mᘁ (𝟙_ C)).symm_apply_apply b
  simpa [formToRightDual, tensorRightHomEquiv, unitors_inv_equal] using h

/-- Characterization of `formToRightDual b` via evaluation against `M`. -/
theorem formToRightDual_eq_iff {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) (f : M ⟶ Mᘁ) :
    formToRightDual b = f ↔ f ▷ M ≫ ε_ M Mᘁ = b :=
  ⟨fun h ↦ h ▸ formToRightDual_whiskerRight_comp_evaluation b,
   fun hf ↦ ExactPairing.rightHom_ext (X := M) <|
     (formToRightDual_whiskerRight_comp_evaluation b).trans hf.symm⟩

@[simp]
theorem formToRightDual_whiskerRight_evaluation {M : C} [HasRightDual M] (f : M ⟶ Mᘁ) :
    formToRightDual (f ▷ M ≫ ε_ M Mᘁ) = f :=
  (formToRightDual_eq_iff _ _).2 rfl

/-- Pulling back a bilinear form `b` along `f : N ⟶ M` conjugates `formToRightDual b` by `f` and
its right adjoint mate `fᘁ`. -/
theorem formToRightDual_pullback {M N : C} [HasRightDual M] [HasRightDual N]
    (f : N ⟶ M) (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual ((f ⊗ₘ f) ≫ b) = f ≫ formToRightDual b ≫ fᘁ := by
  rw [formToRightDual_eq_iff]
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, ← tensorHom_def_assoc,
    formToRightDual_whiskerRight_comp_evaluation]

/-- A bilinear form `b : M ⊗ M ⟶ 𝟙_ C` is *non-singular* if `formToRightDual b` is an
isomorphism. -/
def IsNonsingularForm {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) : Prop :=
  IsIso (formToRightDual b)

/-- Definitional unfolding of `IsNonsingularForm`. -/
theorem isNonsingularForm_def {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) :
    IsNonsingularForm b ↔ IsIso (formToRightDual b) :=
  Iff.rfl

/-- Pulling back a non-singular form along an isomorphism yields a non-singular form. -/
theorem IsNonsingularForm.pullback_of_isIso {M N : C} [HasRightDual M] [HasRightDual N]
    {b : M ⊗ M ⟶ 𝟙_ C} (hb : IsNonsingularForm b) (f : N ⟶ M) [IsIso f] :
    IsNonsingularForm ((f ⊗ₘ f) ≫ b) := by
  rw [isNonsingularForm_def, formToRightDual_pullback]
  have : IsIso (formToRightDual b) := hb
  have : IsIso (fᘁ) := by
    have h := (asIso f).rightAdjointMate.isIso_hom
    simpa [Iso.rightAdjointMate_hom] using h
  infer_instance

section PreadditiveForms

variable [Preadditive C] [MonoidalPreadditive C]

@[simp]
theorem formToRightDual_zero {M : C} [HasRightDual M] :
    formToRightDual (0 : M ⊗ M ⟶ 𝟙_ C) = 0 := by
  rw [formToRightDual_eq_iff, MonoidalPreadditive.zero_whiskerRight, zero_comp]

@[simp]
theorem formToRightDual_add {M : C} [HasRightDual M] (b₁ b₂ : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual (b₁ + b₂) = formToRightDual b₁ + formToRightDual b₂ := by
  rw [formToRightDual_eq_iff, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    formToRightDual_whiskerRight_comp_evaluation, formToRightDual_whiskerRight_comp_evaluation]

@[simp]
theorem formToRightDual_neg {M : C} [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual (-b) = -formToRightDual b :=
  eq_neg_of_add_eq_zero_left <| by rw [← formToRightDual_add, neg_add_cancel, formToRightDual_zero]

/-- Negating a non-singular bilinear form preserves non-singularity. -/
theorem IsNonsingularForm.neg {M : C} [HasRightDual M] {b : M ⊗ M ⟶ 𝟙_ C}
    (hb : IsNonsingularForm b) : IsNonsingularForm (-b) := by
  rw [isNonsingularForm_def, formToRightDual_neg]
  have : IsIso (formToRightDual b) := hb
  exact ⟨⟨-(inv (formToRightDual b)), by simp, by simp⟩⟩

section LinearForms

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

@[simp]
theorem formToRightDual_smul {M : C} [HasRightDual M] (r : k) (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual (r • b) = r • formToRightDual b := by
  rw [formToRightDual_eq_iff, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    formToRightDual_whiskerRight_comp_evaluation]

/-- The `k`-linear equivalence `(M ⊗ M ⟶ 𝟙_ C) ≃ₗ[k] (M ⟶ Mᘁ)` induced by `formToRightDual`. -/
noncomputable def formToRightDualLinearEquiv (M : C) [HasRightDual M] :
    (M ⊗ M ⟶ 𝟙_ C) ≃ₗ[k] (M ⟶ Mᘁ) :=
  (TauCeti.tensorRightHomLinearEquiv k M M Mᘁ (𝟙_ C)).trans
    (Linear.homCongr k (Iso.refl M) (λ_ Mᘁ))

@[simp]
theorem formToRightDualLinearEquiv_apply (M : C) [HasRightDual M] (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDualLinearEquiv k M b = formToRightDual b := by
  simp [formToRightDualLinearEquiv, formToRightDual, Linear.homCongr_apply]

@[simp]
theorem formToRightDualLinearEquiv_symm_apply (M : C) [HasRightDual M] (f : M ⟶ Mᘁ) :
    (formToRightDualLinearEquiv k M).symm f = f ▷ M ≫ ε_ M Mᘁ := by
  apply (formToRightDualLinearEquiv k M).injective
  simp

end LinearForms

end PreadditiveForms

section SymmetricForms

variable [BraidedCategory C]

/-- A bilinear form `b : M ⊗ M ⟶ 𝟙_ C` is *symmetric* if `(β_ M M).hom ≫ b = b`. -/
def IsSymmetricForm {M : C} (b : M ⊗ M ⟶ 𝟙_ C) : Prop :=
  (β_ M M).hom ≫ b = b

/-- Definitional unfolding of `IsSymmetricForm`. -/
theorem isSymmetricForm_def {M : C} (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSymmetricForm b ↔ (β_ M M).hom ≫ b = b :=
  Iff.rfl

/-- Pulling back a symmetric form along any morphism yields a symmetric form. -/
theorem IsSymmetricForm.pullback {M N : C} {b : M ⊗ M ⟶ 𝟙_ C} (hb : IsSymmetricForm b)
    (f : N ⟶ M) : IsSymmetricForm ((f ⊗ₘ f) ≫ b) := by
  rw [isSymmetricForm_def, ← braiding_naturality_assoc, hb]

theorem isSymmetricForm_zero [Preadditive C] {M : C} : IsSymmetricForm (0 : M ⊗ M ⟶ 𝟙_ C) := by
  rw [isSymmetricForm_def, comp_zero]

theorem IsSymmetricForm.add [Preadditive C] {M : C} {b₁ b₂ : M ⊗ M ⟶ 𝟙_ C}
    (h₁ : IsSymmetricForm b₁) (h₂ : IsSymmetricForm b₂) : IsSymmetricForm (b₁ + b₂) := by
  rw [isSymmetricForm_def, Preadditive.comp_add, h₁, h₂]

theorem IsSymmetricForm.neg [Preadditive C] {M : C} {b : M ⊗ M ⟶ 𝟙_ C}
    (hb : IsSymmetricForm b) : IsSymmetricForm (-b) := by
  rw [isSymmetricForm_def, Preadditive.comp_neg, hb]

theorem IsSymmetricForm.smul {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {M : C} {b : M ⊗ M ⟶ 𝟙_ C} (r : k) (hb : IsSymmetricForm b) : IsSymmetricForm (r • b) := by
  rw [isSymmetricForm_def, Linear.comp_smul, hb]

/-- Precomposing a bilinear form `b` with `(β_ M M).hom` corresponds on right-dual transposes to
taking the right adjoint mate precomposed with `TauCeti.drinfeldIso M`. -/
theorem formToRightDual_braiding_comp {M : C} [HasRightDual M] [HasRightDual Mᘁ]
    (b : M ⊗ M ⟶ 𝟙_ C) :
    formToRightDual ((β_ M M).hom ≫ b) = (TauCeti.drinfeldIso M).hom ≫ (formToRightDual b)ᘁ := by
  rw [formToRightDual_eq_iff, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, TauCeti.drinfeldIso_hom_comp_evaluation,
    braiding_naturality_right_assoc, formToRightDual_whiskerRight_comp_evaluation]

/-- A bilinear form `b : M ⊗ M ⟶ 𝟙_ C` is symmetric if and only if its right-dual transpose
satisfies `(TauCeti.drinfeldIso M).hom ≫ (formToRightDual b)ᘁ = formToRightDual b`. -/
theorem isSymmetricForm_iff_drinfeldIso_comp_mate {M : C} [HasRightDual M] [HasRightDual Mᘁ]
    (b : M ⊗ M ⟶ 𝟙_ C) :
    IsSymmetricForm b ↔ (TauCeti.drinfeldIso M).hom ≫ (formToRightDual b)ᘁ = formToRightDual b := by
  rw [← formToRightDual_braiding_comp, isSymmetricForm_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    rw [← formToRightDual_whiskerRight_comp_evaluation ((β_ M M).hom ≫ b), h,
      formToRightDual_whiskerRight_comp_evaluation]⟩

end SymmetricForms

end BilinearForms

/-! ### Weakly symmetric objects and quadratic objects -/

section WeaklySymmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object `M` with a right dual `Mᘁ` is *weakly symmetric* if
`(β_ Mᘁ M).hom ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ = ε_ M Mᘁ`. -/
def IsWeaklySymmetricObj (M : C) [HasRightDual M] : Prop :=
  (β_ Mᘁ M).hom ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ = ε_ M Mᘁ

/-- Definitional unfolding of `IsWeaklySymmetricObj`. -/
theorem isWeaklySymmetricObj_def (M : C) [HasRightDual M] :
    IsWeaklySymmetricObj M ↔ (β_ Mᘁ M).hom ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ = ε_ M Mᘁ :=
  Iff.rfl

/-- An object `M` is weakly symmetric if and only if the Drinfeld isomorphism on `Mᘁ` equals the
right adjoint mate of the inverse Drinfeld isomorphism on `M`. -/
theorem isWeaklySymmetricObj_iff_drinfeldIso_rightDual (M : C)
    [HasRightDual M] [HasRightDual Mᘁ] [HasRightDual ((Mᘁ : C)ᘁ : C)] :
    IsWeaklySymmetricObj M ↔
      (TauCeti.drinfeldIso Mᘁ).hom = ((TauCeti.drinfeldIso M).inv)ᘁ := by
  constructor
  · intro hM
    refine ExactPairing.rightHom_ext (X := ((Mᘁ : C)ᘁ : C)) ?_
    rw [TauCeti.drinfeldIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
      ← cancel_epi (Mᘁ ◁ (TauCeti.drinfeldIso M).hom), braiding_naturality_right_assoc,
      TauCeti.drinfeldIso_hom_comp_evaluation, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp]
    exact hM
  · intro h
    have h1 := congrArg (fun f : Mᘁ ⟶ (((Mᘁ : C)ᘁ : C)ᘁ : C) ↦
      Mᘁ ◁ (TauCeti.drinfeldIso M).hom ≫ f ▷ ((Mᘁ : C)ᘁ : C) ≫
        ε_ ((Mᘁ : C)ᘁ : C) (((Mᘁ : C)ᘁ : C)ᘁ : C)) h
    rw [TauCeti.drinfeldIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
      braiding_naturality_right_assoc, TauCeti.drinfeldIso_hom_comp_evaluation,
      ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp] at h1
    exact h1

end WeaklySymmetric

/-- In a symmetric monoidal category, every object with a right dual is weakly symmetric. -/
theorem isWeaklySymmetricObj_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (M : C) [HasRightDual M] : IsWeaklySymmetricObj M := by
  rw [isWeaklySymmetricObj_def, SymmetricCategory.symmetry_assoc]

section WeaklySymmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor unit is always weakly symmetric. -/
theorem isWeaklySymmetricObj_tensorUnit [HasRightDual (𝟙_ C)] :
    IsWeaklySymmetricObj (𝟙_ C) := by
  rw [isWeaklySymmetricObj_def]
  simp [braiding_tensorUnit_right, braiding_tensorUnit_left]

/-- Weak symmetry is preserved under isomorphisms. -/
theorem IsWeaklySymmetricObj.of_iso {M N : C} [HasRightDual M] [HasRightDual N]
    (hM : IsWeaklySymmetricObj M) (e : M ≅ N) : IsWeaklySymmetricObj N := by
  rw [isWeaklySymmetricObj_def, ← cancel_epi (e.symm.rightAdjointMate.hom ⊗ₘ e.hom)]
  have h1 : (e.symm.rightAdjointMate.hom ⊗ₘ e.hom) ≫ ε_ N Nᘁ = ε_ M Mᘁ := by
    rw [tensorHom_def, Category.assoc, ← whisker_exchange_assoc, Iso.rightAdjointMate_hom,
      rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, Iso.symm_hom, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp]
  rw [braiding_naturality_assoc, braiding_naturality_assoc, h1, hM]

/-- Weak symmetry is invariant under isomorphisms. -/
theorem isWeaklySymmetricObj_congr {M N : C} [HasRightDual M] [HasRightDual N] (e : M ≅ N) :
    IsWeaklySymmetricObj M ↔ IsWeaklySymmetricObj N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An object is weakly symmetric if and only if its right dual is weakly symmetric. -/
theorem isWeaklySymmetricObj_rightDual_iff (M : C) [HasRightDual M] [HasRightDual Mᘁ] :
    IsWeaklySymmetricObj Mᘁ ↔ IsWeaklySymmetricObj M := by
  rw [isWeaklySymmetricObj_def, isWeaklySymmetricObj_def,
    ← cancel_epi ((TauCeti.drinfeldIso M).hom ▷ Mᘁ), braiding_naturality_left_assoc,
    braiding_naturality_right_assoc, TauCeti.drinfeldIso_hom_comp_evaluation]
  exact cancel_epi (β_ M Mᘁ).hom

/-- The zero object is weakly symmetric in any monoidal preadditive braided category. -/
theorem isWeaklySymmetricObj_zero [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C]
    [HasRightDual (0 : C)] : IsWeaklySymmetricObj (0 : C) :=
  (Functor.map_isZero (tensorLeft (0 : C)ᘁ) (Limits.isZero_zero C)).eq_of_src _ _

/-- Binary biproducts of weakly symmetric objects are weakly symmetric. -/
theorem IsWeaklySymmetricObj.biprod [Preadditive C] [MonoidalPreadditive C]
    {M N : C} [HasRightDual M] [HasRightDual N] [HasBinaryBiproduct M N]
    [HasBinaryBiproduct Mᘁ Nᘁ] [HasRightDual (M ⊞ N)]
    (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N) :
    IsWeaklySymmetricObj (M ⊞ N) := by
  rw [isWeaklySymmetricObj_def]
  let e := TauCeti.rightDualBiprodIso M N
  have hstep : ∀ (Z : C) (p : M ⊞ N ⟶ Z) [HasRightDual Z] (i : Zᘁ ⟶ (M ⊞ N)ᘁ),
      i ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ = Zᘁ ◁ p ≫ ε_ Z Zᘁ →
      IsWeaklySymmetricObj Z →
      i ▷ (M ⊞ N) ≫ (β_ (M ⊞ N)ᘁ (M ⊞ N)).hom ≫ (β_ (M ⊞ N) (M ⊞ N)ᘁ).hom ≫
        ε_ (M ⊞ N) (M ⊞ N)ᘁ = i ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ := by
    intro Z p _ i hi hZ
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, hi,
      ← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc, hZ]
  have hL : (biprod.inl ≫ e.inv) ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ =
      Mᘁ ◁ biprod.fst ≫ ε_ M Mᘁ := by
    rw [TauCeti.inl_rightDualBiprodIso_inv, rightAdjointMate_comp_evaluation]
  have hR : (biprod.inr ≫ e.inv) ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ =
      Nᘁ ◁ biprod.snd ≫ ε_ N Nᘁ := by
    rw [TauCeti.inr_rightDualBiprodIso_inv, rightAdjointMate_comp_evaluation]
  have htot : e.hom ≫ biprod.fst ≫ (biprod.inl ≫ e.inv) +
      e.hom ≫ biprod.snd ≫ (biprod.inr ≫ e.inv) = 𝟙 ((M ⊞ N)ᘁ) := by
    rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
      biprod.total, Category.id_comp, Iso.hom_inv_id]
  have hsum (g : (M ⊞ N)ᘁ ⊗ (M ⊞ N) ⟶ 𝟙_ C) :
      g = (e.hom ≫ biprod.fst) ▷ (M ⊞ N) ≫ ((biprod.inl ≫ e.inv) ▷ (M ⊞ N) ≫ g) +
          (e.hom ≫ biprod.snd) ▷ (M ⊞ N) ≫ ((biprod.inr ≫ e.inv) ▷ (M ⊞ N) ≫ g) := by
    simp only [← comp_whiskerRight_assoc, ← Preadditive.add_comp,
      ← MonoidalPreadditive.add_whiskerRight, Category.assoc, htot, id_whiskerRight,
      Category.id_comp]
  rw [hsum ((β_ (M ⊞ N)ᘁ (M ⊞ N)).hom ≫ (β_ (M ⊞ N) (M ⊞ N)ᘁ).hom ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ),
    hstep M biprod.fst _ hL hM, hstep N biprod.snd _ hR hN, ← hsum (ε_ (M ⊞ N) (M ⊞ N)ᘁ)]

/-- Braided strong monoidal functors preserve weakly symmetric objects. -/
theorem IsWeaklySymmetricObj.map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] {M : C} [HasRightDual M] [HasRightDual (F.obj M)]
    (hM : IsWeaklySymmetricObj M) : IsWeaklySymmetricObj (F.obj M) := by
  rw [isWeaklySymmetricObj_def, ← cancel_epi ((F.mapRightDualIso M).hom ▷ F.obj M),
    braiding_naturality_left_assoc, braiding_naturality_right_assoc,
    F.mapRightDualIso_hom_whiskerRight_evaluation,
    ← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc,
    ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, hM]

end WeaklySymmetric

/-! ### Non-singular quadratic objects and isometries -/

section QuadraticObjects

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A non-singular symmetric quadratic object `(M, b)` in a right-rigid braided monoidal
category `C`. -/
structure QuadraticObj where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The bilinear form `obj ⊗ obj ⟶ 𝟙_ C`. -/
  form : obj ⊗ obj ⟶ 𝟙_ C
  /-- Symmetry of the bilinear form. -/
  symm : IsSymmetricForm form
  /-- Non-singularity of the bilinear form. -/
  nonsingular : IsNonsingularForm form

variable {C}

/-- The canonical isomorphism `Q.obj ≅ Q.objᘁ` induced by the non-singular form of `Q`. -/
noncomputable def QuadraticObj.formIso (Q : QuadraticObj C) : Q.obj ≅ Q.objᘁ :=
  have : IsIso (formToRightDual Q.form) := Q.nonsingular
  asIso (formToRightDual Q.form)

@[simp]
theorem QuadraticObj.formIso_hom (Q : QuadraticObj C) :
    Q.formIso.hom = formToRightDual Q.form :=
  rfl

/-- Every object underlying a non-singular symmetric quadratic object is weakly symmetric. -/
theorem QuadraticObj.isWeaklySymmetric (Q : QuadraticObj C) : IsWeaklySymmetricObj Q.obj := by
  rw [isWeaklySymmetricObj_def, ← cancel_epi (Q.formIso.hom ▷ Q.obj),
    braiding_naturality_left_assoc, braiding_naturality_right_assoc, QuadraticObj.formIso_hom,
    formToRightDual_whiskerRight_comp_evaluation, Q.symm, Q.symm]

/-- An isometry between two non-singular quadratic objects `Q₁` and `Q₂`. -/
@[ext]
structure QuadraticObj.Iso (Q₁ Q₂ : QuadraticObj C) where
  /-- The underlying isomorphism `Q₁.obj ≅ Q₂.obj`. -/
  iso : Q₁.obj ≅ Q₂.obj
  /-- Preservation of the bilinear form. -/
  map_form : (iso.hom ⊗ₘ iso.hom) ≫ Q₂.form = Q₁.form

namespace QuadraticObj.Iso

/-- The identity isometry on `Q`. -/
@[simps]
def refl (Q : QuadraticObj C) : Q.Iso Q where
  iso := CategoryTheory.Iso.refl Q.obj
  map_form := by simp

/-- The inverse of an isometry. -/
@[simps]
def symm {Q₁ Q₂ : QuadraticObj C} (e : Q₁.Iso Q₂) : Q₂.Iso Q₁ where
  iso := e.iso.symm
  map_form := by
    rw [← e.map_form, tensorHom_comp_tensorHom_assoc, Iso.symm_hom, e.iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]

/-- Composition of isometries. -/
@[simps]
def trans {Q₁ Q₂ Q₃ : QuadraticObj C} (e₁ : Q₁.Iso Q₂) (e₂ : Q₂.Iso Q₃) : Q₁.Iso Q₃ where
  iso := e₁.iso ≪≫ e₂.iso
  map_form := by
    rw [CategoryTheory.Iso.trans_hom, ← tensorHom_comp_tensorHom_assoc, e₂.map_form, e₁.map_form]

end QuadraticObj.Iso

end QuadraticObjects

/-- The isometry equivalence relation on `QuadraticObj C`. -/
def QuadraticObj.isoSetoid (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] : Setoid (QuadraticObj C) where
  r Q₁ Q₂ := Nonempty (Q₁.Iso Q₂)
  iseqv := ⟨fun Q ↦ ⟨.refl Q⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-! ### Orthogonal sums, negation, and hyperbolic objects -/

section OrthSumAndHyperbolic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- Negation `(M, -b)` of a non-singular quadratic object. -/
@[simps obj form]
def QuadraticObj.neg (Q : QuadraticObj C) : QuadraticObj C where
  obj := Q.obj
  form := -Q.form
  symm := Q.symm.neg
  nonsingular := Q.nonsingular.neg

@[simp]
theorem QuadraticObj.neg_neg (Q : QuadraticObj C) : Q.neg.neg = Q := by
  cases Q with
  | mk obj form symm nonsingular =>
    dsimp only [QuadraticObj.neg]
    congr
    exact _root_.neg_neg form

/-- Negation preserves isometries. -/
@[simps]
def QuadraticObj.Iso.neg {Q₁ Q₂ : QuadraticObj C} (e : Q₁.Iso Q₂) : Q₁.neg.Iso Q₂.neg where
  iso := e.iso
  map_form := by simp [QuadraticObj.neg, Preadditive.comp_neg, e.map_form]

omit [BraidedCategory C] in
/-- The right dual of a zero object is zero. -/
theorem isZero_rightDual_zero [HasZeroObject C] : IsZero ((0 : C)ᘁ) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (𝟙 (0 : C))ᘁ = 0 := by rw [Limits.id_zero, TauCeti.rightAdjointMate_zero]
  rw [rightAdjointMate_id] at h
  exact h

/-- The zero quadratic object `(0, 0)`. -/
@[simps obj form]
noncomputable def QuadraticObj.zero [HasZeroObject C] : QuadraticObj C where
  obj := 0
  form := 0
  symm := isSymmetricForm_zero
  nonsingular := by
    rw [isNonsingularForm_def, formToRightDual_zero]
    exact ⟨⟨0, (Limits.isZero_zero C).eq_of_src _ _, isZero_rightDual_zero.eq_of_src _ _⟩⟩

section BinaryBiproducts

variable [HasBinaryBiproducts C]

/-- The orthogonal sum `Q₁ ⊥ Q₂` of two non-singular quadratic objects on `Q₁.obj ⊞ Q₂.obj`. -/
@[simps obj form]
noncomputable def QuadraticObj.orthSum (Q₁ Q₂ : QuadraticObj C) : QuadraticObj C where
  obj := Q₁.obj ⊞ Q₂.obj
  form := (biprod.fst ⊗ₘ biprod.fst) ≫ Q₁.form + (biprod.snd ⊗ₘ biprod.snd) ≫ Q₂.form
  symm := (Q₁.symm.pullback biprod.fst).add (Q₂.symm.pullback biprod.snd)
  nonsingular := by
    rw [isNonsingularForm_def]
    have hmap : formToRightDual ((biprod.fst ⊗ₘ biprod.fst) ≫ Q₁.form +
          (biprod.snd ⊗ₘ biprod.snd) ≫ Q₂.form) ≫
          (TauCeti.rightDualBiprodIso Q₁.obj Q₂.obj).hom =
        biprod.map (formToRightDual Q₁.form) (formToRightDual Q₂.form) := by
      rw [formToRightDual_add, formToRightDual_pullback, formToRightDual_pullback]
      apply biprod.hom_ext
      · simp only [Preadditive.add_comp, Category.assoc, TauCeti.rightDualBiprodIso_hom_fst,
          ← comp_rightAdjointMate, biprod.inl_fst, biprod.inl_snd, rightAdjointMate_id,
          TauCeti.rightAdjointMate_zero, Category.comp_id, comp_zero, add_zero, biprod.map_fst]
      · simp only [Preadditive.add_comp, Category.assoc, TauCeti.rightDualBiprodIso_hom_snd,
          ← comp_rightAdjointMate, biprod.inr_fst, biprod.inr_snd, rightAdjointMate_id,
          TauCeti.rightAdjointMate_zero, Category.comp_id, comp_zero, zero_add, biprod.map_snd]
    have : IsIso (formToRightDual Q₁.form) := Q₁.nonsingular
    have : IsIso (formToRightDual Q₂.form) := Q₂.nonsingular
    have hbip : IsIso (biprod.map (formToRightDual Q₁.form) (formToRightDual Q₂.form)) :=
      (biprod.mapIso Q₁.formIso Q₂.formIso).isIso_hom
    rw [← hmap] at hbip
    exact IsIso.of_isIso_comp_right _ (TauCeti.rightDualBiprodIso Q₁.obj Q₂.obj).hom

/-- Orthogonal sum of isometries. -/
@[simps]
noncomputable def QuadraticObj.Iso.orthSum {Q₁ Q₁' Q₂ Q₂' : QuadraticObj C}
    (e₁ : Q₁.Iso Q₁') (e₂ : Q₂.Iso Q₂') : (Q₁.orthSum Q₂).Iso (Q₁'.orthSum Q₂') where
  iso := biprod.mapIso e₁.iso e₂.iso
  map_form := by
    dsimp only [QuadraticObj.orthSum]
    rw [biprod.mapIso_hom, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, biprod.map_fst, biprod.map_snd,
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, e₁.map_form, e₂.map_form]

/-- Commutativity isometry `Q₁ ⊥ Q₂ ≅ Q₂ ⊥ Q₁`. -/
@[simps]
noncomputable def QuadraticObj.orthSumCommIso (Q₁ Q₂ : QuadraticObj C) :
    (Q₁.orthSum Q₂).Iso (Q₂.orthSum Q₁) where
  iso := biprod.braiding Q₁.obj Q₂.obj
  map_form := by
    dsimp only [QuadraticObj.orthSum]
    rw [biprod.braiding_hom, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, biprod.lift_fst, biprod.lift_snd, add_comm]

/-- Associativity isometry `(Q₁ ⊥ Q₂) ⊥ Q₃ ≅ Q₁ ⊥ (Q₂ ⊥ Q₃)`. -/
@[simps]
noncomputable def QuadraticObj.orthSumAssocIso (Q₁ Q₂ Q₃ : QuadraticObj C) :
    ((Q₁.orthSum Q₂).orthSum Q₃).Iso (Q₁.orthSum (Q₂.orthSum Q₃)) where
  iso := biprod.associator Q₁.obj Q₂.obj Q₃.obj
  map_form := by
    dsimp only [QuadraticObj.orthSum]
    simp only [biprod.associator_hom, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      biprod.lift_fst, biprod.lift_snd, biprod.lift_snd_assoc, add_assoc]

/-- Left unitor isomorphism `0 ⊞ X ≅ X`. -/
noncomputable def zeroBiprodIso [HasZeroObject C] (X : C) : (0 : C) ⊞ X ≅ X where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    have h0 : (biprod.fst : (0 : C) ⊞ X ⟶ 0) ≫ (biprod.inl : 0 ⟶ (0 : C) ⊞ X) = 0 := by
      rw [(Limits.isZero_zero C).eq_of_tgt biprod.fst 0, zero_comp]
    simpa [h0] using biprod.total (X := (0 : C)) (Y := X)
  inv_hom_id := biprod.inr_snd

/-- Right unitor isomorphism `X ⊞ 0 ≅ X`. -/
noncomputable def biprodZeroIso [HasZeroObject C] (X : C) : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    have h0 : (biprod.snd : X ⊞ (0 : C) ⟶ 0) ≫ (biprod.inr : 0 ⟶ X ⊞ (0 : C)) = 0 := by
      rw [(Limits.isZero_zero C).eq_of_tgt biprod.snd 0, zero_comp]
    simpa [h0] using biprod.total (X := X) (Y := (0 : C))
  inv_hom_id := biprod.inl_fst

/-- Left unitor isometry `0 ⊥ Q ≅ Q`. -/
@[simps]
noncomputable def QuadraticObj.zeroOrthSumIso [HasZeroObject C] (Q : QuadraticObj C) :
    (QuadraticObj.zero.orthSum Q).Iso Q where
  iso := zeroBiprodIso Q.obj
  map_form := by simp [QuadraticObj.orthSum, QuadraticObj.zero, zeroBiprodIso]

/-- Right unitor isometry `Q ⊥ 0 ≅ Q`. -/
@[simps]
noncomputable def QuadraticObj.orthSumZeroIso [HasZeroObject C] (Q : QuadraticObj C) :
    (Q.orthSum QuadraticObj.zero).Iso Q where
  iso := biprodZeroIso Q.obj
  map_form := by simp [QuadraticObj.orthSum, QuadraticObj.zero, biprodZeroIso]

omit [MonoidalPreadditive C] in
/-- The canonical hyperbolic bilinear form on `M ⊞ Mᘁ`. -/
noncomputable def hyperbolicForm (M : C) : (M ⊞ Mᘁ) ⊗ (M ⊞ Mᘁ) ⟶ 𝟙_ C :=
  (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ +
    (biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ

omit [MonoidalPreadditive C] in
/-- Definitional unfolding of `hyperbolicForm`. -/
theorem hyperbolicForm_def (M : C) :
    hyperbolicForm M =
      (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ +
        (biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ :=
  rfl

/-- The hyperbolic quadratic object `H(M)` associated to a weakly symmetric object `M`. -/
@[simps obj form]
noncomputable def QuadraticObj.hyperbolic (M : C) (hM : IsWeaklySymmetricObj M) :
    QuadraticObj C where
  obj := M ⊞ Mᘁ
  form := hyperbolicForm M
  symm := by
    rw [isSymmetricForm_def, hyperbolicForm_def, Preadditive.comp_add,
      ← braiding_naturality_assoc, ← braiding_naturality_assoc, hM, add_comm]
  nonsingular := by
    rw [isNonsingularForm_def]
    have hmap : formToRightDual (hyperbolicForm M) ≫
          (TauCeti.rightDualBiprodIso M Mᘁ).hom =
        (biprod.braiding M Mᘁ).hom ≫ biprod.map (𝟙 Mᘁ) (TauCeti.drinfeldIso M).hom := by
      apply biprod.hom_ext
      · rw [Category.assoc, Category.assoc, TauCeti.rightDualBiprodIso_hom_fst, biprod.map_fst,
          Category.comp_id, biprod.braiding_hom, biprod.lift_fst]
        refine ExactPairing.rightHom_ext (X := M) ?_
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, formToRightDual_whiskerRight_comp_evaluation,
          hyperbolicForm_def, Preadditive.comp_add]
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          biprod.inl_fst, biprod.inl_snd, MonoidalPreadditive.tensor_zero, zero_comp, add_zero,
          tensorHom_id]
      · rw [Category.assoc, Category.assoc, TauCeti.rightDualBiprodIso_hom_snd, biprod.map_snd,
          biprod.braiding_hom, biprod.lift_snd_assoc]
        refine ExactPairing.rightHom_ext (X := Mᘁ) ?_
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, formToRightDual_whiskerRight_comp_evaluation,
          hyperbolicForm_def, Preadditive.comp_add]
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          biprod.inr_fst, biprod.inr_snd, MonoidalPreadditive.tensor_zero, zero_comp, zero_add,
          tensorHom_id, comp_whiskerRight, Category.assoc, TauCeti.drinfeldIso_hom_comp_evaluation]
    have hbip : IsIso ((biprod.braiding M Mᘁ).hom ≫
        biprod.map (𝟙 Mᘁ) (TauCeti.drinfeldIso M).hom) :=
      ((biprod.braiding M Mᘁ) ≪≫
        biprod.mapIso (CategoryTheory.Iso.refl Mᘁ) (TauCeti.drinfeldIso M)).isIso_hom
    rw [← hmap] at hbip
    exact IsIso.of_isIso_comp_right _ (TauCeti.rightDualBiprodIso M Mᘁ).hom

/-- Functoriality of `QuadraticObj.hyperbolic` on isomorphisms: `e : M ≅ N` induces `H(M) ≅ H(N)`
via `e ⊞ (e⁻¹)ᘁ`. -/
@[simps]
noncomputable def QuadraticObj.hyperbolicIsoOfIso {M N : C} (e : M ≅ N)
    (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N) :
    (QuadraticObj.hyperbolic M hM).Iso (QuadraticObj.hyperbolic N hN) where
  iso := biprod.mapIso e e.symm.rightAdjointMate
  map_form := by
    have h1 : (e.symm.rightAdjointMate.hom ⊗ₘ e.hom) ≫ ε_ N Nᘁ = ε_ M Mᘁ := by
      rw [tensorHom_def, Category.assoc, ← whisker_exchange_assoc, Iso.rightAdjointMate_hom,
        rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, Iso.symm_hom, Iso.hom_inv_id,
        whiskerLeft_id, Category.id_comp]
    have h2 : (e.hom ⊗ₘ e.symm.rightAdjointMate.hom) ≫ (β_ N Nᘁ).hom ≫ ε_ N Nᘁ =
        (β_ M Mᘁ).hom ≫ ε_ M Mᘁ := by
      rw [braiding_naturality_assoc, h1]
    dsimp only [QuadraticObj.hyperbolic, hyperbolicForm_def]
    rw [biprod.mapIso_hom, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, biprod.map_fst, biprod.map_snd,
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, h1, h2]

/-- The hyperbolic object on `0` is isometric to `QuadraticObj.zero`. -/
noncomputable def QuadraticObj.hyperbolicZeroIso [HasZeroObject C] :
    (QuadraticObj.hyperbolic (0 : C) isWeaklySymmetricObj_zero).Iso QuadraticObj.zero := by
  have h0b : IsZero ((0 : C) ⊞ (0 : C)ᘁ) :=
    (Limits.isZero_zero C).of_iso (zeroBiprodIso (0 : C)ᘁ ≪≫ isZero_rightDual_zero.isoZero)
  exact ⟨h0b.isoZero, (Functor.map_isZero (tensorLeft _) h0b).eq_of_src _ _⟩

/-- Middle-swap isomorphism `(A ⊞ B) ⊞ (C' ⊞ D') ≅ (A ⊞ C') ⊞ (B ⊞ D')`. -/
noncomputable def biprodFourSwap (A B C' D' : C) :
    (A ⊞ B) ⊞ (C' ⊞ D') ≅ (A ⊞ C') ⊞ (B ⊞ D') :=
  biprod.associator A B (C' ⊞ D') ≪≫
    biprod.mapIso (CategoryTheory.Iso.refl A)
      ((biprod.associator B C' D').symm ≪≫
        biprod.mapIso (biprod.braiding B C') (CategoryTheory.Iso.refl D') ≪≫
        biprod.associator C' B D') ≪≫
    (biprod.associator A C' (B ⊞ D')).symm

/-- Additivity of the hyperbolic construction: `H(M ⊞ N) ≅ H(M) ⊥ H(N)`. -/
noncomputable def QuadraticObj.hyperbolicBiprodIso (M N : C)
    (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N) :
    (QuadraticObj.hyperbolic (M ⊞ N) (hM.biprod hN)).Iso
      ((QuadraticObj.hyperbolic M hM).orthSum (QuadraticObj.hyperbolic N hN)) where
  iso := biprod.mapIso (CategoryTheory.Iso.refl (M ⊞ N)) (TauCeti.rightDualBiprodIso M N) ≪≫
    biprodFourSwap M N Mᘁ Nᘁ
  map_form := by
    let e := TauCeti.rightDualBiprodIso M N
    let f := (biprod.mapIso (CategoryTheory.Iso.refl (M ⊞ N)) e ≪≫
      biprodFourSwap M N Mᘁ Nᘁ).hom
    have hf11 : f ≫ biprod.fst ≫ biprod.fst = biprod.fst ≫ biprod.fst := by
      simp [f, biprodFourSwap]
    have hf12 : f ≫ biprod.fst ≫ biprod.snd = biprod.snd ≫ e.hom ≫ biprod.fst := by
      simp [f, biprodFourSwap]
    have hf21 : f ≫ biprod.snd ≫ biprod.fst = biprod.fst ≫ biprod.snd := by
      simp [f, biprodFourSwap]
    have hf22 : f ≫ biprod.snd ≫ biprod.snd = biprod.snd ≫ e.hom ≫ biprod.snd := by
      simp [f, biprodFourSwap]
    have hev : (e.hom ≫ biprod.fst ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ +
        (e.hom ≫ biprod.snd ⊗ₘ biprod.snd) ≫ ε_ N Nᘁ = ε_ (M ⊞ N) (M ⊞ N)ᘁ := by
      have h1 : (e.hom ≫ biprod.fst ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ =
          ((e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv)) ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ := by
        rw [comp_whiskerRight_assoc, TauCeti.inl_rightDualBiprodIso_inv,
          rightAdjointMate_comp_evaluation, ← tensorHom_def_assoc]
      have h2 : (e.hom ≫ biprod.snd ⊗ₘ biprod.snd) ≫ ε_ N Nᘁ =
          ((e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv)) ▷ (M ⊞ N) ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ := by
        rw [comp_whiskerRight_assoc, TauCeti.inr_rightDualBiprodIso_inv,
          rightAdjointMate_comp_evaluation, ← tensorHom_def_assoc]
      have htot : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
          (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 ((M ⊞ N)ᘁ) := by
        simp only [Category.assoc]
        rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
          biprod.total, Category.id_comp, Iso.hom_inv_id]
      rw [h1, h2, ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight, htot,
        id_whiskerRight, Category.id_comp]
    have hbev : (biprod.fst ⊗ₘ e.hom ≫ biprod.fst) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ +
        (biprod.snd ⊗ₘ e.hom ≫ biprod.snd) ≫ (β_ N Nᘁ).hom ≫ ε_ N Nᘁ =
        (β_ (M ⊞ N) (M ⊞ N)ᘁ).hom ≫ ε_ (M ⊞ N) (M ⊞ N)ᘁ := by
      rw [← hev, Preadditive.comp_add, ← braiding_naturality_assoc, ← braiding_naturality_assoc]
    dsimp only [QuadraticObj.orthSum, QuadraticObj.hyperbolic]
    change (f ⊗ₘ f) ≫ ((biprod.fst ⊗ₘ biprod.fst) ≫ hyperbolicForm M +
        (biprod.snd ⊗ₘ biprod.snd) ≫ hyperbolicForm N) = hyperbolicForm (M ⊞ N)
    simp only [hyperbolicForm_def, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      hf11, hf12, hf21, hf22]
    rw [add_add_add_comm]
    congr 1
    · rw [← hev, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc]
    · rw [← hbev, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc]

/-- When `2` is invertible in `k`, every non-singular quadratic object satisfies
`Q ⊥ (-Q) ≅ H(Q.obj)`. -/
noncomputable def QuadraticObj.orthSumNegIsoHyperbolic (k : Type w) [CommRing k]
    [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C] (Q : QuadraticObj C) :
    (Q.orthSum Q.neg).Iso (QuadraticObj.hyperbolic Q.obj Q.isWeaklySymmetric) := by
  have smulL {W X Y Z : C} (r : k) (a : W ⟶ X) (b : Y ⟶ Z) : (r • a) ⊗ₘ b = r • (a ⊗ₘ b) := by
    simp [tensorHom_def]
  have smulR {W X Y Z : C} (r : k) (a : W ⟶ X) (b : Y ⟶ Z) : a ⊗ₘ (r • b) = r • (a ⊗ₘ b) := by
    simp [tensorHom_def]
  let h : Q.obj ⟶ Q.objᘁ := Q.formIso.hom
  let hinv : Q.objᘁ ⟶ Q.obj := Q.formIso.inv
  let half : k := ⅟(2 : k)
  have h2 : half + half = (1 : k) := by
    have : (2 : k) * half = 1 := mul_invOf_self 2
    simpa [two_mul] using this
  let u : Q.obj ⊞ Q.obj ⟶ Q.obj ⊞ Q.objᘁ :=
    biprod.lift (biprod.fst + biprod.snd) (half • ((biprod.fst - biprod.snd) ≫ h))
  let v : Q.obj ⊞ Q.objᘁ ⟶ Q.obj ⊞ Q.obj :=
    biprod.lift (half • biprod.fst + biprod.snd ≫ hinv) (half • biprod.fst - biprod.snd ≫ hinv)
  have huv : u ≫ v = 𝟙 (Q.obj ⊞ Q.obj) := by
    apply biprod.hom_ext
    · rw [Category.assoc, Category.id_comp, biprod.lift_fst, Preadditive.comp_add,
        Linear.comp_smul, biprod.lift_fst, biprod.lift_snd_assoc, Linear.smul_comp,
        Category.assoc, Q.formIso.hom_inv_id, Category.comp_id, smul_add, smul_sub,
        add_add_sub_cancel, ← add_smul, h2, one_smul]
    · rw [Category.assoc, Category.id_comp, biprod.lift_snd, Preadditive.comp_sub,
        Linear.comp_smul, biprod.lift_fst, biprod.lift_snd_assoc, Linear.smul_comp,
        Category.assoc, Q.formIso.hom_inv_id, Category.comp_id, smul_add, smul_sub,
        add_sub_sub_cancel, ← add_smul, h2, one_smul]
  have hvu : v ≫ u = 𝟙 (Q.obj ⊞ Q.objᘁ) := by
    apply biprod.hom_ext
    · rw [Category.assoc, Category.id_comp, biprod.lift_fst, Preadditive.comp_add,
        biprod.lift_fst, biprod.lift_snd, add_add_sub_cancel, ← add_smul, h2, one_smul]
    · rw [Category.assoc, Category.id_comp, biprod.lift_snd, Linear.comp_smul,
        Preadditive.sub_comp, Preadditive.comp_sub, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, Q.formIso.inv_hom_id,
        Category.comp_id, add_sub_sub_cancel, ← two_smul k, smul_smul, invOf_mul_self, one_smul]
  refine ⟨⟨u, v, huv, hvu⟩, ?_⟩
  change (u ⊗ₘ u) ≫ hyperbolicForm Q.obj = (Q.orthSum Q.neg).form
  have hfst : u ≫ biprod.fst = biprod.fst + biprod.snd := biprod.lift_fst _ _
  have hsnd : u ≫ biprod.snd = half • ((biprod.fst - biprod.snd) ≫ h) := biprod.lift_snd _ _
  have hterm1 : (u ⊗ₘ u) ≫ (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ Q.obj Q.objᘁ =
      half • (((biprod.fst - biprod.snd) ⊗ₘ (biprod.fst + biprod.snd)) ≫ Q.form) := by
    rw [tensorHom_comp_tensorHom_assoc, hsnd, hfst, smulL, Linear.smul_comp]
    congr 1
    rw [← Category.comp_id (biprod.fst + biprod.snd), ← tensorHom_comp_tensorHom_assoc,
      tensorHom_id, Category.comp_id]
    dsimp only [h]
    rw [QuadraticObj.formIso_hom, formToRightDual_whiskerRight_comp_evaluation]
  have hterm2 : (u ⊗ₘ u) ≫ (biprod.fst ⊗ₘ biprod.snd) ≫ (β_ Q.obj Q.objᘁ).hom ≫ ε_ Q.obj Q.objᘁ =
      half • (((biprod.fst + biprod.snd) ⊗ₘ (biprod.fst - biprod.snd)) ≫ Q.form) := by
    rw [tensorHom_comp_tensorHom_assoc, hfst, hsnd, smulR, Linear.smul_comp]
    congr 1
    rw [← Category.comp_id (biprod.fst + biprod.snd), ← tensorHom_comp_tensorHom_assoc,
      id_tensorHom, Category.comp_id, braiding_naturality_right_assoc]
    dsimp only [h]
    rw [QuadraticObj.formIso_hom, formToRightDual_whiskerRight_comp_evaluation, Q.symm]
  have halg : (biprod.fst (X := Q.obj) (Y := Q.obj) - biprod.snd) ⊗ₘ
        (biprod.fst (X := Q.obj) (Y := Q.obj) + biprod.snd) +
      (biprod.fst + biprod.snd) ⊗ₘ (biprod.fst - biprod.snd) =
      (2 : k) • (biprod.fst ⊗ₘ biprod.fst - biprod.snd ⊗ₘ biprod.snd) := by
    have hnL {X Y : C} (a : Q.obj ⊞ Q.obj ⟶ X) (b : Q.obj ⊞ Q.obj ⟶ Y) :
        (-a) ⊗ₘ b = -(a ⊗ₘ b) := by
      rw [← neg_one_smul k a, smulL, neg_one_smul]
    have hnR {X Y : C} (a : Q.obj ⊞ Q.obj ⟶ X) (b : Q.obj ⊞ Q.obj ⟶ Y) :
        a ⊗ₘ (-b) = -(a ⊗ₘ b) := by
      rw [← neg_one_smul k b, smulR, neg_one_smul]
    simp only [sub_eq_add_neg, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      hnL, hnR, two_smul]
    abel
  dsimp only [QuadraticObj.orthSum, QuadraticObj.neg]
  rw [hyperbolicForm_def, Preadditive.comp_add, hterm1, hterm2, ← smul_add,
    ← Preadditive.add_comp, halg, Linear.smul_comp, smul_smul, invOf_mul_self, one_smul,
    Preadditive.sub_comp, Preadditive.comp_neg, sub_eq_add_neg]

end BinaryBiproducts

end OrthSumAndHyperbolic

/-! ### The Witt group $W(\mathcal{C})$ -/

/-- Isometry classes of non-singular quadratic objects in `C`, forming an `AddCommMonoid` under
orthogonal sum. -/
def QuadraticIsoClass (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] : Type (max u v) :=
  Quotient (QuadraticObj.isoSetoid C)

/-- The canonical projection `QuadraticObj C → QuadraticIsoClass C`. -/
def QuadraticIsoClass.mk {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (Q : QuadraticObj C) : QuadraticIsoClass C :=
  Quotient.mk (QuadraticObj.isoSetoid C) Q

section WittGroupDef

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-- Zero instance on `QuadraticIsoClass C`. -/
noncomputable instance instZeroQuadraticIsoClass : Zero (QuadraticIsoClass C) :=
  ⟨QuadraticIsoClass.mk QuadraticObj.zero⟩

/-- Addition instance on `QuadraticIsoClass C` induced by orthogonal sum. -/
noncomputable instance instAddQuadraticIsoClass : Add (QuadraticIsoClass C) :=
  ⟨Quotient.lift₂ (fun Q₁ Q₂ ↦ QuadraticIsoClass.mk (Q₁.orthSum Q₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ Quotient.sound ⟨e₁.orthSum e₂⟩)⟩

/-- Orthogonal sum equips `QuadraticIsoClass C` with an `AddCommMonoid` structure. -/
noncomputable instance instAddCommMonoidQuadraticIsoClass :
    AddCommMonoid (QuadraticIsoClass C) where
  zero_add x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.zeroOrthSumIso⟩
  add_zero x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.orthSumZeroIso⟩
  add_assoc x y z := Quotient.inductionOn₃ x y z fun Q₁ Q₂ Q₃ ↦
    Quotient.sound ⟨QuadraticObj.orthSumAssocIso Q₁ Q₂ Q₃⟩
  add_comm x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦
    Quotient.sound ⟨QuadraticObj.orthSumCommIso Q₁ Q₂⟩
  nsmul := nsmulRec

/-- The subgroup of the Grothendieck group `K_0(Q(C))` generated by hyperbolic quadratic objects. -/
noncomputable def hyperbolicSubgroup :
    AddSubgroup (Algebra.GrothendieckAddGroup (QuadraticIsoClass C)) :=
  AddSubgroup.closure
    {x | ∃ (M : C) (hM : IsWeaklySymmetricObj M),
      Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk (QuadraticObj.hyperbolic M hM)) = x}

/-- The Witt group `W(C) = K_0(Q(C)) / Im(K_0(H))` of a right-rigid braided preadditive monoidal
category `C` with a zero object and binary biproducts. -/
def WittGroup : Type (max u v) :=
  Algebra.GrothendieckAddGroup (QuadraticIsoClass C) ⧸ hyperbolicSubgroup C

/-- The additive commutative group structure on `WittGroup C`. -/
noncomputable instance instAddCommGroupWittGroup : AddCommGroup (WittGroup C) :=
  QuotientAddGroup.Quotient.addCommGroup (hyperbolicSubgroup C)

variable {C}

namespace WittGroup

/-- The canonical map sending a non-singular quadratic object to its Witt class. -/
noncomputable def mk (Q : QuadraticObj C) : WittGroup C :=
  QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q))

/-- Isometric quadratic objects define the same class in `WittGroup C`. -/
theorem mk_eq_of_iso {Q₁ Q₂ : QuadraticObj C} (e : Q₁.Iso Q₂) : mk Q₁ = mk Q₂ :=
  congrArg (fun x : QuadraticIsoClass C ↦
    (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of x) : WittGroup C))
    (Quotient.sound ⟨e⟩)

@[simp]
theorem mk_zero : mk (QuadraticObj.zero (C := C)) = 0 := by
  change (QuotientAddGroup.mk
    (Algebra.GrothendieckAddGroup.of (0 : QuadraticIsoClass C)) : WittGroup C) = 0
  rw [map_zero]
  rfl

@[simp]
theorem mk_orthSum (Q₁ Q₂ : QuadraticObj C) : mk (Q₁.orthSum Q₂) = mk Q₁ + mk Q₂ := by
  change (QuotientAddGroup.mk
    (Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁ + QuadraticIsoClass.mk Q₂)) :
    WittGroup C) = _
  rw [map_add]
  rfl

@[simp]
theorem mk_hyperbolic (M : C) (hM : IsWeaklySymmetricObj M) :
    mk (QuadraticObj.hyperbolic M hM) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨M, hM, rfl⟩)

/-- Every element of `WittGroup C` is a difference of two classes `mk Q₁ - mk Q₂`. -/
theorem exists_sub (x : WittGroup C) : ∃ Q₁ Q₂ : QuadraticObj C, mk Q₁ - mk Q₂ = x := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction g using AddLocalization.ind with
  | _ p =>
    rcases p with ⟨a, ⟨b, _⟩⟩
    obtain ⟨Q₁, rfl⟩ := Quotient.exists_rep (s := QuadraticObj.isoSetoid C) a
    obtain ⟨Q₂, rfl⟩ := Quotient.exists_rep (s := QuadraticObj.isoSetoid C) b
    refine ⟨Q₁, Q₂, ?_⟩
    change (QuotientAddGroup.mk
      (Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁) -
        Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₂)) : WittGroup C) = _
    congr 1
    rw [sub_eq_add_neg]
    change AddLocalization.mk (QuadraticIsoClass.mk Q₁) 0 +
      -(AddLocalization.mk (QuadraticIsoClass.mk Q₂) 0) =
      AddLocalization.mk (QuadraticIsoClass.mk Q₁) ⟨QuadraticIsoClass.mk Q₂, trivial⟩
    rw [Algebra.GrothendieckAddGroup.neg_mk, AddLocalization.mk_add]
    simp

/-- Two additive homomorphisms out of `WittGroup C` agree if they agree on all `WittGroup.mk Q`. -/
@[ext]
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : WittGroup C →+ G}
    (h : ∀ Q : QuadraticObj C, f (mk Q) = g (mk Q)) : f = g := by
  ext x
  obtain ⟨Q₁, Q₂, rfl⟩ := exists_sub x
  rw [map_sub, map_sub, h Q₁, h Q₂]

/-- Universal property of `WittGroup C`: any isometry-invariant additive map on `QuadraticObj C`
that vanishes on hyperbolic objects descends uniquely to an `AddMonoidHom` from `WittGroup C`. -/
noncomputable def lift {G : Type*} [AddCommGroup G] (f : QuadraticObj C → G)
    (hiso : ∀ Q₁ Q₂ : QuadraticObj C, Q₁.Iso Q₂ → f Q₁ = f Q₂)
    (hadd : ∀ Q₁ Q₂ : QuadraticObj C, f (Q₁.orthSum Q₂) = f Q₁ + f Q₂)
    (hhyp : ∀ (M : C) (hM : IsWeaklySymmetricObj M), f (QuadraticObj.hyperbolic M hM) = 0) :
    WittGroup C →+ G :=
  let fQ : QuadraticIsoClass C →+ G :=
    { toFun := Quotient.lift f fun _ _ ⟨e⟩ ↦ hiso _ _ e
      map_zero' := add_right_cancel (b := f QuadraticObj.zero) <| by
        change f QuadraticObj.zero + f QuadraticObj.zero = 0 + f QuadraticObj.zero
        rw [zero_add, ← hadd, hiso _ _ (QuadraticObj.zeroOrthSumIso _)]
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ hadd Q₁ Q₂ }
  let fK : Algebra.GrothendieckAddGroup (QuadraticIsoClass C) →+ G :=
    Algebra.GrothendieckAddGroup.lift fQ
  QuotientAddGroup.lift (hyperbolicSubgroup C) fK fun x hx ↦ by
    refine AddSubgroup.closure_induction (p := fun y _ ↦ fK y = 0) ?_ (map_zero fK)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ ha ↦ by rw [map_neg, ha, neg_zero]) hx
    rintro y ⟨M, hM, rfl⟩
    have hspec := congrArg (fun φ : QuadraticIsoClass C →+ G ↦
      φ (QuadraticIsoClass.mk (QuadraticObj.hyperbolic M hM)))
      (Algebra.GrothendieckAddGroup.lift.left_inv fQ)
    exact hspec.trans (hhyp M hM)

@[simp]
theorem lift_mk {G : Type*} [AddCommGroup G] (f : QuadraticObj C → G)
    (hiso : ∀ Q₁ Q₂ : QuadraticObj C, Q₁.Iso Q₂ → f Q₁ = f Q₂)
    (hadd : ∀ Q₁ Q₂ : QuadraticObj C, f (Q₁.orthSum Q₂) = f Q₁ + f Q₂)
    (hhyp : ∀ (M : C) (hM : IsWeaklySymmetricObj M), f (QuadraticObj.hyperbolic M hM) = 0)
    (Q : QuadraticObj C) :
    lift f hiso hadd hhyp (mk Q) = f Q := by
  let fQ : QuadraticIsoClass C →+ G :=
    { toFun := Quotient.lift f fun _ _ ⟨e⟩ ↦ hiso _ _ e
      map_zero' := add_right_cancel (b := f QuadraticObj.zero) <| by
        change f QuadraticObj.zero + f QuadraticObj.zero = 0 + f QuadraticObj.zero
        rw [zero_add, ← hadd, hiso _ _ (QuadraticObj.zeroOrthSumIso _)]
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ hadd Q₁ Q₂ }
  exact congrArg (fun φ : QuadraticIsoClass C →+ G ↦ φ (QuadraticIsoClass.mk Q))
    (Algebra.GrothendieckAddGroup.lift.left_inv fQ)

private theorem mem_hyperbolicSubgroup_iff
    (x : Algebra.GrothendieckAddGroup (QuadraticIsoClass C)) :
    x ∈ hyperbolicSubgroup C ↔
      ∃ (M N : C) (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N),
        x = Algebra.GrothendieckAddGroup.of
              (QuadraticIsoClass.mk (QuadraticObj.hyperbolic M hM)) -
            Algebra.GrothendieckAddGroup.of
              (QuadraticIsoClass.mk (QuadraticObj.hyperbolic N hN)) := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨M, hM, rfl⟩
      refine ⟨M, 0, hM, isWeaklySymmetricObj_zero, ?_⟩
      have h0 : QuadraticIsoClass.mk (QuadraticObj.hyperbolic (0 : C) isWeaklySymmetricObj_zero) =
          0 := Quotient.sound ⟨QuadraticObj.hyperbolicZeroIso⟩
      rw [h0, map_zero, sub_zero]
    · exact ⟨0, 0, isWeaklySymmetricObj_zero, isWeaklySymmetricObj_zero, (sub_self _).symm⟩
    · rintro a b _ _ ⟨M₁, N₁, hM₁, hN₁, rfl⟩ ⟨M₂, N₂, hM₂, hN₂, rfl⟩
      refine ⟨M₁ ⊞ M₂, N₁ ⊞ N₂, hM₁.biprod hM₂, hN₁.biprod hN₂, ?_⟩
      have hm : QuadraticIsoClass.mk (QuadraticObj.hyperbolic (M₁ ⊞ M₂) (hM₁.biprod hM₂)) =
          QuadraticIsoClass.mk (QuadraticObj.hyperbolic M₁ hM₁) +
          QuadraticIsoClass.mk (QuadraticObj.hyperbolic M₂ hM₂) :=
        Quotient.sound ⟨QuadraticObj.hyperbolicBiprodIso M₁ M₂ hM₁ hM₂⟩
      have hn : QuadraticIsoClass.mk (QuadraticObj.hyperbolic (N₁ ⊞ N₂) (hN₁.biprod hN₂)) =
          QuadraticIsoClass.mk (QuadraticObj.hyperbolic N₁ hN₁) +
          QuadraticIsoClass.mk (QuadraticObj.hyperbolic N₂ hN₂) :=
        Quotient.sound ⟨QuadraticObj.hyperbolicBiprodIso N₁ N₂ hN₁ hN₂⟩
      rw [hm, hn, map_add, map_add]; abel
    · rintro a _ ⟨M, N, hM, hN, rfl⟩
      exact ⟨N, M, hN, hM, neg_sub _ _⟩
  · rintro ⟨M, N, hM, hN, rfl⟩
    exact sub_mem (AddSubgroup.subset_closure ⟨M, hM, rfl⟩)
      (AddSubgroup.subset_closure ⟨N, hN, rfl⟩)

/-- When `2` is invertible in `k`, `mk Q + mk Q.neg = 0` in `WittGroup C`. -/
theorem mk_add_mk_neg (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] (Q : QuadraticObj C) : mk Q + mk Q.neg = 0 := by
  rw [← mk_orthSum, mk_eq_of_iso (Q.orthSumNegIsoHyperbolic k), mk_hyperbolic]

/-- When `2` is invertible in `k`, the additive inverse of `mk Q` is `mk Q.neg`. -/
theorem mk_neg (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] (Q : QuadraticObj C) : mk Q.neg = -mk Q :=
  eq_neg_of_add_eq_zero_right (mk_add_mk_neg k Q)

/-- When `2` is invertible in `k`, `WittGroup.mk` is surjective. -/
theorem mk_surjective (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] : Function.Surjective (mk (C := C)) := fun x ↦ by
  obtain ⟨Q₁, Q₂, rfl⟩ := exists_sub x
  exact ⟨Q₁.orthSum Q₂.neg, by rw [mk_orthSum, mk_neg k, sub_eq_add_neg]⟩

/-- Induction principle on `WittGroup C` when `2` is invertible in `k`. -/
theorem induction_on (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] {P : WittGroup C → Prop} (h : ∀ Q : QuadraticObj C, P (mk Q))
    (x : WittGroup C) : P x := by
  obtain ⟨Q, rfl⟩ := mk_surjective k x
  exact h Q

/-- Exact Witt equivalence criterion when `2` is invertible in `k`: `mk Q₁ = mk Q₂` if and only if
`Q₁ ⊥ H(M) ≅ Q₂ ⊥ H(N)` for some weakly symmetric objects `M, N`. -/
theorem mk_eq_mk_iff (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] {Q₁ Q₂ : QuadraticObj C} :
    mk Q₁ = mk Q₂ ↔
      ∃ (M N : C) (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N),
        Nonempty ((Q₁.orthSum (.hyperbolic M hM)).Iso (Q₂.orthSum (.hyperbolic N hN))) := by
  constructor
  · intro heq
    have hmem : -Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁) +
        Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₂) ∈ hyperbolicSubgroup C :=
      (QuotientAddGroup.eq).mp heq
    obtain ⟨M, N, hM, hN, hsub⟩ := (mem_hyperbolicSubgroup_iff _).mp hmem
    have hof : Algebra.GrothendieckAddGroup.of
          (QuadraticIsoClass.mk (Q₁.orthSum (.hyperbolic M hM))) =
        Algebra.GrothendieckAddGroup.of
          (QuadraticIsoClass.mk (Q₂.orthSum (.hyperbolic N hN))) := by
      change Algebra.GrothendieckAddGroup.of
          (QuadraticIsoClass.mk Q₁ + QuadraticIsoClass.mk (.hyperbolic M hM)) =
        Algebra.GrothendieckAddGroup.of
          (QuadraticIsoClass.mk Q₂ + QuadraticIsoClass.mk (.hyperbolic N hN))
      rw [map_add, map_add]
      calc Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁) +
            Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk (.hyperbolic M hM))
          = Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁) +
              ((-Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₁) +
                Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk Q₂)) +
                Algebra.GrothendieckAddGroup.of (QuadraticIsoClass.mk (.hyperbolic N hN))) := by
            rw [hsub, sub_add_cancel]
        _ = _ := by abel
    have hloc :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (QuadraticIsoClass C))).eq_iff_exists.mp hof
    obtain ⟨⟨c, _⟩, hc⟩ := hloc
    obtain ⟨Q₃, rfl⟩ := Quotient.exists_rep (s := QuadraticObj.isoSetoid C) c
    have hc' : Quotient.mk (QuadraticObj.isoSetoid C) ((Q₁.orthSum (.hyperbolic M hM)).orthSum Q₃) =
        Quotient.mk (QuadraticObj.isoSetoid C) ((Q₂.orthSum (.hyperbolic N hN)).orthSum Q₃) := by
      change QuadraticIsoClass.mk (Q₁.orthSum (.hyperbolic M hM)) + QuadraticIsoClass.mk Q₃ =
        QuadraticIsoClass.mk (Q₂.orthSum (.hyperbolic N hN)) + QuadraticIsoClass.mk Q₃
      rw [add_comm, add_comm (QuadraticIsoClass.mk (Q₂.orthSum _))]
      exact hc
    obtain ⟨e⟩ := Quotient.exact hc'
    refine ⟨M ⊞ Q₃.obj, N ⊞ Q₃.obj, hM.biprod Q₃.isWeaklySymmetric,
      hN.biprod Q₃.isWeaklySymmetric, ⟨?_⟩⟩
    have e' := (QuadraticObj.orthSumAssocIso _ Q₃ Q₃.neg).symm.trans
      ((e.orthSum (.refl Q₃.neg)).trans (QuadraticObj.orthSumAssocIso _ Q₃ Q₃.neg))
    have eL := ((QuadraticObj.Iso.refl Q₁).orthSum
      ((QuadraticObj.hyperbolicBiprodIso M Q₃.obj hM Q₃.isWeaklySymmetric).trans
        ((QuadraticObj.Iso.refl _).orthSum (Q₃.orthSumNegIsoHyperbolic k).symm))).trans
      (QuadraticObj.orthSumAssocIso Q₁ (.hyperbolic M hM) (Q₃.orthSum Q₃.neg)).symm
    have eR := (QuadraticObj.orthSumAssocIso Q₂ (.hyperbolic N hN) (Q₃.orthSum Q₃.neg)).trans
      ((QuadraticObj.Iso.refl Q₂).orthSum
        (((QuadraticObj.Iso.refl _).orthSum (Q₃.orthSumNegIsoHyperbolic k)).trans
          (QuadraticObj.hyperbolicBiprodIso N Q₃.obj hN Q₃.isWeaklySymmetric).symm))
    exact eL.trans (e'.trans eR)
  · rintro ⟨M, N, hM, hN, ⟨e⟩⟩
    simpa [mk_orthSum, mk_hyperbolic] using mk_eq_of_iso e

/-- Characterization of trivial classes in `WittGroup C` when `2` is invertible in `k`. -/
theorem mk_eq_zero_iff (k : Type w) [CommRing k] [Invertible (2 : k)] [Linear k C]
    [MonoidalLinear k C] {Q : QuadraticObj C} :
    mk Q = 0 ↔
      ∃ (M N : C) (hM : IsWeaklySymmetricObj M) (hN : IsWeaklySymmetricObj N),
        Nonempty ((Q.orthSum (.hyperbolic M hM)).Iso (.hyperbolic N hN)) := by
  rw [← mk_zero, mk_eq_mk_iff k]
  exact ⟨fun ⟨M, N, hM, hN, ⟨e⟩⟩ ↦ ⟨M, N, hM, hN, ⟨e.trans (QuadraticObj.zeroOrthSumIso _)⟩⟩,
    fun ⟨M, N, hM, hN, ⟨e⟩⟩ ↦ ⟨M, N, hM, hN, ⟨e.trans (QuadraticObj.zeroOrthSumIso _).symm⟩⟩⟩

/-- If `k` contains an element `i` with `i ^ 2 = -1`, then every element of `WittGroup C` satisfies
`x + x = 0`. -/
theorem nsmul_two_eq_zero_of_sq_eq_neg_one (k : Type w) [CommRing k] [Invertible (2 : k)]
    [Linear k C] [MonoidalLinear k C] (i : k) (hi : i ^ 2 = -1) (x : WittGroup C) :
    x + x = 0 := by
  obtain ⟨Q, rfl⟩ := mk_surjective k x
  let f : Q.obj ≅ Q.obj :=
    { hom := i • 𝟙 Q.obj
      inv := (-i) • 𝟙 Q.obj
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_neg,
          ← sq, hi, neg_neg, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, neg_mul,
          ← sq, hi, neg_neg, one_smul] }
  have hiso : Q.Iso Q.neg :=
    { iso := f
      map_form := by
        dsimp only [f, QuadraticObj.neg]
        rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          Linear.smul_comp, Linear.smul_comp, smul_smul, ← sq, hi, Preadditive.comp_neg,
          Category.id_comp, neg_one_smul, neg_neg] }
  rw [← mk_add_mk_neg k Q, mk_eq_of_iso hiso]

/-- Corollary over an integral domain `k` with `2` invertible: if `k` contains a primitive fourth
root of unity, then every element of `WittGroup C` satisfies `x + x = 0`. -/
theorem nsmul_two_eq_zero_of_isPrimitiveRoot_four (k : Type w) [CommRing k] [IsDomain k]
    [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C] (i : k)
    (hi : IsPrimitiveRoot i 4) (x : WittGroup C) : x + x = 0 := by
  have hsq : i ^ 2 = -1 := by
    have hmul : (i ^ 2 - 1) * (i ^ 2 + 1) = 0 := by
      calc (i ^ 2 - 1) * (i ^ 2 + 1) = i ^ 4 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hi.pow_eq_one
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (hi.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h1)) (by omega)
    · exact eq_neg_of_add_eq_zero_left h2
  exact nsmul_two_eq_zero_of_sq_eq_neg_one k i hsq x

end WittGroup

end WittGroupDef

/-! ### Braided monoidal functoriality of `WittGroup` -/

section Functoriality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

/-- Transport of a non-singular quadratic object along a braided strong monoidal functor `F`. -/
@[simps obj form]
noncomputable def QuadraticObj.map (F : C ⥤ D) [F.Braided] (Q : QuadraticObj C) :
    QuadraticObj D where
  obj := F.obj Q.obj
  form := μ F Q.obj Q.obj ≫ F.map Q.form ≫ η F
  symm := by
    rw [isSymmetricForm_def, ← Functor.LaxBraided.braided_assoc, ← F.map_comp_assoc, Q.symm]
  nonsingular := by
    rw [isNonsingularForm_def]
    have htr : formToRightDual (μ F Q.obj Q.obj ≫ F.map Q.form ≫ η F) =
        F.map (formToRightDual Q.form) ≫ (F.mapRightDualIso Q.obj).hom := by
      rw [formToRightDual_eq_iff, comp_whiskerRight, Category.assoc,
        F.mapRightDualIso_hom_whiskerRight_evaluation, μ_natural_left_assoc, ← F.map_comp_assoc,
        formToRightDual_whiskerRight_comp_evaluation]
    rw [htr]
    have : IsIso (formToRightDual Q.form) := Q.nonsingular
    infer_instance

/-- Braided strong monoidal functors send isometries to isometries. -/
@[simps]
noncomputable def QuadraticObj.Iso.map (F : C ⥤ D) [F.Braided]
    {Q₁ Q₂ : QuadraticObj C} (e : Q₁.Iso Q₂) : (Q₁.map F).Iso (Q₂.map F) where
  iso := F.mapIso e.iso
  map_form := by
    dsimp only [QuadraticObj.map, Functor.mapIso_hom]
    rw [μ_natural_assoc, ← F.map_comp_assoc, e.map_form]

/-- Naturality of `QuadraticObj.map` with respect to a monoidal natural isomorphism. -/
@[simps]
noncomputable def QuadraticObj.mapCongrIso {F G : C ⥤ D} [F.Braided] [G.Braided]
    (α : F ≅ G) [α.hom.IsMonoidal] (Q : QuadraticObj C) :
    (Q.map F).Iso (Q.map G) where
  iso := α.app Q.obj
  map_form := by
    have hη : α.hom.app (𝟙_ C) ≫ η G = η F := by
      rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc, ε_η, ε_η]
    dsimp only [QuadraticObj.map]
    rw [Iso.app_hom, ← NatTrans.IsMonoidal.tensor_assoc, ← α.hom.naturality_assoc, hη]

/-- Identity law for `QuadraticObj.map`. -/
@[simps]
noncomputable def QuadraticObj.mapIdIso (Q : QuadraticObj C) : (Q.map (𝟭 C)).Iso Q where
  iso := CategoryTheory.Iso.refl Q.obj
  map_form := by simp [QuadraticObj.map]

/-- Composition law for `QuadraticObj.map`. -/
@[simps]
noncomputable def QuadraticObj.mapCompIso {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [G.Braided]
    (Q : QuadraticObj C) : (Q.map (F ⋙ G)).Iso ((Q.map F).map G) where
  iso := CategoryTheory.Iso.refl (G.obj (F.obj Q.obj))
  map_form := by
    dsimp only [QuadraticObj.map, CategoryTheory.Iso.refl_hom]
    simp [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_η]

end Functoriality

section AdditiveBiprod

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasBinaryBiproducts D]

/-- Canonical binary biproduct comparison `F(X ⊞ Y) ≅ F(X) ⊞ F(Y)` for an additive functor. -/
noncomputable def additiveMapBiprod (F : C ⥤ D) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [← F.map_comp]
    · apply biprod.hom_ext <;> simp [← F.map_comp]

@[reassoc (attr := simp)]
theorem additiveMapBiprod_hom_fst (F : C ⥤ D) [F.Additive] (X Y : C) :
    (additiveMapBiprod F X Y).hom ≫ biprod.fst = F.map biprod.fst := by
  simp [additiveMapBiprod]

@[reassoc (attr := simp)]
theorem additiveMapBiprod_hom_snd (F : C ⥤ D) [F.Additive] (X Y : C) :
    (additiveMapBiprod F X Y).hom ≫ biprod.snd = F.map biprod.snd := by
  simp [additiveMapBiprod]

@[reassoc (attr := simp)]
theorem inl_additiveMapBiprod_inv (F : C ⥤ D) [F.Additive] (X Y : C) :
    biprod.inl ≫ (additiveMapBiprod F X Y).inv = F.map biprod.inl := by
  simp [additiveMapBiprod]

@[reassoc (attr := simp)]
theorem inr_additiveMapBiprod_inv (F : C ⥤ D) [F.Additive] (X Y : C) :
    biprod.inr ≫ (additiveMapBiprod F X Y).inv = F.map biprod.inr := by
  simp [additiveMapBiprod]

end AdditiveBiprod

section AdditiveFunctoriality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]
variable [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Preadditive D] [MonoidalPreadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- A braided additive strong monoidal functor preserves orthogonal sums up to isometry. -/
@[simps]
noncomputable def QuadraticObj.mapOrthSumIso (F : C ⥤ D) [F.Braided] [F.Additive]
    (Q₁ Q₂ : QuadraticObj C) :
    ((Q₁.orthSum Q₂).map F).Iso ((Q₁.map F).orthSum (Q₂.map F)) where
  iso := additiveMapBiprod F Q₁.obj Q₂.obj
  map_form := by
    dsimp only [QuadraticObj.orthSum, QuadraticObj.map, additiveMapBiprod]
    rw [Preadditive.comp_add, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      biprod.lift_fst, biprod.lift_snd, μ_natural_assoc, μ_natural_assoc, F.map_add,
      Preadditive.add_comp, Preadditive.comp_add, ← F.map_comp_assoc, ← F.map_comp_assoc]

/-- A braided additive strong monoidal functor preserves hyperbolic objects up to isometry. -/
@[simps]
noncomputable def QuadraticObj.mapHyperbolicIso (F : C ⥤ D) [F.Braided] [F.Additive]
    (M : C) (hM : IsWeaklySymmetricObj M) :
    ((QuadraticObj.hyperbolic M hM).map F).Iso
      (QuadraticObj.hyperbolic (F.obj M) (hM.map F)) where
  iso := additiveMapBiprod F M Mᘁ ≪≫
    biprod.mapIso (CategoryTheory.Iso.refl (F.obj M)) (F.mapRightDualIso M)
  map_form := by
    have h1 : ((F.map biprod.snd ≫ (F.mapRightDualIso M).hom) ⊗ₘ F.map biprod.fst) ≫
          ε_ (F.obj M) (F.obj M)ᘁ =
        μ F (M ⊞ Mᘁ) (M ⊞ Mᘁ) ≫ F.map ((biprod.snd ⊗ₘ biprod.fst) ≫ ε_ M Mᘁ) ≫ η F := by
      rw [← Category.comp_id (F.map biprod.fst), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        F.mapRightDualIso_hom_whiskerRight_evaluation, μ_natural_assoc, ← F.map_comp_assoc]
    have h2 : (F.map biprod.fst ⊗ₘ (F.map biprod.snd ≫ (F.mapRightDualIso M).hom)) ≫
          (β_ (F.obj M) (F.obj M)ᘁ).hom ≫ ε_ (F.obj M) (F.obj M)ᘁ =
        μ F (M ⊞ Mᘁ) (M ⊞ Mᘁ) ≫
          F.map ((biprod.fst ⊗ₘ biprod.snd) ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ) ≫ η F := by
      rw [← Category.comp_id (F.map biprod.fst), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        braiding_naturality_right_assoc, F.mapRightDualIso_hom_whiskerRight_evaluation,
        ← Functor.LaxBraided.braided_assoc, μ_natural_assoc, ← F.map_comp_assoc,
        ← F.map_comp_assoc, Category.assoc]
    dsimp only [QuadraticObj.hyperbolic, QuadraticObj.map, hyperbolicForm_def,
      additiveMapBiprod, CategoryTheory.Iso.trans_hom]
    rw [biprod.mapIso_hom, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, biprod.map_fst,
      biprod.map_snd, CategoryTheory.Iso.refl_hom, Category.comp_id, biprod.lift_fst,
      biprod.lift_snd_assoc, h1, h2, F.map_add, Preadditive.add_comp, Preadditive.comp_add]

namespace WittGroup

/-- The group homomorphism `W(F) : WittGroup C →+ WittGroup D` induced by a braided additive strong
monoidal functor `F : C ⥤ D`. -/
noncomputable def mapAddMonoidHom (F : C ⥤ D) [F.Braided] [F.Additive] :
    WittGroup C →+ WittGroup D :=
  lift (fun Q ↦ mk (Q.map F))
    (fun _ _ e ↦ mk_eq_of_iso (e.map F))
    (fun Q₁ Q₂ ↦ (mk_eq_of_iso (QuadraticObj.mapOrthSumIso F Q₁ Q₂)).trans (mk_orthSum _ _))
    (fun M hM ↦ (mk_eq_of_iso (QuadraticObj.mapHyperbolicIso F M hM)).trans (mk_hyperbolic _ _))

@[simp]
theorem mapAddMonoidHom_mk (F : C ⥤ D) [F.Braided] [F.Additive] (Q : QuadraticObj C) :
    mapAddMonoidHom F (mk Q) = mk (Q.map F) :=
  lift_mk _ _ _ _ Q

@[simp]
theorem mapAddMonoidHom_id :
    mapAddMonoidHom (𝟭 C) = AddMonoidHom.id (WittGroup C) := by
  ext Q
  simp [mk_eq_of_iso (Q.mapIdIso)]

theorem mapAddMonoidHom_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E] [Preadditive E] [MonoidalPreadditive E]
    [HasZeroObject E] [HasBinaryBiproducts E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [F.Additive] [G.Braided] [G.Additive] :
    mapAddMonoidHom (F ⋙ G) = (mapAddMonoidHom G).comp (mapAddMonoidHom F) := by
  ext Q
  simp [mk_eq_of_iso (Q.mapCompIso F G)]

/-- Monoidally naturally isomorphic braided additive functors induce the same map on `WittGroup`. -/
theorem mapAddMonoidHom_congr {F G : C ⥤ D} [F.Braided] [F.Additive] [G.Braided] [G.Additive]
    (α : F ≅ G) [α.hom.IsMonoidal] : mapAddMonoidHom F = mapAddMonoidHom G := by
  ext Q
  simp [mk_eq_of_iso (QuadraticObj.mapCongrIso α Q)]

/-- A braided additive equivalence of categories `e : C ≌ D` induces an additive equivalence
`WittGroup C ≃+ WittGroup D`. -/
noncomputable def addEquivOfBraidedEquivalence (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive] : WittGroup C ≃+ WittGroup D := by
  let _ : e.inverse.Monoidal := e.inverseMonoidal
  let _ : e.inverse.Braided :=
    { toMonoidal := inferInstance
      braided := e.toAdjunction.μ_comp_map_braiding_hom fun _ _ ↦ by simp }
  exact
    { toFun := mapAddMonoidHom e.functor
      invFun := mapAddMonoidHom e.inverse
      left_inv := fun x ↦ by
        change (mapAddMonoidHom e.inverse).comp (mapAddMonoidHom e.functor) x = x
        rw [← mapAddMonoidHom_comp, ← mapAddMonoidHom_congr e.unitIso, mapAddMonoidHom_id]
        rfl
      right_inv := fun y ↦ by
        change (mapAddMonoidHom e.functor).comp (mapAddMonoidHom e.inverse) y = y
        rw [← mapAddMonoidHom_comp, mapAddMonoidHom_congr e.counitIso, mapAddMonoidHom_id]
        rfl
      map_add' := (mapAddMonoidHom e.functor).map_add }

@[simp]
theorem addEquivOfBraidedEquivalence_apply (e : C ≌ D)
    [e.functor.Braided] [e.functor.Additive] (x : WittGroup C) :
    addEquivOfBraidedEquivalence e x = mapAddMonoidHom e.functor x :=
  rfl

end WittGroup

end AdditiveFunctoriality

end CategoryTheory.MonoidalCategory
