/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.SemiRing

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Symmetric, Exterior, and Divided Power Squares and Categorical Quadratic Forms

This module formalizes categorical symmetric, exterior, and divided power squares (`symSquare`,
`extSquare`, `divSquare`), alternating bilinear forms (`IsAlternatingForm`), the categorical
Frobenius twist (`frobTwist`), the characteristic-`2` identifications (`altSubSquareIsoImage`,
`altQuotSquareIsoCokernelDivSquare`, `altQuotSquareIsoAltSubSquare`), the associated bilinear
form `assocBilinForm` of a quadratic form `divSquare V ⟶ 𝟙_ C`, the vanishing-Frobenius-twist
bijection, orthogonal sums and isometry classes of non-degenerate quadratic forms (`NondegQuadObj`,
`QuadIsoClass`), and the characteristic-`2` counterexample to `bilinActQuadForm`.

## Main declarations

* `CategoryTheory.MonoidalCategory.symSquare`, `extSquare`, `divSquare`, `symSquareMap`,
  `extSquareMap`, `divSquareMap`, `symSquareIso`, `extSquareIso`, `divSquareIso`, `divToSym`.
* `CategoryTheory.MonoidalCategory.IsAlternatingForm`, `isSymmetricForm_iff_exists_symSquare`,
  `isSkewSymmetricForm_iff_exists_extSquare`, `isAlternatingForm_iff_exists_cokernel_divSquare`,
  `IsAlternatingForm.isSkewSymmetricForm`, `IsAlternatingForm.isSymmetricForm`,
  `extSquare_eq_symSquare`.
* `CategoryTheory.MonoidalCategory.frobTwist`, `altSubSquare`, `altQuotSquare`,
  `altSubSquareIsoImage`, `altQuotSquareIsoCokernelDivSquare`, `altQuotSquareIsoAltSubSquare`,
  `liftOneSubBraiding`, `assocBilinForm`, `assocBilinForm_eq_altQuotSquare_comp`,
  `assocBilinForm_pullback`, `symSquareIsoDivSquareOfFrobTwistZero`,
  `quadFormEquivSymmetricFormOfFrobTwistZero`.
* `CategoryTheory.MonoidalCategory.AreEquivalentQuadForms`, `orthSumQuadForm`, `NondegQuadObj`,
  `NondegQuadObj.Iso`, `QuadIsoClass`, `QuadIsoClass.assocBilinHom`, `bilinActQuadForm`,
  `assocBilinForm_bilinActQuadForm_eq_zero`.
* `CategoryTheory.MonoidalCategory.diagForm`, `hyperbolicQuadForm`,
  `not_isAlternatingForm_diagForm_zmodTwo`, `assocBilinForm_hyperbolicQuadForm_zmodTwo`,
  `not_isNonsingularForm_assocBilinForm_bilinActQuadForm_zmodTwo`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory
open scoped ZeroObject TensorProduct

namespace CategoryTheory.MonoidalCategory

universe w v u

/-! ### Second symmetric, exterior, and divided power objects -/

section QuadraticSquares
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]

section Cokernels
variable [HasCokernels C]

/-- The second symmetric power `S²(V) := cokernel (𝟙 (V ⊗ V) - (β_ V V).hom)`. -/
noncomputable abbrev symSquare (V : C) : C := cokernel (𝟙 (V ⊗ V) - (β_ V V).hom)

/-- The canonical quotient epimorphism `V ⊗ V ⟶ S²(V)`. -/
noncomputable abbrev symSquare.π (V : C) : V ⊗ V ⟶ symSquare V :=
  cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom)

/-- Functorial action `S²(f) : S²(V) ⟶ S²(W)` induced by `f : V ⟶ W`. -/
noncomputable def symSquareMap {V W : C} (f : V ⟶ W) : symSquare V ⟶ symSquare W :=
  cokernel.map _ _ (f ⊗ₘ f) (f ⊗ₘ f)
    (by simp [Preadditive.comp_sub, Preadditive.sub_comp, braiding_naturality])

theorem symSquareMap_def {V W : C} (f : V ⟶ W) :
    symSquareMap f = cokernel.map (𝟙 (V ⊗ V) - (β_ V V).hom) (𝟙 (W ⊗ W) - (β_ W W).hom)
      (f ⊗ₘ f) (f ⊗ₘ f)
      (by simp [Preadditive.comp_sub, Preadditive.sub_comp, braiding_naturality]) := rfl

@[reassoc (attr := simp)] theorem π_symSquareMap {V W : C} (f : V ⟶ W) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ symSquareMap f =
      (f ⊗ₘ f) ≫ cokernel.π (𝟙 (W ⊗ W) - (β_ W W).hom) := by simp [symSquareMap]

@[simp] theorem symSquareMap_id (V : C) : symSquareMap (𝟙 V) = 𝟙 (symSquare V) := by ext; simp

@[reassoc] theorem symSquareMap_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    symSquareMap (f ≫ g) = symSquareMap f ≫ symSquareMap g := by
  ext; simp [tensorHom_comp_tensorHom_assoc]
attribute [simp] symSquareMap_comp
/-- The isomorphism `S²(V) ≅ S²(W)` induced by `e : V ≅ W`. -/
@[simps] noncomputable def symSquareIso {V W : C} (e : V ≅ W) : symSquare V ≅ symSquare W where
  hom := symSquareMap e.hom; inv := symSquareMap e.inv
  hom_inv_id := by rw [← symSquareMap_comp, e.hom_inv_id, symSquareMap_id]
  inv_hom_id := by rw [← symSquareMap_comp, e.inv_hom_id, symSquareMap_id]

/-- The second exterior power `∧²(V) := cokernel (𝟙 (V ⊗ V) + (β_ V V).hom)`. -/
noncomputable abbrev extSquare (V : C) : C := cokernel (𝟙 (V ⊗ V) + (β_ V V).hom)

/-- The canonical quotient epimorphism `V ⊗ V ⟶ ∧²(V)`. -/
noncomputable abbrev extSquare.π (V : C) : V ⊗ V ⟶ extSquare V :=
  cokernel.π (𝟙 (V ⊗ V) + (β_ V V).hom)

/-- Functorial action `∧²(f) : ∧²(V) ⟶ ∧²(W)` induced by `f : V ⟶ W`. -/
noncomputable def extSquareMap {V W : C} (f : V ⟶ W) : extSquare V ⟶ extSquare W :=
  cokernel.map _ _ (f ⊗ₘ f) (f ⊗ₘ f)
    (by simp [Preadditive.comp_add, Preadditive.add_comp, braiding_naturality])

theorem extSquareMap_def {V W : C} (f : V ⟶ W) :
    extSquareMap f = cokernel.map (𝟙 (V ⊗ V) + (β_ V V).hom) (𝟙 (W ⊗ W) + (β_ W W).hom)
      (f ⊗ₘ f) (f ⊗ₘ f)
      (by simp [Preadditive.comp_add, Preadditive.add_comp, braiding_naturality]) := rfl

@[reassoc (attr := simp)] theorem π_extSquareMap {V W : C} (f : V ⟶ W) :
    cokernel.π (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ extSquareMap f =
      (f ⊗ₘ f) ≫ cokernel.π (𝟙 (W ⊗ W) + (β_ W W).hom) := by simp [extSquareMap]

@[simp] theorem extSquareMap_id (V : C) : extSquareMap (𝟙 V) = 𝟙 (extSquare V) := by ext; simp

@[reassoc] theorem extSquareMap_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    extSquareMap (f ≫ g) = extSquareMap f ≫ extSquareMap g := by
  ext; simp [tensorHom_comp_tensorHom_assoc]
attribute [simp] extSquareMap_comp
/-- The isomorphism `∧²(V) ≅ ∧²(W)` induced by `e : V ≅ W`. -/
@[simps] noncomputable def extSquareIso {V W : C} (e : V ≅ W) : extSquare V ≅ extSquare W where
  hom := extSquareMap e.hom; inv := extSquareMap e.inv
  hom_inv_id := by rw [← extSquareMap_comp, e.hom_inv_id, extSquareMap_id]
  inv_hom_id := by rw [← extSquareMap_comp, e.inv_hom_id, extSquareMap_id]

end Cokernels

section Kernels
variable [HasKernels C]

/-- The second divided power `Γ²(V) := kernel (𝟙 (V ⊗ V) - (β_ V V).hom)`. -/
noncomputable abbrev divSquare (V : C) : C := kernel (𝟙 (V ⊗ V) - (β_ V V).hom)

/-- The canonical inclusion monomorphism `Γ²(V) ⟶ V ⊗ V`. -/
noncomputable abbrev divSquare.ι (V : C) : divSquare V ⟶ V ⊗ V :=
  kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)

/-- Functorial action `Γ²(f) : Γ²(V) ⟶ Γ²(W)` induced by `f : V ⟶ W`. -/
noncomputable def divSquareMap {V W : C} (f : V ⟶ W) : divSquare V ⟶ divSquare W :=
  kernel.map _ _ (f ⊗ₘ f) (f ⊗ₘ f)
    (by simp [Preadditive.comp_sub, Preadditive.sub_comp, braiding_naturality])

theorem divSquareMap_def {V W : C} (f : V ⟶ W) :
    divSquareMap f = kernel.map (𝟙 (V ⊗ V) - (β_ V V).hom) (𝟙 (W ⊗ W) - (β_ W W).hom)
      (f ⊗ₘ f) (f ⊗ₘ f)
      (by simp [Preadditive.comp_sub, Preadditive.sub_comp, braiding_naturality]) := rfl

@[reassoc (attr := simp)] theorem divSquareMap_ι {V W : C} (f : V ⟶ W) :
    divSquareMap f ≫ kernel.ι (𝟙 (W ⊗ W) - (β_ W W).hom) =
      kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (f ⊗ₘ f) := by simp [divSquareMap]

@[simp] theorem divSquareMap_id (V : C) : divSquareMap (𝟙 V) = 𝟙 (divSquare V) := by ext; simp

@[reassoc] theorem divSquareMap_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    divSquareMap (f ≫ g) = divSquareMap f ≫ divSquareMap g := by
  ext; simp [tensorHom_comp_tensorHom]
attribute [simp] divSquareMap_comp
@[simp] theorem divSquareMap_zero [MonoidalPreadditive C] (V W : C) :
    divSquareMap (0 : V ⟶ W) = 0 := by ext; simp

/-- The isomorphism `Γ²(V) ≅ Γ²(W)` induced by `e : V ≅ W`. -/
@[simps] noncomputable def divSquareIso {V W : C} (e : V ≅ W) : divSquare V ≅ divSquare W where
  hom := divSquareMap e.hom; inv := divSquareMap e.inv
  hom_inv_id := by rw [← divSquareMap_comp, e.hom_inv_id, divSquareMap_id]
  inv_hom_id := by rw [← divSquareMap_comp, e.inv_hom_id, divSquareMap_id]

end Kernels

section DivToSym
variable [HasKernels C] [HasCokernels C]

/-- The canonical composite morphism `Γ²(V) ↪ V ⊗ V ↠ S²(V)`. -/
noncomputable def divToSym (V : C) : divSquare V ⟶ symSquare V :=
  kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom)

theorem divToSym_def (V : C) :
    divToSym V =
      kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) := rfl

@[reassoc] theorem divToSym_naturality {V W : C} (f : V ⟶ W) :
    divSquareMap f ≫ divToSym W = divToSym V ≫ symSquareMap f := by
  rw [divToSym_def, divToSym_def, divSquareMap_ι_assoc, Category.assoc, π_symSquareMap]

end DivToSym
end QuadraticSquares

/-! ### Alternating bilinear forms and cokernel factorizations -/

section AlternatingForms
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]

section Basic
variable [HasKernels C]

/-- A bilinear form `b : V ⊗ V ⟶ 𝟙_ C` is *alternating* if
`kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b = 0`. -/
def IsAlternatingForm {V : C} (b : V ⊗ V ⟶ 𝟙_ C) : Prop :=
  kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b = 0

theorem isAlternatingForm_def {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    IsAlternatingForm b = (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b = 0) := rfl

@[simp, grind =] theorem isAlternatingForm_iff {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    IsAlternatingForm b ↔ kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b = 0 := Iff.rfl

theorem isAlternatingForm_zero {V : C} : IsAlternatingForm (0 : V ⊗ V ⟶ 𝟙_ C) := by
  rw [isAlternatingForm_iff, comp_zero]

theorem IsAlternatingForm.add {V : C} {b₁ b₂ : V ⊗ V ⟶ 𝟙_ C}
    (h₁ : IsAlternatingForm b₁) (h₂ : IsAlternatingForm b₂) : IsAlternatingForm (b₁ + b₂) := by
  rw [isAlternatingForm_iff, Preadditive.comp_add, h₁, h₂, add_zero]

theorem IsAlternatingForm.neg {V : C} {b : V ⊗ V ⟶ 𝟙_ C} (hb : IsAlternatingForm b) :
    IsAlternatingForm (-b) := by rw [isAlternatingForm_iff, Preadditive.comp_neg, hb, neg_zero]

theorem IsAlternatingForm.sub {V : C} {b₁ b₂ : V ⊗ V ⟶ 𝟙_ C}
    (h₁ : IsAlternatingForm b₁) (h₂ : IsAlternatingForm b₂) : IsAlternatingForm (b₁ - b₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsAlternatingForm.smul {k : Type w} [Semiring k] [Linear k C] {V : C}
    {b : V ⊗ V ⟶ 𝟙_ C} (r : k) (hb : IsAlternatingForm b) : IsAlternatingForm (r • b) := by
  rw [isAlternatingForm_iff, Linear.comp_smul, hb, smul_zero]

/-- Pulling back an alternating bilinear form along any morphism yields an alternating form. -/
theorem IsAlternatingForm.pullback {V W : C} {b : V ⊗ V ⟶ 𝟙_ C}
    (hb : IsAlternatingForm b) (f : W ⟶ V) : IsAlternatingForm ((f ⊗ₘ f) ≫ b) := by
  rw [isAlternatingForm_iff, ← divSquareMap_ι_assoc, hb, comp_zero]

/-- Equivalence of bilinear forms preserves the alternating property. -/
theorem AreEquivalentForms.isAlternatingForm {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C}
    {b₂ : W ⊗ W ⟶ 𝟙_ C} (h : AreEquivalentForms b₁ b₂) (hb₂ : IsAlternatingForm b₂) :
    IsAlternatingForm b₁ := by obtain ⟨φ, hφ⟩ := h; rw [← hφ]; exact hb₂.pullback φ.hom

theorem AreEquivalentForms.isAlternatingForm_iff {V W : C} {b₁ : V ⊗ V ⟶ 𝟙_ C}
    {b₂ : W ⊗ W ⟶ 𝟙_ C} (h : AreEquivalentForms b₁ b₂) :
    IsAlternatingForm b₁ ↔ IsAlternatingForm b₂ := ⟨h.symm.isAlternatingForm, h.isAlternatingForm⟩

/-- The orthogonal sum of two alternating bilinear forms is alternating. -/
theorem IsAlternatingForm.orthSum {V W : C} [HasBinaryBiproduct V W]
    {b₁ : V ⊗ V ⟶ 𝟙_ C} {b₂ : W ⊗ W ⟶ 𝟙_ C}
    (h₁ : IsAlternatingForm b₁) (h₂ : IsAlternatingForm b₂) :
    IsAlternatingForm (orthSumForm b₁ b₂) := by
  rw [orthSumForm_def]; exact (h₁.pullback biprod.fst).add (h₂.pullback biprod.snd)

end Basic

section Factorizations

/-- A bilinear form is symmetric if and only if it factors through `S²(V)`. -/
theorem isSymmetricForm_iff_exists_symSquare [HasCokernels C] {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    IsSymmetricForm b ↔ ∃ f : symSquare V ⟶ 𝟙_ C, cokernel.π _ ≫ f = b := by
  refine ⟨fun hb ↦ ⟨cokernel.desc _ b ?_, cokernel.π_desc _ _ _⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · rw [Preadditive.sub_comp, Category.id_comp, (isSymmetricForm_def b).mp hb, sub_self]
  · rw [isSymmetricForm_def, ← hf]
    have h0 := cokernel.condition (𝟙 (V ⊗ V) - (β_ V V).hom)
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h0; rw [← reassoc_of% h0]

/-- Canonical descent of a symmetric bilinear form `b : V ⊗ V ⟶ 𝟙_ C` to `symSquare V ⟶ 𝟙_ C`. -/
noncomputable def IsSymmetricForm.desc [HasCokernels C] {V : C} {b : V ⊗ V ⟶ 𝟙_ C}
    (hb : IsSymmetricForm b) : symSquare V ⟶ 𝟙_ C :=
  cokernel.desc (𝟙 (V ⊗ V) - (β_ V V).hom) b <| by
    rw [Preadditive.sub_comp, Category.id_comp, (isSymmetricForm_def b).mp hb, sub_self]

@[reassoc (attr := simp)] theorem IsSymmetricForm.π_desc [HasCokernels C] {V : C}
    {b : V ⊗ V ⟶ 𝟙_ C} (hb : IsSymmetricForm b) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ hb.desc = b := cokernel.π_desc _ _ _

/-- A bilinear form is skew-symmetric if and only if it factors through `∧²(V)`. -/
theorem isSkewSymmetricForm_iff_exists_extSquare [HasCokernels C] {V : C} (b : V ⊗ V ⟶ 𝟙_ C) :
    IsSkewSymmetricForm b ↔ ∃ f : extSquare V ⟶ 𝟙_ C, cokernel.π _ ≫ f = b := by
  refine ⟨fun hb ↦ ⟨cokernel.desc _ b ?_, cokernel.π_desc _ _ _⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · rw [Preadditive.add_comp, Category.id_comp, (isSkewSymmetricForm_iff b).mp hb, add_neg_cancel]
  · rw [isSkewSymmetricForm_iff, ← hf]
    have h0 := cokernel.condition (𝟙 (V ⊗ V) + (β_ V V).hom)
    rw [Preadditive.add_comp, Category.id_comp] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0; rw [reassoc_of% h1, Preadditive.neg_comp]

/-- A bilinear form is alternating if and only if it factors through `(V ⊗ V) / Γ²(V)`. -/
theorem isAlternatingForm_iff_exists_cokernel_divSquare [HasKernels C] [HasCokernels C] {V : C}
    (b : V ⊗ V ⟶ 𝟙_ C) :
    IsAlternatingForm b ↔
      ∃ f : cokernel (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) ⟶ 𝟙_ C, cokernel.π _ ≫ f = b :=
  ⟨fun hb ↦ ⟨cokernel.desc _ b ((isAlternatingForm_iff b).mp hb), cokernel.π_desc _ _ _⟩,
   fun ⟨_, hf⟩ ↦ by rw [isAlternatingForm_iff, ← hf, cokernel.condition_assoc, zero_comp]⟩

end Factorizations

/-- In characteristic `2`, `∧²(V)` and `S²(V)` are literally equal: `extSquare V = symSquare V`. -/
theorem extSquare_eq_symSquare [HasCokernels C]
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) : extSquare V = symSquare V := by
  have heq : 𝟙 (V ⊗ V) + (β_ V V).hom = 𝟙 (V ⊗ V) - (β_ V V).hom := by
    rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (h2 _)).symm]
  simp only [extSquare, symSquare, heq]

end AlternatingForms

/-- In any `k`-linear preadditive category with `CharP k 2`, every morphism satisfies
`f + f = 0`. -/
theorem add_self_eq_zero_of_charP_two {C : Type u} [Category.{v} C] [Preadditive C]
    (k : Type w) [Semiring k] [CharP k 2] [Linear k C] {X Y : C} (f : X ⟶ Y) : f + f = 0 := by
  have h2 : (2 : k) = 0 := by simpa using (CharP.cast_eq_zero k 2)
  calc
    f + f = (1 : k) • f + (1 : k) • f := by rw [one_smul]
    _ = ((1 : k) + 1) • f := (add_smul 1 1 f).symm
    _ = (0 : k) • f := by rw [one_add_one_eq_two, h2]
    _ = 0 := zero_smul k f

section SymmetricAlternating
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [HasKernels C]

/-- In a symmetric preadditive monoidal category with kernels, every alternating bilinear form is
skew-symmetric. -/
theorem IsAlternatingForm.isSkewSymmetricForm {V : C} {b : V ⊗ V ⟶ 𝟙_ C}
    (hb : IsAlternatingForm b) : IsSkewSymmetricForm b := by
  have h0 : (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ (𝟙 (V ⊗ V) - (β_ V V).hom) = 0 := by
    rw [Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, SymmetricCategory.symmetry]; abel
  have hk : (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ b = 0 := by
    rw [← kernel.lift_ι (𝟙 (V ⊗ V) - (β_ V V).hom) (𝟙 (V ⊗ V) + (β_ V V).hom) h0,
      Category.assoc, (isAlternatingForm_iff b).mp hb, comp_zero]
  rw [Preadditive.add_comp, Category.id_comp] at hk
  exact (isSkewSymmetricForm_iff b).mpr (eq_neg_of_add_eq_zero_right hk)

/-- In characteristic `2`, every alternating bilinear form is symmetric. -/
theorem IsAlternatingForm.isSymmetricForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} {b : V ⊗ V ⟶ 𝟙_ C} (hb : IsAlternatingForm b) : IsSymmetricForm b :=
  (isSkewSymmetricForm_iff_isSymmetricForm_of_add_self (h2 b)).mp hb.isSkewSymmetricForm

/-- Whenever `2`-torsion is trivial on `divSquare V ⟶ 𝟙_ C`, alternating and skew-symmetric
bilinear forms coincide. -/
theorem isAlternatingForm_iff_isSkewSymmetricForm_of_add_self_eq_zero
    {V : C} (hdiv : ∀ g : divSquare V ⟶ 𝟙_ C, g + g = 0 → g = 0) (b : V ⊗ V ⟶ 𝟙_ C) :
    IsAlternatingForm b ↔ IsSkewSymmetricForm b := by
  refine ⟨IsAlternatingForm.isSkewSymmetricForm, fun hb ↦ ?_⟩
  rw [isAlternatingForm_iff]; apply hdiv
  have hc := kernel.condition (𝟙 (V ⊗ V) - (β_ V V).hom)
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hc
  have hneg : kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b =
      -(kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b) := by
    calc
      kernel.ι _ ≫ b = (kernel.ι _ ≫ (β_ V V).hom) ≫ b := by rw [← hc]
      _ = kernel.ι _ ≫ ((β_ V V).hom ≫ b) := Category.assoc _ _ _
      _ = -(kernel.ι _ ≫ b) := by rw [(isSkewSymmetricForm_iff b).mp hb, Preadditive.comp_neg]
  have hsub := sub_eq_zero.mpr hneg; rwa [sub_neg_eq_add] at hsub

/-- When `2` is invertible in `k`, alternating and skew-symmetric bilinear forms coincide. -/
theorem isAlternatingForm_iff_isSkewSymmetricForm (k : Type w) [CommRing k] [Invertible (2 : k)]
    [Linear k C] {V : C} (b : V ⊗ V ⟶ 𝟙_ C) : IsAlternatingForm b ↔ IsSkewSymmetricForm b := by
  apply isAlternatingForm_iff_isSkewSymmetricForm_of_add_self_eq_zero; intro g hg
  have h2g : (2 : k) • g = 0 := by rwa [two_smul]
  calc
    g = (⅟(2 : k) * 2) • g := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : k) • ((2 : k) • g) := mul_smul _ _ _
    _ = 0 := by rw [h2g, smul_zero]

end SymmetricAlternating

/-! ### Characteristic-2 quadratic lift, associated bilinear form, and Frobenius twist -/

section CharTwoBilinearLift
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]

/-- In characteristic `2`, `(𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) - (β_ V V).hom) = 0`. -/
@[reassoc] theorem oneSubBraiding_comp_oneSubBraiding (V : C)
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) - (β_ V V).hom) = 0 := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    SymmetricCategory.symmetry]
  have hneg : -(β_ V V).hom = (β_ V V).hom := (eq_neg_of_add_eq_zero_left (h2 _)).symm
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, hneg,
    ← add_assoc, add_assoc (𝟙 (V ⊗ V)), h2 (β_ V V).hom, add_zero, h2 (𝟙 (V ⊗ V))]

section Kernels
variable [HasKernels C]

/-- The canonical lift `V ⊗ V ⟶ Γ²(V)` of `𝟙 (V ⊗ V) - (β_ V V).hom` in characteristic `2`. -/
noncomputable def liftOneSubBraiding (V : C) (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    V ⊗ V ⟶ divSquare V :=
  kernel.lift (𝟙 (V ⊗ V) - (β_ V V).hom) (𝟙 (V ⊗ V) - (β_ V V).hom)
    (oneSubBraiding_comp_oneSubBraiding V h2)

@[reassoc (attr := simp)] theorem liftOneSubBraiding_ι (V : C)
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    liftOneSubBraiding V h2 ≫ kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) =
      𝟙 (V ⊗ V) - (β_ V V).hom := kernel.lift_ι _ _ _

@[reassoc] theorem liftOneSubBraiding_naturality {W V : C}
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (f : W ⟶ V) :
    liftOneSubBraiding W h2 ≫ divSquareMap f = (f ⊗ₘ f) ≫ liftOneSubBraiding V h2 := by
  rw [← cancel_mono (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)), Category.assoc, Category.assoc,
    divSquareMap_ι, liftOneSubBraiding_ι, liftOneSubBraiding_ι_assoc,
    Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    braiding_naturality]

@[reassoc (attr := simp)] theorem kernel_ι_comp_liftOneSubBraiding (V : C)
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ liftOneSubBraiding V h2 = 0 := by
  rw [← cancel_mono (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)), Category.assoc,
    liftOneSubBraiding_ι, kernel.condition, zero_comp]

/-- The associated bilinear form `β_q : V ⊗ V ⟶ 𝟙_ C` of `q : Γ²(V) ⟶ 𝟙_ C` in char `2`. -/
noncomputable def assocBilinForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} (q : divSquare V ⟶ 𝟙_ C) : V ⊗ V ⟶ 𝟙_ C := liftOneSubBraiding V h2 ≫ q

theorem assocBilinForm_def (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} (q : divSquare V ⟶ 𝟙_ C) : assocBilinForm h2 q = liftOneSubBraiding V h2 ≫ q := rfl

@[simp] theorem assocBilinForm_zero (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    assocBilinForm h2 (0 : divSquare V ⟶ 𝟙_ C) = 0 := by rw [assocBilinForm_def, comp_zero]

theorem assocBilinForm_add (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) {V : C}
    (q₁ q₂ : divSquare V ⟶ 𝟙_ C) :
    assocBilinForm h2 (q₁ + q₂) = assocBilinForm h2 q₁ + assocBilinForm h2 q₂ := by
  rw [assocBilinForm_def, Preadditive.comp_add, assocBilinForm_def, assocBilinForm_def]

@[simp] theorem assocBilinForm_neg (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) {V : C}
    (q : divSquare V ⟶ 𝟙_ C) : assocBilinForm h2 (-q) = -assocBilinForm h2 q := by
  rw [assocBilinForm_def, Preadditive.comp_neg, assocBilinForm_def]

@[simp] theorem assocBilinForm_smul {k : Type w} [Semiring k] [Linear k C]
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) {V : C} (r : k) (q : divSquare V ⟶ 𝟙_ C) :
    assocBilinForm h2 (r • q) = r • assocBilinForm h2 q := by
  rw [assocBilinForm_def, Linear.comp_smul, assocBilinForm_def]

theorem isAlternatingForm_assocBilinForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} (q : divSquare V ⟶ 𝟙_ C) : IsAlternatingForm (assocBilinForm h2 q) := by
  rw [isAlternatingForm_iff, assocBilinForm_def, kernel_ι_comp_liftOneSubBraiding_assoc, zero_comp]

theorem isSymmetricForm_assocBilinForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} (q : divSquare V ⟶ 𝟙_ C) : IsSymmetricForm (assocBilinForm h2 q) :=
  (isAlternatingForm_assocBilinForm h2 q).isSymmetricForm h2

/-- Restriction compatibility for `assocBilinForm`: for any `i : W ⟶ V`,
`assocBilinForm h2 (divSquareMap i ≫ q) = (i ⊗ₘ i) ≫ assocBilinForm h2 q`. -/
theorem assocBilinForm_pullback (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {W V : C} (i : W ⟶ V) (q : divSquare V ⟶ 𝟙_ C) :
    assocBilinForm h2 (divSquareMap i ≫ q) = (i ⊗ₘ i) ≫ assocBilinForm h2 q := by
  rw [assocBilinForm_def, liftOneSubBraiding_naturality_assoc, assocBilinForm_def]

/-- Restricting any symmetric form `b` to `Γ²(V)` gives associated bilinear form `0`. -/
theorem assocBilinForm_comp_of_isSymmetricForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} {b : V ⊗ V ⟶ 𝟙_ C} (hb : IsSymmetricForm b) :
    assocBilinForm h2 (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ b) = 0 := by
  rw [assocBilinForm_def, liftOneSubBraiding_ι_assoc, Preadditive.sub_comp, Category.id_comp,
    (isSymmetricForm_def b).mp hb, sub_self]

end Kernels

section SymToDiv
variable [HasKernels C] [HasCokernels C]

/-- In characteristic `2`, `liftOneSubBraiding V h2` descends to `S²(V) ⟶ Γ²(V)`. -/
noncomputable def symToDiv (V : C) (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    symSquare V ⟶ divSquare V :=
  cokernel.desc (𝟙 (V ⊗ V) - (β_ V V).hom) (liftOneSubBraiding V h2) <| by
    rw [← cancel_mono (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)), Category.assoc,
      liftOneSubBraiding_ι, oneSubBraiding_comp_oneSubBraiding V h2, zero_comp]

@[reassoc (attr := simp)] theorem π_symToDiv (V : C)
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ symToDiv V h2 = liftOneSubBraiding V h2 :=
  cokernel.π_desc _ _ _

/-- Outside characteristic `2` (`Invertible (2 : k)`), `divToSym V` is an isomorphism. -/
theorem isIso_divToSym_of_invertible_two (k : Type w) [CommRing k] [Invertible (2 : k)]
    [Linear k C] (V : C) : IsIso (divToSym V) := by
  have hds : (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) + (β_ V V).hom) = 0 := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      SymmetricCategory.symmetry]; abel
  have hsd : (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ (𝟙 (V ⊗ V) - (β_ V V).hom) = 0 := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      SymmetricCategory.symmetry]; abel
  have hsum : (𝟙 (V ⊗ V) - (β_ V V).hom) + (𝟙 (V ⊗ V) + (β_ V V).hom) =
      (2 : k) • 𝟙 (V ⊗ V) := by rw [two_smul]; abel
  let q : V ⊗ V ⟶ divSquare V := ⅟(2 : k) • kernel.lift _ (𝟙 (V ⊗ V) + (β_ V V).hom) hsd
  have hqι : q ≫ kernel.ι _ = ⅟(2 : k) • (𝟙 (V ⊗ V) + (β_ V V).hom) := by
    rw [Linear.smul_comp, kernel.lift_ι]
  have hdq : (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ q = 0 := by
    rw [← cancel_mono (kernel.ι _), Category.assoc, hqι, Linear.comp_smul, hds, smul_zero,
      zero_comp]
  let inv : symSquare V ⟶ divSquare V := cokernel.desc _ q hdq
  have hcok : cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ inv = q := cokernel.π_desc _ _ _
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · rw [← cancel_mono (kernel.ι _), Category.assoc, Category.id_comp, divToSym_def, Category.assoc,
      reassoc_of% hcok, hqι, Linear.comp_smul]
    have hks : kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) + (β_ V V).hom) =
        (2 : k) • kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) := by
      have h : kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫
          ((𝟙 (V ⊗ V) - (β_ V V).hom) + (𝟙 (V ⊗ V) + (β_ V V).hom)) =
          kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) + (β_ V V).hom) := by
        rw [Preadditive.comp_add, kernel.condition, zero_add]
      rw [← h, hsum, Linear.comp_smul, Category.comp_id]
    rw [hks, smul_smul, invOf_mul_self, one_smul]
  · rw [← cancel_epi (cokernel.π _), Category.comp_id, ← Category.assoc, hcok, divToSym_def,
      ← Category.assoc, hqι, Linear.smul_comp]
    have hπs : (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) =
        (2 : k) • cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) := by
      have h : ((𝟙 (V ⊗ V) - (β_ V V).hom) + (𝟙 (V ⊗ V) + (β_ V V).hom)) ≫
          cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) =
          (𝟙 (V ⊗ V) + (β_ V V).hom) ≫ cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) := by
        rw [Preadditive.add_comp, cokernel.condition, zero_add]
      rw [← h, hsum, Linear.smul_comp, Category.id_comp]
    rw [hπs, smul_smul, invOf_mul_self, one_smul]

end SymToDiv
end CharTwoBilinearLift

section AbelianFrobeniusTwist
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]

/-- The categorical Frobenius twist `V^{(1)} := image (divToSym V)`. -/
noncomputable abbrev frobTwist (V : C) : C := image (divToSym V)

/-- The kernel subobject `A²(V) := kernel (divToSym V)` of `Γ²(V) ⟶ S²(V)`. -/
noncomputable abbrev altSubSquare (V : C) : C := kernel (divToSym V)

/-- The cokernel quotient object `𝐀²(V) := cokernel (divToSym V)` of `Γ²(V) ⟶ S²(V)`. -/
noncomputable abbrev altQuotSquare (V : C) : C := cokernel (divToSym V)

theorem isZero_frobTwist_iff_divToSym_eq_zero (V : C) :
    IsZero (frobTwist V) ↔ divToSym V = 0 := by
  refine ⟨fun h ↦ by rw [← image.fac (divToSym V), h.eq_of_src (image.ι _) 0, comp_zero],
    fun h ↦ ?_⟩
  have hι : image.ι (divToSym V) = 0 := by
    rw [← cancel_epi (factorThruImage (divToSym V)), image.fac, h, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (image.ι (divToSym V)), hι, comp_zero, zero_comp]

/-- In characteristic `2`, `A²(V) ≅ image (𝟙 (V ⊗ V) - (β_ V V).hom)` compatibly into `V ⊗ V`. -/
noncomputable def altSubSquareIsoImage (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    altSubSquare V ≅ image (𝟙 (V ⊗ V) - (β_ V V).hom) :=
  have hk_im : (kernel.ι (divToSym V) ≫ kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) ≫
      cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) = 0 := by
    rw [Category.assoc, ← divToSym_def, kernel.condition]
  have him_d : image.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (𝟙 (V ⊗ V) - (β_ V V).hom) = 0 := by
    rw [← cancel_epi (factorThruImage _), image.fac_assoc, oneSubBraiding_comp_oneSubBraiding V h2,
      comp_zero]
  have him_coker : kernel.lift _ (image.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) him_d ≫ divToSym V = 0 := by
    rw [divToSym_def, kernel.lift_ι_assoc, ← cancel_epi (factorThruImage _), image.fac_assoc,
      cokernel.condition, comp_zero]
  { hom := kernel.lift _ (kernel.ι (divToSym V) ≫ kernel.ι _) hk_im ≫
      (Abelian.imageIsoImage (𝟙 (V ⊗ V) - (β_ V V).hom)).hom
    inv := kernel.lift (divToSym V) (kernel.lift _ (image.ι _) him_d) him_coker
    hom_inv_id := by
      rw [← cancel_mono (kernel.ι (divToSym V)), ← cancel_mono (kernel.ι _), Category.assoc,
        Category.assoc, Category.assoc, kernel.lift_ι_assoc, kernel.lift_ι,
        Abelian.imageIsoImage_hom_comp_image_ι, kernel.lift_ι, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (image.ι (𝟙 (V ⊗ V) - (β_ V V).hom)), Category.assoc, Category.assoc,
        Abelian.imageIsoImage_hom_comp_image_ι, kernel.lift_ι, kernel.lift_ι_assoc, kernel.lift_ι,
        Category.id_comp] }

@[reassoc (attr := simp)] theorem altSubSquareIsoImage_hom_comp_ι
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    (altSubSquareIsoImage h2 V).hom ≫ image.ι (𝟙 (V ⊗ V) - (β_ V V).hom) =
      kernel.ι (divToSym V) ≫ kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) := by
  dsimp [altSubSquareIsoImage]; rw [Category.assoc, Abelian.imageIsoImage_hom_comp_image_ι,
    kernel.lift_ι]

@[reassoc (attr := simp)] theorem altSubSquareIsoImage_inv_comp_ι
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    (altSubSquareIsoImage h2 V).inv ≫ kernel.ι (divToSym V) ≫
        kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) =
      image.ι (𝟙 (V ⊗ V) - (β_ V V).hom) := by
  dsimp [altSubSquareIsoImage]; rw [kernel.lift_ι_assoc, kernel.lift_ι]

/-- In characteristic `2`, `𝐀²(V) ≅ cokernel (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom))`. -/
noncomputable def altQuotSquareIsoCokernelDivSquare (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    (V : C) : altQuotSquare V ≅ cokernel (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) :=
  have hd_coim : (𝟙 (V ⊗ V) - (β_ V V).hom) ≫
      cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) = 0 := by
    calc
      (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom))
          = (liftOneSubBraiding V h2 ≫ kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) ≫
              cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) := by rw [liftOneSubBraiding_ι]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  have hdiv_coim : divToSym V ≫ cokernel.desc _ (cokernel.π (kernel.ι _)) hd_coim = 0 := by
    rw [divToSym_def, Category.assoc, cokernel.π_desc, cokernel.condition]
  have hι_alt : kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom) ≫
      (cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (divToSym V)) = 0 := by
    rw [← Category.assoc, ← divToSym_def, cokernel.condition]
  { hom := cokernel.desc (divToSym V) (cokernel.desc _ (cokernel.π (kernel.ι _)) hd_coim) hdiv_coim
    inv := cokernel.desc (kernel.ι _) (cokernel.π _ ≫ cokernel.π (divToSym V)) hι_alt
    hom_inv_id := by
      rw [← cancel_epi (cokernel.π (divToSym V)),
        ← cancel_epi (cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom)), Category.comp_id,
        cokernel.π_desc_assoc, cokernel.π_desc_assoc, cokernel.π_desc]
    inv_hom_id := by
      rw [← cancel_epi (cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom))), Category.comp_id,
        cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc] }

@[reassoc (attr := simp)] theorem π_comp_altQuotSquareIsoCokernelDivSquare_hom
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (divToSym V) ≫
        (altQuotSquareIsoCokernelDivSquare h2 V).hom =
      cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) := by
  dsimp [altQuotSquareIsoCokernelDivSquare]; rw [cokernel.π_desc, cokernel.π_desc]

@[reassoc (attr := simp)] theorem π_comp_altQuotSquareIsoCokernelDivSquare_inv
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) ≫
        (altQuotSquareIsoCokernelDivSquare h2 V).inv =
      cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (divToSym V) := by
  dsimp [altQuotSquareIsoCokernelDivSquare]; exact cokernel.π_desc _ _ _

/-- In characteristic `2`, `𝐀²(V) ≅ A²(V)` via `Abelian.coimageIsoImage'`. -/
noncomputable def altQuotSquareIsoAltSubSquare (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    altQuotSquare V ≅ altSubSquare V :=
  altQuotSquareIsoCokernelDivSquare h2 V ≪≫
    Abelian.coimageIsoImage' (𝟙 (V ⊗ V) - (β_ V V).hom) ≪≫ (altSubSquareIsoImage h2 V).symm

private theorem π_π_altQuotSquareIsoAltSubSquare_comp_ι
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (divToSym V) ≫
        (altQuotSquareIsoAltSubSquare h2 V).hom ≫ kernel.ι (divToSym V) =
      liftOneSubBraiding V h2 := by
  have hcoim : cokernel.π (kernel.ι (𝟙 (V ⊗ V) - (β_ V V).hom)) ≫
      (Abelian.coimageIsoImage' (𝟙 (V ⊗ V) - (β_ V V).hom)).hom =
      factorThruImage (𝟙 (V ⊗ V) - (β_ V V).hom) := by
    rw [← Abelian.factorThruImage_comp_coimageIsoImage'_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← cancel_mono (kernel.ι _), liftOneSubBraiding_ι]
  dsimp only [altQuotSquareIsoAltSubSquare, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, π_comp_altQuotSquareIsoCokernelDivSquare_hom_assoc, reassoc_of% hcoim,
    altSubSquareIsoImage_inv_comp_ι, image.fac]

/-- `assocBilinForm h2 q` equals `V ⊗ V ↠ S²(V) ↠ 𝐀²(V) ≅ A²(V) ↪ Γ²(V) → 𝟙_ C`. -/
theorem assocBilinForm_eq_altQuotSquare_comp (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V : C} (q : divSquare V ⟶ 𝟙_ C) :
    assocBilinForm h2 q =
      cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ cokernel.π (divToSym V) ≫
        (altQuotSquareIsoAltSubSquare h2 V).hom ≫ kernel.ι (divToSym V) ≫ q := by
  rw [assocBilinForm_def, ← reassoc_of% (π_π_altQuotSquareIsoAltSubSquare_comp_ι h2 V)]

/-- When `divToSym V = 0`, `S²(V)` is canonically isomorphic to `Γ²(V)`. -/
noncomputable def symSquareIsoDivSquareOfFrobTwistZero
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0) :
    symSquare V ≅ divSquare V :=
  (cokernelIsoOfEq h0 ≪≫ cokernelZeroIsoTarget).symm ≪≫
    altQuotSquareIsoAltSubSquare h2 V ≪≫ (kernelIsoOfEq h0 ≪≫ kernelZeroIsoSource)

@[reassoc (attr := simp)] theorem π_symSquareIsoDivSquareOfFrobTwistZero_hom
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0) :
    cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom) ≫
        (symSquareIsoDivSquareOfFrobTwistZero h2 V h0).hom =
      liftOneSubBraiding V h2 := by
  dsimp only [symSquareIsoDivSquareOfFrobTwistZero, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, cokernelZeroIsoTarget_inv, kernelZeroIsoSource_hom]
  simp only [Category.assoc, π_comp_cokernelIsoOfEq_inv_assoc, kernelIsoOfEq_hom_comp_ι]
  exact π_π_altQuotSquareIsoAltSubSquare_comp_ι h2 V

theorem symSquareIsoDivSquareOfFrobTwistZero_hom_eq_symToDiv
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0) :
    (symSquareIsoDivSquareOfFrobTwistZero h2 V h0).hom = symToDiv V h2 := by
  rw [← cancel_epi (cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom)),
    π_symSquareIsoDivSquareOfFrobTwistZero_hom, π_symToDiv]

/-- When `divToSym V = 0` in characteristic `2`, symmetric and alternating forms coincide. -/
theorem isSymmetricForm_iff_isAlternatingForm_of_divToSym_eq_zero
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) {V : C} (h0 : divToSym V = 0)
    (b : V ⊗ V ⟶ 𝟙_ C) : IsSymmetricForm b ↔ IsAlternatingForm b :=
  ⟨fun hb ↦ by
      rw [isAlternatingForm_iff, ← hb.π_desc, ← Category.assoc, ← divToSym_def, h0, zero_comp],
   fun hb ↦ hb.isSymmetricForm h2⟩

/-- When `divToSym V = 0` in characteristic `2`, `q ↦ assocBilinForm h2 q` gives an explicit
bijection `(divSquare V ⟶ 𝟙_ C) ≃ { b : V ⊗ V ⟶ 𝟙_ C // IsSymmetricForm b }`. -/
noncomputable def quadFormEquivSymmetricFormOfFrobTwistZero
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0) :
    (divSquare V ⟶ 𝟙_ C) ≃ { b : V ⊗ V ⟶ 𝟙_ C // IsSymmetricForm b } where
  toFun q := ⟨assocBilinForm h2 q, isSymmetricForm_assocBilinForm h2 q⟩
  invFun b := (symSquareIsoDivSquareOfFrobTwistZero h2 V h0).inv ≫ b.2.desc
  left_inv q := by
    dsimp only
    rw [Iso.inv_comp_eq, ← cancel_epi (cokernel.π (𝟙 (V ⊗ V) - (β_ V V).hom)),
      IsSymmetricForm.π_desc, ← Category.assoc, π_symSquareIsoDivSquareOfFrobTwistZero_hom,
      assocBilinForm_def]
  right_inv b := by
    apply Subtype.ext; dsimp only
    rw [assocBilinForm_def, ← π_symSquareIsoDivSquareOfFrobTwistZero_hom h2 V h0, Category.assoc,
      Iso.hom_inv_id_assoc, IsSymmetricForm.π_desc]

@[simp] theorem quadFormEquivSymmetricFormOfFrobTwistZero_apply
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0)
    (q : divSquare V ⟶ 𝟙_ C) :
    (quadFormEquivSymmetricFormOfFrobTwistZero h2 V h0 q).1 = assocBilinForm h2 q := rfl

@[simp] theorem quadFormEquivSymmetricFormOfFrobTwistZero_symm_apply
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) (V : C) (h0 : divToSym V = 0)
    (b : { b : V ⊗ V ⟶ 𝟙_ C // IsSymmetricForm b }) :
    (quadFormEquivSymmetricFormOfFrobTwistZero h2 V h0).symm b =
      (symSquareIsoDivSquareOfFrobTwistZero h2 V h0).inv ≫ b.2.desc := rfl

theorem isNonsingularForm_quadFormEquivSymmetricFormOfFrobTwistZero_symm
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) {V : C} [HasRightDual V] (h0 : divToSym V = 0)
    (b : { b : V ⊗ V ⟶ 𝟙_ C // IsSymmetricForm b }) :
    IsNonsingularForm
        (assocBilinForm h2 ((quadFormEquivSymmetricFormOfFrobTwistZero h2 V h0).symm b)) ↔
      IsNonsingularForm b.1 := by
  have h := congrArg Subtype.val
    ((quadFormEquivSymmetricFormOfFrobTwistZero h2 V h0).apply_symm_apply b)
  rw [quadFormEquivSymmetricFormOfFrobTwistZero_apply] at h; rw [h]

end AbelianFrobeniusTwist

/-! ### Operations on quadratic forms, `QuadIsoClass`, and bilinear-action erratum -/

section QuadOperations

section Braided
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [HasKernels C]

/-- Two quadratic forms `q₁, q₂` are *equivalent* if
`∃ e : V ≅ W, divSquareMap e.hom ≫ q₂ = q₁`. -/
def AreEquivalentQuadForms {V W : C} (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) :
    Prop := ∃ e : V ≅ W, divSquareMap e.hom ≫ q₂ = q₁

theorem areEquivalentQuadForms_def {V W : C} (q₁ : divSquare V ⟶ 𝟙_ C)
    (q₂ : divSquare W ⟶ 𝟙_ C) :
    AreEquivalentQuadForms q₁ q₂ = (∃ e : V ≅ W, divSquareMap e.hom ≫ q₂ = q₁) := rfl

@[simp, grind =] theorem areEquivalentQuadForms_iff {V W : C} (q₁ : divSquare V ⟶ 𝟙_ C)
    (q₂ : divSquare W ⟶ 𝟙_ C) :
    AreEquivalentQuadForms q₁ q₂ ↔ ∃ e : V ≅ W, divSquareMap e.hom ≫ q₂ = q₁ := Iff.rfl

theorem AreEquivalentQuadForms.refl {V : C} (q : divSquare V ⟶ 𝟙_ C) :
    AreEquivalentQuadForms q q := ⟨Iso.refl V, by simp⟩

theorem AreEquivalentQuadForms.symm {V W : C} {q₁ : divSquare V ⟶ 𝟙_ C}
    {q₂ : divSquare W ⟶ 𝟙_ C} (h : AreEquivalentQuadForms q₁ q₂) :
    AreEquivalentQuadForms q₂ q₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, by
    rw [← he, Iso.symm_hom, ← divSquareMap_comp_assoc, e.inv_hom_id, divSquareMap_id,
      Category.id_comp]⟩

theorem AreEquivalentQuadForms.trans {U V W : C} {q₁ : divSquare U ⟶ 𝟙_ C}
    {q₂ : divSquare V ⟶ 𝟙_ C} {q₃ : divSquare W ⟶ 𝟙_ C}
    (h₁ : AreEquivalentQuadForms q₁ q₂) (h₂ : AreEquivalentQuadForms q₂ q₃) :
    AreEquivalentQuadForms q₁ q₃ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, divSquareMap_comp, Category.assoc, he₂, he₁]⟩

/-- The orthogonal sum `q₁ ⊥ q₂ : Γ²(V ⊞ W) ⟶ 𝟙_ C` of two quadratic forms. -/
noncomputable def orthSumQuadForm {V W : C} [HasBinaryBiproduct V W]
    (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) : divSquare (V ⊞ W) ⟶ 𝟙_ C :=
  divSquareMap biprod.fst ≫ q₁ + divSquareMap biprod.snd ≫ q₂

theorem orthSumQuadForm_def {V W : C} [HasBinaryBiproduct V W]
    (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) :
    orthSumQuadForm q₁ q₂ = divSquareMap biprod.fst ≫ q₁ + divSquareMap biprod.snd ≫ q₂ := rfl

@[simp] theorem inl_orthSumQuadForm [MonoidalPreadditive C] {V W : C} [HasBinaryBiproduct V W]
    (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) :
    divSquareMap biprod.inl ≫ orthSumQuadForm q₁ q₂ = q₁ := by
  rw [orthSumQuadForm_def, Preadditive.comp_add, ← divSquareMap_comp_assoc,
    ← divSquareMap_comp_assoc, biprod.inl_fst, biprod.inl_snd, divSquareMap_id, divSquareMap_zero,
    Category.id_comp, zero_comp, add_zero]

@[simp] theorem inr_orthSumQuadForm [MonoidalPreadditive C] {V W : C} [HasBinaryBiproduct V W]
    (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) :
    divSquareMap biprod.inr ≫ orthSumQuadForm q₁ q₂ = q₂ := by
  rw [orthSumQuadForm_def, Preadditive.comp_add, ← divSquareMap_comp_assoc,
    ← divSquareMap_comp_assoc, biprod.inr_fst, biprod.inr_snd, divSquareMap_id, divSquareMap_zero,
    Category.id_comp, zero_comp, zero_add]

theorem AreEquivalentQuadForms.orthSum {V V' W W' : C} [HasBinaryBiproduct V W]
    [HasBinaryBiproduct V' W'] {q₁ : divSquare V ⟶ 𝟙_ C} {q₁' : divSquare V' ⟶ 𝟙_ C}
    {q₂ : divSquare W ⟶ 𝟙_ C} {q₂' : divSquare W' ⟶ 𝟙_ C}
    (h₁ : AreEquivalentQuadForms q₁ q₁') (h₂ : AreEquivalentQuadForms q₂ q₂') :
    AreEquivalentQuadForms (orthSumQuadForm q₁ q₂) (orthSumQuadForm q₁' q₂') := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨biprod.mapIso e₁ e₂, ?_⟩
  rw [orthSumQuadForm_def, orthSumQuadForm_def, biprod.mapIso_hom, Preadditive.comp_add,
    ← divSquareMap_comp_assoc, ← divSquareMap_comp_assoc, biprod.map_fst, biprod.map_snd,
    divSquareMap_comp_assoc, divSquareMap_comp_assoc, he₁, he₂]

end Braided

section Symmetric
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [HasKernels C]

theorem AreEquivalentQuadForms.assocBilinForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V W : C} {q₁ : divSquare V ⟶ 𝟙_ C} {q₂ : divSquare W ⟶ 𝟙_ C}
    (h : AreEquivalentQuadForms q₁ q₂) :
    AreEquivalentForms (assocBilinForm h2 q₁) (assocBilinForm h2 q₂) := by
  obtain ⟨e, he⟩ := h; exact ⟨e, by rw [← he, assocBilinForm_pullback]⟩

/-- `assocBilinForm` preserves orthogonal sums. -/
theorem assocBilinForm_orthSumQuadForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V W : C} [HasBinaryBiproduct V W] (q₁ : divSquare V ⟶ 𝟙_ C) (q₂ : divSquare W ⟶ 𝟙_ C) :
    assocBilinForm h2 (orthSumQuadForm q₁ q₂) =
      orthSumForm (assocBilinForm h2 q₁) (assocBilinForm h2 q₂) := by
  rw [orthSumQuadForm_def, assocBilinForm_add, assocBilinForm_pullback, assocBilinForm_pullback,
    orthSumForm_def]

/-- The candidate action `γ · q : Γ²(V ⊗ W) ⟶ 𝟙_ C` restricting `tensorForm γ (assocBilinForm q)`
along `kernel.ι`. -/
noncomputable def bilinActQuadForm (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V W : C} (γ : V ⊗ V ⟶ 𝟙_ C) (q : divSquare W ⟶ 𝟙_ C) : divSquare (V ⊗ W) ⟶ 𝟙_ C :=
  kernel.ι (𝟙 ((V ⊗ W) ⊗ (V ⊗ W)) - (β_ (V ⊗ W) (V ⊗ W)).hom) ≫
    tensorForm γ (assocBilinForm h2 q)

theorem bilinActQuadForm_def (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V W : C} (γ : V ⊗ V ⟶ 𝟙_ C) (q : divSquare W ⟶ 𝟙_ C) :
    bilinActQuadForm h2 γ q =
      kernel.ι (𝟙 ((V ⊗ W) ⊗ (V ⊗ W)) - (β_ (V ⊗ W) (V ⊗ W)).hom) ≫
        tensorForm γ (assocBilinForm h2 q) := rfl

/-- Refutation of the `W(C)`-action claim in arXiv:2406.06712 (§2.2): in characteristic `2`,
`assocBilinForm h2 (bilinActQuadForm h2 γ q) = 0` for any symmetric `γ` and quadratic `q`. -/
theorem assocBilinForm_bilinActQuadForm_eq_zero (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0)
    {V W : C} {γ : V ⊗ V ⟶ 𝟙_ C} (hγ : IsSymmetricForm γ) (q : divSquare W ⟶ 𝟙_ C) :
    assocBilinForm h2 (bilinActQuadForm h2 γ q) = 0 := by
  rw [bilinActQuadForm_def]
  exact assocBilinForm_comp_of_isSymmetricForm h2 (hγ.tensor (isSymmetricForm_assocBilinForm h2 q))

end Symmetric

/-- On any non-zero right-dualizable object `V`, the zero bilinear form is not non-singular. -/
theorem not_isNonsingularForm_zero_of_not_isZero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {V : C} [HasRightDual V] (hV : ¬ IsZero V) :
    ¬ IsNonsingularForm (0 : V ⊗ V ⟶ 𝟙_ C) := by
  intro hns; rw [isNonsingularForm_def, formToRightDual_zero] at hns
  exact hV ((Limits.IsZero.iff_id_eq_zero V).mpr
    ((IsIso.hom_inv_id (0 : V ⟶ Vᘁ)).symm.trans zero_comp))

end QuadOperations

/-! ### Non-degenerate quadratic objects and the monoid `QuadIsoClass` -/

section NondegQuadObjects
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [HasKernels C]

/-- A non-degenerate quadratic object `(V, q)` in characteristic `2`. -/
structure NondegQuadObj (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The quadratic form `Γ²(obj) ⟶ 𝟙_ C`. -/
  form : divSquare obj ⟶ 𝟙_ C
  /-- Non-degeneracy of the associated symmetric bilinear form. -/
  nondegenerate : IsNonsingularForm (assocBilinForm h2 form)

variable {C}

/-- The non-singular symmetric bilinear object `QuadraticObj C` underlying `Q`. -/
@[simps obj form] noncomputable def NondegQuadObj.toQuadraticObj
    {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0} (Q : NondegQuadObj C h2) : QuadraticObj C where
  obj := Q.obj; form := assocBilinForm h2 Q.form
  symm := isSymmetricForm_assocBilinForm h2 Q.form; nonsingular := Q.nondegenerate

/-- An isometry between two non-degenerate quadratic objects `Q₁` and `Q₂`. -/
@[ext] structure NondegQuadObj.Iso {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0}
    (Q₁ Q₂ : NondegQuadObj C h2) where
  /-- The underlying isomorphism `Q₁.obj ≅ Q₂.obj`. -/
  iso : Q₁.obj ≅ Q₂.obj
  /-- Compatibility of `iso` with the quadratic forms. -/
  map_form : divSquareMap iso.hom ≫ Q₂.form = Q₁.form

namespace NondegQuadObj.Iso
variable {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0}

/-- Identity isometry on a non-degenerate quadratic object. -/
@[simps] def refl (Q : NondegQuadObj C h2) : Q.Iso Q where
  iso := CategoryTheory.Iso.refl Q.obj; map_form := by simp

/-- Inverse of an isometry between non-degenerate quadratic objects. -/
@[simps] def symm {Q₁ Q₂ : NondegQuadObj C h2} (e : Q₁.Iso Q₂) : Q₂.Iso Q₁ where
  iso := e.iso.symm
  map_form := by
    rw [← e.map_form, Iso.symm_hom, ← divSquareMap_comp_assoc, e.iso.inv_hom_id, divSquareMap_id,
      Category.id_comp]

/-- Composition of isometries between non-degenerate quadratic objects. -/
@[simps] def trans {Q₁ Q₂ Q₃ : NondegQuadObj C h2} (e₁ : Q₁.Iso Q₂) (e₂ : Q₂.Iso Q₃) :
    Q₁.Iso Q₃ where
  iso := e₁.iso ≪≫ e₂.iso
  map_form := by rw [Iso.trans_hom, divSquareMap_comp_assoc, e₂.map_form, e₁.map_form]

/-- Underlying bilinear isometry induced by a quadratic isometry. -/
@[simps] noncomputable def toQuadraticObj {Q₁ Q₂ : NondegQuadObj C h2} (e : Q₁.Iso Q₂) :
    Q₁.toQuadraticObj.Iso Q₂.toQuadraticObj where
  iso := e.iso
  map_form := by
    dsimp only [NondegQuadObj.toQuadraticObj]; rw [← e.map_form, assocBilinForm_pullback]

end NondegQuadObj.Iso
end NondegQuadObjects

/-- The isometry equivalence relation on `NondegQuadObj C h2`. -/
def NondegQuadObj.isoSetoid (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] [Preadditive C] [HasKernels C]
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) : Setoid (NondegQuadObj C h2) where
  r Q₁ Q₂ := Nonempty (Q₁.Iso Q₂)
  iseqv := ⟨fun Q ↦ ⟨.refl Q⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

section NondegQuadMonoidOps
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [HasKernels C]
  {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0} [MonoidalPreadditive C]

/-- The zero non-degenerate quadratic object on `0 : C`. -/
@[simps obj form] noncomputable def NondegQuadObj.zero [HasZeroObject C] : NondegQuadObj C h2 where
  obj := 0; form := 0
  nondegenerate := by rw [assocBilinForm_zero]; exact QuadraticObj.zero.nonsingular

section BinaryBiproducts
variable [HasBinaryBiproducts C]

/-- Orthogonal direct sum of two non-degenerate quadratic objects. -/
@[simps obj form] noncomputable def NondegQuadObj.orthSum (Q₁ Q₂ : NondegQuadObj C h2) :
    NondegQuadObj C h2 where
  obj := Q₁.obj ⊞ Q₂.obj; form := orthSumQuadForm Q₁.form Q₂.form
  nondegenerate := by
    rw [assocBilinForm_orthSumQuadForm]; exact Q₁.nondegenerate.orthSum Q₂.nondegenerate

/-- Orthogonal direct sum of two quadratic isometries. -/
@[simps] noncomputable def NondegQuadObj.Iso.orthSum {Q₁ Q₁' Q₂ Q₂' : NondegQuadObj C h2}
    (e₁ : Q₁.Iso Q₁') (e₂ : Q₂.Iso Q₂') : (Q₁.orthSum Q₂).Iso (Q₁'.orthSum Q₂') where
  iso := biprod.mapIso e₁.iso e₂.iso
  map_form := by
    dsimp only [NondegQuadObj.orthSum]
    rw [orthSumQuadForm_def, orthSumQuadForm_def, biprod.mapIso_hom, Preadditive.comp_add,
      ← divSquareMap_comp_assoc, ← divSquareMap_comp_assoc, biprod.map_fst, biprod.map_snd,
      divSquareMap_comp_assoc, divSquareMap_comp_assoc, e₁.map_form, e₂.map_form]

/-- Commutativity isometry `Q₁ ⊥ Q₂ ≅ Q₂ ⊥ Q₁` of non-degenerate quadratic objects. -/
@[simps] noncomputable def NondegQuadObj.orthSumCommIso (Q₁ Q₂ : NondegQuadObj C h2) :
    (Q₁.orthSum Q₂).Iso (Q₂.orthSum Q₁) where
  iso := biprod.braiding Q₁.obj Q₂.obj
  map_form := by
    dsimp only [NondegQuadObj.orthSum]
    rw [orthSumQuadForm_def, orthSumQuadForm_def, biprod.braiding_hom, Preadditive.comp_add,
      ← divSquareMap_comp_assoc, ← divSquareMap_comp_assoc, biprod.lift_fst, biprod.lift_snd,
      add_comm]

/-- Associativity isometry `(Q₁ ⊥ Q₂) ⊥ Q₃ ≅ Q₁ ⊥ (Q₂ ⊥ Q₃)` of non-degenerate quadratic
objects. -/
@[simps] noncomputable def NondegQuadObj.orthSumAssocIso (Q₁ Q₂ Q₃ : NondegQuadObj C h2) :
    ((Q₁.orthSum Q₂).orthSum Q₃).Iso (Q₁.orthSum (Q₂.orthSum Q₃)) where
  iso := biprod.associator Q₁.obj Q₂.obj Q₃.obj
  map_form := by
    dsimp only [NondegQuadObj.orthSum]
    simp only [orthSumQuadForm_def, biprod.associator_hom, Preadditive.comp_add,
      ← divSquareMap_comp_assoc, biprod.lift_fst, biprod.lift_snd, biprod.lift_snd_assoc,
      add_assoc]

/-- Left unit isometry `0 ⊥ Q ≅ Q` of non-degenerate quadratic objects. -/
noncomputable def NondegQuadObj.zeroOrthSumIso [HasZeroObject C] (Q : NondegQuadObj C h2) :
    (NondegQuadObj.zero.orthSum Q).Iso Q where
  iso :=
    { hom := biprod.snd, inv := biprod.inr
      hom_inv_id := by
        dsimp only [NondegQuadObj.orthSum, NondegQuadObj.zero]
        have h0 : (biprod.fst : (0 : C) ⊞ Q.obj ⟶ 0) ≫ (biprod.inl : 0 ⟶ (0 : C) ⊞ Q.obj) =
            0 := by rw [(Limits.isZero_zero C).eq_of_tgt biprod.fst 0, zero_comp]
        simpa [h0] using biprod.total (X := (0 : C)) (Y := Q.obj)
      inv_hom_id := biprod.inr_snd }
  map_form := by
    dsimp only [NondegQuadObj.orthSum, NondegQuadObj.zero]
    rw [orthSumQuadForm_def, comp_zero, zero_add]

/-- Right unit isometry `Q ⊥ 0 ≅ Q` of non-degenerate quadratic objects. -/
noncomputable def NondegQuadObj.orthSumZeroIso [HasZeroObject C] (Q : NondegQuadObj C h2) :
    (Q.orthSum NondegQuadObj.zero).Iso Q where
  iso :=
    { hom := biprod.fst, inv := biprod.inl
      hom_inv_id := by
        dsimp only [NondegQuadObj.orthSum, NondegQuadObj.zero]
        have h0 : (biprod.snd : Q.obj ⊞ (0 : C) ⟶ 0) ≫ (biprod.inr : 0 ⟶ Q.obj ⊞ (0 : C)) =
            0 := by rw [(Limits.isZero_zero C).eq_of_tgt biprod.snd 0, zero_comp]
        simpa [h0] using biprod.total (X := Q.obj) (Y := (0 : C))
      inv_hom_id := biprod.inl_fst }
  map_form := by
    dsimp only [NondegQuadObj.orthSum, NondegQuadObj.zero]
    rw [orthSumQuadForm_def, comp_zero, add_zero]

end BinaryBiproducts
end NondegQuadMonoidOps

/-- Isometry classes of non-degenerate quadratic objects in `C` in characteristic `2`. -/
def QuadIsoClass (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [RightRigidCategory C] [Preadditive C] [HasKernels C]
    (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) : Type (max u v) :=
  Quotient (NondegQuadObj.isoSetoid C h2)

/-- The canonical projection `NondegQuadObj C h2 → QuadIsoClass C h2`. -/
def QuadIsoClass.mk {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [RightRigidCategory C] [Preadditive C] [HasKernels C]
    {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0} (Q : NondegQuadObj C h2) : QuadIsoClass C h2 :=
  Quotient.mk (NondegQuadObj.isoSetoid C h2) Q

section QuadIsoClassMonoid
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [HasKernels C]
  (h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) [MonoidalPreadditive C]

noncomputable instance instZeroQuadIsoClass [HasZeroObject C] : Zero (QuadIsoClass C h2) :=
  ⟨QuadIsoClass.mk NondegQuadObj.zero⟩

noncomputable instance instAddQuadIsoClass [HasBinaryBiproducts C] : Add (QuadIsoClass C h2) :=
  ⟨Quotient.lift₂ (fun Q₁ Q₂ ↦ QuadIsoClass.mk (Q₁.orthSum Q₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ Quotient.sound ⟨e₁.orthSum e₂⟩)⟩

/-- Orthogonal sum equips `QuadIsoClass C h2` with an `AddCommMonoid` structure. -/
noncomputable instance instAddCommMonoidQuadIsoClass [HasZeroObject C] [HasBinaryBiproducts C] :
    AddCommMonoid (QuadIsoClass C h2) where
  zero_add x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.zeroOrthSumIso⟩
  add_zero x := Quotient.inductionOn x fun Q ↦ Quotient.sound ⟨Q.orthSumZeroIso⟩
  add_assoc x y z := Quotient.inductionOn₃ x y z fun Q₁ Q₂ Q₃ ↦
    Quotient.sound ⟨NondegQuadObj.orthSumAssocIso Q₁ Q₂ Q₃⟩
  add_comm x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦
    Quotient.sound ⟨NondegQuadObj.orthSumCommIso Q₁ Q₂⟩
  nsmul := nsmulRec

end QuadIsoClassMonoid

namespace QuadIsoClass
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [Preadditive C] [HasKernels C]
  {h2 : ∀ {X Y : C} (f : X ⟶ Y), f + f = 0}

theorem mk_eq_of_iso {Q₁ Q₂ : NondegQuadObj C h2} (e : Q₁.Iso Q₂) : mk Q₁ = mk Q₂ :=
  Quotient.sound ⟨e⟩

@[simp] theorem mk_eq_mk_iff {Q₁ Q₂ : NondegQuadObj C h2} :
    mk Q₁ = mk Q₂ ↔ Nonempty (Q₁.Iso Q₂) := Quotient.eq (r := NondegQuadObj.isoSetoid C h2)

theorem mk_surjective : Function.Surjective (mk (C := C) (h2 := h2)) := Quotient.exists_rep

@[elab_as_elim] theorem induction_on {P : QuadIsoClass C h2 → Prop} (x : QuadIsoClass C h2)
    (h : ∀ Q : NondegQuadObj C h2, P (mk Q)) : P x := Quotient.inductionOn x h

section MonoidHom
variable [MonoidalPreadditive C]

@[simp] theorem mk_zero [HasZeroObject C] :
    mk (NondegQuadObj.zero (C := C) (h2 := h2)) = 0 := rfl

@[simp] theorem mk_orthSum [HasBinaryBiproducts C] (Q₁ Q₂ : NondegQuadObj C h2) :
    mk (Q₁.orthSum Q₂) = mk Q₁ + mk Q₂ := rfl

/-- The canonical additive monoid homomorphism `QuadIsoClass C h2 →+ QuadraticIsoClass C`. -/
noncomputable def assocBilinHom [HasZeroObject C] [HasBinaryBiproducts C] :
    QuadIsoClass C h2 →+ QuadraticIsoClass C where
  toFun := Quotient.lift (fun Q ↦ QuadraticIsoClass.mk Q.toQuadraticObj)
    fun _ _ ⟨e⟩ ↦ QuadraticIsoClass.mk_eq_of_iso e.toQuadraticObj
  map_zero' := QuadraticIsoClass.mk_eq_mk_iff.mpr <| by
    have hmk : ∀ {M : C} (b : M ⊗ M ⟶ 𝟙_ C) {Q₁ Q₂ : QuadraticObj C},
        Q₁.obj = M → Q₂.obj = M → HEq Q₁.form b → HEq Q₂.form b → Nonempty (Q₁.Iso Q₂) := by
      rintro M b ⟨o₁, f₁, s₁, n₁⟩ ⟨o₂, f₂, s₂, n₂⟩ rfl rfl hf₁ hf₂
      cases hf₁; cases hf₂; exact ⟨⟨Iso.refl _, by simp⟩⟩
    exact hmk (0 : (0 : C) ⊗ 0 ⟶ 𝟙_ C) rfl QuadraticObj.zero_obj
      (heq_of_eq (by simp [NondegQuadObj.toQuadraticObj, NondegQuadObj.zero]))
      (heq_of_eq QuadraticObj.zero_form)
  map_add' x y := Quotient.inductionOn₂ x y fun Q₁ Q₂ ↦ QuadraticIsoClass.mk_eq_mk_iff.mpr <| by
    have hmk : ∀ {M : C} (b : M ⊗ M ⟶ 𝟙_ C) {R₁ R₂ : QuadraticObj C},
        R₁.obj = M → R₂.obj = M → HEq R₁.form b → HEq R₂.form b → Nonempty (R₁.Iso R₂) := by
      rintro M b ⟨o₁, f₁, s₁, n₁⟩ ⟨o₂, f₂, s₂, n₂⟩ rfl rfl hf₁ hf₂
      cases hf₁; cases hf₂; exact ⟨⟨Iso.refl _, by simp⟩⟩
    exact hmk (orthSumForm (assocBilinForm h2 Q₁.form) (assocBilinForm h2 Q₂.form))
      rfl (QuadraticObj.orthSum_obj _ _)
      (heq_of_eq (by simp [NondegQuadObj.toQuadraticObj, NondegQuadObj.orthSum,
        assocBilinForm_orthSumQuadForm]))
      (heq_of_eq (QuadraticObj.orthSum_form_eq_orthSumForm _ _))

@[simp] theorem assocBilinHom_mk [HasZeroObject C] [HasBinaryBiproducts C]
    (Q : NondegQuadObj C h2) : assocBilinHom (mk Q) = QuadraticIsoClass.mk Q.toQuadraticObj := rfl

end MonoidHom
end QuadIsoClass

/-! ### Concrete non-vacuity and separation witnesses on `FGModuleCat` -/

section ConcreteWitnesses

/-- The upper-triangular bilinear form `u ⊗ₜ v ↦ u 0 * v 1` on `FGModuleCat.of K (Fin 2 → K)`. -/
noncomputable def upperProjForm (K : Type u) [Field K] :
    FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K) ⟶ 𝟙_ (FGModuleCat K) :=
  ConcreteCategory.ofHom
    (X := FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K))
    (Y := 𝟙_ (FGModuleCat K)) <|
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ u 0 * v 1
            map_add' := fun v w ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          change (u₁ 0 + u₂ 0) * v 1 = u₁ 0 * v 1 + u₂ 0 * v 1; ring
        map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
          change (c * u 0) * v 1 = c * (u 0 * v 1); ring }

theorem upperProjForm_hom_hom_tmul (K : Type u) [Field K] (u v : Fin 2 → K) :
    (upperProjForm K).hom.hom (u ⊗ₜ[K] v) = u 0 * v 1 := rfl

/-- The diagonal dot-product form `u ⊗ₜ v ↦ u 0 * v 0 + u 1 * v 1` on `Fin 2 → K`. -/
noncomputable def diagForm (K : Type u) [Field K] :
    FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K) ⟶ 𝟙_ (FGModuleCat K) :=
  ConcreteCategory.ofHom
    (X := FGModuleCat.of K (Fin 2 → K) ⊗ FGModuleCat.of K (Fin 2 → K))
    (Y := 𝟙_ (FGModuleCat K)) <|
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ u 0 * v 0 + u 1 * v 1
            map_add' := fun v w ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          change (u₁ 0 + u₂ 0) * v 0 + (u₁ 1 + u₂ 1) * v 1 =
            (u₁ 0 * v 0 + u₁ 1 * v 1) + (u₂ 0 * v 0 + u₂ 1 * v 1); ring
        map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
          change (c * u 0) * v 0 + (c * u 1) * v 1 = c * (u 0 * v 0 + u 1 * v 1); ring }

theorem diagForm_hom_hom_tmul (K : Type u) [Field K] (u v : Fin 2 → K) :
    (diagForm K).hom.hom (u ⊗ₜ[K] v) = u 0 * v 0 + u 1 * v 1 := rfl

/-- The standard hyperbolic quadratic form `q(x) = x 0 * x 1` on `FGModuleCat.of K (Fin 2 → K)`. -/
noncomputable def hyperbolicQuadForm (K : Type u) [Field K] :
    divSquare (FGModuleCat.of K (Fin 2 → K)) ⟶ 𝟙_ (FGModuleCat K) := kernel.ι _ ≫ upperProjForm K

private theorem symplecticForm_tmul (K : Type u) [Field K] (u v : Fin 2 → K) :
    (symplecticForm K).hom.hom (u ⊗ₜ[K] v) = u 0 * v 1 - u 1 * v 0 := rfl

private theorem fgModuleCat_sub_hom_hom {R : Type u} [Ring R] {A B : FGModuleCat.{v} R}
    (f g : A ⟶ B) : (f - g).hom.hom = f.hom.hom - g.hom.hom := rfl

/-- Over any field `K`, `diagForm K` is symmetric. -/
theorem isSymmetricForm_diagForm (K : Type u) [Field K] : IsSymmetricForm (diagForm K) := by
  rw [isSymmetricForm_def]; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro u v
  have hbr : (β_ (FGModuleCat.of K (Fin 2 → K)) (FGModuleCat.of K (Fin 2 → K))).hom.hom.hom
      (u ⊗ₜ[K] v) = v ⊗ₜ[K] u := by rw [FGModuleCat.braiding_hom_hom_hom]; rfl
  rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hbr, diagForm_hom_hom_tmul,
    diagForm_hom_hom_tmul]; ring

/-- Over `ZMod 2`, `diagForm (ZMod 2)` is symmetric but NOT alternating. -/
theorem not_isAlternatingForm_diagForm_zmodTwo : ¬ IsAlternatingForm (diagForm (ZMod 2)) := by
  intro h
  let V : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)
  let e0 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let z : 𝟙_ (FGModuleCat.{0} (ZMod 2)) ⟶ (V ⊗ V : FGModuleCat.{0} (ZMod 2)) :=
    (FGModuleCat.tensorUnitHomLinearEquiv (V ⊗ V)).symm (e0 ⊗ₜ[ZMod 2] e0)
  have hz1 : z.hom.hom (1 : ZMod 2) = e0 ⊗ₜ[ZMod 2] e0 := by
    rw [← FGModuleCat.tensorUnitHomLinearEquiv_apply (V ⊗ V) z, LinearEquiv.apply_symm_apply]
  have hz0 : z ≫ (𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom) = 0 := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
    let c : ZMod 2 := a
    have ha : c = c • (1 : ZMod 2) := ((smul_eq_mul c 1).trans (mul_one c)).symm
    have hbr : (β_ V V).hom.hom.hom (e0 ⊗ₜ[ZMod 2] e0) = e0 ⊗ₜ[ZMod 2] e0 := by
      rw [FGModuleCat.braiding_hom_hom_hom]; rfl
    have h1 : (𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom).hom.hom
        (z.hom.hom (1 : ZMod 2)) = 0 := by
      rw [fgModuleCat_sub_hom_hom, LinearMap.sub_apply, FGModuleCat.hom_hom_id,
        LinearMap.id_apply, hz1, hbr, sub_self]
    change (𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom).hom.hom (z.hom.hom c) = 0
    rw [ha, map_smul, map_smul, h1, smul_zero]
  let kz := kernel.lift (𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom) z hz0
  have hzero : z ≫ diagForm (ZMod 2) = 0 := by
    calc
      z ≫ diagForm (ZMod 2)
          = (kz ≫ kernel.ι (𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom)) ≫
              diagForm (ZMod 2) := by rw [kernel.lift_ι]
      _ = kz ≫ (kernel.ι _ ≫ diagForm (ZMod 2)) := Category.assoc _ _ _
      _ = 0 := by rw [(isAlternatingForm_iff (diagForm (ZMod 2))).mp h, comp_zero]
  have hev := congrArg (fun f : 𝟙_ (FGModuleCat.{0} (ZMod 2)) ⟶ 𝟙_ (FGModuleCat.{0} (ZMod 2)) ↦
    f.hom.hom (1 : ZMod 2)) hzero
  change (diagForm (ZMod 2)).hom.hom (z.hom.hom (1 : ZMod 2)) = (0 : ZMod 2) at hev
  rw [hz1, diagForm_hom_hom_tmul] at hev
  simp only [e0, ↓reduceIte, mul_one, Fin.isValue, one_ne_zero, mul_zero, add_zero] at hev
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hev

/-- Over `ZMod 2`, `assocBilinForm` of `hyperbolicQuadForm (ZMod 2)` is
`symplecticForm (ZMod 2)`. -/
theorem assocBilinForm_hyperbolicQuadForm_zmodTwo :
    assocBilinForm (add_self_eq_zero_of_charP_two (ZMod 2)) (hyperbolicQuadForm (ZMod 2)) =
      symplecticForm (ZMod 2) := by
  let V : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)
  rw [assocBilinForm_def, hyperbolicQuadForm, ← Category.assoc, liftOneSubBraiding_ι]
  apply FGModuleCat.hom_ext; apply TensorProduct.ext'
  intro (u : Fin 2 → ZMod 2) (v : Fin 2 → ZMod 2)
  have hbr : (β_ V V).hom.hom.hom (u ⊗ₜ[ZMod 2] v) = v ⊗ₜ[ZMod 2] u := by
    rw [FGModuleCat.braiding_hom_hom_hom]; rfl
  change (upperProjForm (ZMod 2)).hom.hom
      ((𝟙 (V ⊗ V : FGModuleCat.{0} (ZMod 2)) - (β_ V V).hom).hom.hom (u ⊗ₜ[ZMod 2] v)) =
    (symplecticForm (ZMod 2)).hom.hom (u ⊗ₜ[ZMod 2] v)
  rw [fgModuleCat_sub_hom_hom, LinearMap.sub_apply, FGModuleCat.hom_hom_id, LinearMap.id_apply,
    hbr, map_sub, upperProjForm_hom_hom_tmul, upperProjForm_hom_hom_tmul, symplecticForm_tmul,
    mul_comm (v 0) (u 1)]

theorem isAlternatingForm_symplecticForm_zmodTwo : IsAlternatingForm (symplecticForm (ZMod 2)) := by
  rw [← assocBilinForm_hyperbolicQuadForm_zmodTwo]; exact isAlternatingForm_assocBilinForm _ _

theorem isAlternatingForm_symplecticForm_rat : IsAlternatingForm (symplecticForm ℚ) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact (isAlternatingForm_iff_isSkewSymmetricForm ℚ _).mpr (isSkewSymmetricForm_symplecticForm ℚ)

/-- Non-degenerate hyperbolic quadratic object `(Fin 2 → ZMod 2, hyperbolicQuadForm (ZMod 2))`. -/
noncomputable def hyperbolicQuadObjZModTwo :
    NondegQuadObj (FGModuleCat.{0} (ZMod 2)) (add_self_eq_zero_of_charP_two (ZMod 2)) where
  obj := FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)
  form := hyperbolicQuadForm (ZMod 2)
  nondegenerate := by
    rw [assocBilinForm_hyperbolicQuadForm_zmodTwo]; exact isNonsingularForm_symplecticForm (ZMod 2)

instance instNontrivialQuadIsoClassFGModuleCatZModTwo :
    Nontrivial (QuadIsoClass (FGModuleCat.{0} (ZMod 2))
      (add_self_eq_zero_of_charP_two (ZMod 2))) := by
  refine ⟨⟨QuadIsoClass.mk hyperbolicQuadObjZModTwo, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun x ↦ QuadraticIsoClass.finrankHom (ZMod 2)
    (QuadIsoClass.assocBilinHom (h2 := add_self_eq_zero_of_charP_two (ZMod 2)) x)) h
  rw [QuadIsoClass.assocBilinHom_mk, ← QuadIsoClass.mk_zero (C := FGModuleCat.{0} (ZMod 2))
      (h2 := add_self_eq_zero_of_charP_two (ZMod 2)), QuadIsoClass.assocBilinHom_mk,
    QuadraticIsoClass.finrankHom_mk, QuadraticIsoClass.finrankHom_mk] at h1
  change Module.finrank (ZMod 2) (Fin 2 → ZMod 2) =
    Module.finrank (ZMod 2) ((0 : FGModuleCat.{0} (ZMod 2)) : Type) at h1
  have hsub : Subsingleton ((0 : FGModuleCat.{0} (ZMod 2)) : Type) :=
    FGModuleCat.isZero_iff_subsingleton.mp (Limits.isZero_zero (FGModuleCat.{0} (ZMod 2)))
  rw [Module.finrank_fin_fun, Module.finrank_zero_of_subsingleton] at h1
  omega

/-- Over `ZMod 2`, acting by `(λ_ (𝟙_ _)).hom` on `hyperbolicQuadForm (ZMod 2)` via
`bilinActQuadForm` yields associated bilinear form `0`, which is not non-singular. -/
theorem not_isNonsingularForm_assocBilinForm_bilinActQuadForm_zmodTwo :
    ¬ IsNonsingularForm (assocBilinForm (add_self_eq_zero_of_charP_two (ZMod 2))
      (bilinActQuadForm (add_self_eq_zero_of_charP_two (ZMod 2))
        (λ_ (𝟙_ (FGModuleCat.{0} (ZMod 2)))).hom (hyperbolicQuadForm (ZMod 2)))) := by
  let h2 : ∀ {X Y : FGModuleCat.{0} (ZMod 2)} (f : X ⟶ Y), f + f = 0 :=
    add_self_eq_zero_of_charP_two (ZMod 2)
  let W : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)
  have hnonzero : ¬ IsZero ((𝟙_ (FGModuleCat.{0} (ZMod 2))) ⊗ W) := by
    intro h0
    have hsub : Subsingleton (Fin 2 → ZMod 2) :=
      FGModuleCat.isZero_iff_subsingleton.mp (h0.of_iso (λ_ W).symm)
    exact absurd (Subsingleton.elim (fun _ : Fin 2 ↦ (0 : ZMod 2)) (fun _ ↦ 1)) (by decide)
  have hsym : IsSymmetricForm (λ_ (𝟙_ (FGModuleCat.{0} (ZMod 2)))).hom := by
    rw [isSymmetricForm_def, braiding_tensorUnit_tensorUnit, Category.id_comp]
  rw [assocBilinForm_bilinActQuadForm_eq_zero h2 hsym (hyperbolicQuadForm (ZMod 2))]
  exact not_isNonsingularForm_zero_of_not_isZero hnonzero

end ConcreteWitnesses

end CategoryTheory.MonoidalCategory
