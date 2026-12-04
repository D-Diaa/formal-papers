/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Braided Evaluation Scalars, Symmetric Simple Classes, and Orthogonal Splitting

This module develops the foundational structural tools for the Witt group `WittGroup C` of a
braided fusion category `C` over an algebraically closed field `k`:

* Self-dual simple classes (`IsSelfDualClass`), chosen simple evaluation morphisms (`simpleEval`,
  `simpleEvalDual`, `selfDualForm`), and the braided-evaluation scalar `d_s : kˣ`
  (`braidedEvalScalar`), satisfying `d_s * d_{s*} = 1 ↔ IsWeaklySymmetricObj s.repr` and the
  self-dual dichotomy `d_s = ±1` under weak symmetry.
* Symmetric simple classes (`IsSymmetricSimpleClass`, `SymmetricSimpleClasses`), characterized as
  self-dual simple classes with `d_s = 1`, with uniqueness of the non-singular symmetric form on
  a simple representative up to isometry over an algebraically closed field.
* The canonical `ZMod 2`-module structure on `WittGroup C` when `x + x = 0` (in particular when
  `k` contains a square root of `-1` and `2` is invertible).
* Categorical orthogonal complement splitting (`QuadraticObj.orthSplitIso`), hyperbolic dual
  symmetry (`QuadraticObj.hyperbolicRightDualIso`), and right-dual simple multiplicities
  (`simpleMultiplicities_rightDual`).

## Main declarations

* `CategoryTheory.MonoidalCategory.IsSelfDualClass`,
  `CategoryTheory.MonoidalCategory.simpleEval`,
  `CategoryTheory.MonoidalCategory.braidedEvalScalar`,
  `CategoryTheory.MonoidalCategory.braidedEvalScalar_mul_dual_eq_one_iff`,
  `CategoryTheory.MonoidalCategory.braidedEvalScalar_eq_one_or_neg_one_of_isSelfDual`.
* `CategoryTheory.MonoidalCategory.IsSymmetricSimpleClass`,
  `CategoryTheory.MonoidalCategory.SymmetricSimpleClasses`,
  `CategoryTheory.MonoidalCategory.isSymmetricSimpleClass_iff`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.nonempty_iso_symmetricSimple_of_iso`.
* `CategoryTheory.MonoidalCategory.WittGroup.zmodTwoModuleOfAddSelf`,
  `CategoryTheory.MonoidalCategory.WittGroup.zmodTwoModuleOfExistsSqNegOne`,
  `CategoryTheory.MonoidalCategory.WittGroup.zmodTwoModuleOfIsAlgClosed`.
* `CategoryTheory.MonoidalCategory.QuadraticObj.hyperbolicRightDualIso`,
  `CategoryTheory.MonoidalCategory.QuadraticObj.orthSplitIso`,
  `CategoryTheory.MonoidalCategory.simpleMultiplicities_rightDual`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject

namespace CategoryTheory.MonoidalCategory

universe w v u

/-! ### Self-dual simple classes and braided evaluation scalars -/

section SelfDualAndScalars

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- A simple isomorphism class is *self-dual* if it equals its dual class under right duality. -/
def IsSelfDualClass (s : SimpleClasses C) : Prop :=
  s.dual = s

/-- Definitional unfolding of `IsSelfDualClass`. -/
theorem isSelfDualClass_def (s : SimpleClasses C) :
    IsSelfDualClass s ↔ s.dual = s :=
  Iff.rfl

/-- A simple class is self-dual if and only if its representative is isomorphic to its right
dual. -/
theorem isSelfDualClass_iff_nonempty_iso_rightDual (s : SimpleClasses C) :
    IsSelfDualClass s ↔ Nonempty (s.repr ≅ s.reprᘁ) := by
  rw [isSelfDualClass_def, eq_comm, SimpleClasses.eq_dual_iff]

/-- When the tensor unit is simple, its isomorphism class is self-dual. -/
theorem isSelfDualClass_classOf_unit [Simple (𝟙_ C)] :
    IsSelfDualClass (SimpleClasses.classOf (𝟙_ C)) := by
  rw [isSelfDualClass_iff_nonempty_iso_rightDual]
  let d := RightRigidCategory.rightDual (𝟙_ C)
  exact ⟨SimpleClasses.classOfReprIso (𝟙_ C) ≪≫
    (rightDualIso d.exact exactPairingUnit).symm ≪≫
    (SimpleClasses.classOfReprIso (𝟙_ C)).rightAdjointMate⟩

/-- The chosen evaluation morphism `s.dual.repr ⊗ s.repr ⟶ 𝟙_ C` on simple representatives,
obtained by transporting `ε_ s.repr s.reprᘁ` along `s.dualReprIso`. -/
noncomputable def simpleEval (s : SimpleClasses C) : s.dual.repr ⊗ s.repr ⟶ 𝟙_ C :=
  s.dualReprIso.hom ▷ s.repr ≫ ε_ s.repr s.reprᘁ

/-- Definitional unfolding of `simpleEval`. -/
theorem simpleEval_def (s : SimpleClasses C) :
    simpleEval s = s.dualReprIso.hom ▷ s.repr ≫ ε_ s.repr s.reprᘁ :=
  rfl

/-- The evaluation morphism on a simple object is nonzero. -/
theorem evaluation_ne_zero_of_simple (X : C) [Simple X] :
    ε_ X Xᘁ ≠ 0 := by
  intro h
  have hz := ExactPairing.evaluation_coevaluation X Xᘁ
  rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
  have h0 : 𝟙 X = 0 := by
    calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
      _ = (λ_ X).inv ≫ 0 ≫ (ρ_ X).hom := by rw [← hz]
      _ = 0 := by simp
  exact CategoryTheory.id_ne_zero X h0

/-- The chosen simple evaluation `simpleEval s` is nonzero. -/
theorem simpleEval_ne_zero (s : SimpleClasses C) : simpleEval s ≠ 0 := by
  intro h
  apply evaluation_ne_zero_of_simple s.repr
  have h1 := congrArg (s.dualReprIso.inv ▷ s.repr ≫ ·) h
  simpa [simpleEval, ← comp_whiskerRight_assoc] using h1

private theorem simpleEval_eqToHom {s t : SimpleClasses C} (h : t = s) :
    (eqToHom (congrArg (fun x : SimpleClasses C ↦ x.dual.repr) h.symm) ⊗ₘ
      eqToHom (congrArg SimpleClasses.repr h.symm)) ≫ simpleEval t = simpleEval s := by
  subst h
  simp

/-- On a self-dual simple class `s` (`s.dual = s`), the canonical non-singular bilinear form
`s.repr ⊗ s.repr ⟶ 𝟙_ C` induced by `simpleEval s`. -/
noncomputable def selfDualForm (s : SimpleClasses C) (hs : IsSelfDualClass s) :
    s.repr ⊗ s.repr ⟶ 𝟙_ C :=
  eqToHom (congrArg SimpleClasses.repr ((isSelfDualClass_def s).1 hs).symm) ▷ s.repr ≫ simpleEval s

/-- Definitional unfolding of `selfDualForm`. -/
theorem selfDualForm_def (s : SimpleClasses C) (hs : IsSelfDualClass s) :
    selfDualForm s hs =
      eqToHom (congrArg SimpleClasses.repr ((isSelfDualClass_def s).1 hs).symm) ▷ s.repr ≫
        simpleEval s :=
  rfl

/-- `selfDualForm s hs` is non-singular. -/
theorem isNonsingularForm_selfDualForm (s : SimpleClasses C) (hs : IsSelfDualClass s) :
    IsNonsingularForm (selfDualForm s hs) := by
  rw [isNonsingularForm_def, selfDualForm_def, simpleEval_def, ← comp_whiskerRight_assoc,
    formToRightDual_whiskerRight_evaluation]
  infer_instance

section BraidedEval

variable [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]

/-- The transported dual evaluation morphism `s.repr ⊗ s.dual.repr ⟶ 𝟙_ C`, obtained by
transporting `simpleEval s.dual` along `s.dual_dual : s.dual.dual = s`. -/
noncomputable def simpleEvalDual (s : SimpleClasses C) : s.repr ⊗ s.dual.repr ⟶ 𝟙_ C :=
  eqToHom (congrArg SimpleClasses.repr s.dual_dual.symm) ▷ s.dual.repr ≫ simpleEval s.dual

/-- Definitional unfolding of `simpleEvalDual`. -/
theorem simpleEvalDual_def (s : SimpleClasses C) :
    simpleEvalDual s =
      eqToHom (congrArg SimpleClasses.repr s.dual_dual.symm) ▷ s.dual.repr ≫ simpleEval s.dual :=
  rfl

/-- The dual simple evaluation `simpleEvalDual s` is nonzero. -/
theorem simpleEvalDual_ne_zero (s : SimpleClasses C) : simpleEvalDual s ≠ 0 := by
  intro h
  apply simpleEval_ne_zero s.dual
  have h1 := congrArg (eqToHom (congrArg SimpleClasses.repr s.dual_dual) ▷ s.dual.repr ≫ ·) h
  simpa [simpleEvalDual, ← comp_whiskerRight_assoc] using h1

private theorem whiskerLeft_eqToHom_simpleEvalDual (s : SimpleClasses C) (hs : IsSelfDualClass s) :
    s.repr ◁ eqToHom (congrArg SimpleClasses.repr ((isSelfDualClass_def s).1 hs).symm) ≫
      simpleEvalDual s = selfDualForm s hs := by
  have hs' : s.dual = s := (isSelfDualClass_def s).1 hs
  have h := simpleEval_eqToHom (s := s) (t := s.dual) hs'
  have h1 := congrArg (eqToHom (congrArg SimpleClasses.repr hs'.symm) ▷ s.repr ≫ ·) h
  rw [selfDualForm_def, ← h1, simpleEvalDual_def, ← id_tensorHom, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Category.id_comp, eqToHom_trans]

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [BraidedCategory C]

/-- Existence of a unique nonzero scalar relating `(β_ s.repr s.dual.repr).hom ≫ simpleEval s`
to `simpleEvalDual s`. -/
theorem exists_braidedEvalScalar (s : SimpleClasses C) :
    ∃ d : kˣ, (β_ s.repr s.dual.repr).hom ≫ simpleEval s = (d : k) • simpleEvalDual s := by
  let e : s.repr ≅ s.dual.reprᘁ :=
    eqToIso (congrArg SimpleClasses.repr s.dual_dual.symm) ≪≫ s.dual.dualReprIso
  have hev : simpleEvalDual s = e.hom ▷ s.dual.repr ≫ ε_ s.dual.repr s.dual.reprᘁ := by
    simp [simpleEvalDual, simpleEval, e, comp_whiskerRight]
  let f : s.dual.reprᘁ ⊗ s.dual.repr ⟶ 𝟙_ C :=
    e.inv ▷ s.dual.repr ≫ (β_ s.repr s.dual.repr).hom ≫ simpleEval s
  obtain ⟨c, hc⟩ := TauCeti.hom_tensorUnit_eq_smul_evaluation_of_simple_left k f
  have hceq : (β_ s.repr s.dual.repr).hom ≫ simpleEval s = c • simpleEvalDual s := by
    have h1 := congrArg (e.hom ▷ s.dual.repr ≫ ·) hc
    simpa [f, hev, ← comp_whiskerRight_assoc, Linear.comp_smul] using h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hceq
    exact simpleEval_ne_zero s ((cancel_epi (β_ s.repr s.dual.repr).hom).1 (by simpa using hceq))
  exact ⟨Units.mk0 c hc0, hceq⟩

/-- The braided-evaluation scalar `d_s : kˣ` of a simple class `s`, characterized by
`(β_ s.repr s.dual.repr).hom ≫ simpleEval s = (braidedEvalScalar k s : k) • simpleEvalDual s`. -/
noncomputable def braidedEvalScalar (s : SimpleClasses C) : kˣ :=
  (exists_braidedEvalScalar k s).choose

/-- Defining identity of `braidedEvalScalar k s`. -/
theorem braiding_comp_simpleEval (s : SimpleClasses C) :
    (β_ s.repr s.dual.repr).hom ≫ simpleEval s =
      (braidedEvalScalar k s : k) • simpleEvalDual s :=
  (exists_braidedEvalScalar k s).choose_spec

/-- Uniqueness characterization of `braidedEvalScalar k s`. -/
theorem braidedEvalScalar_eq_iff (s : SimpleClasses C) (d : kˣ) :
    braidedEvalScalar k s = d ↔
      (β_ s.repr s.dual.repr).hom ≫ simpleEval s = (d : k) • simpleEvalDual s := by
  constructor
  · rintro rfl
    exact braiding_comp_simpleEval k s
  · intro h
    ext
    have hsub : ((braidedEvalScalar k s : k) - (d : k)) • simpleEvalDual s = 0 := by
      rw [sub_smul, ← braiding_comp_simpleEval k s, h, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (simpleEvalDual_ne_zero s)

/-- Double braiding on `ε_ s.repr s.reprᘁ` multiplies by `d_s * d_{s*}`. -/
theorem double_braiding_comp_evaluation_eq_smul (s : SimpleClasses C) :
    (β_ s.reprᘁ s.repr).hom ≫ (β_ s.repr s.reprᘁ).hom ≫ ε_ s.repr s.reprᘁ =
      ((braidedEvalScalar k s * braidedEvalScalar k s.dual : kˣ) : k) • ε_ s.repr s.reprᘁ := by
  have h1 : (β_ s.dual.repr s.repr).hom ≫ (β_ s.repr s.dual.repr).hom ≫ simpleEval s =
      ((braidedEvalScalar k s * braidedEvalScalar k s.dual : kˣ) : k) • simpleEval s := by
    rw [braiding_comp_simpleEval k s, Linear.comp_smul]
    have h2 : (β_ s.dual.repr s.repr).hom ≫ simpleEvalDual s =
        (braidedEvalScalar k s.dual : k) • simpleEval s := by
      have hb := braiding_comp_simpleEval k s.dual
      have h3 := congrArg
        (s.dual.repr ◁ eqToHom (congrArg SimpleClasses.repr s.dual_dual.symm) ≫ ·) hb
      rw [braiding_naturality_right_assoc, ← simpleEvalDual_def, Linear.comp_smul] at h3
      have h4 : s.dual.repr ◁ eqToHom (congrArg SimpleClasses.repr s.dual_dual.symm) ≫
            simpleEvalDual s.dual = simpleEval s := by
        rw [simpleEvalDual_def, ← id_tensorHom, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
        exact simpleEval_eqToHom (s := s) (t := s.dual.dual) s.dual_dual
      rw [h4] at h3
      exact h3
    rw [h2, smul_smul, Units.val_mul]
  rw [← cancel_epi (s.dualReprIso.hom ▷ s.repr)]
  have hbr : s.dualReprIso.hom ▷ s.repr ≫ (β_ s.reprᘁ s.repr).hom ≫
        (β_ s.repr s.reprᘁ).hom ≫ ε_ s.repr s.reprᘁ =
      (β_ s.dual.repr s.repr).hom ≫ (β_ s.repr s.dual.repr).hom ≫ simpleEval s := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, simpleEval_def]
  rw [hbr, h1, Linear.comp_smul, simpleEval_def]

/-- `d_s * d_{s*} = 1` if and only if `s.repr` is weakly symmetric. -/
theorem braidedEvalScalar_mul_dual_eq_one_iff (s : SimpleClasses C) :
    braidedEvalScalar k s * braidedEvalScalar k s.dual = 1 ↔ IsWeaklySymmetricObj s.repr := by
  rw [isWeaklySymmetricObj_def, double_braiding_comp_evaluation_eq_smul k s]
  constructor
  · intro h
    rw [h, Units.val_one, one_smul]
  · intro h
    ext
    have hsub :
        (((braidedEvalScalar k s * braidedEvalScalar k s.dual : kˣ) : k) - 1) •
          ε_ s.repr s.reprᘁ = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (evaluation_ne_zero_of_simple s.repr)

/-- For a self-dual simple class, weak symmetry forces `d_s = 1` or `d_s = -1`. -/
theorem braidedEvalScalar_eq_one_or_neg_one_of_isSelfDual {s : SimpleClasses C}
    (hs : IsSelfDualClass s) (hw : IsWeaklySymmetricObj s.repr) :
    braidedEvalScalar k s = 1 ∨ braidedEvalScalar k s = -1 := by
  have hmul : braidedEvalScalar k s * braidedEvalScalar k s = 1 := by
    have h := (braidedEvalScalar_mul_dual_eq_one_iff k s).2 hw
    rwa [(isSelfDualClass_def s).1 hs] at h
  have hval : ((braidedEvalScalar k s : k) - 1) * ((braidedEvalScalar k s : k) + 1) = 0 := by
    have h1 : (braidedEvalScalar k s : k) * (braidedEvalScalar k s : k) = 1 := by
      simpa using congrArg Units.val hmul
    linear_combination h1
  rcases mul_eq_zero.mp hval with h1 | h2
  · left; exact Units.ext (sub_eq_zero.mp h1)
  · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)

/-- Braiding `selfDualForm s hs` multiplies it by `braidedEvalScalar k s`. -/
theorem braiding_comp_selfDualForm (s : SimpleClasses C) (hs : IsSelfDualClass s) :
    (β_ s.repr s.repr).hom ≫ selfDualForm s hs =
      (braidedEvalScalar k s : k) • selfDualForm s hs := by
  conv_lhs => rw [selfDualForm_def]
  rw [← braiding_naturality_right_assoc, braiding_comp_simpleEval k s,
    Linear.comp_smul, whiskerLeft_eqToHom_simpleEvalDual s hs]

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [BraidedCategory C] in
/-- Every bilinear form on a self-dual simple representative is a scalar multiple of
`selfDualForm s hs`. -/
theorem exists_smul_selfDualForm (s : SimpleClasses C) (hs : IsSelfDualClass s)
    (b : s.repr ⊗ s.repr ⟶ 𝟙_ C) :
    ∃ c : k, b = c • selfDualForm s hs := by
  let h0 : s.repr ≅ s.reprᘁ :=
    have : IsIso (formToRightDual (selfDualForm s hs)) := isNonsingularForm_selfDualForm s hs
    asIso (formToRightDual (selfDualForm s hs))
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (formToRightDual b ≫ h0.inv)
  refine ⟨c, ?_⟩
  rw [← formToRightDual_whiskerRight_comp_evaluation b,
    ← formToRightDual_whiskerRight_comp_evaluation (c • selfDualForm s hs)]
  congr 1
  rw [formToRightDual_smul]
  have h1 := congrArg (· ≫ h0.hom) hc
  rw [Category.assoc, h0.inv_hom_id, Category.comp_id, Linear.smul_comp, Category.id_comp] at h1
  congr 1
  exact h1.symm

/-- On a self-dual simple representative, braiding any bilinear form multiplies it by
`braidedEvalScalar k s`. -/
theorem braiding_comp_eq_braidedEvalScalar_smul (s : SimpleClasses C) (hs : IsSelfDualClass s)
    (b : s.repr ⊗ s.repr ⟶ 𝟙_ C) :
    (β_ s.repr s.repr).hom ≫ b = (braidedEvalScalar k s : k) • b := by
  obtain ⟨c, rfl⟩ := exists_smul_selfDualForm k s hs b
  rw [Linear.comp_smul, braiding_comp_selfDualForm k s hs, smul_comm]

/-- A self-dual simple class has `d_s = 1` if and only if its representative admits a non-singular
symmetric bilinear form. -/
theorem braidedEvalScalar_eq_one_iff_exists_form {s : SimpleClasses C} (hs : IsSelfDualClass s) :
    braidedEvalScalar k s = 1 ↔
      ∃ b : s.repr ⊗ s.repr ⟶ 𝟙_ C, IsSymmetricForm b ∧ IsNonsingularForm b := by
  constructor
  · intro hd
    refine ⟨selfDualForm s hs, ?_, isNonsingularForm_selfDualForm s hs⟩
    rw [isSymmetricForm_def, braiding_comp_selfDualForm k s hs, hd, Units.val_one, one_smul]
  · rintro ⟨b, hsym, hns⟩
    have hb0 : b ≠ 0 := by
      intro h
      have : IsIso (formToRightDual b) := hns
      rw [h, formToRightDual_zero] at this
      exact CategoryTheory.id_ne_zero s.repr (by
        rw [← IsIso.hom_inv_id (0 : s.repr ⟶ s.reprᘁ), zero_comp])
    have hbr := braiding_comp_eq_braidedEvalScalar_smul k s hs b
    rw [(isSymmetricForm_def b).1 hsym] at hbr
    have hsub : ((braidedEvalScalar k s : k) - 1) • b = 0 := by
      rw [sub_smul, one_smul, ← hbr, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact Units.ext (sub_eq_zero.mp h0)
    · exact absurd h0 hb0

end BraidedEval

end SelfDualAndScalars

/-! ### Symmetric simple classes -/

section SymmetricSimpleClasses

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [HasZeroMorphisms C]

/-- A simple isomorphism class is *symmetric* if its representative admits a non-singular
symmetric bilinear form. In a braided fusion category this is equivalent to being self-dual
with `braidedEvalScalar k s = 1`. -/
def IsSymmetricSimpleClass (s : SimpleClasses C) : Prop :=
  ∃ b : s.repr ⊗ s.repr ⟶ 𝟙_ C, IsSymmetricForm b ∧ IsNonsingularForm b

/-- Definitional unfolding of `IsSymmetricSimpleClass`. -/
theorem isSymmetricSimpleClass_def (s : SimpleClasses C) :
    IsSymmetricSimpleClass s ↔
      ∃ b : s.repr ⊗ s.repr ⟶ 𝟙_ C, IsSymmetricForm b ∧ IsNonsingularForm b :=
  Iff.rfl

variable (C) in
/-- The subtype of simple isomorphism classes admitting a non-singular symmetric bilinear form. -/
abbrev SymmetricSimpleClasses : Type u :=
  {s : SimpleClasses C // IsSymmetricSimpleClass s}

/-- A chosen non-singular symmetric quadratic object supported on `s.1.repr`. Over an algebraically
closed field this object is unique up to isometry. -/
noncomputable def SymmetricSimpleClasses.quadraticObj (s : SymmetricSimpleClasses C) :
    QuadraticObj C where
  obj := s.1.repr
  form := s.2.choose
  symm := s.2.choose_spec.1
  nonsingular := s.2.choose_spec.2

@[simp]
theorem SymmetricSimpleClasses.quadraticObj_obj (s : SymmetricSimpleClasses C) :
    s.quadraticObj.obj = s.1.repr :=
  rfl

/-- The tensor unit always represents a symmetric simple class when it is simple. -/
theorem isSymmetricSimpleClass_classOf_unit [Simple (𝟙_ C)] :
    IsSymmetricSimpleClass (SimpleClasses.classOf (𝟙_ C)) := by
  let e : (SimpleClasses.classOf (𝟙_ C)).repr ≅ 𝟙_ C := SimpleClasses.classOfReprIso (𝟙_ C)
  have h1sym : IsSymmetricForm (λ_ (𝟙_ C)).hom := by
    rw [isSymmetricForm_def, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, unitors_equal]
  have h1ns : IsNonsingularForm (λ_ (𝟙_ C)).hom := by
    rw [isNonsingularForm_def]
    have htr : formToRightDual (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      rw [formToRightDual_eq_iff, id_whiskerRight, Category.id_comp]
      exact unitors_equal.symm
    rw [htr]
    infer_instance
  exact ⟨(e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ C)).hom, h1sym.pullback e.hom, h1ns.pullback_of_isIso e.hom⟩

/-- The distinguished symmetric simple class of the tensor unit. -/
noncomputable def SymmetricSimpleClasses.unit [Simple (𝟙_ C)] : SymmetricSimpleClasses C :=
  ⟨SimpleClasses.classOf (𝟙_ C), isSymmetricSimpleClass_classOf_unit⟩

@[simp]
theorem SymmetricSimpleClasses.unit_val [Simple (𝟙_ C)] :
    (SymmetricSimpleClasses.unit (C := C)).1 = SimpleClasses.classOf (𝟙_ C) :=
  rfl

/-- When the tensor unit is simple, `SymmetricSimpleClasses C` is nonempty. -/
instance instNonemptySymmetricSimpleClasses [Simple (𝟙_ C)] :
    Nonempty (SymmetricSimpleClasses C) :=
  ⟨SymmetricSimpleClasses.unit⟩

end SymmetricSimpleClasses

section SymmetricSimpleChar

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

/-- In a braided fusion category, a simple class is symmetric if and only if it is self-dual and
has `braidedEvalScalar k s = 1`. -/
theorem isSymmetricSimpleClass_iff (s : SimpleClasses C) :
    IsSymmetricSimpleClass s ↔ IsSelfDualClass s ∧ braidedEvalScalar k s = 1 := by
  constructor
  · rintro ⟨b, hsym, hns⟩
    have hs : IsSelfDualClass s := by
      rw [isSelfDualClass_iff_nonempty_iso_rightDual]
      have : IsIso (formToRightDual b) := hns
      exact ⟨asIso (formToRightDual b)⟩
    exact ⟨hs, (braidedEvalScalar_eq_one_iff_exists_form k hs).2 ⟨b, hsym, hns⟩⟩
  · rintro ⟨hs, hd⟩
    exact (braidedEvalScalar_eq_one_iff_exists_form k hs).1 hd

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
/-- Every symmetric simple class is self-dual. -/
theorem SymmetricSimpleClasses.isSelfDual (s : SymmetricSimpleClasses C) :
    IsSelfDualClass s.1 := by
  rw [isSelfDualClass_iff_nonempty_iso_rightDual]
  exact ⟨s.quadraticObj.formIso⟩

/-- Every symmetric simple class has `braidedEvalScalar k s.1 = 1`. -/
@[simp]
theorem SymmetricSimpleClasses.braidedEvalScalar_eq_one (s : SymmetricSimpleClasses C) :
    braidedEvalScalar k s.1 = 1 :=
  ((isSymmetricSimpleClass_iff k s.1).1 s.2).2

/-- The braided-evaluation scalar of the tensor unit class is `1`. -/
@[simp]
theorem braidedEvalScalar_classOf_unit :
    braidedEvalScalar k (SimpleClasses.classOf (𝟙_ C)) = 1 :=
  SymmetricSimpleClasses.braidedEvalScalar_eq_one k SymmetricSimpleClasses.unit

omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
include k in
/-- Over an algebraically closed field, any non-singular symmetric quadratic object whose
underlying object is isomorphic to `s.1.repr` is isometric to `s.quadraticObj`. -/
theorem QuadraticObj.nonempty_iso_symmetricSimple_of_iso
    {s : SymmetricSimpleClasses C} (Q : QuadraticObj C) (e : Q.obj ≅ s.1.repr) :
    Nonempty (Q.Iso s.quadraticObj) := by
  let b₁ : s.1.repr ⊗ s.1.repr ⟶ 𝟙_ C := (e.inv ⊗ₘ e.inv) ≫ Q.form
  let b₂ : s.1.repr ⊗ s.1.repr ⟶ 𝟙_ C := s.quadraticObj.form
  have hb₁ns : IsNonsingularForm b₁ := Q.nonsingular.pullback_of_isIso e.inv
  let h₂ : s.1.repr ≅ s.1.reprᘁ := s.quadraticObj.formIso
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (formToRightDual b₁ ≫ h₂.inv)
  have hb₁eq : b₁ = c • b₂ := by
    rw [← formToRightDual_whiskerRight_comp_evaluation b₁,
      ← formToRightDual_whiskerRight_comp_evaluation (c • b₂)]
    congr 1
    rw [formToRightDual_smul]
    have h1 := congrArg (· ≫ h₂.hom) hc
    rw [Category.assoc, h₂.inv_hom_id, Category.comp_id, Linear.smul_comp, Category.id_comp] at h1
    congr 1
    exact h1.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hb₁eq
    have : IsIso (formToRightDual b₁) := hb₁ns
    rw [hb₁eq, formToRightDual_zero] at this
    exact CategoryTheory.id_ne_zero s.1.repr (by
      rw [← IsIso.hom_inv_id (0 : s.1.repr ⟶ s.1.reprᘁ), zero_comp])
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare c
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hc0 hr
  let u : s.1.repr ≅ s.1.repr :=
    { hom := r • 𝟙 s.1.repr
      inv := r⁻¹ • 𝟙 s.1.repr
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hr0,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hr0,
          one_smul] }
  have hu : ((r • 𝟙 s.1.repr) ⊗ₘ (r • 𝟙 s.1.repr)) ≫ b₂ = b₁ := by
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Linear.smul_comp, Linear.smul_comp, smul_smul, ← hr, Category.id_comp, ← hb₁eq]
  refine ⟨⟨e ≪≫ u, ?_⟩⟩
  change ((e.hom ≫ (r • 𝟙 s.1.repr)) ⊗ₘ (e.hom ≫ (r • 𝟙 s.1.repr))) ≫ b₂ = Q.form
  rw [← tensorHom_comp_tensorHom_assoc, hu]
  dsimp only [b₁]
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]

end SymmetricSimpleChar

/-! ### The `ZMod 2`-module structure on `WittGroup C` -/

section ZModTwoModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-- Any `AddCommGroup` of exponent `2` (in particular `WittGroup C` when `x + x = 0`) carries a
canonical `ZMod 2`-module structure, definitionally independent of the proof of `x + x = 0`. -/
@[instance_reducible]
noncomputable def WittGroup.zmodTwoModuleOfAddSelf (h2 : ∀ x : WittGroup C, x + x = 0) :
    Module (ZMod 2) (WittGroup C) where
  smul a x := if a = 0 then 0 else x
  one_smul x := ite_eq_right one_ne_zero
  mul_smul a b x := by
    fin_cases a <;> fin_cases b
    · change (if (0 : ZMod 2) * 0 = 0 then 0 else x) =
        if (0 : ZMod 2) = 0 then 0 else if (0 : ZMod 2) = 0 then 0 else x
      simp
    · change (if (0 : ZMod 2) * 1 = 0 then 0 else x) =
        if (0 : ZMod 2) = 0 then 0 else if (1 : ZMod 2) = 0 then 0 else x
      simp
    · change (if (1 : ZMod 2) * 0 = 0 then 0 else x) =
        if (1 : ZMod 2) = 0 then 0 else if (0 : ZMod 2) = 0 then 0 else x
      simp
    · change (if (1 : ZMod 2) * 1 = 0 then 0 else x) =
        if (1 : ZMod 2) = 0 then 0 else if (1 : ZMod 2) = 0 then 0 else x
      simp
  smul_zero a := by
    fin_cases a
    · change (if (0 : ZMod 2) = 0 then (0 : WittGroup C) else 0) = 0; simp
    · change (if (1 : ZMod 2) = 0 then (0 : WittGroup C) else 0) = 0; simp
  smul_add a x y := by
    fin_cases a
    · change (if (0 : ZMod 2) = 0 then 0 else x + y) =
        (if (0 : ZMod 2) = 0 then 0 else x) + (if (0 : ZMod 2) = 0 then 0 else y)
      simp
    · change (if (1 : ZMod 2) = 0 then 0 else x + y) =
        (if (1 : ZMod 2) = 0 then 0 else x) + (if (1 : ZMod 2) = 0 then 0 else y)
      simp
  add_smul a b x := by
    fin_cases a <;> fin_cases b
    · change (if (0 : ZMod 2) + 0 = 0 then 0 else x) =
        (if (0 : ZMod 2) = 0 then 0 else x) + (if (0 : ZMod 2) = 0 then 0 else x)
      simp
    · change (if (0 : ZMod 2) + 1 = 0 then 0 else x) =
        (if (0 : ZMod 2) = 0 then 0 else x) + (if (1 : ZMod 2) = 0 then 0 else x)
      simp
    · change (if (1 : ZMod 2) + 0 = 0 then 0 else x) =
        (if (1 : ZMod 2) = 0 then 0 else x) + (if (0 : ZMod 2) = 0 then 0 else x)
      simp
    · change (if (1 : ZMod 2) + 1 = 0 then 0 else x) =
        (if (1 : ZMod 2) = 0 then 0 else x) + (if (1 : ZMod 2) = 0 then 0 else x)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h11, h2 x]
  zero_smul x := ite_eq_left rfl

/-- The `ZMod 2`-module structure on `WittGroup C` when `2` is invertible in `k` and `k` contains
a square root of `-1`. -/
@[instance_reducible]
noncomputable def WittGroup.zmodTwoModuleOfExistsSqNegOne (k : Type w) [CommRing k]
    [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C] (hi : ∃ i : k, i ^ 2 = -1) :
    Module (ZMod 2) (WittGroup C) :=
  WittGroup.zmodTwoModuleOfAddSelf fun x ↦ by
    obtain ⟨i, hi⟩ := hi
    exact WittGroup.nsmul_two_eq_zero_of_sq_eq_neg_one k i hi x

/-- The `ZMod 2`-module structure on `WittGroup C` over an algebraically closed field `k` with `2`
invertible. -/
@[instance_reducible]
noncomputable def WittGroup.zmodTwoModuleOfIsAlgClosed (k : Type w) [Field k] [IsAlgClosed k]
    [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C] :
    Module (ZMod 2) (WittGroup C) :=
  WittGroup.zmodTwoModuleOfExistsSqNegOne k <| by
    obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : k)
    exact ⟨i, by rw [sq, ← hi]⟩

/-- Upgrade any additive equivalence between `ZMod 2`-modules to a `ZMod 2`-linear equivalence. -/
def WittGroup.addEquivToZModTwoLinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (e : M ≃+ N) : M ≃ₗ[ZMod 2] N where
  __ := e
  map_smul' a x := by
    fin_cases a
    · change e ((0 : ZMod 2) • x) = (0 : ZMod 2) • e x
      rw [zero_smul, map_zero, zero_smul]
    · change e ((1 : ZMod 2) • x) = (1 : ZMod 2) • e x
      rw [one_smul, one_smul]

end ZModTwoModule

/-! ### Orthogonal splitting, hyperbolic dual symmetry, and right-dual multiplicities -/

section StructuralLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Any retract of a weakly symmetric object is weakly symmetric. -/
theorem IsWeaklySymmetricObj.of_splitMono {A M : C} [HasRightDual A] [HasRightDual M]
    (ι : A ⟶ M) (π : M ⟶ A) (hιπ : ι ≫ π = 𝟙 A) (hM : IsWeaklySymmetricObj M) :
    IsWeaklySymmetricObj A := by
  have hev : (πᘁ ⊗ₘ ι) ≫ ε_ M Mᘁ = ε_ A Aᘁ := by
    rw [tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation,
      ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, hιπ, rightAdjointMate_id,
      id_whiskerRight, Category.id_comp]
  rw [isWeaklySymmetricObj_def, ← hev, ← braiding_naturality_assoc,
    ← braiding_naturality_assoc, hM]

/-- The left summand of a weakly symmetric binary biproduct is weakly symmetric. -/
theorem IsWeaklySymmetricObj.of_biprod_left [Preadditive C] {A B : C}
    [HasRightDual A] [HasBinaryBiproduct A B] [HasRightDual (A ⊞ B)]
    (h : IsWeaklySymmetricObj (A ⊞ B)) : IsWeaklySymmetricObj A :=
  h.of_splitMono biprod.inl biprod.fst biprod.inl_fst

/-- The right summand of a weakly symmetric binary biproduct is weakly symmetric. -/
theorem IsWeaklySymmetricObj.of_biprod_right [Preadditive C] {A B : C}
    [HasRightDual B] [HasBinaryBiproduct A B] [HasRightDual (A ⊞ B)]
    (h : IsWeaklySymmetricObj (A ⊞ B)) : IsWeaklySymmetricObj B :=
  h.of_splitMono biprod.inr biprod.snd biprod.inr_snd

/-- For any weakly symmetric object `X`, the hyperbolic objects `H(X)` and `H(Xᘁ)` are
isometric via `biprod.braiding X Xᘁ ≪≫ biprod.mapIso (Iso.refl Xᘁ) (TauCeti.drinfeldIso X)`. -/
noncomputable def QuadraticObj.hyperbolicRightDualIso [RightRigidCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasBinaryBiproducts C] (X : C) (hX : IsWeaklySymmetricObj X) :
    (QuadraticObj.hyperbolic X hX).Iso
      (QuadraticObj.hyperbolic Xᘁ ((isWeaklySymmetricObj_rightDual_iff X).2 hX)) where
  iso := biprod.braiding X Xᘁ ≪≫
    biprod.mapIso (CategoryTheory.Iso.refl Xᘁ) (TauCeti.drinfeldIso X)
  map_form := by
    let e : X ⊞ Xᘁ ≅ Xᘁ ⊞ ((Xᘁ : C)ᘁ : C) :=
      biprod.braiding X Xᘁ ≪≫
        biprod.mapIso (CategoryTheory.Iso.refl Xᘁ) (TauCeti.drinfeldIso X)
    have hfst : e.hom ≫ biprod.fst = biprod.snd := by
      simp [e]
    have hsnd : e.hom ≫ biprod.snd = biprod.fst ≫ (TauCeti.drinfeldIso X).hom := by
      simp [e]
    have hterm1 : (e.hom ⊗ₘ e.hom) ≫ (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C) =
        (biprod.fst ⊗ₘ biprod.snd) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
      rw [tensorHom_comp_tensorHom_assoc, hsnd, hfst, ← Category.comp_id (biprod.snd : X ⊞ Xᘁ ⟶ Xᘁ),
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id, Category.comp_id,
        TauCeti.drinfeldIso_hom_comp_evaluation]
    have hterm2 : (e.hom ⊗ₘ e.hom) ≫ (biprod.fst ⊗ₘ biprod.snd) ≫
          (β_ Xᘁ ((Xᘁ : C)ᘁ : C)).hom ≫ ε_ Xᘁ ((Xᘁ : C)ᘁ : C) =
        (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ X Xᘁ := by
      rw [tensorHom_comp_tensorHom_assoc, hfst, hsnd,
        ← Category.comp_id (biprod.snd : X ⊞ Xᘁ ⟶ Xᘁ), ← tensorHom_comp_tensorHom_assoc,
        id_tensorHom, Category.comp_id, braiding_naturality_right_assoc,
        TauCeti.drinfeldIso_hom_comp_evaluation, hX]
    change (e.hom ⊗ₘ e.hom) ≫ hyperbolicForm Xᘁ = hyperbolicForm X
    rw [hyperbolicForm_def, hyperbolicForm_def, Preadditive.comp_add, hterm1, hterm2, add_comm]

/-- **Orthogonal complement splitting**: in a right-rigid braided abelian monoidal-preadditive
category, any morphism `u : N ⟶ Q.obj` pulling back `Q.form` to a non-singular form splits `Q`
orthogonally as `Q ≅ (N, (u ⊗ₘ u) ≫ Q.form) ⊥ Q_K`. -/
theorem QuadraticObj.orthSplitIso [Abelian C] [MonoidalPreadditive C] [RightRigidCategory C]
    (Q : QuadraticObj C) {N : C} (u : N ⟶ Q.obj)
    (hu : IsNonsingularForm ((u ⊗ₘ u) ≫ Q.form)) :
    ∃ Q_K : QuadraticObj C,
      Nonempty (Q.Iso (({ obj := N
                          form := (u ⊗ₘ u) ≫ Q.form
                          symm := Q.symm.pullback u
                          nonsingular := hu } : QuadraticObj C).orthSum Q_K)) := by
  let Q_N : QuadraticObj C :=
    { obj := N
      form := (u ⊗ₘ u) ≫ Q.form
      symm := Q.symm.pullback u
      nonsingular := hu }
  let π : Q.obj ⟶ N := formToRightDual Q.form ≫ uᘁ ≫ Q_N.formIso.inv
  have huπ : u ≫ π = 𝟙 N := by
    have h1 : u ≫ formToRightDual Q.form ≫ uᘁ = formToRightDual Q_N.form :=
      (formToRightDual_pullback u Q.form).symm
    calc u ≫ π = (u ≫ formToRightDual Q.form ≫ uᘁ) ≫ Q_N.formIso.inv := by simp [π]
      _ = Q_N.formIso.hom ≫ Q_N.formIso.inv := by rw [h1, QuadraticObj.formIso_hom]
      _ = 𝟙 N := Q_N.formIso.hom_inv_id
  let K : C := kernel π
  let κ : K ⟶ Q.obj := kernel.ι π
  have hκπ : κ ≫ π = 0 := kernel.condition π
  let ρ : Q.obj ⟶ K :=
    kernel.lift π (𝟙 Q.obj - π ≫ u) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, huπ, Category.comp_id, sub_self])
  have hρκ : ρ ≫ κ = 𝟙 Q.obj - π ≫ u := kernel.lift_ι π _ _
  have huρ : u ≫ ρ = 0 := by
    rw [← cancel_mono κ, Category.assoc, hρκ, zero_comp, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, huπ, Category.id_comp, sub_self]
  have hκρ : κ ≫ ρ = 𝟙 K := by
    rw [← cancel_mono κ, Category.assoc, hρκ, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, hκπ, zero_comp, sub_zero]
  let e : N ⊞ K ≅ Q.obj :=
    { hom := biprod.desc u κ
      inv := biprod.lift π ρ
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [huπ, huρ]
        · apply biprod.hom_ext <;> simp [hκπ, hκρ]
      inv_hom_id := by
        rw [biprod.lift_desc, hρκ, add_sub_cancel] }
  have hκu : (κ ⊗ₘ u) ≫ Q.form = 0 := by
    rw [← formToRightDual_whiskerRight_comp_evaluation Q.form, tensorHom_def_assoc,
      whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc]
    have hzero : κ ≫ formToRightDual Q.form ≫ uᘁ = 0 := by
      have h1 : formToRightDual Q.form ≫ uᘁ = π ≫ Q_N.formIso.hom := by
        dsimp only [π]
        rw [Category.assoc, Category.assoc, Q_N.formIso.inv_hom_id, Category.comp_id]
      rw [h1, ← Category.assoc, hκπ, zero_comp]
    rw [Category.assoc, hzero, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have huκ : (u ⊗ₘ κ) ≫ Q.form = 0 := by
    rw [← Q.symm, braiding_naturality_assoc, hκu, comp_zero]
  have hehom : e.hom = biprod.fst ≫ u + biprod.snd ≫ κ := by
    apply biprod.hom_ext' <;> simp [e]
  let b_K : K ⊗ K ⟶ 𝟙_ C := (κ ⊗ₘ κ) ≫ Q.form
  have hpull : (e.hom ⊗ₘ e.hom) ≫ Q.form =
      (biprod.fst ⊗ₘ biprod.fst) ≫ Q_N.form + (biprod.snd ⊗ₘ biprod.snd) ≫ b_K := by
    rw [hehom, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.add_comp,
      Preadditive.add_comp]
    have h12 : (biprod.fst (X := N) (Y := K) ≫ u ⊗ₘ biprod.snd (X := N) (Y := K) ≫ κ) ≫
        Q.form = 0 := by
      rw [← tensorHom_comp_tensorHom_assoc, huκ, comp_zero]
    have h21 : (biprod.snd (X := N) (Y := K) ≫ κ ⊗ₘ biprod.fst (X := N) (Y := K) ≫ u) ≫
        Q.form = 0 := by
      rw [← tensorHom_comp_tensorHom_assoc, hκu, comp_zero]
    rw [h12, h21, add_zero, zero_add, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc]
  have hb_K_ns : IsNonsingularForm b_K := by
    rw [isNonsingularForm_def]
    have : IsIso e.hom := e.isIso_hom
    have hbp : IsIso (formToRightDual ((e.hom ⊗ₘ e.hom) ≫ Q.form)) :=
      Q.nonsingular.pullback_of_isIso e.hom
    have hmap : formToRightDual ((e.hom ⊗ₘ e.hom) ≫ Q.form) ≫
          (TauCeti.rightDualBiprodIso N K).hom =
        biprod.map (formToRightDual Q_N.form) (formToRightDual b_K) := by
      rw [hpull, formToRightDual_add]
      have hL : formToRightDual ((biprod.fst ⊗ₘ biprod.fst) ≫ Q_N.form) =
          biprod.fst ≫ formToRightDual Q_N.form ≫ (biprod.fst : N ⊞ K ⟶ N)ᘁ :=
        formToRightDual_pullback biprod.fst Q_N.form
      have hR : formToRightDual ((biprod.snd ⊗ₘ biprod.snd) ≫ b_K) =
          biprod.snd ≫ formToRightDual b_K ≫ (biprod.snd : N ⊞ K ⟶ K)ᘁ :=
        formToRightDual_pullback biprod.snd b_K
      rw [hL, hR]
      apply biprod.hom_ext
      · rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          TauCeti.rightDualBiprodIso_hom_fst, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
          biprod.inl_fst, biprod.inl_snd, rightAdjointMate_id, TauCeti.rightAdjointMate_zero,
          Category.comp_id, comp_zero, comp_zero, add_zero, biprod.map_fst]
      · rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          TauCeti.rightDualBiprodIso_hom_snd, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
          biprod.inr_fst, biprod.inr_snd, rightAdjointMate_id, TauCeti.rightAdjointMate_zero,
          Category.comp_id, comp_zero, comp_zero, zero_add, biprod.map_snd]
    let f := biprod.map (formToRightDual Q_N.form) (formToRightDual b_K)
    have hf : IsIso f := by
      dsimp only [f]
      rw [← hmap]
      infer_instance
    refine ⟨⟨biprod.inr ≫ inv f ≫ biprod.snd, ?_, ?_⟩⟩
    · have h1 : formToRightDual b_K ≫ biprod.inr = biprod.inr ≫ f := by simp [f]
      rw [reassoc_of% h1, IsIso.hom_inv_id_assoc, biprod.inr_snd]
    · have h2 : f ≫ biprod.snd = biprod.snd ≫ formToRightDual b_K := by simp [f]
      rw [Category.assoc, Category.assoc, ← h2, IsIso.inv_hom_id_assoc, biprod.inr_snd]
  let Q_K : QuadraticObj C :=
    { obj := K
      form := b_K
      symm := Q.symm.pullback κ
      nonsingular := hb_K_ns }
  refine ⟨Q_K, ⟨⟨e.symm, ?_⟩⟩⟩
  change (e.inv ⊗ₘ e.inv) ≫ ((biprod.fst ⊗ₘ biprod.fst) ≫ Q_N.form +
      (biprod.snd ⊗ₘ biprod.snd) ≫ b_K) = Q.form
  rw [← hpull, tensorHom_comp_tensorHom_assoc, e.inv_hom_id, id_tensorHom_id, Category.id_comp]

end StructuralLemmas

section MultiplicitiesOfDual

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C]

/-- The multiplicity of a simple class `s` in `Xᘁ` equals the multiplicity of `s.dual` in `X`. -/
theorem simpleMultiplicities_rightDual [MonoidalPreadditive C] [Simple (𝟙_ C)]
    (X : C) (s : SimpleClasses C) :
    simpleMultiplicities Xᘁ s = simpleMultiplicities X s.dual := by
  classical
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι
  let _ : ∀ i, Simple (f i) := hf
  let _ := hbf
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ : ExactPairing (⨁ f) (⨁ fun i ↦ (f i)ᘁ) := ExactPairing.biproduct f (fun i ↦ (f i)ᘁ)
  let e' : Xᘁ ≅ ⨁ fun i ↦ (f i)ᘁ :=
    e.symm.rightAdjointMate ≪≫ rightDualIso HasRightDual.exact inferInstance
  rw [simpleMultiplicities_eq_of_iso_biproduct (fun i ↦ (f i)ᘁ) e',
    simpleMultiplicities_eq_of_iso_biproduct f e]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcl : SimpleClasses.classOf (f i)ᘁ = (SimpleClasses.classOf (f i)).dual :=
    (SimpleClasses.dual_classOf (f i)).symm
  rw [hcl]
  by_cases h : SimpleClasses.classOf (f i) = s.dual
  · rw [ite_eq_left h, ite_eq_left (by rw [h, SimpleClasses.dual_dual])]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (by rw [← h', SimpleClasses.dual_dual]))]

/-- For a braided category, every simple summand of a weakly symmetric object is weakly
symmetric. -/
theorem isWeaklySymmetricObj_of_simpleMultiplicities_ne_zero [BraidedCategory C] {M : C}
    (hM : IsWeaklySymmetricObj M) {s : SimpleClasses C}
    (hs : simpleMultiplicities M s ≠ 0) : IsWeaklySymmetricObj s.repr := by
  rw [← SimpleClasses.classOf_repr s, simpleMultiplicities_apply_classOf_ne_zero_iff] at hs
  obtain ⟨f, hf⟩ := hs
  have := isSplitMono_of_nonzero_from_simple hf
  exact hM.of_splitMono f (retraction f) (IsSplitMono.id f)

end MultiplicitiesOfDual

end CategoryTheory.MonoidalCategory
