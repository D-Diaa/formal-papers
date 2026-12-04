/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.HaradaIdentity
public import PaperLib.CategoryTheory.FusionCategory.ModularQuantumDouble

import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterModularity
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
import TauCeti.CategoryTheory.Monoidal.Center.Rigid
import TauCeti.CategoryTheory.Monoidal.Grading.Adjoint
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Premodular Class-Function Characters, Fusion Integrality, and Structure Constants

Establishes four core results for complex fusion categories and premodular categories under
standard Lean axioms: closure of integer Frobenius–Perron dimensions under fusion summands in
weakly integral fusion categories, evaluation of class-function characters on irreducible
characters as normalized Drinfeld-center Hopf links, a Verlinde-type character formula for
conjugacy-class structure constants, and Burciu's nonnegative integrality theorem for premodular
structure constants.

## Main results

* `PaperLib.CategoryTheory.exists_nat_eq_frobeniusPerronDim_of_fusionCoeff_ne_zero`: closure of
  integer Frobenius–Perron dimensions under fusion summands in weakly integral complex fusion
  categories.
* `PaperLib.CategoryTheory.classFuncChar_irredChar_eq_center_hopfLink_div`: evaluation of
  `classFuncChar` on `irredChar` as a normalized Drinfeld-center Hopf link.
* `PaperLib.CategoryTheory.conjClassDim_mul_classStructConst_eq_sum_classFuncChar`: expression of
  conjugacy-class structure constants as a character sum over simple objects.
* `PaperLib.CategoryTheory.exists_nat_eq_conjClassDim_mul_classStructConst_of_isWeaklyIntegral`:
  nonnegative integrality of `FPdim(C^l) * c^l_{i j}` in weakly integral premodular categories.

## References

* [S. Burciu, *Structure constants for premodular categories*, Bull. Lond. Math. Soc. 53 (2021),
  no. 3, 777–791][Bur21] (DOI `10.1112/blms.12459`), Theorem 1.2.
* [K. Shimizu, *Conjugacy classes for finite tensor categories*, Israel J. Math. 219 (2017),
  379–448][Shi17] (DOI `10.1007/s11856-017-1484-0`).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015][EGNO15] (ISBN 978-1-4704-2024-6).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory TauCeti
open scoped ComplexConjugate

universe w' v u

namespace PaperLib.CategoryTheory

/-! ### 1. Integrality of Fusion Summands in Weakly Integral Fusion Categories -/

section FusionIntegrality

/-- If a rational number `q ≥ 0` satisfies `q ^ 2 = n` for a natural number `n`, then `q` is a
natural number. -/
private lemma exists_nat_eq_of_rat_sq_eq_nat {q : ℚ} (hq0 : 0 ≤ q) {n : ℕ}
    (hsq : q ^ 2 = (n : ℚ)) : ∃ m : ℕ, q = (m : ℚ) := by
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hmul : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (n : ℚ) := by
      rw [Rat.num_div_den]; exact hsq
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_pos.ne')] at h1
    exact h1
  have hint : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    zify
    simpa only [sq_abs] using hint
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := ⟨n * q.den, by rw [hnat]; ring⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
  have hden1 : q.den = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  refine ⟨q.num.toNat, ?_⟩
  rw [← Rat.num_div_den q, hden1, Nat.cast_one, div_one]
  exact_mod_cast (Int.toNat_of_nonneg hnum0).symm

/-- In a weakly integral complex fusion category, if `A` and `B` are simple objects of integer
Frobenius–Perron dimension and `M` occurs as a simple summand of `A ⊗ B`, then `M` also has
integer Frobenius–Perron dimension. -/
theorem exists_nat_eq_frobeniusPerronDim_of_fusionCoeff_ne_zero
    {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E]
    [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)]
    [Fintype (SimpleClasses E)] [Simple (𝟙_ E)] [EssentiallySmall.{w'} E]
    (hWI : IsWeaklyIntegral.{w'} ℂ E) {A B M : SimpleClasses E}
    (hM : TauCeti.fusionCoeff ℂ A B M ≠ 0)
    (hA : ∃ a : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ A.repr = (a : ℝ))
    (hB : ∃ b : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ B.repr = (b : ℝ)) :
    ∃ m : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ M.repr = (m : ℝ) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < (a : ℝ) := ha ▸ TauCeti.frobeniusPerronDim_pos_of_simple ℂ A.repr
    exact_mod_cast this
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < (b : ℝ) := hb ▸ TauCeti.frobeniusPerronDim_pos_of_simple ℂ B.repr
    exact_mod_cast this
  have hdegM : universalGradingGroup.degree M =
      universalGradingGroup.degree A * universalGradingGroup.degree B := by
    rw [TauCeti.fusionCoeff_eq_finrank_hom ℂ] at hM
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hM)
    exact universalGradingGroup.degree_mul A B M f hf
  have hprod_nat : ∀ Y : SimpleClasses E, TauCeti.fusionCoeff ℂ A B Y ≠ 0 →
      ∃ c : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ M.repr *
        TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr = (c : ℝ) := by
    intro Y hY
    have hdegY : universalGradingGroup.degree Y =
        universalGradingGroup.degree A * universalGradingGroup.degree B := by
      rw [TauCeti.fusionCoeff_eq_finrank_hom ℂ] at hY
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hY)
      exact universalGradingGroup.degree_mul A B Y f hf
    have hU_nat : ∀ U : SimpleClasses E,
        ∃ c : ℕ, (TauCeti.simpleMultiplicities (M.repr ⊗ Y.reprᘁ) U : ℝ) *
          TauCeti.frobeniusPerronDim.{w'} ℂ U.repr = (c : ℝ) := by
      intro U
      by_cases hU0 : TauCeti.simpleMultiplicities (M.repr ⊗ Y.reprᘁ) U = 0
      · exact ⟨0, by simp [hU0]⟩
      · have hU0' : TauCeti.simpleMultiplicities (M.repr ⊗ Y.reprᘁ)
            (SimpleClasses.classOf U.repr) ≠ 0 := by
          rwa [SimpleClasses.classOf_repr]
        obtain ⟨g, hg⟩ :=
          (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff (M.repr ⊗ Y.reprᘁ) U.repr).mp hU0'
        have hdegU : universalGradingGroup.degree U = 1 := by
          have h1 := universalGradingGroup.degree_classOf_eq_mul g hg
          rw [SimpleClasses.classOf_repr, SimpleClasses.classOf_repr] at h1
          have hYdual : SimpleClasses.classOf Y.reprᘁ = Y.dual := by
            rw [← SimpleClasses.dual_classOf, SimpleClasses.classOf_repr]
          rw [hYdual, universalGradingGroup.degree_dual, hdegM, hdegY, mul_inv_cancel] at h1
          exact h1
        have hUadj : U.IsAdjoint := (universalGradingGroup.degree_eq_one_iff U).mp hdegU
        obtain ⟨k, _, hk⟩ :=
          exists_nat_eq_frobeniusPerronDim_of_isAdjoint_of_isWeaklyIntegral hWI hUadj
        exact ⟨TauCeti.simpleMultiplicities (M.repr ⊗ Y.reprᘁ) U * k, by
          rw [hk]; push_cast; rfl⟩
    choose c hc using hU_nat
    refine ⟨∑ U : SimpleClasses E, c U, ?_⟩
    rw [← TauCeti.frobeniusPerronDim_rightDual (k := ℂ) Y.repr,
      ← TauCeti.frobeniusPerronDim_tensorObj ℂ M.repr Y.reprᘁ,
      TauCeti.frobeniusPerronDim_eq_sum ℂ]
    push_cast
    exact Finset.sum_congr rfl fun U _ ↦ hc U
  have hterm_nat : ∀ Y : SimpleClasses E,
      ∃ d : ℕ, (TauCeti.fusionCoeff ℂ A B Y : ℝ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ M.repr *
          TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr) = (d : ℝ) := by
    intro Y
    by_cases hY : TauCeti.fusionCoeff ℂ A B Y = 0
    · exact ⟨0, by simp [hY]⟩
    · obtain ⟨c, hc⟩ := hprod_nat Y hY
      exact ⟨TauCeti.fusionCoeff ℂ A B Y * c, by rw [hc]; push_cast; rfl⟩
  choose d hd using hterm_nat
  let K : ℕ := ∑ Y : SimpleClasses E, d Y
  have hK : TauCeti.frobeniusPerronDim.{w'} ℂ M.repr * ((a * b : ℕ) : ℝ) = (K : ℝ) := by
    have hAB : ((a * b : ℕ) : ℝ) =
        ∑ Y : SimpleClasses E, (TauCeti.fusionCoeff ℂ A B Y : ℝ) *
          TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr := by
      calc ((a * b : ℕ) : ℝ)
          = TauCeti.frobeniusPerronDim.{w'} ℂ A.repr *
              TauCeti.frobeniusPerronDim.{w'} ℂ B.repr := by
            rw [ha, hb]; push_cast; rfl
        _ = TauCeti.frobeniusPerronDim.{w'} ℂ (A.repr ⊗ B.repr) :=
            (TauCeti.frobeniusPerronDim_tensorObj ℂ A.repr B.repr).symm
        _ = ∑ Y : SimpleClasses E, (TauCeti.simpleMultiplicities (A.repr ⊗ B.repr) Y : ℝ) *
              TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr :=
            TauCeti.frobeniusPerronDim_eq_sum ℂ _
        _ = ∑ Y : SimpleClasses E, (TauCeti.fusionCoeff ℂ A B Y : ℝ) *
              TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr := by
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            rw [TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ]
    rw [hAB, Finset.mul_sum]
    calc ∑ Y : SimpleClasses E, TauCeti.frobeniusPerronDim.{w'} ℂ M.repr *
            ((TauCeti.fusionCoeff ℂ A B Y : ℝ) * TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr)
        = ∑ Y : SimpleClasses E, (TauCeti.fusionCoeff ℂ A B Y : ℝ) *
            (TauCeti.frobeniusPerronDim.{w'} ℂ M.repr *
              TauCeti.frobeniusPerronDim.{w'} ℂ Y.repr) := by
          refine Finset.sum_congr rfl fun Y _ ↦ by ring
      _ = ∑ Y : SimpleClasses E, (d Y : ℝ) := Finset.sum_congr rfl fun Y _ ↦ hd Y
      _ = (K : ℝ) := by simp [K]
  let q : ℚ := (K : ℚ) / ((a * b : ℕ) : ℚ)
  have hab_ne : ((a * b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos ha_pos hb_pos).ne'
  have hq_eq : TauCeti.frobeniusPerronDim.{w'} ℂ M.repr = (q : ℝ) := by
    have h1 : TauCeti.frobeniusPerronDim.{w'} ℂ M.repr = (K : ℝ) / ((a * b : ℕ) : ℝ) :=
      (eq_div_iff hab_ne).mpr hK
    simpa [q] using h1
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨n, _, hn⟩ := exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral hWI M
  have hqsq : q ^ 2 = (n : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← hq_eq]
    exact hn
  obtain ⟨m, hm⟩ := exists_nat_eq_of_rat_sq_eq_nat hq0 hqsq
  exact ⟨m, by rw [hq_eq, hm]; push_cast; rfl⟩

end FusionIntegrality

/-! ### 2. Premodular Class-Function Characters as Drinfeld-Center Hopf Links -/

section CenterHopfLinkHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The underlying morphism of the pivotal evaluation in `Center C` is the pivotal evaluation in
`C`. -/
private lemma center_pivotalExactPairing_evaluation_f (X : Center C) :
    (@ExactPairing.evaluation (Center C) _ _ Xᘁ X (pivotalExactPairing X)).f =
      @ExactPairing.evaluation C _ _ X.1ᘁ X.1 (pivotalExactPairing X.1) := by
  rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation]
  simp only [Center.comp_f, Center.whiskerRight_f, Center.pivotalIsoApp_hom_f,
    Center.evaluation_f]
  rfl

/-- Diagrammatic identity comparing the action of `irredChar ℂ S` via the induction unit with the
partial right trace of the double braiding `Z ⊗ ι_+(S) ⟶ Z ⊗ ι_+(S)` composed with `v : Z.1 ⟶ 𝟙`.
-/
private lemma inductionUnit_irredChar_eq_partialTrace_comp
    [Abelian C] [BraidedCategory C]
    (Z : Center C) (S : SimpleClasses C) (v : Z.1 ⟶ 𝟙_ C) :
    let evP := @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr)
    (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
        (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom ≫
        S.repr ◁ (v ▷ S.reprᘁ) ≫ S.repr ◁ (λ_ S.reprᘁ).hom ≫ evP =
      ((ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
        ((Z.2.β S.repr).hom ≫ (β_ S.repr Z.1).hom) ▷ S.reprᘁ ≫
        (α_ Z.1 S.repr S.reprᘁ).hom ≫ Z.1 ◁ evP ≫ (ρ_ Z.1).hom) ≫ v := by
  intro evP
  have hpush1 : (ρ_ Z.1).hom ≫ v = v ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality]
  have hpush2 : Z.1 ◁ evP ≫ v ▷ 𝟙_ C = v ▷ (S.repr ⊗ S.reprᘁ) ≫ 𝟙_ C ◁ evP := by
    rw [← whisker_exchange]
  have hpush3 : (α_ Z.1 S.repr S.reprᘁ).hom ≫ v ▷ (S.repr ⊗ S.reprᘁ) =
      (v ▷ S.repr) ▷ S.reprᘁ ≫ (α_ (𝟙_ C) S.repr S.reprᘁ).hom := by
    rw [associator_naturality_left]
  have hpush4 : (β_ S.repr Z.1).hom ▷ S.reprᘁ ≫ (v ▷ S.repr) ▷ S.reprᘁ =
      (S.repr ◁ v) ▷ S.reprᘁ ≫ (β_ S.repr (𝟙_ C)).hom ▷ S.reprᘁ := by
    rw [← comp_whiskerRight, ← braiding_naturality_right, comp_whiskerRight]
  have htail :
      (α_ Z.1 S.repr S.reprᘁ).hom ≫ Z.1 ◁ evP ≫ (ρ_ Z.1).hom ≫ v =
        (v ▷ S.repr) ▷ S.reprᘁ ≫ (α_ (𝟙_ C) S.repr S.reprᘁ).hom ≫
          𝟙_ C ◁ evP ≫ (ρ_ (𝟙_ C)).hom := by
    calc (α_ Z.1 S.repr S.reprᘁ).hom ≫ Z.1 ◁ evP ≫ (ρ_ Z.1).hom ≫ v
        = (α_ Z.1 S.repr S.reprᘁ).hom ≫ (Z.1 ◁ evP ≫ v ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
          rw [hpush1]; simp only [Category.assoc]
      _ = ((α_ Z.1 S.repr S.reprᘁ).hom ≫ v ▷ (S.repr ⊗ S.reprᘁ)) ≫
            𝟙_ C ◁ evP ≫ (ρ_ (𝟙_ C)).hom := by
          rw [hpush2]; simp only [Category.assoc]
      _ = _ := by
          rw [hpush3]; simp only [Category.assoc]
  calc (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
          (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom ≫
          S.repr ◁ (v ▷ S.reprᘁ) ≫ S.repr ◁ (λ_ S.reprᘁ).hom ≫ evP
      = (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
          (Z.2.β S.repr).hom ▷ S.reprᘁ ≫
          ((S.repr ◁ v) ▷ S.reprᘁ ≫ (β_ S.repr (𝟙_ C)).hom ▷ S.reprᘁ) ≫
          (α_ (𝟙_ C) S.repr S.reprᘁ).hom ≫ 𝟙_ C ◁ evP ≫ (ρ_ (𝟙_ C)).hom := by
        rw [braiding_tensorUnit_right]
        monoidal
    _ = (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
          (Z.2.β S.repr).hom ▷ S.reprᘁ ≫
          ((β_ S.repr Z.1).hom ▷ S.reprᘁ ≫ (v ▷ S.repr) ▷ S.reprᘁ) ≫
          (α_ (𝟙_ C) S.repr S.reprᘁ).hom ≫ 𝟙_ C ◁ evP ≫ (ρ_ (𝟙_ C)).hom := by
        rw [← hpush4]
    _ = ((ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
          ((Z.2.β S.repr).hom ≫ (β_ S.repr Z.1).hom) ▷ S.reprᘁ ≫
          (α_ Z.1 S.repr S.reprᘁ).hom ≫ Z.1 ◁ evP ≫ (ρ_ Z.1).hom) ≫ v := by
        simp only [comp_whiskerRight, Category.assoc]
        rw [htail]

end CenterHopfLinkHelpers

section CenterHopfLink

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C]

omit [BraidedCategory C] [PivotalCategory C] [EssentiallySmall.{w'} C] in
/-- Applying `Center.forgetInductionHomLinearEquiv` to `u ≫ (classFunctionsAlgEquivEnd f).asHom`
yields `u.f ≫ f.hom`. -/
private lemma forgetInductionHomLinearEquiv_comp_classFunctionsAlgEquivEnd_asHom
    {Z : Center C} (u : Z ⟶ adjointCenterObj ℂ C) (f : ClassFunctions ℂ C) :
    Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C)
        (u ≫ (classFunctionsAlgEquivEnd ℂ C f).asHom) =
      u.f ≫ f.hom := by
  let f' : (Center.forget C).obj (adjointCenterObj ℂ C) ⟶ 𝟙_ C := f.hom
  have hlin : classFunctionsAlgEquivEnd ℂ C f = classFunctionsLinearEquivEnd ℂ C f :=
    congrArg (fun e : ClassFunctions ℂ C ≃ₗ[ℂ] End (adjointCenterObj ℂ C) ↦ e f)
      (classFunctionsAlgEquivEnd_toLinearEquiv ℂ C)
  have h1 : (classFunctionsAlgEquivEnd ℂ C f).asHom =
      (Center.forgetInductionAdj ℂ C).homEquiv (adjointCenterObj ℂ C) (𝟙_ C) f' := by
    rw [hlin]
    exact (classFunctionsLinearEquivEnd_apply_asHom ℂ C f).trans
      (Center.forgetInductionAdj_homEquiv_apply ℂ (adjointCenterObj ℂ C) (𝟙_ C) f').symm
  have h2 : Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C)
        (u ≫ (classFunctionsAlgEquivEnd ℂ C f).asHom) =
      ((Center.forgetInductionAdj ℂ C).homEquiv Z (𝟙_ C)).symm
        (u ≫ (classFunctionsAlgEquivEnd ℂ C f).asHom) := by
    rw [Center.forgetInductionHomLinearEquiv_apply, Center.forgetInductionAdj_homEquiv_symm_apply]
  refine h2.trans ?_
  rw [h1]
  exact ((Center.forgetInductionAdj ℂ C).homEquiv_naturality_left_symm u
    ((Center.forgetInductionAdj ℂ C).homEquiv (adjointCenterObj ℂ C) (𝟙_ C) f')).trans
    (congrArg (u.f ≫ ·)
      (((Center.forgetInductionAdj ℂ C).homEquiv (adjointCenterObj ℂ C)
        (𝟙_ C)).symm_apply_apply f'))

/-- **Premodular class-function character formula**: in a braided complex fusion category `C`
under canonical positive spherical dimensions (`leftDim X = FPdim X • 𝟙`), the value of the
`i`-th class-function character on `irredChar ℂ S` equals the normalized Hopf link of the
conjugacy-class simple object `i.1.repr` with `(centerEmbedPos C).obj S.repr` in `Center C`. -/
theorem classFuncChar_irredChar_eq_center_hopfLink_div
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (i : ConjClassIndex ℂ C) (S : SimpleClasses C) :
    let _ : TauCeti.SphericalCategory C :=
      TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
    let _ : TauCeti.SphericalCategory (Center C) := Center.sphericalCategory
    classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Center C))
        (End.of (hopfLink i.1.repr ((centerEmbedPos C).obj S.repr))) /
        (TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) := by
  let _ : TauCeti.SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  let _ : TauCeti.SphericalCategory (Center C) := Center.sphericalCategory
  have _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  dsimp only
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  let Z : Center C := i.1.repr
  let W : Center C := (centerEmbedPos C).obj S.repr
  have hnontriv : Nontrivial (Z ⟶ adjointCenterObj ℂ C) :=
    not_subsingleton_iff_nontrivial.mp i.2
  obtain ⟨u, hu⟩ := exists_ne (0 : Z ⟶ adjointCenterObj ℂ C)
  let v : Z.1 ⟶ 𝟙_ C := Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C) u
  have hv_ne : v ≠ 0 := fun hv0 ↦ hu <|
    (Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C)).injective (hv0.trans (map_zero _).symm)
  have hu_eq : u = Center.inductionUnitApp ℂ Z ≫ (Center.induction ℂ C).map v := by
    rw [← Center.forgetInductionHomLinearEquiv_symm_apply]
    exact ((Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C)).symm_apply_apply u).symm
  have huf : u.f = Center.inductionUnitHom Z ≫ Center.inductionMap v := by
    rw [hu_eq, Center.comp_f, Center.inductionUnitApp_f, Center.induction_map_f]
    rfl
  -- LHS: compute `classFuncChar ... • v` as `u.f ≫ (irredChar ℂ S).hom`.
  have hLHS : classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) • v =
      u.f ≫ (irredChar ℂ S).hom := by
    have hact := comp_classFunctionsAlgEquivEnd_asHom ℂ C (fun x y ↦ mul_comm x y)
      (irredChar ℂ S) i u
    have h1 := congrArg (Center.forgetInductionHomLinearEquiv ℂ Z (𝟙_ C)) hact
    rw [map_smul, forgetInductionHomLinearEquiv_comp_classFunctionsAlgEquivEnd_asHom] at h1
    exact h1.symm
  have huf_irred : u.f ≫ (irredChar ℂ S).hom =
      (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
        (Z.2.β S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr Z.1 S.reprᘁ).hom ≫
        S.repr ◁ (v ▷ S.reprᘁ) ≫ S.repr ◁ (λ_ S.reprᘁ).hom ≫
        @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
    have hmap_π : Center.inductionMap v ≫ biproduct.π (Center.inductionSummand (𝟙_ C)) S =
        biproduct.π (Center.inductionSummand Z.1) S ≫ S.repr ◁ (v ▷ S.reprᘁ) :=
      biproduct.map_π _ S
    calc u.f ≫ (irredChar ℂ S).hom
        = (Center.inductionUnitHom Z ≫ Center.inductionMap v) ≫
            biproduct.π (Center.inductionSummand (𝟙_ C)) S ≫
            S.repr ◁ (λ_ S.reprᘁ).hom ≫
            @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
          rw [huf, irredChar_hom]; rfl
      _ = Center.inductionUnitHom Z ≫
            (Center.inductionMap v ≫ biproduct.π (Center.inductionSummand (𝟙_ C)) S) ≫
            S.repr ◁ (λ_ S.reprᘁ).hom ≫
            @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
          simp only [Category.assoc]
      _ = (Center.inductionUnitHom Z ≫ biproduct.π (Center.inductionSummand Z.1) S) ≫
            S.repr ◁ (v ▷ S.reprᘁ) ≫ S.repr ◁ (λ_ S.reprᘁ).hom ≫
            @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) := by
          rw [hmap_π]
          simp only [Category.assoc]
      _ = _ := by
          rw [Center.inductionUnitHom_comp_π, Center.inductionUnitComponent_def]
          simp only [Category.assoc]
  -- RHS: define the partial right trace `Φ : Z ⟶ Z` in `Center C`.
  let Φ : Z ⟶ Z :=
    (ρ_ Z).inv ≫ Z ◁ η_ W Wᘁ ≫ (α_ Z W Wᘁ).inv ≫
      ((β_ Z W).hom ≫ (β_ W Z).hom) ▷ Wᘁ ≫ (α_ Z W Wᘁ).hom ≫
      Z ◁ @ExactPairing.evaluation (Center C) _ _ Wᘁ W (pivotalExactPairing W) ≫ (ρ_ Z).hom
  let lam : ℂ := TauCeti.endAlgEquivOfSimple ℂ Z (End.of Φ)
  have hΦ_eq : Φ = lam • 𝟙 Z :=
    (TauCeti.endAlgEquivOfSimple_apply_eq_iff (End.of Φ) lam).1 rfl
  have htrace_hopf : TauCeti.trace Φ = hopfLink Z W := by
    rw [hopfLink_def, TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace]
    exact (TauCeti.rightTrace_tensorObj ((β_ Z W).hom ≫ (β_ W Z).hom)).symm
  have hleftDimZ : TauCeti.leftDim Z =
      (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ) • 𝟙 (𝟙_ (Center C)) := by
    ext
    rw [Center.leftDim_f, hpos Z.1, Center.smul_f, Center.id_f]
    rfl
  have htrace_lam : TauCeti.trace Φ =
      (lam * (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ)) • 𝟙 (𝟙_ (Center C)) := by
    rw [hΦ_eq, TauCeti.trace_smul, TauCeti.trace_id, TauCeti.quantumDim_eq_leftDim,
      hleftDimZ, smul_smul]
  have hlam_mul : lam * (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Center C)) (End.of (hopfLink Z W)) := by
    have hhopf_eq : hopfLink Z W =
        (lam * (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ)) • 𝟙 (𝟙_ (Center C)) :=
      htrace_hopf.symm.trans htrace_lam
    exact ((TauCeti.endAlgEquivOfSimple_apply_eq_iff (End.of (hopfLink Z W)) _).2 hhopf_eq).symm
  have hfp_ne : (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    rw [← Center.frobeniusPerronDim_center_eq_forget ℂ Z]
    exact (TauCeti.frobeniusPerronDim_pos_of_simple ℂ Z).ne'
  have hlam_eq : lam =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Center C)) (End.of (hopfLink Z W)) /
        (TauCeti.frobeniusPerronDim.{w'} ℂ Z.1 : ℂ) :=
    (eq_div_iff hfp_ne).mpr hlam_mul
  have hΦf : Φ.f =
      (ρ_ Z.1).inv ≫ Z.1 ◁ η_ S.repr S.reprᘁ ≫ (α_ Z.1 S.repr S.reprᘁ).inv ≫
        ((Z.2.β S.repr).hom ≫ (β_ S.repr Z.1).hom) ▷ S.reprᘁ ≫
        (α_ Z.1 S.repr S.reprᘁ).hom ≫
        Z.1 ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (pivotalExactPairing S.repr) ≫
        (ρ_ Z.1).hom := by
    simp only [Φ, Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.rightUnitor_hom_f, Center.rightUnitor_inv_f, Center.associator_hom_f,
      Center.associator_inv_f, Center.coevaluation_f, center_pivotalExactPairing_evaluation_f,
      Center.braiding_hom_f', W, centerEmbedPos_obj_β_hom]
    rfl
  have hRHS : Φ.f ≫ v = lam • v := by
    rw [hΦ_eq, Center.smul_f, Center.id_f, Linear.smul_comp, Category.id_comp]
  have hsmul_eq : classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) • v = lam • v := by
    rw [hLHS, huf_irred, inductionUnit_irredChar_eq_partialTrace_comp, ← hΦf, hRHS]
  have hsub : (classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) - lam) • v = 0 := by
    rw [sub_smul, hsmul_eq, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)).trans hlam_eq

end CenterHopfLink

/-! ### 3. Conjugacy-Class Structure Constants via Class-Function Characters -/

section PosDimHelpers

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Finite (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

private lemma leftDimScalar_eq_fpDim_of_pos
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (X : C) :
    leftDimScalar ℂ X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) := by
  rw [leftDimScalar_def, hpos X]
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl

private lemma rightDimScalar_eq_fpDim_of_pos
    [MonoidalLinear ℂ C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (S : SimpleClasses C) :
    rightDimScalar ℂ S.repr = (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
  have _ : SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  rw [← leftDimScalar_eq_rightDimScalar]
  exact leftDimScalar_eq_fpDim_of_pos hpos S.repr

end PosDimHelpers

section ClassStructConstFormula

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Fintype (SimpleClasses C)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C]

omit [BraidedCategory C] in
private lemma globalDimScalar_eq_fpGlobalDim_of_pos
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    Center.globalDimScalar ℂ C = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) := by
  have _ : TauCeti.IsPseudoUnitary.{w'} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  rw [Center.globalDimScalar_def, TauCeti.IsPseudoUnitary.globalDim_eq.{w'}]
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl

/-- **Character formula for conjugacy-class structure constants**: in a braided complex fusion
category `C` with canonical positive spherical dimensions,
`FPdim(C^l) * c^l_{i, j} = (FPdim(C^i) * FPdim(C^j) * FPdim(C^l) / FPdim(C)) *
∑ S, μ_i(χ_S) * μ_j(χ_S) * star (μ_l(χ_S)) / FPdim(S)`. -/
theorem conjClassDim_mul_classStructConst_eq_sum_classFuncChar
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (i j l : ConjClassIndex ℂ C) :
    (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        classStructConst ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos)
          (fun x y ↦ mul_comm x y) i j l =
      ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) /
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
      ∑ S : SimpleClasses C,
        classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) *
          classFuncChar ℂ C (fun x y ↦ mul_comm x y) j (irredChar ℂ S) *
          star (classFuncChar ℂ C (fun x y ↦ mul_comm x y) l (irredChar ℂ S)) /
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
  classical
  let hdim := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  let hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x := fun x y ↦ mul_comm x y
  have _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  have hgd_ne : (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hchar (S : SimpleClasses C) :
      ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
          classFuncChar ℂ C hcomm i (irredChar ℂ S)) *
        ((TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
          classFuncChar ℂ C hcomm j (irredChar ℂ S)) =
      ∑ k : ConjClassIndex ℂ C,
        classStructConst ℂ C hdim hcomm i j k *
          ((TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
            classFuncChar ℂ C hcomm k (irredChar ℂ S)) := by
    have h1 := congrArg (centralElementChar ℂ S) (conjClassSum_mul ℂ C hdim hcomm i j)
    rw [map_mul, map_sum, centralElementChar_conjClassSum, centralElementChar_conjClassSum,
      leftDimScalar_eq_fpDim_of_pos hpos, leftDimScalar_eq_fpDim_of_pos hpos,
      rightDimScalar_eq_fpDim_of_pos hpos] at h1
    refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, smul_eq_mul, centralElementChar_conjClassSum,
      leftDimScalar_eq_fpDim_of_pos hpos, rightDimScalar_eq_fpDim_of_pos hpos]
  have hsum_eq :
      ∑ S : SimpleClasses C,
        (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
          classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) *
          (((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
              (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
              classFuncChar ℂ C hcomm i (irredChar ℂ S)) *
            ((TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
              (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
              classFuncChar ℂ C hcomm j (irredChar ℂ S))) =
      ∑ S : SimpleClasses C,
        (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
          classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) *
          ∑ k : ConjClassIndex ℂ C,
            classStructConst ℂ C hdim hcomm i j k *
              ((TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) /
                (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
                classFuncChar ℂ C hcomm k (irredChar ℂ S)) :=
    Finset.sum_congr rfl fun S _ ↦ by rw [hchar S]
  -- Simplify RHS using Shimizu second orthogonality.
  have hRHS_mul :
      (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        (∑ S : SimpleClasses C,
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
            classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) *
            ∑ k : ConjClassIndex ℂ C,
              classStructConst ℂ C hdim hcomm i j k *
                ((TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) /
                  (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
                  classFuncChar ℂ C hcomm k (irredChar ℂ S))) =
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
        ((TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
          classStructConst ℂ C hdim hcomm i j l) := by
    have hswap :
        ∑ S : SimpleClasses C,
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
            classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) *
            ∑ k : ConjClassIndex ℂ C,
              classStructConst ℂ C hdim hcomm i j k *
                ((TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) /
                  (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
                  classFuncChar ℂ C hcomm k (irredChar ℂ S)) =
        ∑ k : ConjClassIndex ℂ C,
          classStructConst ℂ C hdim hcomm i j k *
            (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) *
            ∑ S : SimpleClasses C,
              classFuncChar ℂ C hcomm k (irredChar ℂ S) *
                classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hS_ne : (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
      field_simp [hS_ne]
    rw [hswap, Finset.mul_sum]
    have horth (k : ConjClassIndex ℂ C) :
        (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
          ∑ S : SimpleClasses C,
            classFuncChar ℂ C hcomm k (irredChar ℂ S) *
              classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) =
          if k = l then (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) else 0 := by
      have h2 := shimizu_second_orthogonality ℂ C hdim hcomm k l
      rwa [leftDimScalar_eq_fpDim_of_pos hpos, globalDimScalar_eq_fpGlobalDim_of_pos hpos] at h2
    calc ∑ k : ConjClassIndex ℂ C,
            (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
              (classStructConst ℂ C hdim hcomm i j k *
                (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) *
                ∑ S : SimpleClasses C,
                  classFuncChar ℂ C hcomm k (irredChar ℂ S) *
                    classFuncChar ℂ C hcomm l (irredChar ℂ S.dual))
        = ∑ k : ConjClassIndex ℂ C,
            (classStructConst ℂ C hdim hcomm i j k *
              (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ)) *
              ((TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
                ∑ S : SimpleClasses C,
                  classFuncChar ℂ C hcomm k (irredChar ℂ S) *
                    classFuncChar ℂ C hcomm l (irredChar ℂ S.dual)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : ConjClassIndex ℂ C,
            (classStructConst ℂ C hdim hcomm i j k *
              (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ)) *
              (if k = l then (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [horth k]
      _ = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
            ((TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
              classStructConst ℂ C hdim hcomm i j l) := by
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte]; ring
          · intro k _ hkl
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, mul_zero]
          · simp
  -- Simplify LHS.
  have hLHS_mul :
      (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        (∑ S : SimpleClasses C,
          (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
            classFuncChar ℂ C hcomm l (irredChar ℂ S.dual) *
            (((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) /
                (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
                classFuncChar ℂ C hcomm i (irredChar ℂ S)) *
              ((TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) /
                (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) *
                classFuncChar ℂ C hcomm j (irredChar ℂ S)))) =
      (TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        ∑ S : SimpleClasses C,
          classFuncChar ℂ C hcomm i (irredChar ℂ S) *
            classFuncChar ℂ C hcomm j (irredChar ℂ S) *
            star (classFuncChar ℂ C hcomm l (irredChar ℂ S)) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hS_ne : (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr).ne'
    rw [classFuncChar_dual_irredChar]
    change _ = _
    rw [show conj (classFuncChar ℂ C hcomm l (irredChar ℂ S)) =
      star (classFuncChar ℂ C hcomm l (irredChar ℂ S)) from rfl]
    field_simp [hS_ne]
  have hmain :
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
        ((TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
          classStructConst ℂ C hdim hcomm i j l) =
      (TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) *
        (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        ∑ S : SimpleClasses C,
          classFuncChar ℂ C hcomm i (irredChar ℂ S) *
            classFuncChar ℂ C hcomm j (irredChar ℂ S) *
            star (classFuncChar ℂ C hcomm l (irredChar ℂ S)) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
    rw [← hRHS_mul, ← hsum_eq, hLHS_mul]
  calc (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
          classStructConst ℂ C hdim hcomm i j l
      = ((TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) *
          ((TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
            classStructConst ℂ C hdim hcomm i j l)) /
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) := by
        rw [mul_div_cancel_left₀ _ hgd_ne]
    _ = ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) *
          (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) *
          (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) /
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
        ∑ S : SimpleClasses C,
          classFuncChar ℂ C hcomm i (irredChar ℂ S) *
            classFuncChar ℂ C hcomm j (irredChar ℂ S) *
            star (classFuncChar ℂ C hcomm l (irredChar ℂ S)) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
        rw [hmain, mul_div_right_comm]

/-- **Burciu premodular structure-constant integrality** (`[Bur21, Theorem 1.2]`): in any
weakly integral complex braided fusion category equipped with its canonical positive spherical
pivotal structure, `FPdim(C^l) * c^l_{i, j}` is a nonnegative integer. -/
theorem exists_nat_eq_conjClassDim_mul_classStructConst_of_isWeaklyIntegral
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) (i j l : ConjClassIndex ℂ C) :
    ∃ m : ℕ,
      (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
        classStructConst ℂ C (globalDim_ne_zero_of_leftDim_eq_fpDim hpos)
          (fun x y ↦ mul_comm x y) i j l = (m : ℂ) := by
  classical
  let _ : TauCeti.SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hpos X
  let _ : TauCeti.SphericalCategory (Center C) := Center.sphericalCategory
  let _ := balancedOfBraidedPivotal (Center C)
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  have hdim : TauCeti.globalDim C ≠ 0 := globalDim_ne_zero_of_leftDim_eq_fpDim hpos
  let _ : EssentiallySmall.{w'} (Center C) :=
    Center.essentiallySmall_center_of_globalDim_ne_zero ℂ hdim
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  obtain ⟨n, M, ⟨e, hR⟩, hM_gd⟩ := Center.exists_modularFusionRing_center hpos
  let a : Fin (n + 1) := e.symm i.1
  let b : Fin (n + 1) := e.symm j.1
  let c : Fin (n + 1) := e.symm l.1
  let P := Center.centerEmbedPosEssImage C
  let Q := mugerCentralizerProp P
  let J : Finset (Fin (n + 1)) := Finset.univ.filter fun y ↦ P (e y).repr
  let K : Finset (Fin (n + 1)) := Finset.univ.filter fun x ↦ Q (e x).repr
  have hfp_ne (k : ConjClassIndex ℂ C) :
      (TauCeti.frobeniusPerronDim.{w'} ℂ k.1.repr.1 : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr ?_
    rw [← Center.frobeniusPerronDim_center_eq_forget ℂ k.1.repr]
    exact (TauCeti.frobeniusPerronDim_pos_of_simple ℂ k.1.repr).ne'
  have hgdC_ne : (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le zero_lt_one (TauCeti.one_le_frobeniusPerronGlobalDim.{w'} ℂ)).ne'
  have hMgd_ne : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hqdim_eq (r : Fin (n + 1)) :
      M.qdim r = TauCeti.frobeniusPerronDim.{w'} ℂ (e r).repr := by
    refine Complex.ofReal_injective <| (hR.map_qdim r).symm.trans <|
      (TauCeti.endAlgEquivOfSimple_apply_eq_iff (k := ℂ)
        (End.of (TauCeti.quantumDim (e r).repr)) _).mpr ?_
    rw [TauCeti.quantumDim_eq_leftDim]
    apply Center.ext
    rw [Center.leftDim_f, hpos (e r).repr.1, ← Center.frobeniusPerronDim_center_eq_forget ℂ]
    rfl
  let φ : SimpleClasses C ≃ { y : Fin (n + 1) // y ∈ J } :=
    (Center.centerEmbedPosSimpleClassesEquiv C).trans
      (Equiv.subtypeEquiv e.symm fun Z ↦ by
        simp only [J, P, Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply])
  have hhopf_eq (k : ConjClassIndex ℂ C) (S : SimpleClasses C) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Center C))
          (End.of (hopfLink k.1.repr ((centerEmbedPos C).obj S.repr))) =
        M.sMatrix (e.symm k.1) (φ S).1 := by
    let _ := Center.simple_centerEmbedPos_obj S.repr
    have ek : k.1.repr ≅ (e (e.symm k.1)).repr :=
      eqToIso (congrArg SimpleClasses.repr (e.apply_symm_apply k.1).symm)
    have hφS : e (φ S).1 = SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) := by
      change e (e.symm (Center.centerEmbedPosSimpleClassesEquiv C S).1) = _
      rw [e.apply_symm_apply, Center.centerEmbedPosSimpleClassesEquiv_apply_val]
    have eS : (centerEmbedPos C).obj S.repr ≅ (e (φ S).1).repr :=
      (SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.repr)).symm ≪≫
        eqToIso (congrArg SimpleClasses.repr hφS.symm)
    rw [hopfLink_eq_of_iso ek eS, hR.map_sMatrix]
  have hqdim_φ (S : SimpleClasses C) :
      (M.qdim (φ S).1 : ℂ) = (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) := by
    let _ := Center.simple_centerEmbedPos_obj S.repr
    have hφS : e (φ S).1 = SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) := by
      change e (e.symm (Center.centerEmbedPosSimpleClassesEquiv C S).1) = _
      rw [e.apply_symm_apply, Center.centerEmbedPosSimpleClassesEquiv_apply_val]
    have eS : (e (φ S).1).repr ≅ (centerEmbedPos C).obj S.repr :=
      eqToIso (congrArg SimpleClasses.repr hφS) ≪≫
        SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.repr)
    rw [hqdim_eq, TauCeti.frobeniusPerronDim_eq_of_iso ℂ eS,
      Center.frobeniusPerronDim_center_eq_forget ℂ, centerEmbedPos_obj_fst]
  have hstep1 :
      (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) *
          classStructConst ℂ C hdim (fun x y ↦ mul_comm x y) i j l =
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ *
          ∑ y ∈ J, M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ) := by
    rw [conjClassDim_mul_classStructConst_eq_sum_classFuncChar hpos i j l]
    have hsumS :
        ((TauCeti.frobeniusPerronDim.{w'} ℂ i.1.repr.1 : ℂ) *
          (TauCeti.frobeniusPerronDim.{w'} ℂ j.1.repr.1 : ℂ) *
          (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) /
          (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)) *
        ∑ S : SimpleClasses C,
          classFuncChar ℂ C (fun x y ↦ mul_comm x y) i (irredChar ℂ S) *
            classFuncChar ℂ C (fun x y ↦ mul_comm x y) j (irredChar ℂ S) *
            star (classFuncChar ℂ C (fun x y ↦ mul_comm x y) l (irredChar ℂ S)) /
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr : ℂ) =
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ *
          ∑ S : SimpleClasses C,
            M.sMatrix a (φ S).1 * M.sMatrix b (φ S).1 * star (M.sMatrix c (φ S).1) /
              (M.qdim (φ S).1 : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [classFuncChar_irredChar_eq_center_hopfLink_div hpos i S,
        classFuncChar_irredChar_eq_center_hopfLink_div hpos j S,
        classFuncChar_irredChar_eq_center_hopfLink_div hpos l S,
        hhopf_eq i S, hhopf_eq j S, hhopf_eq l S, hqdim_φ S]
      have hstar_div :
          star (M.sMatrix c (φ S).1 / (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ)) =
            star (M.sMatrix c (φ S).1) / (TauCeti.frobeniusPerronDim.{w'} ℂ l.1.repr.1 : ℂ) := by
        simp [RCLike.star_def]
      rw [hstar_div]
      have hfi := hfp_ne i
      have hfj := hfp_ne j
      have hfl := hfp_ne l
      field_simp [hfi, hfj, hfl, hgdC_ne]
      dsimp only [a, b, c]
      ring
    rw [hsumS]
    congr 1
    rw [← Finset.sum_coe_sort J
      (fun y ↦ M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ))]
    exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
  have hstep2 :
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ *
          ∑ y ∈ J, M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ) =
        ∑ x ∈ K, ∑ k : Fin (n + 1),
          (M.qdim x : ℂ) * ((M.fusion a b k : ℂ) * (M.fusion c x k : ℂ)) := by
    have hsum_ins :
        (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ)⁻¹ *
            ∑ y ∈ J, M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ) =
          (M.globalDim : ℂ)⁻¹ *
            ∑ y : Fin (n + 1),
              (M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / ((M.qdim y : ℂ) ^ 2)) *
                (∑ x ∈ K, (M.qdim x : ℂ) * star (M.sMatrix y x)) := by
      have hJ :
          ∑ y ∈ J, M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ) =
            ∑ y : Fin (n + 1),
              if y ∈ J then
                M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / (M.qdim y : ℂ)
              else 0 := by
        rw [Finset.sum_filter]
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hJ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hchar := Center.sum_qdim_mul_conj_sMatrix_mugerCentralizer hpos hR y
      dsimp only at hchar
      rw [hchar]
      split_ifs with hyJ
      · have hqy : (M.qdim y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_pos y).ne'
        have hMgdC : (M.globalDim : ℂ) =
            (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) ^ 2 := by
          exact_mod_cast hM_gd
        rw [hMgdC]
        field_simp [hqy, hgdC_ne]
      · simp
    rw [hsum_ins]
    have hinner (y : Fin (n + 1)) (x : Fin (n + 1)) :
        (M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / ((M.qdim y : ℂ) ^ 2)) *
            ((M.qdim x : ℂ) * star (M.sMatrix y x)) =
          (M.qdim x : ℂ) *
            ((∑ k : Fin (n + 1), (M.fusion a b k : ℂ) * M.sMatrix k y) *
              (∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y))) := by
      have hqy : (M.qdim y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_pos y).ne'
      have hv1 := M.verlinde_character_law a b y
      have hv2 : star (M.sMatrix c y) * star (M.sMatrix y x) =
          (M.qdim y : ℂ) * ∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y) := by
        have hs := congrArg star (M.verlinde_character_law c x y)
        rw [star_mul', star_mul', star_sum] at hs
        simp only [RCLike.star_def, Complex.conj_ofReal, map_mul, Complex.conj_natCast] at hs
        calc star (M.sMatrix c y) * star (M.sMatrix y x)
            = star (M.sMatrix c y) * star (M.sMatrix x y) := by rw [M.sMatrix_symm y x]
          _ = (M.qdim y : ℂ) * ∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y) := by
              simpa only [RCLike.star_def] using hs
      calc (M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / ((M.qdim y : ℂ) ^ 2)) *
              ((M.qdim x : ℂ) * star (M.sMatrix y x))
          = (M.qdim x : ℂ) *
              ((M.sMatrix a y * M.sMatrix b y) *
                (star (M.sMatrix c y) * star (M.sMatrix y x)) / ((M.qdim y : ℂ) ^ 2)) := by
            ring
        _ = (M.qdim x : ℂ) *
              (((M.qdim y : ℂ) * ∑ k : Fin (n + 1), (M.fusion a b k : ℂ) * M.sMatrix k y) *
                ((M.qdim y : ℂ) * ∑ r : Fin (n + 1),
                  (M.fusion c x r : ℂ) * star (M.sMatrix r y)) / ((M.qdim y : ℂ) ^ 2)) := by
            rw [hv1, hv2]
        _ = (M.qdim x : ℂ) *
              ((∑ k : Fin (n + 1), (M.fusion a b k : ℂ) * M.sMatrix k y) *
                (∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y))) := by
            congr 1
            field_simp [hqy]
    have hswap :
        ∑ y : Fin (n + 1),
            (M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / ((M.qdim y : ℂ) ^ 2)) *
              (∑ x ∈ K, (M.qdim x : ℂ) * star (M.sMatrix y x)) =
          ∑ x ∈ K, (M.qdim x : ℂ) *
            ∑ k : Fin (n + 1), ∑ r : Fin (n + 1),
              (M.fusion a b k : ℂ) * (M.fusion c x r : ℂ) *
                ∑ y : Fin (n + 1), M.sMatrix k y * star (M.sMatrix r y) := by
      calc ∑ y : Fin (n + 1),
              (M.sMatrix a y * M.sMatrix b y * star (M.sMatrix c y) / ((M.qdim y : ℂ) ^ 2)) *
                (∑ x ∈ K, (M.qdim x : ℂ) * star (M.sMatrix y x))
          = ∑ y : Fin (n + 1), ∑ x ∈ K,
              (M.qdim x : ℂ) *
                ((∑ k : Fin (n + 1), (M.fusion a b k : ℂ) * M.sMatrix k y) *
                  (∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y))) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ hinner y x
        _ = ∑ x ∈ K, (M.qdim x : ℂ) *
              ∑ y : Fin (n + 1),
                (∑ k : Fin (n + 1), (M.fusion a b k : ℂ) * M.sMatrix k y) *
                  (∑ r : Fin (n + 1), (M.fusion c x r : ℂ) * star (M.sMatrix r y)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ ↦ congrArg ((M.qdim x : ℂ) * ·) ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have horth (k r : Fin (n + 1)) :
        ∑ y : Fin (n + 1), M.sMatrix k y * star (M.sMatrix r y) =
          if k = r then (M.globalDim : ℂ) else 0 := by
      simpa only [ModularFusionRing.globalDim_def, Complex.ofReal_sum, Complex.ofReal_pow] using
        M.sMatrix_orthog k r
    simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hMgd_ne]
  have hWI_Z : IsWeaklyIntegral.{w'} ℂ (Center C) := Center.isWeaklyIntegral_center hWI
  have hconj_nat (k : ConjClassIndex ℂ C) :
      ∃ d : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ (e (e.symm k.1)).repr = (d : ℝ) := by
    obtain ⟨d, _, hd⟩ := exists_pos_nat_eq_frobeniusPerronDim_conjClass hWI k
    refine ⟨d, ?_⟩
    have ek : (e (e.symm k.1)).repr ≅ k.1.repr :=
      eqToIso (congrArg SimpleClasses.repr (e.apply_symm_apply k.1))
    rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ ek, Center.frobeniusPerronDim_center_eq_forget ℂ, hd]
  have hterm_nat (x k : Fin (n + 1)) :
      ∃ m : ℕ, (M.qdim x : ℂ) * ((M.fusion a b k : ℂ) * (M.fusion c x k : ℂ)) = (m : ℂ) := by
    by_cases hab : M.fusion a b k = 0
    · exact ⟨0, by simp [hab]⟩
    by_cases hcx : M.fusion c x k = 0
    · exact ⟨0, by simp [hcx]⟩
    have hfc_ab : TauCeti.fusionCoeff ℂ (e a) (e b) (e k) ≠ 0 := by
      rwa [TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ, hR.map_fusion]
    have hfc_cx : TauCeti.fusionCoeff ℂ (e c) (e x) (e k) ≠ 0 := by
      rwa [TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ, hR.map_fusion]
    have hfc_ck : TauCeti.fusionCoeff ℂ (e c).dual (e k) (e x) ≠ 0 := by
      rwa [← TauCeti.fusionCoeff_dual_left ℂ, SimpleClasses.dual_dual]
    have hkd : ∃ d : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ (e k).repr = (d : ℝ) :=
      exists_nat_eq_frobeniusPerronDim_of_fusionCoeff_ne_zero hWI_Z hfc_ab
        (hconj_nat i) (hconj_nat j)
    have hcdual : ∃ d : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ (e c).dual.repr = (d : ℝ) := by
      obtain ⟨d, hd⟩ := hconj_nat l
      refine ⟨d, ?_⟩
      rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.dualReprIso (e c)),
        TauCeti.frobeniusPerronDim_rightDual (k := ℂ), hd]
    obtain ⟨dx, hdx⟩ :=
      exists_nat_eq_frobeniusPerronDim_of_fusionCoeff_ne_zero hWI_Z hfc_ck hcdual hkd
    refine ⟨dx * (M.fusion a b k * M.fusion c x k), ?_⟩
    rw [hqdim_eq x, hdx]
    push_cast
    rfl
  choose m hm using hterm_nat
  refine ⟨∑ x ∈ K, ∑ k : Fin (n + 1), m x k, ?_⟩
  rw [hstep1, hstep2]
  push_cast
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ hm x k

end ClassStructConstFormula

end PaperLib.CategoryTheory
