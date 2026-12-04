/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.BorodinOkounkov
public import PaperLib.Probability.RandomMatrix.CircularUnitary.RationalToeplitz

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational Hankel Factorization and Strong Szegő Limit for CUE Ratios

This module establishes the finite-rank Hankel Fourier mode formulas, the strong Szegő limit in
the finite subset algebra, and the resulting Borodin--Okounkov Fredholm determinant identity for
the rational CUE ratio symbol `PaperLib.ProbabilityTheory.cueSym`.

All results are proved under standard Lean axioms.

## Main declarations

* **Szegő limit and Hankel matrices**:
  `PaperLib.ProbabilityTheory.cueSzegoLog`, `PaperLib.ProbabilityTheory.cueSzegoLog_def`,
  `PaperLib.ProbabilityTheory.eval_empty_cueSzegoLog`,
  `PaperLib.ProbabilityTheory.cueSzegoLimit`, `PaperLib.ProbabilityTheory.cueSzegoLimit_def`,
  `PaperLib.ProbabilityTheory.eval_empty_cueSzegoLimit`,
  `PaperLib.ProbabilityTheory.cueHankelLeft`, `PaperLib.ProbabilityTheory.cueHankelLeft_def`,
  `PaperLib.ProbabilityTheory.cueHankelLeft_apply`,
  `PaperLib.ProbabilityTheory.cueHankelRight`, `PaperLib.ProbabilityTheory.cueHankelRight_def`,
  `PaperLib.ProbabilityTheory.cueHankelRight_apply`.
* **Finite-rank Fourier modes**:
  `PaperLib.ProbabilityTheory.subsetFourierCoeff_cueSymB_of_pos`,
  `PaperLib.ProbabilityTheory.subsetFourierCoeff_cueSymBInv_of_neg`.
* **Strong Szegő limit**:
  `PaperLib.ProbabilityTheory.tendsto_eval_det_toeplitz_cueSym`.
* **Borodin--Okounkov determinant identity for CUE rational symbols**:
  `PaperLib.ProbabilityTheory.det_toeplitz_cueSym_eq_szego_mul_det_one_sub_hankel`.

## Formalization notes

None.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Part 1: Szegő Limit and Finite-Rank Hankel Matrices -/

section Definitions

/-- The strong Szegő logarithm in `SubsetAlgebra` for the rational CUE symbol `cueSym A B`. -/
noncomputable def cueSzegoLog (A B : Finset ℂ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  ∑ α ∈ A, ∑ β ∈ B,
    (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
      (SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α) *
        SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))

/-- Definitional unfolding of `ProbabilityTheory.cueSzegoLog`. -/
theorem cueSzegoLog_def (A B : Finset ℂ) :
    cueSzegoLog A B =
      ∑ α ∈ A, ∑ β ∈ B,
        (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
          (SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α) *
            SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β)) := (rfl)

/-- The empty-subset component of `cueSzegoLog A B` vanishes. -/
@[simp, grind =]
theorem eval_empty_cueSzegoLog (A B : Finset ℂ) : (cueSzegoLog A B).eval ∅ = 0 := by
  rw [cueSzegoLog_def, SubsetAlgebra.eval_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [SubsetAlgebra.eval_sum]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [SubsetAlgebra.eval_smul, ← SubsetAlgebra.evalEmptyHom_apply, map_mul,
    SubsetAlgebra.evalEmptyHom_apply, SubsetAlgebra.eval_single_empty, zero_mul, mul_zero]

/-- The strong Szegő limit `subExp (cueSzegoLog A B)` in `SubsetAlgebra`. -/
noncomputable def cueSzegoLimit (A B : Finset ℂ) :
    SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr) :=
  SubsetAlgebra.subExp (A.image Sum.inl ∪ B.image Sum.inr) (cueSzegoLog A B)

/-- Definitional unfolding of `ProbabilityTheory.cueSzegoLimit`. -/
theorem cueSzegoLimit_def (A B : Finset ℂ) :
    cueSzegoLimit A B =
      SubsetAlgebra.subExp (A.image Sum.inl ∪ B.image Sum.inr) (cueSzegoLog A B) := (rfl)

/-- The empty-subset component of `cueSzegoLimit A B` equals `1`. -/
@[simp, grind =]
theorem eval_empty_cueSzegoLimit (A B : Finset ℂ) : (cueSzegoLimit A B).eval ∅ = 1 := by
  rw [cueSzegoLimit_def, SubsetAlgebra.eval_subExp_empty (eval_empty_cueSzegoLog A B)]

/-- Left finite-rank Hankel matrix factor over `SubsetAlgebra` indexed by `B × A`. -/
noncomputable def cueHankelLeft (A B : Finset ℂ) :
    Matrix B A (SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr)) :=
  Matrix.of fun β α ↦
    (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) • cueCoeffA A B α.1

/-- Definitional unfolding of `ProbabilityTheory.cueHankelLeft`. -/
theorem cueHankelLeft_def (A B : Finset ℂ) :
    cueHankelLeft A B =
      Matrix.of fun β α ↦
        (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
          cueCoeffA A B α.1 := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.cueHankelLeft`. -/
@[simp, grind =]
theorem cueHankelLeft_apply (A B : Finset ℂ) (β : B) (α : A) :
    cueHankelLeft A B β α =
      (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
        cueCoeffA A B α.1 := (rfl)

/-- Right finite-rank Hankel matrix factor over `SubsetAlgebra` indexed by `A × B`. -/
noncomputable def cueHankelRight (N : ℕ) (A B : Finset ℂ) :
    Matrix A B (SubsetAlgebra (A.image Sum.inl ∪ B.image Sum.inr)) :=
  Matrix.of fun α β ↦
    (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
      cueCoeffB A B β.1

/-- Definitional unfolding of `ProbabilityTheory.cueHankelRight`. -/
theorem cueHankelRight_def (N : ℕ) (A B : Finset ℂ) :
    cueHankelRight N A B =
      Matrix.of fun α β ↦
        (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
          cueCoeffB A B β.1 := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.cueHankelRight`. -/
@[simp, grind =]
theorem cueHankelRight_apply (N : ℕ) (A B : Finset ℂ) (α : A) (β : B) :
    cueHankelRight N A B α β =
      (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
        cueCoeffB A B β.1 := (rfl)

end Definitions

/-! ### Part 2: Finite-Rank Fourier Mode Formulas for `cueSymB` and `cueSymBInv` -/

section HankelModes

private theorem norm_exp_neg_add_lt_one {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ‖Complex.exp (-(a + b))‖ < 1 :=
  norm_exp_neg_lt_one (by simp [Complex.add_re]; linarith)

private theorem integrable_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) zeroTwoPiProbMeasure) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) zeroTwoPiProbMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h := (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
    exact h.congr (Filter.Eventually.of_forall fun t ↦ by
      change f i t + ∑ j ∈ s, f j t = ∑ j ∈ insert i s, f j t
      exact (Finset.sum_insert (f := fun j ↦ f j t) hi).symm)

private theorem integral_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) zeroTwoPiProbMeasure) :
    ∫ t : ℝ, (∑ i ∈ s, f i t) ∂zeroTwoPiProbMeasure =
      ∑ i ∈ s, ∫ t : ℝ, f i t ∂zeroTwoPiProbMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs := integrable_sum_finset s fun j hj ↦ hf j (mem_insert_of_mem hj)
    have h1 : (fun t : ℝ ↦ ∑ j ∈ insert i s, f j t) = fun t : ℝ ↦ f i t + ∑ j ∈ s, f j t :=
      funext fun t ↦ Finset.sum_insert hi
    rw [h1, integral_add (hf i (mem_insert_self i s)) hs,
      ih (fun j hj ↦ hf j (mem_insert_of_mem hj)),
      Finset.sum_insert hi]

private theorem one_sub_exp_neg_mul_exp_I_ne_zero {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    1 - Complex.exp (-z) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := by
  intro h0
  have hn := congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_one] at hn
  exact (norm_exp_neg_lt_one hz).ne hn

private theorem one_sub_exp_neg_mul_exp_neg_I_ne_zero {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    1 - Complex.exp (-z) * (Complex.exp (Complex.I * (t : ℂ)))⁻¹ ≠ 0 := by
  intro h0
  have hn := congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_mul, norm_inv, Complex.norm_exp_I_mul_ofReal, inv_one, mul_one, norm_one] at hn
  exact (norm_exp_neg_lt_one hz).ne hn

private theorem norm_exp_neg_I_int_mul_real (n : ℤ) (t : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  have h : -Complex.I * (n : ℂ) * (t : ℂ) = (((-(n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem integrable_const_mul_exp_neg_I_zeroTwoPi (C : ℂ) (n : ℤ) :
    Integrable (fun t : ℝ ↦ C * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))
      zeroTwoPiProbMeasure := by
  refine Integrable.of_bound
    (Continuous.aestronglyMeasurable
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))))
    ‖C‖ (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_int_mul_real, mul_one]

private theorem integrable_ratShift_exp_mul_exp_neg_I {z : ℂ} (hz : 0 < z.re) (s : ℝ) (n : ℤ) :
    Integrable
      (fun t : ℝ ↦
        ratShift (Complex.exp (-z)) (Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))) *
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))
      zeroTwoPiProbMeasure := by
  have hlt : ‖Complex.exp (-z)‖ < 1 := norm_exp_neg_lt_one hz
  have hunit : ∀ t : ℝ, ‖Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    have h : (s : ℂ) * Complex.I * (t : ℂ) = (((s * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hne : ∀ t : ℝ, 1 - Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)) ≠ 0 := by
    intro t h0
    have hn := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, hunit t, mul_one, norm_one] at hn
    exact hlt.ne hn
  have hnum : Continuous fun t : ℝ ↦
      Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hden : Continuous fun t : ℝ ↦
      1 - Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)) :=
    continuous_const.sub hnum
  have hrat : Continuous fun t : ℝ ↦
      ratShift (Complex.exp (-z)) (Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))) := by
    have hdiv : Continuous fun t : ℝ ↦
        (Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))) /
          (1 - Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))) :=
      hnum.div hden hne
    simpa only [ratShift_def] using hdiv
  have hcont : Continuous fun t : ℝ ↦
      ratShift (Complex.exp (-z)) (Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) :=
    hrat.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (‖Complex.exp (-z)‖ / (1 - ‖Complex.exp (-z)‖)) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_int_mul_real, mul_one, ratShift_def, norm_div, norm_mul,
    hunit t, mul_one]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hlt) ?_
  have htri := norm_sub_norm_le (1 : ℂ)
    (Complex.exp (-z) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)))
  rw [norm_one, norm_mul, hunit t, mul_one] at htri
  exact htri

private theorem neg_exp_sub_div_eq (z w : ℂ) :
    -Complex.exp (-(w - z)) / (1 - Complex.exp (-(w - z))) =
      -(Complex.exp (-w) / (Complex.exp (-z) - Complex.exp (-w))) := by
  have hmul : Complex.exp (-z) * Complex.exp (-(w - z)) = Complex.exp (-w) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hden : Complex.exp (-z) * (1 - Complex.exp (-(w - z))) =
      Complex.exp (-z) - Complex.exp (-w) := by
    rw [mul_sub, mul_one, hmul]
  rw [neg_div, neg_inj, ← hden, ← hmul, mul_div_mul_left _ _ (Complex.exp_ne_zero (-z))]

private theorem neg_neg_exp_add_div_eq_ratShift (α β : ℂ) :
    -(-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) =
      ratShift (Complex.exp (-α)) (Complex.exp (-β)) := by
  rw [neg_div, neg_neg, ratShift_def, ← Complex.exp_add]
  congr 2 <;> ring

private theorem eval_cueCoeffB {A B : Finset ℂ} {β : ℂ} (hβ : β ∈ B)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    (cueCoeffB A B β).eval J =
      if Sum.inr β ∈ J then
        (-1 : ℂ) ^ (B.filter fun b ↦ Sum.inr b ∈ J).card *
          (∏ α ∈ A.filter (fun a ↦ Sum.inl a ∈ J),
            ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
          (∏ β' ∈ (B.filter (fun b ↦ Sum.inr b ∈ J)).erase β,
            Complex.exp (-β') / (Complex.exp (-β) - Complex.exp (-β')))
      else 0 := by
  classical
  let S := A.image Sum.inl ∪ B.image Sum.inr
  let fA : ℂ → ℂ := fun α ↦ -(-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))))
  let fB : ℂ → ℂ := fun β' ↦
    if β' = β then 0 else -Complex.exp (-(β' - β)) / (1 - Complex.exp (-(β' - β)))
  have hprodB :
      (∏ β' ∈ B.erase β, (1 + (-Complex.exp (-(β' - β)) / (1 - Complex.exp (-(β' - β)))) •
        SubsetAlgebra.single S (Sum.inr β'))) =
      ∏ β' ∈ B, (1 + fB β' • SubsetAlgebra.single S (Sum.inr β')) := by
    rw [← Finset.mul_prod_erase B _ hβ]
    simp only [fB, ↓reduceIte, zero_smul, add_zero, one_mul]
    exact Finset.prod_congr rfl fun β' hβ' ↦ by simp [Finset.ne_of_mem_erase hβ']
  have hprodA :
      (∏ α ∈ A, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
        SubsetAlgebra.single S (Sum.inl α))) =
      ∏ α ∈ A, (1 + fA α • SubsetAlgebra.single S (Sum.inl α)) :=
    Finset.prod_congr rfl fun α _ ↦ by simp only [fA, neg_smul, sub_eq_add_neg]
  have hdef : cueCoeffB A B β =
      -(SubsetAlgebra.single S (Sum.inr β) *
        ((∏ α ∈ A, (1 + fA α • SubsetAlgebra.single S (Sum.inl α))) *
          (∏ β' ∈ B, (1 + fB β' • SubsetAlgebra.single S (Sum.inr β'))))) := by
    rw [cueCoeffB_def, hprodA, hprodB, neg_mul, neg_mul, mul_assoc]
  rw [hdef, SubsetAlgebra.eval_neg,
    eval_single_mul (mem_union_right _ (mem_image_of_mem _ hβ))]
  split_ifs with hmem
  · rw [eval_prod_inl_mul_prod_inr fA fB ((erase_subset _ _).trans hJ)]
    have hfiltA : A.filter (fun a ↦ Sum.inl a ∈ J.erase (Sum.inr β)) =
        A.filter (fun a ↦ Sum.inl a ∈ J) := by ext a; simp [mem_erase]
    have hfiltB : B.filter (fun b ↦ Sum.inr b ∈ J.erase (Sum.inr β)) =
        (B.filter (fun b ↦ Sum.inr b ∈ J)).erase β := by ext b; simp [mem_erase, and_left_comm]
    rw [hfiltA, hfiltB]
    have hAeq : ∏ α ∈ A.filter (fun a ↦ Sum.inl a ∈ J), fA α =
        ∏ α ∈ A.filter (fun a ↦ Sum.inl a ∈ J),
          ratShift (Complex.exp (-α)) (Complex.exp (-β)) :=
      Finset.prod_congr rfl fun α _ ↦ neg_neg_exp_add_div_eq_ratShift α β
    have hBeq : ∏ β' ∈ (B.filter (fun b ↦ Sum.inr b ∈ J)).erase β, fB β' =
        (-1 : ℂ) ^ ((B.filter (fun b ↦ Sum.inr b ∈ J)).erase β).card *
          ∏ β' ∈ (B.filter (fun b ↦ Sum.inr b ∈ J)).erase β,
            Complex.exp (-β') / (Complex.exp (-β) - Complex.exp (-β')) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun β' hβ' ↦ ?_
      simp only [fB, Finset.ne_of_mem_erase hβ', ↓reduceIte, neg_exp_sub_div_eq, neg_one_mul]
    have hmemK : β ∈ B.filter (fun b ↦ Sum.inr b ∈ J) := mem_filter.mpr ⟨hβ, hmem⟩
    have hcard := Finset.card_erase_add_one hmemK
    rw [hAeq, hBeq, ← hcard, pow_succ]
    ring
  · simp

private theorem eval_cueCoeffA {A B : Finset ℂ} {α : ℂ} (hα : α ∈ A)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    (cueCoeffA A B α).eval J =
      if Sum.inl α ∈ J then
        (-1 : ℂ) ^ (A.filter fun a ↦ Sum.inl a ∈ J).card *
          (∏ β ∈ B.filter (fun b ↦ Sum.inr b ∈ J),
            ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
          (∏ α' ∈ (A.filter (fun a ↦ Sum.inl a ∈ J)).erase α,
            Complex.exp (-α') / (Complex.exp (-α) - Complex.exp (-α')))
      else 0 := by
  classical
  let S := A.image Sum.inl ∪ B.image Sum.inr
  let fB : ℂ → ℂ := fun β ↦ -(-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))))
  let fA : ℂ → ℂ := fun α' ↦
    if α' = α then 0 else -Complex.exp (-(α' - α)) / (1 - Complex.exp (-(α' - α)))
  have hprodA :
      (∏ α' ∈ A.erase α, (1 + (-Complex.exp (-(α' - α)) / (1 - Complex.exp (-(α' - α)))) •
        SubsetAlgebra.single S (Sum.inl α'))) =
      ∏ α' ∈ A, (1 + fA α' • SubsetAlgebra.single S (Sum.inl α')) := by
    rw [← Finset.mul_prod_erase A _ hα]
    simp only [fA, ↓reduceIte, zero_smul, add_zero, one_mul]
    exact Finset.prod_congr rfl fun α' hα' ↦ by simp [Finset.ne_of_mem_erase hα']
  have hprodB :
      (∏ β ∈ B, (1 - (-Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β)))) •
        SubsetAlgebra.single S (Sum.inr β))) =
      ∏ β ∈ B, (1 + fB β • SubsetAlgebra.single S (Sum.inr β)) :=
    Finset.prod_congr rfl fun β _ ↦ by simp only [fB, neg_smul, sub_eq_add_neg]
  have hdef : cueCoeffA A B α =
      -(SubsetAlgebra.single S (Sum.inl α) *
        ((∏ α' ∈ A, (1 + fA α' • SubsetAlgebra.single S (Sum.inl α'))) *
          (∏ β ∈ B, (1 + fB β • SubsetAlgebra.single S (Sum.inr β))))) := by
    rw [cueCoeffA_def, hprodA, hprodB]; ring
  rw [hdef, SubsetAlgebra.eval_neg,
    eval_single_mul (mem_union_left _ (mem_image_of_mem _ hα))]
  split_ifs with hmem
  · rw [eval_prod_inl_mul_prod_inr fA fB ((erase_subset _ _).trans hJ)]
    have hfiltB : B.filter (fun b ↦ Sum.inr b ∈ J.erase (Sum.inl α)) =
        B.filter (fun b ↦ Sum.inr b ∈ J) := by ext b; simp [mem_erase]
    have hfiltA : A.filter (fun a ↦ Sum.inl a ∈ J.erase (Sum.inl α)) =
        (A.filter (fun a ↦ Sum.inl a ∈ J)).erase α := by ext a; simp [mem_erase, and_left_comm]
    rw [hfiltA, hfiltB]
    have hBeq : ∏ β ∈ B.filter (fun b ↦ Sum.inr b ∈ J), fB β =
        ∏ β ∈ B.filter (fun b ↦ Sum.inr b ∈ J),
          ratShift (Complex.exp (-α)) (Complex.exp (-β)) :=
      Finset.prod_congr rfl fun β _ ↦ neg_neg_exp_add_div_eq_ratShift α β
    have hAeq : ∏ α' ∈ (A.filter (fun a ↦ Sum.inl a ∈ J)).erase α, fA α' =
        (-1 : ℂ) ^ ((A.filter (fun a ↦ Sum.inl a ∈ J)).erase α).card *
          ∏ α' ∈ (A.filter (fun a ↦ Sum.inl a ∈ J)).erase α,
            Complex.exp (-α') / (Complex.exp (-α) - Complex.exp (-α')) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α' hα' ↦ ?_
      simp only [fA, Finset.ne_of_mem_erase hα', ↓reduceIte, neg_exp_sub_div_eq, neg_one_mul]
    have hmemI : α ∈ A.filter (fun a ↦ Sum.inl a ∈ J) := mem_filter.mpr ⟨hα, hmem⟩
    have hcard := Finset.card_erase_add_one hmemI
    rw [hAeq, hBeq, ← hcard, pow_succ]
    ring
  · simp

private theorem integral_prod_ratShift_exp_zeroTwoPi {I K : Finset ℂ}
    (hI : ∀ α ∈ I, 0 < α.re) (hK : ∀ β ∈ K, 0 < β.re)
    (hI_exp : ∀ α₁ ∈ I, ∀ α₂ ∈ I, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hK_exp : ∀ β₁ ∈ K, ∀ β₂ ∈ K, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂))
    {n : ℤ} (hn : n ≠ 0) :
    ∫ t : ℝ,
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
          (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
      (if n < 0 then ∑ α ∈ I,
        ((∏ β ∈ K, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
          (∏ α' ∈ I.erase α, Complex.exp (-α') / (Complex.exp (-α) - Complex.exp (-α')))) *
        Complex.exp (-α) ^ (-n).toNat else 0) +
      (if 0 < n then ∑ β ∈ K,
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
          (∏ β' ∈ K.erase β, Complex.exp (-β') / (Complex.exp (-β) - Complex.exp (-β')))) *
        Complex.exp (-β) ^ n.toNat else 0) := by
  classical
  obtain ⟨C, hC⟩ := prod_ratShift_inv_mul_prod_ratShift I K hI_exp hK_exp
    (fun α hα β hβ ↦ one_sub_exp_neg_add_ne_zero (hI α hα) (hK β hβ))
  let cI : ℂ → ℂ := fun α ↦
    (∏ β ∈ K, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
      (∏ α' ∈ I.erase α, Complex.exp (-α') / (Complex.exp (-α) - Complex.exp (-α')))
  let cK : ℂ → ℂ := fun β ↦
    (∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
      (∏ β' ∈ K.erase β, Complex.exp (-β') / (Complex.exp (-β) - Complex.exp (-β')))
  have hpt : ∀ t : ℝ,
      ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
        (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) *
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        C * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) +
          (∑ α ∈ I, cI α * (ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ))) *
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))) +
          (∑ β ∈ K, cK β * (ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))) *
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))) := fun t ↦ by
    have hinv : (Complex.exp (Complex.I * (t : ℂ)))⁻¹ = Complex.exp (-Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have h1 := hC (w := Complex.exp (Complex.I * (t : ℂ))) (Complex.exp_ne_zero _)
      (fun α hα ↦ one_sub_exp_neg_mul_exp_neg_I_ne_zero (hI α hα) t)
      (fun β hβ ↦ one_sub_exp_neg_mul_exp_I_ne_zero (hK β hβ) t)
    rw [hinv] at h1
    rw [h1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
    · exact Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hpt]
  have hintC := integrable_const_mul_exp_neg_I_zeroTwoPi C n
  have hintI : ∀ α ∈ I, Integrable (fun t : ℝ ↦
      cI α * (ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))) zeroTwoPiProbMeasure := fun α hα ↦ by
    have h := integrable_ratShift_exp_mul_exp_neg_I (hI α hα) (-1) n
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using h.const_mul (cI α)
  have hintK : ∀ β ∈ K, Integrable (fun t : ℝ ↦
      cK β * (ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))) zeroTwoPiProbMeasure := fun β hβ ↦ by
    have h := integrable_ratShift_exp_mul_exp_neg_I (hK β hβ) 1 n
    simpa only [Complex.ofReal_one, one_mul] using h.const_mul (cK β)
  have hintCI : Integrable (fun t : ℝ ↦
      C * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) +
        ∑ α ∈ I, cI α * (ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ))) *
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))) zeroTwoPiProbMeasure :=
    hintC.add (integrable_sum_finset I hintI)
  rw [integral_add hintCI (integrable_sum_finset K hintK),
    integral_add hintC (integrable_sum_finset I hintI),
    integral_sum_finset I hintI, integral_sum_finset K hintK]
  have hC0 : ∫ t : ℝ, C * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure =
    0 := by
    rw [integral_const_mul]
    have hexp : (fun t : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) :=
      funext fun t ↦ by congr 1; push_cast; ring
    rw [hexp, integral_exp_I_mul_zeroTwoPi, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [hC0, zero_add]
  congr 1
  · split_ifs with hlt
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [integral_const_mul,
        integral_ratShift_exp_neg_I_mul_zeroTwoPi (norm_exp_neg_lt_one (hI α hα)),
        ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
    · exact Finset.sum_eq_zero fun α hα ↦ by
        rw [integral_const_mul,
          integral_ratShift_exp_neg_I_mul_zeroTwoPi (norm_exp_neg_lt_one (hI α hα)),
          ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim), mul_zero]
  · split_ifs with hgt
    · refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [integral_const_mul,
        integral_ratShift_exp_I_mul_zeroTwoPi (norm_exp_neg_lt_one (hK β hβ)),
        ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim)]
    · exact Finset.sum_eq_zero fun β hβ ↦ by
        rw [integral_const_mul,
          integral_ratShift_exp_I_mul_zeroTwoPi (norm_exp_neg_lt_one (hK β hβ)),
          ite_eq_right_iff.mpr (fun h ↦ (hgt h).elim), mul_zero]

/-- Positive Fourier modes of `cueSymB A B` decompose into a finite rank sum over `β ∈ B`
with coefficients `cueCoeffB A B β`. -/
theorem subsetFourierCoeff_cueSymB_of_pos {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂))
    {n : ℤ} (hn : 0 < n) :
    subsetFourierCoeff _ (cueSymB A B) n =
      ∑ β ∈ B, (Complex.exp (-β) ^ n.toNat) • cueCoeffB A B β := by
  classical
  refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
  rw [eval_subsetFourierCoeff _ _ hJ, SubsetAlgebra.eval_sum]
  let I := A.filter fun α ↦ Sum.inl α ∈ J
  let K := B.filter fun β ↦ Sum.inr β ∈ J
  have hI : ∀ α ∈ I, 0 < α.re := fun α hα ↦ hA α (mem_filter.mp hα).1
  have hK : ∀ β ∈ K, 0 < β.re := fun β hβ ↦ hB β (mem_filter.mp hβ).1
  have hI_exp : ∀ α₁ ∈ I, ∀ α₂ ∈ I, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂) :=
    fun α₁ h₁ α₂ h₂ ↦ hA_exp α₁ (mem_filter.mp h₁).1 α₂ (mem_filter.mp h₂).1
  have hK_exp : ∀ β₁ ∈ K, ∀ β₂ ∈ K, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂) :=
    fun β₁ h₁ β₂ h₂ ↦ hB_exp β₁ (mem_filter.mp h₁).1 β₂ (mem_filter.mp h₂).1
  have heval_t : ∀ t : ℝ, (cueSymB A B t).eval J =
      (-1 : ℂ) ^ K.card *
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
          (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) := fun t ↦ by
    have hrewrite : cueSymB A B t =
        (∏ α ∈ A, (1 + cueShiftFun (Sum.inl α) t •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))) *
        (∏ β ∈ B, (1 + (-cueShiftFun (Sum.inr β) t) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))) := by
      rw [cueSymB_def, cueSymMinus_def, cueSymPlusInv_def]
      congr 1; exact Finset.prod_congr rfl fun β _ ↦ by simp [sub_eq_add_neg]
    rw [hrewrite, eval_prod_inl_mul_prod_inr _ _ hJ]
    have hKprod : ∏ β ∈ K, (-cueShiftFun (Sum.inr β) t) =
        (-1 : ℂ) ^ K.card *
          ∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun β _ ↦ by simp [cueShiftFun_inr, ratShift_def]
    have hIprod : ∏ α ∈ I, cueShiftFun (Sum.inl α) t =
        ∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ))) :=
      Finset.prod_congr rfl fun α _ ↦ by simp [cueShiftFun_inl, ratShift_def]
    rw [hIprod, hKprod]; ring
  have hpull :
      ∫ t : ℝ, (cueSymB A B t).eval J * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        ∂zeroTwoPiProbMeasure =
      (-1 : ℂ) ^ K.card * ∫ t : ℝ,
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
          (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [heval_t t,
      mul_assoc])
  rw [hpull, integral_prod_ratShift_exp_zeroTwoPi hI hK hI_exp hK_exp (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h hn).elim),
    zero_add, Finset.mul_sum]
  symm
  calc ∑ β ∈ B, ((Complex.exp (-β) ^ n.toNat) • cueCoeffB A B β).eval J
      = ∑ β ∈ B, if Sum.inr β ∈ J then
          (-1 : ℂ) ^ K.card *
            (((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
              (∏ β' ∈ K.erase β,
                Complex.exp (-β') / (Complex.exp (-β) - Complex.exp (-β')))) *
              Complex.exp (-β) ^ n.toNat) else 0 :=
        Finset.sum_congr rfl fun β hβ ↦ by
          rw [SubsetAlgebra.eval_smul, eval_cueCoeffB hβ hJ]; split_ifs <;> ring
    _ = _ := by rw [Finset.sum_filter]

/-- Negative Fourier modes of `cueSymBInv A B` decompose into a finite rank sum over `α ∈ A`
with coefficients `cueCoeffA A B α`. -/
theorem subsetFourierCoeff_cueSymBInv_of_neg {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂))
    {n : ℤ} (hn : n < 0) :
    subsetFourierCoeff _ (cueSymBInv A B) n =
      ∑ α ∈ A, (Complex.exp (-α) ^ (-n).toNat) • cueCoeffA A B α := by
  classical
  refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
  rw [eval_subsetFourierCoeff _ _ hJ, SubsetAlgebra.eval_sum]
  let I := A.filter fun α ↦ Sum.inl α ∈ J
  let K := B.filter fun β ↦ Sum.inr β ∈ J
  have hI : ∀ α ∈ I, 0 < α.re := fun α hα ↦ hA α (mem_filter.mp hα).1
  have hK : ∀ β ∈ K, 0 < β.re := fun β hβ ↦ hB β (mem_filter.mp hβ).1
  have hI_exp : ∀ α₁ ∈ I, ∀ α₂ ∈ I, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂) :=
    fun α₁ h₁ α₂ h₂ ↦ hA_exp α₁ (mem_filter.mp h₁).1 α₂ (mem_filter.mp h₂).1
  have hK_exp : ∀ β₁ ∈ K, ∀ β₂ ∈ K, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂) :=
    fun β₁ h₁ β₂ h₂ ↦ hB_exp β₁ (mem_filter.mp h₁).1 β₂ (mem_filter.mp h₂).1
  have heval_t : ∀ t : ℝ, (cueSymBInv A B t).eval J =
      (-1 : ℂ) ^ I.card *
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
          (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) := fun t ↦ by
    have hrewrite : cueSymBInv A B t =
        (∏ α ∈ A, (1 + (-cueShiftFun (Sum.inl α) t) •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α))) *
        (∏ β ∈ B, (1 + cueShiftFun (Sum.inr β) t •
          SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))) := by
      rw [cueSymBInv_def, cueSymMinusInv_def, cueSymPlus_def]
      congr 1; exact Finset.prod_congr rfl fun α _ ↦ by simp [sub_eq_add_neg]
    rw [hrewrite, eval_prod_inl_mul_prod_inr _ _ hJ]
    have hIprod : ∏ α ∈ I, (-cueShiftFun (Sum.inl α) t) =
        (-1 : ℂ) ^ I.card *
          ∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ))) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ ↦ by simp [cueShiftFun_inl, ratShift_def]
    have hKprod : ∏ β ∈ K, cueShiftFun (Sum.inr β) t =
        ∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))) :=
      Finset.prod_congr rfl fun β _ ↦ by simp [cueShiftFun_inr, ratShift_def]
    rw [hIprod, hKprod]; ring
  have hpull :
      ∫ t : ℝ, (cueSymBInv A B t).eval J * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        ∂zeroTwoPiProbMeasure =
      (-1 : ℂ) ^ I.card * ∫ t : ℝ,
        ((∏ α ∈ I, ratShift (Complex.exp (-α)) (Complex.exp (-Complex.I * (t : ℂ)))) *
          (∏ β ∈ K, ratShift (Complex.exp (-β)) (Complex.exp (Complex.I * (t : ℂ))))) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) ∂zeroTwoPiProbMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [heval_t t,
      mul_assoc])
  rw [hpull, integral_prod_ratShift_exp_zeroTwoPi hI hK hI_exp hK_exp (by omega),
    ite_eq_left_iff.mpr (fun h ↦ (h hn).elim), ite_eq_right_iff.mpr (fun h ↦ by omega),
    add_zero, Finset.mul_sum]
  symm
  calc ∑ α ∈ A, ((Complex.exp (-α) ^ (-n).toNat) • cueCoeffA A B α).eval J
      = ∑ α ∈ A, if Sum.inl α ∈ J then
          (-1 : ℂ) ^ I.card *
            (((∏ β ∈ K, ratShift (Complex.exp (-α)) (Complex.exp (-β))) *
              (∏ α' ∈ I.erase α,
                Complex.exp (-α') / (Complex.exp (-α) - Complex.exp (-α')))) *
              Complex.exp (-α) ^ (-n).toNat) else 0 :=
        Finset.sum_congr rfl fun α hα ↦ by
          rw [SubsetAlgebra.eval_smul, eval_cueCoeffA hα hJ]; split_ifs <;> ring
    _ = _ := by rw [Finset.sum_filter]

end HankelModes

/-! ### Part 3: Strong Szegő Limit for `cueSym A B` -/

section SzegoLimit

private theorem eval_cueSzegoLog_pair {A B : Finset ℂ} {α β : ℂ} (hα : α ∈ A) (hβ : β ∈ B) :
    (cueSzegoLog A B).eval {Sum.inl α, Sum.inr β} =
      Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2 := by
  classical
  rw [cueSzegoLog_def, SubsetAlgebra.eval_sum, Finset.sum_eq_single α]
  · rw [SubsetAlgebra.eval_sum, Finset.sum_eq_single β]
    · rw [SubsetAlgebra.eval_smul,
        eval_single_mul (mem_union_left _ (mem_image_of_mem _ hα)),
        ite_eq_left_iff.mpr (fun h ↦ (h (mem_insert_self _ _)).elim),
        SubsetAlgebra.eval_single_of_mem (mem_union_right _ (mem_image_of_mem _ hβ)),
        erase_insert (by simp), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
    · intro β' hβ' hne
      rw [SubsetAlgebra.eval_smul,
        eval_single_mul (mem_union_left _ (mem_image_of_mem _ hα)),
        ite_eq_left_iff.mpr (fun h ↦ (h (mem_insert_self _ _)).elim),
        SubsetAlgebra.eval_single_of_mem (mem_union_right _ (mem_image_of_mem _ hβ')),
        erase_insert (by simp), ite_eq_right_iff.mpr, mul_zero]
      intro hEq
      have hmem : Sum.inr β ∈ ({Sum.inr β'} : Finset (ℂ ⊕ ℂ)) := hEq ▸ mem_singleton_self _
      exact (hne (Sum.inr.inj (mem_singleton.mp hmem)).symm).elim
    · exact fun h ↦ (h hβ).elim
  · intro α' hα' hne
    rw [SubsetAlgebra.eval_sum]
    refine Finset.sum_eq_zero fun β' _ ↦ ?_
    rw [SubsetAlgebra.eval_smul,
      eval_single_mul (mem_union_left _ (mem_image_of_mem _ hα')),
      ite_eq_right_iff.mpr, mul_zero]
    intro hmem
    rcases mem_insert.mp hmem with h1 | h2
    · exact (hne (Sum.inl.inj h1)).elim
    · exact (Sum.inl_ne_inr (mem_singleton.mp h2)).elim
  · exact fun h ↦ (h hα).elim

private theorem eval_cueSzegoLog_eq_zero_of_ne_pair {A B : Finset ℂ} {W : Finset (ℂ ⊕ ℂ)}
    (hW : ∀ α ∈ A, ∀ β ∈ B, W ≠ {Sum.inl α, Sum.inr β}) :
    (cueSzegoLog A B).eval W = 0 := by
  classical
  rw [cueSzegoLog_def, SubsetAlgebra.eval_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [SubsetAlgebra.eval_sum]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [SubsetAlgebra.eval_smul,
    eval_single_mul (mem_union_left _ (mem_image_of_mem _ hα))]
  split_ifs with hmem
  · rw [SubsetAlgebra.eval_single_of_mem (mem_union_right _ (mem_image_of_mem _ hβ)),
      ite_eq_right_iff.mpr, mul_zero]
    intro herase
    exact (hW α hα β hβ (by rw [← insert_erase hmem, herase])).elim
  · rw [mul_zero]

private def finpartitionEquivOfEquiv {α : Type*} [DecidableEq α] {ℓ : ℕ}
    {W : Finset α} (e : Fin ℓ ≃ W) :
    Finpartition (Finset.univ : Finset (Fin ℓ)) ≃ Finpartition W := by
  let g : Fin ℓ → α := fun i ↦ (e i).1
  have hg_inj : Function.Injective g := fun i j h ↦ e.injective (Subtype.ext h)
  refine
    { toFun := fun P ↦
        { parts := P.parts.image (fun B ↦ B.image g)
          supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
            rcases mem_image.mp (Finset.mem_coe.mp hs) with ⟨A, hA, rfl⟩
            rcases mem_image.mp (Finset.mem_coe.mp ht) with ⟨B, hB, rfl⟩
            have hdisj : Disjoint A B := P.supIndep.pairwiseDisjoint hA hB fun h ↦ hst (by rw [h])
            change Disjoint (A.image g) (B.image g)
            rw [Finset.disjoint_iff_ne] at hdisj ⊢
            intro x hx y hy heq
            rcases mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases mem_image.mp hy with ⟨b, hb, rfl⟩
            exact hdisj a ha b hb (hg_inj heq)
          bot_notMem := fun h ↦ by
            rcases mem_image.mp h with ⟨B, hB, hBeq⟩
            exact P.bot_notMem (by
              have hBe : B = ⊥ := by
                ext i; simp only [bot_eq_empty, notMem_empty, iff_false]
                intro hi
                have : g i ∈ (⊥ : Finset α) := hBeq ▸ mem_image_of_mem g hi
                simp at this
              rwa [← hBe])
          sup_parts := by
            ext x
            rw [Finset.mem_sup]
            constructor
            · rintro ⟨C, hC, hxC⟩
              rcases mem_image.mp hC with ⟨B, _, rfl⟩
              rcases mem_image.mp hxC with ⟨i, _, rfl⟩
              exact (e i).2
            · intro hx
              have hi : e.symm ⟨x, hx⟩ ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ _
              rcases Finset.mem_sup.mp hi with ⟨B, hB, hiB⟩
              exact ⟨B.image g, mem_image_of_mem _ hB, mem_image.mpr ⟨_, hiB, by simp [g]⟩⟩ }
      invFun := fun Q ↦
        { parts := Q.parts.image (fun C ↦ Finset.univ.filter fun i ↦ g i ∈ C)
          supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
            rcases mem_image.mp (Finset.mem_coe.mp hs) with ⟨A, hA, rfl⟩
            rcases mem_image.mp (Finset.mem_coe.mp ht) with ⟨B, hB, rfl⟩
            have hdisj : Disjoint A B := Q.supIndep.pairwiseDisjoint hA hB fun h ↦ hst (by rw [h])
            change Disjoint (Finset.univ.filter fun i ↦ g i ∈ A)
              (Finset.univ.filter fun i ↦ g i ∈ B)
            rw [Finset.disjoint_iff_ne] at hdisj ⊢
            intro i hi j hj hij
            subst hij
            exact hdisj (g i) (mem_filter.mp hi).2 (g i) (mem_filter.mp hj).2 rfl
          bot_notMem := fun h ↦ by
            rcases mem_image.mp h with ⟨C, hC, hCeq⟩
            apply Q.bot_notMem
            have hCemp : C = ⊥ := by
              ext x; simp only [bot_eq_empty, notMem_empty, iff_false]
              intro hxC
              have hi : e.symm ⟨x, Q.le hC hxC⟩ ∈ Finset.univ.filter (fun i ↦ g i ∈ C) := by
                simp [g, hxC]
              rw [hCeq] at hi; simp at hi
            rwa [← hCemp]
          sup_parts := by
            ext i
            rw [Finset.mem_sup]
            refine ⟨fun _ ↦ mem_univ i, fun _ ↦ ?_⟩
            have hgi : g i ∈ Q.parts.sup id := by rw [Q.sup_parts]; exact (e i).2
            rcases Finset.mem_sup.mp hgi with ⟨C, hC, hgiC⟩
            refine ⟨Finset.univ.filter (fun j ↦ g j ∈ C), mem_image_of_mem _ hC, ?_⟩
            simp only [id_eq, mem_filter, mem_univ, true_and]
            exact hgiC }
      left_inv := fun P ↦ by
        ext B; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
          have hEq : Finset.univ.filter (fun i ↦ g i ∈ A.image g) = A := by
            ext i; simp [hg_inj.eq_iff]
          rwa [hEq]
        · intro hB; exact ⟨B.image g, ⟨B, hB, rfl⟩, by ext i; simp [hg_inj.eq_iff]⟩
      right_inv := fun Q ↦ by
        ext C; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
          have hEq : (Finset.univ.filter (fun i ↦ g i ∈ D)).image g = D := by
            ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨_, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ⟨e.symm ⟨x, Q.le hD hx⟩, by simp [g, hx],
              by simp [g]⟩⟩
          rwa [hEq]
        · intro hC
          refine ⟨Finset.univ.filter (fun i ↦ g i ∈ C), ⟨C, hC, rfl⟩, ?_⟩
          ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ⟨e.symm ⟨x, Q.le hC hx⟩, by simp [g, hx],
            by simp [g]⟩⟩ }

private theorem jointCumulantℂ_equiv {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {ℓ : ℕ} {W : Finset α} (e : Fin ℓ ≃ W) (f : α → Ω → ℂ) (μ : Measure Ω) :
    jointCumulantℂ W f μ =
      jointCumulantℂ (Finset.univ : Finset (Fin ℓ)) (fun i ω ↦ f (e i).1 ω) μ := by
  classical
  let g : Fin ℓ → α := fun i ↦ (e i).1
  have hg_inj : Function.Injective g := fun i j h ↦ e.injective (Subtype.ext h)
  rw [jointCumulantℂ_def, jointCumulantℂ_def, setCumulantℂ_def, setCumulantℂ_def]
  symm
  refine Fintype.sum_equiv (finpartitionEquivOfEquiv e) _ _ fun P ↦ ?_
  have himg_inj : Set.InjOn (fun B : Finset (Fin ℓ) ↦ B.image g) (P.parts : Set (Finset (Fin ℓ))) :=
    fun B₁ _ B₂ _ h ↦ by
      ext i
      simpa [hg_inj.eq_iff] using congrArg (fun s ↦ g i ∈ s) h
  rw [show ((finpartitionEquivOfEquiv e P).parts).card = P.parts.card from
    Finset.card_image_of_injOn himg_inj]
  congr 1
  change (∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, f (g i) ω ∂μ) =
    ∏ C ∈ P.parts.image (fun B ↦ B.image g), ∫ ω, ∏ x ∈ C, f x ω ∂μ
  rw [Finset.prod_image himg_inj]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  congr 1; funext ω
  exact (Finset.prod_image (f := fun x ↦ f x ω) (fun a _ b _ h ↦ hg_inj h)).symm

private theorem summable_natAbs_mul_cueShiftFourierCoeff {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {x : ℂ ⊕ ℂ} (hx : x ∈ A.image Sum.inl ∪ B.image Sum.inr) :
    Summable fun k : ℤ ↦ ((k.natAbs : ℕ) : ℂ) * cueShiftFourierCoeff x k := by
  rw [summable_int_iff_summable_nat_and_neg]
  rcases mem_union.mp hx with h | h
  · rcases mem_image.mp h with ⟨α, hα, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (summable_zero : Summable fun _ : ℕ ↦ (0 : ℂ)).congr fun n ↦ ?_
      simp [cueShiftFourierCoeff_inl, not_lt.mpr (Nat.cast_nonneg n)]
    · have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_exp_neg_lt_one (hA α hα))).summable
      refine hs.congr fun n ↦ ?_
      cases n with
      | zero => simp
      | succ m =>
        have hlt : -((m + 1 : ℕ) : ℤ) < 0 := by omega
        rw [cueShiftFourierCoeff_inl, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
          neg_neg, Int.toNat_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  · rcases mem_image.mp h with ⟨β, hβ, rfl⟩
    refine ⟨?_, ?_⟩
    · have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_exp_neg_lt_one (hB β hβ))).summable
      refine hs.congr fun n ↦ ?_
      cases n with
      | zero => simp
      | succ m =>
        have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
        rw [cueShiftFourierCoeff_inr, ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim),
          Int.toNat_natCast, Int.natAbs_natCast]
    · refine (summable_zero : Summable fun _ : ℕ ↦ (0 : ℂ)).congr fun n ↦ ?_
      simp [cueShiftFourierCoeff_inr]

private theorem tsum_succ_mul_pow_eq {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) = z / (1 - z) ^ 2 := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hz
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  congr 1; funext m; ring

private theorem tendsto_cumulant_cueShiftFun_pair {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Filter.Tendsto
      (fun M : ℕ ↦
        jointCumulantℂ ({Sum.inl α, Sum.inr β} : Finset (ℂ ⊕ ℂ))
          (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j)) (TauCeti.unitaryWeylMeasure M))
      Filter.atTop (nhds (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2)) := by
  classical
  let W : Finset (ℂ ⊕ ℂ) := {Sum.inl α, Sum.inr β}
  let e : Fin 2 ≃ W :=
    { toFun := fun i ↦ if i = 0 then ⟨Sum.inl α, by simp [W]⟩ else ⟨Sum.inr β, by simp [W]⟩
      invFun := fun x ↦ if x.1 = Sum.inl α then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [W, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp }
  let z : ℂ := Complex.exp (-(α + β))
  have hz : ‖z‖ < 1 := norm_exp_neg_add_lt_one hα hβ
  have hrew : ∀ M : ℕ,
      jointCumulantℂ ({Sum.inl α, Sum.inr β} : Finset (ℂ ⊕ ℂ))
        (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j)) (TauCeti.unitaryWeylMeasure M) =
      ∑' m : ℕ, z ^ (m + 1) * ((min (m + 1) M : ℕ) : ℂ) := fun M ↦ by
    change jointCumulantℂ W _ _ = _
    rw [jointCumulantℂ_equiv e]
    let F : Fin 2 → ℝ → ℂ := fun i ↦ cueShiftFun (e i).1
    let c : Fin 2 → ℤ → ℂ := fun i ↦ cueShiftFourierCoeff (e i).1
    have hF_abs : ∀ i : Fin 2, ScalarAbsFourier (F i) (c i) := fun i ↦ by
      fin_cases i
      · exact scalarAbsFourier_cueShiftFun_inl hα
      · exact scalarAbsFourier_cueShiftFun_inr hβ
    rw [jointCumulantℂ_sum_eq_tsum_fourier M
      (fun i ↦ (hF_abs i).summable) (fun i ↦ (hF_abs i).hasSum)]
    let eqZ : ℤ ≃ {k : Fin 2 → ℤ // ∑ i : Fin 2, k i = 0} :=
      { toFun := fun n ↦ ⟨fun i ↦ if i = 0 then -n else n, by simp [Fin.sum_univ_two]⟩
        invFun := fun k ↦ k.1 1
        left_inv := fun n ↦ by simp
        right_inv := fun ⟨k, hk⟩ ↦ by
          ext i; simp only [Fin.sum_univ_two] at hk
          fin_cases i
          · dsimp; omega
          · rfl }
    rw [← eqZ.tsum_eq]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hterm : ∀ n : ℤ,
        (∏ i : Fin 2, c i ((eqZ n).1 i)) *
          jointCumulantℂ (Finset.univ : Finset (Fin 2))
            (fun i θ ↦ unitaryPowerSum M ((eqZ n).1 i) θ) (TauCeti.unitaryWeylMeasure M) =
        if 0 < n then z ^ n.toNat * ((min n.natAbs M : ℕ) : ℂ) else 0 := fun n ↦ by
      have hcum : jointCumulantℂ (Finset.univ : Finset (Fin 2))
            (fun i θ ↦ unitaryPowerSum M ((eqZ n).1 i) θ) (TauCeti.unitaryWeylMeasure M) =
          ((min n.natAbs M : ℕ) : ℂ) := by
        have hpair := jointCumulantℂ_unitaryPowerSum_pair M (-n)
        simp only [Int.natAbs_neg] at hpair
        convert hpair using 2
        funext i θ; fin_cases i <;> simp [eqZ]
      rw [hcum, Fin.prod_univ_two]
      simp only [c, e, eqZ, Equiv.coe_fn_mk, ↓reduceIte, h10,
        cueShiftFourierCoeff_inl, cueShiftFourierCoeff_inr, Left.neg_neg_iff, neg_neg]
      split_ifs with hn
      · rw [← mul_pow, show Complex.exp (-α) * Complex.exp (-β) = z by
          simp only [z, ← Complex.exp_add]; congr 1; ring]
      · simp
    simp_rw [hterm]
    let fZ : ℤ → ℂ := fun n ↦ if 0 < n then z ^ n.toNat * ((min n.natAbs M : ℕ) : ℂ) else 0
    have htsum_nat : ∑' n : ℤ, fZ n = ∑' n : ℕ, fZ (n : ℤ) := by
      have hsupp : Function.support fZ ⊆ Set.range (fun n : ℕ ↦ (n : ℤ)) := fun n hn ↦ by
        simp only [Function.mem_support, ne_eq, fZ] at hn
        have hpos : 0 < n := by by_contra h; simp [h] at hn
        exact ⟨n.toNat, Int.toNat_of_nonneg hpos.le⟩
      rw [← tsum_subtype_eq_of_support_subset hsupp,
        ← (Equiv.ofInjective (fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective).tsum_eq]
      rfl
    have hsummN : Summable fun n : ℕ ↦ fZ (n : ℤ) := by
      have hmaj := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖z‖)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hz)).summable
      refine Summable.of_norm_bounded hmaj fun n ↦ ?_
      cases n with
      | zero => simp [fZ]
      | succ m =>
        simp only [fZ, Nat.cast_pos, Nat.succ_pos, ↓reduceIte, Int.toNat_natCast,
          Int.natAbs_natCast, norm_mul, norm_pow, Complex.norm_natCast]
        calc ‖z‖ ^ (m + 1) * ((min (m + 1) M : ℕ) : ℝ)
            ≤ ‖z‖ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_left _ _))
                (pow_nonneg (norm_nonneg z) _)
          _ = ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ (m + 1) := mul_comm _ _
    rw [htsum_nat, hsummN.tsum_eq_zero_add]
    simp only [fZ, Nat.cast_zero, lt_self_iff_false, ↓reduceIte, zero_add]
    congr 1; funext m
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.cast_pos.mpr (Nat.succ_pos m))).elim),
      Int.toNat_natCast, Int.natAbs_natCast]
  simp_rw [hrew]
  rw [← tsum_succ_mul_pow_eq hz]
  have hbound : Summable fun m : ℕ ↦ ‖z‖ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖z‖)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hz)).summable
    exact (hs.comp_injective Nat.succ_injective).congr fun m ↦ by simp [mul_comm]
  refine tendsto_tsum_of_dominated_convergence hbound (fun m ↦ ?_)
    (Filter.Eventually.of_forall fun M m ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with M hM
    simp [Nat.min_eq_left hM]
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_left _ _))
      (pow_nonneg (norm_nonneg z) _)

private theorem tendsto_cumulant_cueShiftFun_ge_three {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {W : Finset (ℂ ⊕ ℂ)} (hW : W ⊆ A.image Sum.inl ∪ B.image Sum.inr) (hcard : 3 ≤ W.card) :
    Filter.Tendsto
      (fun M : ℕ ↦
        jointCumulantℂ W (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j))
          (TauCeti.unitaryWeylMeasure M))
      Filter.atTop (nhds 0) := by
  classical
  let ℓ := W.card
  let e : Fin ℓ ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let F : Fin ℓ → ℝ → ℂ := fun i ↦ cueShiftFun (e i).1
  let c : Fin ℓ → ℤ → ℂ := fun i ↦ cueShiftFourierCoeff (e i).1
  have hF_abs : ∀ i : Fin ℓ, ScalarAbsFourier (F i) (c i) := fun i ↦ by
    rcases mem_union.mp (hW (e i).2) with h | h
    · rcases mem_image.mp h with ⟨α, hα, heq⟩
      simpa only [F, c, ← heq] using scalarAbsFourier_cueShiftFun_inl (hA α hα)
    · rcases mem_image.mp h with ⟨β, hβ, heq⟩
      simpa only [F, c, ← heq] using scalarAbsFourier_cueShiftFun_inr (hB β hβ)
  have hrew : ∀ M : ℕ,
      jointCumulantℂ W (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j))
        (TauCeti.unitaryWeylMeasure M) =
      ∑' k : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0},
        (∏ i : Fin ℓ, c i (k.1 i)) *
          jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
            (fun i θ ↦ unitaryPowerSum M (k.1 i) θ) (TauCeti.unitaryWeylMeasure M) := fun M ↦ by
    rw [jointCumulantℂ_equiv e]
    exact jointCumulantℂ_sum_eq_tsum_fourier M
      (fun i ↦ (hF_abs i).summable) (fun i ↦ (hF_abs i).hasSum)
  simp_rw [hrew]
  obtain ⟨C, hC_pos, hC⟩ := jointCumulantℂ_unitaryPowerSum_norm_le (ℓ := ℓ) (by omega)
  let bound : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0} → ℝ := fun k ↦
    C * ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ) * ∏ i : Fin ℓ, ‖c i (k.1 i)‖
  have hbound : Summable bound := by
    refine Summable.mul_left C (summable_sum fun j _ ↦ ?_)
    let cj : Fin ℓ → ℤ → ℂ := fun i n ↦
      if i = j then ((n.natAbs : ℕ) : ℂ) * c i n else c i n
    have hcj : ∀ i : Fin ℓ, Summable (cj i) := fun i ↦ by
      by_cases hij : i = j
      · subst hij
        simpa only [cj, ↓reduceIte] using
          summable_natAbs_mul_cueShiftFourierCoeff hA hB (hW (e i).2)
      · simpa only [cj, hij, ↓reduceIte] using (hF_abs i).summable
    refine (summable_zeroSum_majorant_of_fourier hcj).congr fun k ↦ ?_
    calc ∏ i : Fin ℓ, ‖cj i (k.1 i)‖
        = ∏ i : Fin ℓ, ((if i = j then ((k.1 i).natAbs : ℝ) else 1) * ‖c i (k.1 i)‖) :=
          Finset.prod_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [cj, hij]
      _ = (∏ i : Fin ℓ, if i = j then ((k.1 i).natAbs : ℝ) else 1) *
            ∏ i : Fin ℓ, ‖c i (k.1 i)‖ := Finset.prod_mul_distrib
      _ = ((k.1 j).natAbs : ℝ) * ∏ i : Fin ℓ, ‖c i (k.1 i)‖ := by simp
  rw [show (0 : ℂ) = ∑' _ : {k : Fin ℓ → ℤ // ∑ i : Fin ℓ, k i = 0}, (0 : ℂ) from tsum_zero.symm]
  refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_)
    (Filter.Eventually.of_forall fun M k ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (∑ i : Fin ℓ, (k.1 i).natAbs)] with M hM
    rw [jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le M Finset.univ
      (by simpa [ℓ] using hcard) k.1 (by omega), mul_zero]
  · by_cases hdeg : ∑ i : Fin ℓ, (k.1 i).natAbs ≤ 2 * M
    · rw [jointCumulantℂ_unitaryPowerSum_eq_zero_of_sum_natAbs_le M Finset.univ
        (by simpa [ℓ] using hcard) k.1 hdeg, mul_zero, norm_zero]
      exact mul_nonneg hC_pos.le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    · have hM_le : (M : ℝ) ≤ ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ) := by
        exact_mod_cast (show M ≤ ∑ j : Fin ℓ, (k.1 j).natAbs by omega)
      calc ‖(∏ i : Fin ℓ, c i (k.1 i)) *
              jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
                (fun i θ ↦ unitaryPowerSum M (k.1 i) θ) (TauCeti.unitaryWeylMeasure M)‖
          = (∏ i : Fin ℓ, ‖c i (k.1 i)‖) *
              ‖jointCumulantℂ (Finset.univ : Finset (Fin ℓ))
                (fun i θ ↦ unitaryPowerSum M (k.1 i) θ) (TauCeti.unitaryWeylMeasure M)‖ := by
            rw [norm_mul, norm_prod]
        _ ≤ (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC M k.1) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ ≤ (∏ i : Fin ℓ, ‖c i (k.1 i)‖) * (C * ∑ j : Fin ℓ, ((k.1 j).natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le hC_pos.le)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ = bound k := by simp only [bound, ← Finset.sum_mul]; ring

private theorem cumulant_pair_eq_zero_of_same_side {x y : ℂ ⊕ ℂ} (hxy : x ≠ y)
    (hx : ScalarAbsFourier (cueShiftFun x) (cueShiftFourierCoeff x))
    (hy : ScalarAbsFourier (cueShiftFun y) (cueShiftFourierCoeff y))
    (hvanish : ∀ k : ℤ, cueShiftFourierCoeff x k * cueShiftFourierCoeff y (-k) = 0) (M : ℕ) :
    jointCumulantℂ ({x, y} : Finset (ℂ ⊕ ℂ))
      (fun w θ ↦ ∑ j : Fin M, cueShiftFun w (θ j)) (TauCeti.unitaryWeylMeasure M) = 0 := by
  classical
  let e : Fin 2 ≃ ({x, y} : Finset (ℂ ⊕ ℂ)) :=
    { toFun := fun i ↦ if i = 0 then ⟨x, by simp⟩ else ⟨y, by simp⟩
      invFun := fun z ↦ if z.1 = x then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [Ne.symm hxy]
      right_inv := fun ⟨z, hz⟩ ↦ by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp
        · simp [Ne.symm hxy] }
  have hF_abs : ∀ i : Fin 2, ScalarAbsFourier (cueShiftFun (e i).1)
      (cueShiftFourierCoeff (e i).1) := fun i ↦ by fin_cases i <;> assumption
  rw [jointCumulantℂ_equiv e, jointCumulantℂ_sum_eq_tsum_fourier M
    (fun i ↦ (hF_abs i).summable) (fun i ↦ (hF_abs i).hasSum)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hzero : ∀ k : {k : Fin 2 → ℤ // ∑ i : Fin 2, k i = 0},
      (∏ i : Fin 2, cueShiftFourierCoeff (e i).1 (k.1 i)) *
        jointCumulantℂ (Finset.univ : Finset (Fin 2))
          (fun i θ ↦ unitaryPowerSum M (k.1 i) θ) (TauCeti.unitaryWeylMeasure M) = 0 := fun k ↦ by
    have hk1 : k.1 1 = -k.1 0 := by
      have hk := k.2; simp only [Fin.sum_univ_two] at hk; omega
    rw [Fin.prod_univ_two, hk1]
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, h10, hvanish (k.1 0), zero_mul]
  simp_rw [hzero, tsum_zero]

private theorem tendsto_cumulant_cueShiftFun_component {A B : Finset ℂ}
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {W : Finset (ℂ ⊕ ℂ)} (hW : W ⊆ A.image Sum.inl ∪ B.image Sum.inr) (hWne : W.Nonempty) :
    Filter.Tendsto
      (fun M : ℕ ↦
        jointCumulantℂ W (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j))
          (TauCeti.unitaryWeylMeasure M))
      Filter.atTop (nhds ((cueSzegoLog A B).eval W)) := by
  classical
  by_cases h1 : W.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    rw [eval_cueSzegoLog_eq_zero_of_ne_pair fun α _ β _ hEq ↦ by
      have hc := congrArg Finset.card hEq
      simp [Finset.card_pair (Sum.inl_ne_inr (a := α) (b := β))] at hc]
    refine tendsto_const_nhds.congr fun M ↦ ?_
    let e : Fin 1 ≃ ({x} : Finset (ℂ ⊕ ℂ)) :=
      { toFun := fun _ ↦ ⟨x, mem_singleton_self x⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ by fin_cases i; rfl
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (mem_singleton.mp hy).symm }
    have hF_abs : ScalarAbsFourier (cueShiftFun x) (cueShiftFourierCoeff x) := by
      rcases mem_union.mp (hW (mem_singleton_self x)) with h | h
      · rcases mem_image.mp h with ⟨α, hα, rfl⟩; exact scalarAbsFourier_cueShiftFun_inl (hA α hα)
      · rcases mem_image.mp h with ⟨β, hβ, rfl⟩; exact scalarAbsFourier_cueShiftFun_inr (hB β hβ)
    rw [jointCumulantℂ_equiv e]
    simp only [e, Equiv.coe_fn_mk]
    rw [jointCumulantℂ_sum_eq_tsum_fourier M
      (fun _ ↦ hF_abs.summable) (fun _ ↦ hF_abs.hasSum)]
    have hzero : ∀ k : {k : Fin 1 → ℤ // ∑ i : Fin 1, k i = 0},
        (∏ i : Fin 1, cueShiftFourierCoeff x (k.1 i)) *
          jointCumulantℂ (Finset.univ : Finset (Fin 1))
            (fun i θ ↦ unitaryPowerSum M (k.1 i) θ) (TauCeti.unitaryWeylMeasure M) = 0 := fun k ↦ by
      have hk0 : k.1 0 = 0 := by simpa using k.2
      simp [hk0]
    simp_rw [hzero, tsum_zero]
  · by_cases h2 : W.card = 2
    · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
      rcases mem_union.mp (hW (mem_insert_self x {y})) with hx | hx <;>
        rcases mem_union.mp (hW (mem_insert_of_mem (mem_singleton_self y))) with hy | hy
      · rcases mem_image.mp hx with ⟨α₁, hα₁, rfl⟩
        rcases mem_image.mp hy with ⟨α₂, hα₂, rfl⟩
        rw [eval_cueSzegoLog_eq_zero_of_ne_pair fun α _ β _ hEq ↦ by
          have : Sum.inr β ∈ ({Sum.inl α₁, Sum.inl α₂} : Finset (ℂ ⊕ ℂ)) :=
            hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp at this]
        exact tendsto_const_nhds.congr fun M ↦ (cumulant_pair_eq_zero_of_same_side hxy
          (scalarAbsFourier_cueShiftFun_inl (hA α₁ hα₁))
          (scalarAbsFourier_cueShiftFun_inl (hA α₂ hα₂))
          (fun k ↦ by
            simp only [cueShiftFourierCoeff_inl]
            split_ifs <;> first | omega | ring) M).symm
      · rcases mem_image.mp hx with ⟨α, hα, rfl⟩
        rcases mem_image.mp hy with ⟨β, hβ, rfl⟩
        rw [eval_cueSzegoLog_pair hα hβ]
        exact tendsto_cumulant_cueShiftFun_pair (hA α hα) (hB β hβ)
      · rcases mem_image.mp hx with ⟨β, hβ, rfl⟩
        rcases mem_image.mp hy with ⟨α, hα, rfl⟩
        rw [Finset.pair_comm, eval_cueSzegoLog_pair hα hβ]
        exact tendsto_cumulant_cueShiftFun_pair (hA α hα) (hB β hβ)
      · rcases mem_image.mp hx with ⟨β₁, hβ₁, rfl⟩
        rcases mem_image.mp hy with ⟨β₂, hβ₂, rfl⟩
        rw [eval_cueSzegoLog_eq_zero_of_ne_pair fun α _ β _ hEq ↦ by
          have : Sum.inl α ∈ ({Sum.inr β₁, Sum.inr β₂} : Finset (ℂ ⊕ ℂ)) :=
            hEq ▸ mem_insert_self _ _
          simp at this]
        exact tendsto_const_nhds.congr fun M ↦ (cumulant_pair_eq_zero_of_same_side hxy
          (scalarAbsFourier_cueShiftFun_inr (hB β₁ hβ₁))
          (scalarAbsFourier_cueShiftFun_inr (hB β₂ hβ₂))
          (fun k ↦ by
            simp only [cueShiftFourierCoeff_inr]
            split_ifs <;> first | omega | ring) M).symm
    · have h3 : 3 ≤ W.card := by have := hWne.card_pos; omega
      rw [eval_cueSzegoLog_eq_zero_of_ne_pair fun α _ β _ hEq ↦ by
        have hc := congrArg Finset.card hEq
        rw [Finset.card_pair (Sum.inl_ne_inr (a := α) (b := β))] at hc; omega]
      exact tendsto_cumulant_cueShiftFun_ge_three hA hB hW h3

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private theorem tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (hf i (mem_insert_self i s)).mul (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- **Strong Szegő limit** in `SubsetAlgebra` for the rational CUE symbol `cueSym A B`:
as the matrix size `M → ∞`, every component of the `M × M` Toeplitz determinant of `cueSym A B`
converges to the corresponding component of `cueSzegoLimit A B`. -/
theorem tendsto_eval_det_toeplitz_cueSym (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    {J : Finset (ℂ ⊕ ℂ)} (hJ : J ⊆ A.image Sum.inl ∪ B.image Sum.inr) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ((Matrix.of fun r s : Fin M ↦
          subsetFourierCoeff _ (cueSym A B) ((r : ℤ) - (s : ℤ))).det).eval J)
      Filter.atTop (nhds ((cueSzegoLimit A B).eval J)) := by
  classical
  let S := A.image Sum.inl ∪ B.image Sum.inr
  let ψ : ℕ → SubsetAlgebra S := fun M ↦ (toeplitzSubsetMatrix M S cueShiftFun).det
  have hdet_eq : ∀ M : ℕ,
      ((Matrix.of fun r s : Fin M ↦
        subsetFourierCoeff (A.image Sum.inl ∪ B.image Sum.inr)
          (cueSym A B) ((r : ℤ) - (s : ℤ))).det).eval J = (ψ M).eval J := fun M ↦ by
    congr 1
    rw [matrix_subsetFourierCoeff_cueSym_eq_transpose_toeplitzSubsetMatrix, Matrix.det_transpose]
  have hψ_empty : ∀ M : ℕ, (ψ M).eval ∅ = 1 := fun M ↦ by
    dsimp only [ψ]
    rw [← SubsetAlgebra.evalEmptyHom_apply, RingHom.map_det]
    have hmap : (SubsetAlgebra.evalEmptyHom S).mapMatrix (toeplitzSubsetMatrix M S cueShiftFun) =
        (1 : Matrix (Fin M) (Fin M) ℂ) := Matrix.ext fun r s ↦ by
      change SubsetAlgebra.evalEmptyHom S (toeplitzSubsetMatrix M S cueShiftFun r s) = _
      rw [SubsetAlgebra.evalEmptyHom_apply, eval_empty_toeplitzSubsetMatrix, Matrix.one_apply]
    rw [hmap, Matrix.det_one]
  have hψ_subExp : ∀ M : ℕ,
      (ψ M).eval J =
        ∑ P : Finpartition J, ∏ W ∈ P.parts,
          (SubsetAlgebra.subLogOneAdd S (ψ M - 1)).eval W := fun M ↦ by
    have h0 : (ψ M - 1).eval ∅ = 0 := by
      rw [SubsetAlgebra.eval_sub, hψ_empty M, SubsetAlgebra.eval_one_empty, sub_self]
    conv_lhs => rw [← add_sub_cancel (1 : SubsetAlgebra S) (ψ M),
      ← SubsetAlgebra.subExp_subLogOneAdd h0]
    exact SubsetAlgebra.eval_subExp_eq_sum_finpartition
      (SubsetAlgebra.eval_subLogOneAdd_empty h0) hJ
  have hlim_subExp :
      (cueSzegoLimit A B).eval J =
        ∑ P : Finpartition J, ∏ W ∈ P.parts, (cueSzegoLog A B).eval W := by
    rw [cueSzegoLimit_def]
    exact SubsetAlgebra.eval_subExp_eq_sum_finpartition (eval_empty_cueSzegoLog A B) hJ
  simp_rw [hdet_eq, hψ_subExp]
  rw [hlim_subExp]
  refine tendsto_sum_finset Finset.univ fun P _ ↦ tendsto_prod_finset P.parts fun W hW ↦ ?_
  have hWS : W ⊆ S := (P.le hW).trans hJ
  have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hW)
  have hlog_eq : ∀ M : ℕ,
      (SubsetAlgebra.subLogOneAdd S (ψ M - 1)).eval W =
        jointCumulantℂ W (fun x θ ↦ ∑ j : Fin M, cueShiftFun x (θ j))
          (TauCeti.unitaryWeylMeasure M) := fun M ↦ by
    rw [SubsetAlgebra.eval_subLogOneAdd_eq_setCumulantℂ (hψ_empty M) hWS hWne, jointCumulantℂ_def]
    refine setCumulantℂ_congr fun I hIW _ ↦ ?_
    have hint := det_one_add_subsetAlgebra_integral M (hIW.trans hWS)
      (fun x hx ↦ continuous_cueShiftFun hA hB hx)
    rw [one_add_toeplitzDeviationMatrix] at hint
    exact hint.symm
  simp_rw [hlog_eq]
  exact tendsto_cumulant_cueShiftFun_component hA hB hWS hWne

end SzegoLimit

/-! ### Part 4: Borodin--Okounkov Fredholm Determinant Identity for `cueSym A B` -/

section BorodinOkounkovCUE

private theorem exp_neg_mul_exp_neg (a b : ℂ) :
    Complex.exp (-a) * Complex.exp (-b) = Complex.exp (-(a + b)) := by
  rw [← Complex.exp_add]; congr 1; ring

private theorem exp_neg_pow_mul_exp_neg_pow (a b : ℂ) (n : ℕ) :
    Complex.exp (-a) ^ n * Complex.exp (-b) ^ n = Complex.exp (-(n : ℂ) * (a + b)) := by
  rw [← mul_pow, exp_neg_mul_exp_neg, ← Complex.exp_nat_mul]
  congr 1; ring

/-- **Borodin--Okounkov determinant identity** for the rational CUE ratio symbol `cueSym A B`:
the `N × N` Toeplitz determinant equals the strong Szegő limit `cueSzegoLimit A B` times the
finite-rank Fredholm determinant `det (1 - cueHankelLeft A B * cueHankelRight N A B)`. -/
theorem det_toeplitz_cueSym_eq_szego_mul_det_one_sub_hankel (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂)) :
    (Matrix.of fun r s : Fin N ↦
      subsetFourierCoeff _ (cueSym A B) ((r : ℤ) - (s : ℤ))).det =
      cueSzegoLimit A B * (1 - cueHankelLeft A B * cueHankelRight N A B).det := by
  classical
  let S := A.image Sum.inl ∪ B.image Sum.inr
  let U : ℕ → B → SubsetAlgebra S := fun r β ↦
    (Complex.exp (-β.1) ^ r) • cueCoeffB A B β.1
  let V : B → ℕ → SubsetAlgebra S := fun β s ↦
    ∑ α ∈ A,
      (Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) * Complex.exp (-α) ^ s) •
        cueCoeffA A B α
  have hU_sum : ∀ β : B, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (U k β) := fun β ↦ by
    have hgeom := summable_geometric_of_lt_one (norm_nonneg _) (norm_exp_neg_lt_one (hB β.1 β.2))
    refine (hgeom.mul_right (SubsetAlgebra.subsetNorm (cueCoeffB A B β.1))).congr fun k ↦ ?_
    simp only [U, SubsetAlgebra.subsetNorm_smul, norm_pow]
  have hV_sum : ∀ β : B, Summable fun k : ℕ ↦ SubsetAlgebra.subsetNorm (V β k) := fun β ↦ by
    have hmaj : Summable fun k : ℕ ↦ ∑ α ∈ A,
        (‖Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1)))‖ *
          SubsetAlgebra.subsetNorm (cueCoeffA A B α)) * ‖Complex.exp (-α)‖ ^ k :=
      summable_sum fun α hα ↦
        (summable_geometric_of_lt_one (norm_nonneg _)
          (norm_exp_neg_lt_one (hA α hα))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ SubsetAlgebra.subsetNorm_nonneg _) (fun k ↦ ?_) hmaj
    refine (SubsetAlgebra.subsetNorm_sum_le A _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [SubsetAlgebra.subsetNorm_smul, norm_mul, norm_pow]; exact le_of_eq (by ring)
  have hU_empty : ∀ r : ℕ, ∀ β : B, (U r β).eval ∅ = 0 := fun r β ↦ by
    simp [U, eval_empty_cueCoeffB]
  have hHankel : ∀ r s : ℕ,
      SubsetAlgebra.subsetTsum (fun m : ℕ ↦
        subsetFourierCoeff S (cueSymB A B) ((r : ℤ) + (m : ℤ) + 1) *
          subsetFourierCoeff S (cueSymBInv A B) (-((m : ℤ) + 1) - (s : ℤ))) =
        ∑ β : B, U r β * V β s := fun r s ↦ by
    refine SubsetAlgebra.ext_eval fun J hJ ↦ ?_
    rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, SubsetAlgebra.eval_sum]
    have hterm : ∀ m : ℕ,
        (subsetFourierCoeff S (cueSymB A B) ((r : ℤ) + (m : ℤ) + 1) *
          subsetFourierCoeff S (cueSymBInv A B) (-((m : ℤ) + 1) - (s : ℤ))).eval J =
        ∑ β : B, ∑ α ∈ A,
          (Complex.exp (-β.1) ^ r * Complex.exp (-α) ^ s *
            Complex.exp (-(α + β.1)) ^ (m + 1)) *
            (cueCoeffB A B β.1 * cueCoeffA A B α).eval J := fun m ↦ by
      rw [subsetFourierCoeff_cueSymB_of_pos hA hB hA_exp hB_exp (by omega),
        subsetFourierCoeff_cueSymBInv_of_neg hA hB hA_exp hB_exp (by omega)]
      have h1 : ((r : ℤ) + (m : ℤ) + 1).toNat = r + (m + 1) := by omega
      have h2 : (-(-((m : ℤ) + 1) - (s : ℤ))).toNat = s + (m + 1) := by omega
      rw [h1, h2, Finset.sum_mul, SubsetAlgebra.eval_sum, ← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, SubsetAlgebra.eval_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_mul_smul_comm, SubsetAlgebra.eval_smul]
      congr 1
      rw [pow_add (Complex.exp (-β.1)) r (m + 1), pow_add (Complex.exp (-α)) s (m + 1)]
      calc Complex.exp (-β.1) ^ r * Complex.exp (-β.1) ^ (m + 1) *
              (Complex.exp (-α) ^ s * Complex.exp (-α) ^ (m + 1))
          = Complex.exp (-β.1) ^ r * Complex.exp (-α) ^ s *
              (Complex.exp (-α) * Complex.exp (-β.1)) ^ (m + 1) := by rw [mul_pow]; ring
        _ = Complex.exp (-β.1) ^ r * Complex.exp (-α) ^ s *
              Complex.exp (-(α + β.1)) ^ (m + 1) := by rw [exp_neg_mul_exp_neg]
    simp_rw [hterm]
    have hsumm_pair : ∀ (β : B), ∀ α ∈ A, Summable fun m : ℕ ↦
        (Complex.exp (-β.1) ^ r * Complex.exp (-α) ^ s *
          Complex.exp (-(α + β.1)) ^ (m + 1)) *
          (cueCoeffB A B β.1 * cueCoeffA A B α).eval J := fun β α hα ↦ by
      have hz := norm_exp_neg_add_lt_one (hA α hα) (hB β.1 β.2)
      have h1 := (((hasSum_geometric_of_norm_lt_one hz).summable.mul_left
        (Complex.exp (-(α + β.1)))).mul_left
        (Complex.exp (-β.1) ^ r * Complex.exp (-α) ^ s)).mul_right
        ((cueCoeffB A B β.1 * cueCoeffA A B α).eval J)
      exact h1.congr fun m ↦ by rw [pow_succ']
    rw [Summable.tsum_finsetSum (fun β _ ↦ summable_sum fun α hα ↦ hsumm_pair β α hα)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun α hα ↦ hsumm_pair β α hα)]
    simp only [U, V, Finset.mul_sum, SubsetAlgebra.eval_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hz := norm_exp_neg_add_lt_one (hA α hα) (hB β.1 β.2)
    have hgeom : ∑' m : ℕ, Complex.exp (-(α + β.1)) ^ (m + 1) =
        Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) := by
      have h0 := (hasSum_geometric_of_norm_lt_one hz).mul_left (Complex.exp (-(α + β.1)))
      rw [div_eq_mul_inv]
      exact (h0.congr_fun fun m ↦ pow_succ' _ _).tsum_eq
    rw [tsum_mul_right, tsum_mul_left, hgeom, smul_mul_smul_comm, SubsetAlgebra.eval_smul]
    ring
  have hbo := det_toeplitz_eq_szego_mul_det_one_sub_hankel
    (U := U) (V := V) (Z := cueSzegoLimit A B)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSym hA hB hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymMinus hA hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymMinusInv hA hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymPlus hB hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymPlusInv hB hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymB hA hB hJ)
    (SubsetAlgebra.summable_subsetNorm_iff.mpr fun _ hJ ↦
      summable_norm_eval_subsetFourierCoeff_cueSymBInv hA hB hJ)
    (fun _ hn ↦ subsetFourierCoeff_cueSymMinus_eq_zero_of_pos hA hn)
    (fun _ hn ↦ subsetFourierCoeff_cueSymMinusInv_eq_zero_of_pos hA hn)
    (subsetFourierCoeff_cueSymMinusInv_zero hA)
    (fun _ hn ↦ subsetFourierCoeff_cueSymPlus_eq_zero_of_neg hB hn)
    (fun _ hn ↦ subsetFourierCoeff_cueSymPlusInv_eq_zero_of_neg hB hn)
    (subsetFourierCoeff_cueSymPlusInv_zero hB)
    (fun n ↦ SubsetAlgebra.ext_eval fun _ hJ ↦ by
      rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
      exact tsum_subsetFourierCoeff_cueSymMinusInv_mul_cueSymB hA hB hJ n)
    (fun n ↦ SubsetAlgebra.ext_eval fun _ hJ ↦ by
      rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
      exact tsum_subsetFourierCoeff_cueSym_mul_cueSymPlusInv hA hB hJ n)
    (fun n ↦ SubsetAlgebra.ext_eval fun _ hJ ↦ by
      rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
      exact tsum_subsetFourierCoeff_cueSymMinus_mul_cueSymBInv hA hB hJ n)
    (fun n ↦ SubsetAlgebra.ext_eval fun _ hJ ↦ by
      rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
      exact tsum_subsetFourierCoeff_cueSymPlusInv_mul_cueSymPlus hB hJ n)
    (fun n ↦ SubsetAlgebra.ext_eval fun _ hJ ↦ by
      rw [SubsetAlgebra.eval_subsetTsum_of_subset _ hJ]
      exact tsum_subsetFourierCoeff_cueSymB_mul_cueSymBInv hA hB hJ n)
    hU_sum hV_sum hU_empty hHankel
    (fun _ hJ ↦ tendsto_eval_det_toeplitz_cueSym A B hA hB hJ) N
  rw [hbo]
  congr 3
  refine Matrix.ext fun β β' ↦ SubsetAlgebra.ext_eval fun J hJ ↦ ?_
  rw [Matrix.of_apply, SubsetAlgebra.eval_subsetTsum_of_subset _ hJ, Matrix.mul_apply,
    SubsetAlgebra.eval_sum]
  simp only [cueHankelLeft_def, cueHankelRight_def, Matrix.of_apply]
  rw [Finset.sum_coe_sort A (fun α ↦
    ((Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1)))) • cueCoeffA A B α *
      (Complex.exp (-(N : ℂ) * (α + β'.1)) / (1 - Complex.exp (-(α + β'.1)))) •
        cueCoeffB A B β'.1).eval J)]
  have hterm : ∀ k : ℕ, (V β (N + k) * U (N + k) β').eval J =
      ∑ α ∈ A,
        (Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) *
          Complex.exp (-(N : ℂ) * (α + β'.1)) * Complex.exp (-(α + β'.1)) ^ k) *
          (cueCoeffA A B α * cueCoeffB A B β'.1).eval J := fun k ↦ by
    simp only [U, V, Finset.sum_mul, SubsetAlgebra.eval_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_mul_smul_comm, SubsetAlgebra.eval_smul]
    congr 1
    rw [pow_add, pow_add]
    calc Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) *
            (Complex.exp (-α) ^ N * Complex.exp (-α) ^ k) *
            (Complex.exp (-β'.1) ^ N * Complex.exp (-β'.1) ^ k)
        = Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) *
            (Complex.exp (-α) ^ N * Complex.exp (-β'.1) ^ N) *
            (Complex.exp (-α) * Complex.exp (-β'.1)) ^ k := by rw [mul_pow]; ring
      _ = Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) *
            Complex.exp (-(N : ℂ) * (α + β'.1)) * Complex.exp (-(α + β'.1)) ^ k := by
          rw [exp_neg_pow_mul_exp_neg_pow, exp_neg_mul_exp_neg]
  simp_rw [hterm]
  have hsumm : ∀ α ∈ A, Summable fun k : ℕ ↦
      (Complex.exp (-(α + β.1)) / (1 - Complex.exp (-(α + β.1))) *
        Complex.exp (-(N : ℂ) * (α + β'.1)) * Complex.exp (-(α + β'.1)) ^ k) *
        (cueCoeffA A B α * cueCoeffB A B β'.1).eval J := fun α hα ↦
    (((hasSum_geometric_of_norm_lt_one (norm_exp_neg_add_lt_one (hA α hα) (hB β'.1 β'.2))).summable
      |>.mul_left _).mul_right _)
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [tsum_mul_right, tsum_mul_left,
    (hasSum_geometric_of_norm_lt_one (norm_exp_neg_add_lt_one (hA α hα) (hB β'.1 β'.2))).tsum_eq,
    smul_mul_smul_comm, SubsetAlgebra.eval_smul, div_eq_mul_inv, div_eq_mul_inv]
  ring

end BorodinOkounkovCUE

end PaperLib.ProbabilityTheory

end
