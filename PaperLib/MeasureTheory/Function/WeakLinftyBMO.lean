/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import TauCeti.MeasureTheory.Integral.JohnNirenberg

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak `L^∞`, the Logarithmic Rearrangement Inequality, and Bennett–DeVore–Sharpley

This module develops the Bennett–DeVore–Sharpley weak-`L^∞` space `W`, the exact logarithmic
rearrangement identity relating `f**` and `f*`, the local and global Bennett–DeVore–Sharpley
embeddings `BMO ↪ W`, concentric ball average drift in `BMO`, and linear-`q` John–Nirenberg bounds
on Euclidean spaces. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.weakLinftyNorm`, `PaperLib.MeasureTheory.MemWeakLinfty`: the weak-`L^∞`
  functional `sup_{t > 0} (f**(t) - f*(t))` (returning `⊤` whenever `f*(t) = ⊤` for some `t > 0`)
  and membership predicate.
* `PaperLib.MeasureTheory.maximalRearrangement_add_lintegral_decreasingRearrangement_div`,
  `PaperLib.MeasureTheory.maximalRearrangement_le_add_mul_log_of_forall`,
  `PaperLib.MeasureTheory.maximalRearrangement_le_add_weakLinftyNorm_mul_log`: the logarithmic
  rearrangement identity and growth bound `f**(s) ≤ f**(t) + ‖f‖_W * log (t / s)`.
* `PaperLib.MeasureTheory.maximalRearrangement_le_decreasingRearrangement_add_bmoSeminorm`,
  `PaperLib.MeasureTheory.weakLinftyNorm_le_mul_bmoSeminorm`,
  `PaperLib.MeasureTheory.MemWeakLinfty.of_memBMO`,
  `PaperLib.MeasureTheory.MemWeakLinfty.of_memBMO_of_integrable`,
  `PaperLib.MeasureTheory.MemWeakLinfty.indicator_ball_of_memBMO`:
  local and global Bennett–DeVore–Sharpley estimates (`BMO ↪ W`).
* `PaperLib.MeasureTheory.enorm_setAverage_ball_sub_setAverage_ball_le_log`,
  `PaperLib.MeasureTheory.exists_const_setLAverage_enorm_sub_setAverage_rpow_le`: concentric ball
  average drift for arbitrary radii and linear-`q` `L^q` John–Nirenberg inequality on
  `EuclideanSpace`.
-/

public noncomputable section

open Filter Metric Module Set Topology _root_.MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section WeakLinfty

variable {α : Type*} [MeasurableSpace α]

/-- The **Bennett–DeVore–Sharpley weak-`L^∞` functional** of `f : α → E` with respect to `μ`:
equals `⨆ t ∈ Ioi (0 : ℝ), (μ.maximalRearrangement (‖f ·‖ₑ) t -`
`μ.decreasingRearrangement (‖f ·‖ₑ) t)` when `μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞` for all
`t > 0`, and `⊤` otherwise. -/
def weakLinftyNorm {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞)
    (Classical.propDecidable _)
    (⨆ t ∈ Ioi (0 : ℝ),
      (μ.maximalRearrangement (‖f ·‖ₑ) t - μ.decreasingRearrangement (‖f ·‖ₑ) t))
    ⊤

/-- Membership in the **weak-`L^∞` space** `W(μ)`: `AEStronglyMeasurable f μ`, rearrangement
finiteness `∀ t > 0, μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞`, and `weakLinftyNorm f μ < ∞`. -/
def MemWeakLinfty {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : α → E) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧
    (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) ∧
    weakLinftyNorm f μ < ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.weakLinftyNorm`. -/
theorem weakLinftyNorm_def {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    weakLinftyNorm f μ =
      @ite ℝ≥0∞ (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞)
        (Classical.propDecidable _)
        (⨆ t ∈ Ioi (0 : ℝ),
          (μ.maximalRearrangement (‖f ·‖ₑ) t - μ.decreasingRearrangement (‖f ·‖ₑ) t))
        ⊤ :=
  (rfl)

/-- Definitional equivalence unfolding of `PaperLib.MeasureTheory.MemWeakLinfty`. -/
@[grind =]
theorem memWeakLinfty_iff {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} :
    MemWeakLinfty f μ ↔
      AEStronglyMeasurable f μ ∧
        (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) ∧
        weakLinftyNorm f μ < ∞ :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.MemWeakLinfty` via finiteness of
`PaperLib.MeasureTheory.weakLinftyNorm`. -/
theorem memWeakLinfty_iff_weakLinftyNorm_lt_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} :
    MemWeakLinfty f μ ↔ AEStronglyMeasurable f μ ∧ weakLinftyNorm f μ < ∞ := by
  classical
  constructor
  · rintro ⟨hm, _, hlt⟩; exact ⟨hm, hlt⟩
  · rintro ⟨hm, hlt⟩
    refine ⟨hm, ?_, hlt⟩
    by_contra hnot
    rw [weakLinftyNorm_def, ite_eq_right hnot] at hlt
    exact (lt_irrefl ⊤) hlt

theorem weakLinftyNorm_le_iff {E : Type*} [ENorm E] {f : α → E} {μ : Measure α}
    {a : ℝ≥0∞} :
    weakLinftyNorm f μ ≤ a ↔
      a = ⊤ ∨
        ((∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) ∧
          ∀ t : ℝ, 0 < t →
            μ.maximalRearrangement (‖f ·‖ₑ) t - μ.decreasingRearrangement (‖f ·‖ₑ) t ≤ a) := by
  classical
  by_cases hfin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞
  · rw [weakLinftyNorm_def, ite_eq_left hfin, iSup₂_le_iff]
    refine ⟨fun h ↦ by by_cases ha : a = ⊤ <;> [exact Or.inl ha; exact Or.inr ⟨hfin, h⟩], ?_⟩
    rintro (rfl | ⟨_, h⟩)
    · exact fun _ _ ↦ le_top
    · exact h
  · rw [weakLinftyNorm_def, ite_eq_right hfin]
    simp only [top_le_iff, hfin, false_and, or_false]

theorem weakLinftyNorm_le {E : Type*} [ENorm E] {f : α → E} {μ : Measure α} {a : ℝ≥0∞}
    (hfin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞)
    (h : ∀ t : ℝ, 0 < t →
      μ.maximalRearrangement (‖f ·‖ₑ) t - μ.decreasingRearrangement (‖f ·‖ₑ) t ≤ a) :
    weakLinftyNorm f μ ≤ a :=
  weakLinftyNorm_le_iff.2 (Or.inr ⟨hfin, h⟩)

theorem weakLinftyNorm_eq_top_of_eq_top {E : Type*} [ENorm E] {f : α → E} {μ : Measure α}
    {t : ℝ} (ht : 0 < t) (h : μ.decreasingRearrangement (‖f ·‖ₑ) t = ⊤) :
    weakLinftyNorm f μ = ⊤ := by
  classical
  have hnot : ¬ ∀ s : ℝ, 0 < s → μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞ := fun hfin ↦
    (hfin t ht).ne h
  rw [weakLinftyNorm_def, ite_eq_right hnot]

theorem maximalRearrangement_le_decreasingRearrangement_add_weakLinftyNorm {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {t : ℝ} (ht : 0 < t) :
    μ.maximalRearrangement (‖f ·‖ₑ) t ≤
      μ.decreasingRearrangement (‖f ·‖ₑ) t + weakLinftyNorm f μ := by
  classical
  by_cases hfin : ∀ s : ℝ, 0 < s → μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞
  · rw [weakLinftyNorm_def, ite_eq_left hfin]
    exact le_add_tsub.trans (add_le_add_right (le_biSup
      (fun s ↦ μ.maximalRearrangement (‖f ·‖ₑ) s - μ.decreasingRearrangement (‖f ·‖ₑ) s) ht) _)
  · rw [weakLinftyNorm_def, ite_eq_right hfin, add_top]
    exact le_top

theorem weakLinftyNorm_congr_ae {E : Type*} [ENorm E] {f g : α → E} {μ : Measure α}
    (h : f =ᵐ[μ] g) : weakLinftyNorm f μ = weakLinftyNorm g μ := by
  classical
  have hen : (‖f ·‖ₑ) =ᵐ[μ] (‖g ·‖ₑ) := h.mono fun _ hx ↦ by simp [hx]
  have hdec : μ.decreasingRearrangement (‖f ·‖ₑ) = μ.decreasingRearrangement (‖g ·‖ₑ) :=
    μ.decreasingRearrangement_congr_ae hen
  have hmax : μ.maximalRearrangement (‖f ·‖ₑ) = μ.maximalRearrangement (‖g ·‖ₑ) :=
    μ.maximalRearrangement_congr_ae hen
  by_cases h1 : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞
  · have h2 : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖g ·‖ₑ) t < ∞ := hdec ▸ h1
    rw [weakLinftyNorm_def, ite_eq_left h1, weakLinftyNorm_def, ite_eq_left h2, hdec, hmax]
  · have h2 : ¬ ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖g ·‖ₑ) t < ∞ := fun hg ↦
      h1 (hdec ▸ hg)
    rw [weakLinftyNorm_def, ite_eq_right h1, weakLinftyNorm_def, ite_eq_right h2]

@[simp, grind =]
theorem weakLinftyNorm_measure_zero {E : Type*} [ENorm E] (f : α → E) :
    weakLinftyNorm f (0 : Measure α) = 0 := by
  refine nonpos_iff_eq_zero.1 (weakLinftyNorm_le (fun t _ ↦ ?_) fun t _ ↦ ?_)
  · exact ((0 : Measure α).decreasingRearrangement_le_essSup _ t).trans_lt (by simp)
  · have hmax : (0 : Measure α).maximalRearrangement (‖f ·‖ₑ) t ≤ 0 :=
      ((0 : Measure α).maximalRearrangement_le_essSup _ t).trans (by simp)
    exact tsub_le_iff_left.2 (hmax.trans zero_le)

@[simp, grind =]
theorem weakLinftyNorm_zero {E : Type*} [SeminormedAddGroup E]
    (μ : Measure α) : weakLinftyNorm (0 : α → E) μ = 0 := by
  have hzero : (‖(0 : α → E) ·‖ₑ) = (0 : α → ℝ≥0∞) := by ext x; simp
  refine nonpos_iff_eq_zero.1 (weakLinftyNorm_le (fun t _ ↦ ?_) fun t _ ↦ ?_)
  · rw [hzero]
    exact (μ.decreasingRearrangement_le_maximalRearrangement 0 t).trans_lt
      (by rw [μ.maximalRearrangement_zero_fun]; exact ENNReal.zero_lt_top)
  · rw [hzero, μ.maximalRearrangement_zero_fun, zero_tsub]

@[simp, grind =]
theorem weakLinftyNorm_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (μ : Measure α) : weakLinftyNorm (-f) μ = weakLinftyNorm f μ := by
  classical
  have hneg : (fun x ↦ ‖(-f) x‖ₑ) = fun x ↦ ‖f x‖ₑ := by ext x; simp
  by_cases h1 : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞
  · have h2 : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖(-f) ·‖ₑ) t < ∞ := by
      simpa only [hneg] using h1
    rw [weakLinftyNorm_def, ite_eq_left h2, weakLinftyNorm_def, ite_eq_left h1]
    simp_rw [hneg]
  · have h2 : ¬ ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖(-f) ·‖ₑ) t < ∞ := by
      simpa only [hneg] using h1
    rw [weakLinftyNorm_def, ite_eq_right h2, weakLinftyNorm_def, ite_eq_right h1]

@[simp]
theorem weakLinftyNorm_const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (k : 𝕜) (f : α → E) (μ : Measure α) :
    weakLinftyNorm (k • f) μ = ‖k‖ₑ * weakLinftyNorm f μ := by
  classical
  by_cases hk : k = 0
  · subst hk
    have hzero : (fun x ↦ ‖((0 : 𝕜) • f) x‖ₑ) = (0 : α → ℝ≥0∞) := by ext x; simp
    have hlhs : weakLinftyNorm ((0 : 𝕜) • f) μ = 0 := by
      refine nonpos_iff_eq_zero.1 (weakLinftyNorm_le (fun t _ ↦ ?_) fun t _ ↦ ?_)
      · rw [hzero]
        exact (μ.decreasingRearrangement_le_maximalRearrangement 0 t).trans_lt
          (by rw [μ.maximalRearrangement_zero_fun]; exact ENNReal.zero_lt_top)
      · rw [hzero, μ.maximalRearrangement_zero_fun, zero_tsub]
    rw [hlhs, eNorm_zero, zero_mul]
  · have hk0 : ‖k‖ₑ ≠ 0 := eNorm_ne_zero.2 hk
    have hk_top : ‖k‖ₑ ≠ ⊤ := eNorm_ne_top
    have hsmul : (fun x ↦ ‖(k • f) x‖ₑ) = fun x ↦ ‖k‖ₑ * ‖f x‖ₑ := by
      ext x
      simp [eNorm_smul]
    have hfin_iff :
        (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖(k • f) ·‖ₑ) t < ∞) ↔
          (∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) := by
      constructor
      · intro h t ht
        have hlt := h t ht
        rw [hsmul, μ.decreasingRearrangement_const_mul] at hlt
        rcases ENNReal.mul_lt_top_iff.1 hlt with h1 | h_zero | h0
        · exact h1.2
        · exact (hk0 h_zero).elim
        · rw [h0]
          exact ENNReal.zero_lt_top
      · intro h t ht
        rw [hsmul, μ.decreasingRearrangement_const_mul]
        exact ENNReal.mul_lt_top hk_top.lt_top (h t ht)
    by_cases hfin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞
    · have hfin' : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖(k • f) ·‖ₑ) t < ∞ :=
        hfin_iff.2 hfin
      rw [weakLinftyNorm_def, ite_eq_left hfin',
        weakLinftyNorm_def, ite_eq_left hfin]
      simp_rw [hsmul, μ.maximalRearrangement_const_mul, μ.decreasingRearrangement_const_mul,
        ← ENNReal.mul_sub (fun _ _ ↦ hk_top), ENNReal.mul_iSup]
    · have hfin' : ¬ ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖(k • f) ·‖ₑ) t < ∞ :=
        fun h ↦ hfin (hfin_iff.1 h)
      rw [weakLinftyNorm_def, ite_eq_right hfin', weakLinftyNorm_def, ite_eq_right hfin,
        ENNReal.mul_top hk0]

theorem weakLinftyNorm_le_eLpNormEssSup {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    weakLinftyNorm f μ ≤ eLpNormEssSup f μ := by
  by_cases hess : eLpNormEssSup f μ = ⊤
  · exact hess ▸ le_top
  · refine weakLinftyNorm_le (fun t _ ↦ ?_) fun t _ ↦ tsub_le_iff_left.2 ?_
    · exact (μ.decreasingRearrangement_le_essSup _ t).trans_lt
        ((eLpNormEssSup_eq_essSup_eNorm f μ).symm ▸ lt_top_iff_ne_top.2 hess)
    · exact (μ.maximalRearrangement_le_essSup _ t).trans
        ((eLpNormEssSup_eq_essSup_eNorm f μ).symm ▸ le_add_self)

theorem MemWeakLinfty.aestronglyMeasurable {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) : AEStronglyMeasurable f μ :=
  hf.1

theorem MemWeakLinfty.decreasingRearrangement_lt_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞ :=
  hf.2.1 t ht

theorem MemWeakLinfty.maximalRearrangement_lt_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) {t : ℝ} (ht : 0 < t) :
    μ.maximalRearrangement (‖f ·‖ₑ) t < ∞ :=
  (maximalRearrangement_le_decreasingRearrangement_add_weakLinftyNorm f μ ht).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.decreasingRearrangement_lt_top ht, hf.2.2⟩)

theorem MemWeakLinfty.weakLinftyNorm_lt_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) : weakLinftyNorm f μ < ∞ :=
  hf.2.2

theorem MemWeakLinfty.weakLinftyNorm_ne_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) : weakLinftyNorm f μ ≠ ∞ :=
  hf.2.2.ne

theorem MemWeakLinfty.congr_ae {E : Type*} [TopologicalSpace E] [ENorm E]
    {f g : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) (h : f =ᵐ[μ] g) :
    MemWeakLinfty g μ :=
  memWeakLinfty_iff_weakLinftyNorm_lt_top.2
    ⟨hf.1.congr h, (weakLinftyNorm_congr_ae h).symm ▸ hf.2.2⟩

theorem MemWeakLinfty.zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {μ : Measure α} : MemWeakLinfty (0 : α → E) μ := by
  have hzero : (‖(0 : α → E) ·‖ₑ) = (0 : α → ℝ≥0∞) := by ext x; simp
  refine memWeakLinfty_iff_weakLinftyNorm_lt_top.2 ⟨aestronglyMeasurable_zero, ?_⟩
  refine (weakLinftyNorm_le (fun t _ ↦ ?_) fun t _ ↦ ?_).trans_lt ENNReal.zero_lt_top
  · rw [hzero]
    exact (μ.decreasingRearrangement_le_maximalRearrangement 0 t).trans_lt
      (by rw [μ.maximalRearrangement_zero_fun]; exact ENNReal.zero_lt_top)
  · rw [hzero, μ.maximalRearrangement_zero_fun, zero_tsub]

theorem MemWeakLinfty.neg {E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) : MemWeakLinfty (-f) μ :=
  memWeakLinfty_iff_weakLinftyNorm_lt_top.2 ⟨hf.1.neg, by simpa using hf.2.2⟩

theorem MemWeakLinfty.const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] [ContinuousConstSMul 𝕜 E]
    {f : α → E} {μ : Measure α} (hf : MemWeakLinfty f μ) (k : 𝕜) :
    MemWeakLinfty (k • f) μ :=
  memWeakLinfty_iff_weakLinftyNorm_lt_top.2 ⟨hf.1.const_smul k, by
    rw [weakLinftyNorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2.2⟩

theorem MemWeakLinfty.of_memLp_top {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {μ : Measure α} (hf : MemLp f ∞ μ) : MemWeakLinfty f μ :=
  memWeakLinfty_iff_weakLinftyNorm_lt_top.2 ⟨hf.aestronglyMeasurable,
    (weakLinftyNorm_le_eLpNormEssSup f μ).trans_lt
      (by simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top)⟩

/-- Any `μ`-a.e. strongly measurable function with finite `∫⁻ x, ‖f x‖ₑ ∂μ` has finite
decreasing rearrangement at every `t > 0`. -/
theorem decreasingRearrangement_lt_top_of_lintegral_lt_top {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hint : ∫⁻ x, ‖f x‖ₑ ∂μ < ∞) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hg_ae : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ := hf.eNorm
  set g₀ : α → ℝ≥0∞ := hg_ae.mk _
  have hge : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] g₀ := hg_ae.ae_eq_mk
  have hint₀ : ∫⁻ x, g₀ x ∂μ < ∞ := by rwa [← lintegral_congr_ae hge]
  have hdec₀ : μ.decreasingRearrangement g₀ t = ⊤ :=
    (congrFun (μ.decreasingRearrangement_congr_ae hge) t).symm.trans htop
  have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal t ≤ ∫⁻ x, g₀ x ∂μ := fun n ↦ by
    have hm : ENNReal.ofReal t < μ {y | (n : ℝ≥0∞) < g₀ y} :=
      μ.lt_decreasingRearrangement_iff.1 (hdec₀ ▸ ENNReal.natCast_lt_top n)
    have hsub : {y | (n : ℝ≥0∞) < g₀ y} ⊆ {y | (n : ℝ≥0∞) ≤ g₀ y} :=
      fun _ (hy : (n : ℝ≥0∞) < g₀ _) ↦ hy.le
    calc (n : ℝ≥0∞) * ENNReal.ofReal t ≤ (n : ℝ≥0∞) * μ {y | (n : ℝ≥0∞) ≤ g₀ y} :=
          mul_le_mul_right (hm.le.trans (measure_mono hsub)) _
      _ ≤ ∫⁻ x, g₀ x ∂μ := mul_meas_ge_le_lintegral hg_ae.measurable_mk _
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hint₀.ne
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / t)
  have hM_le : (N : ℝ≥0∞) ≤ (M : ℝ≥0∞) * ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(div_lt_iff₀ ht).1 hM])
  exact ((hbound M).trans_lt hN).not_ge hM_le

/-- Every integrable function has finite decreasing rearrangement at every `t > 0`. -/
theorem decreasingRearrangement_lt_top_of_integrable {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : α → E} {μ : Measure α} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞ :=
  decreasingRearrangement_lt_top_of_lintegral_lt_top hf.aestronglyMeasurable
    (by simpa [hasFiniteIntegral_def] using hf.hasFiniteIntegral) ht

end WeakLinfty

section LogRearrangement

variable {α : Type*} [MeasurableSpace α]

private lemma setLIntegral_inv_sq_Ioc {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ∫⁻ τ in Ioc a t, (ENNReal.ofReal τ)⁻¹ ^ 2 =
      (ENNReal.ofReal a)⁻¹ - (ENNReal.ofReal t)⁻¹ := by
  have hcongr : ∫⁻ τ in Ioc a t, (ENNReal.ofReal τ)⁻¹ ^ 2 =
      ∫⁻ τ in Ioc a t, ENNReal.ofReal ((τ ^ 2)⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := ha.trans hτ.1
    rw [← ENNReal.ofReal_inv_of_pos hτ0, ← ENNReal.ofReal_pow (by positivity), inv_pow]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (τ ^ 2)⁻¹) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun τ hτ ↦ ?_
    rw [uIcc_of_le hat] at hτ
    exact pow_ne_zero 2 (ha.trans_le hτ.1).ne'
  have hderiv : ∀ τ ∈ uIcc a t, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((τ ^ 2)⁻¹) τ := by
    intro τ hτ
    rw [uIcc_of_le hat] at hτ
    convert (hasDerivAt_inv (ha.trans_le hτ.1).ne').neg using 1
    ring
  have hval : ∫ τ in a..t, (τ ^ 2)⁻¹ = a⁻¹ - t⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a t)] fun τ : ℝ ↦ (τ ^ 2)⁻¹ :=
    ae_of_all _ fun _ ↦ by positivity
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hint) hnn,
    ← intervalIntegral.integral_of_le hat, hval,
    ENNReal.ofReal_sub _ (inv_nonneg.2 (ha.trans_le hat).le),
    ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_inv_of_pos (ha.trans_le hat)]

/-- **Exact logarithmic rearrangement identity.** For any measure `μ`, any `f : α → ℝ≥0∞`, and
`0 < s ≤ t`,
`μ.maximalRearrangement f s + ∫⁻ τ in Set.Ioc s t, μ.decreasingRearrangement f τ *`
`(ENNReal.ofReal τ)⁻¹ = μ.maximalRearrangement f t +`
`∫⁻ τ in Set.Ioc s t, μ.maximalRearrangement f τ * (ENNReal.ofReal τ)⁻¹`. -/
theorem maximalRearrangement_add_lintegral_decreasingRearrangement_div
    (μ : Measure α) (f : α → ℝ≥0∞) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    μ.maximalRearrangement f s +
        ∫⁻ τ in Ioc s t, μ.decreasingRearrangement f τ * (ENNReal.ofReal τ)⁻¹ =
      μ.maximalRearrangement f t +
        ∫⁻ τ in Ioc s t, μ.maximalRearrangement f τ * (ENNReal.ofReal τ)⁻¹ := by
  have ht : 0 < t := hs.trans_le hst
  set fstar := μ.decreasingRearrangement f
  have hfstar_meas : Measurable fstar := μ.measurable_decreasingRearrangement f
  have hI_eq : ∫⁻ τ in Ioc s t, μ.maximalRearrangement f τ * (ENNReal.ofReal τ)⁻¹ =
      ∫⁻ τ in Ioc s t, ∫⁻ u in Ioo 0 t,
        {p : ℝ × ℝ | p.2 < p.1}.indicator
          (fun p ↦ (ENNReal.ofReal p.1)⁻¹ ^ 2 * fstar p.2) (τ, u) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := hs.trans hτ.1
    rw [μ.maximalRearrangement_of_pos f hτ0, mul_comm _ (ENNReal.ofReal τ)⁻¹, ← mul_assoc,
      ← sq, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← lintegral_const_mul _ hfstar_meas,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext u
    have hiff : u ∈ Ioo 0 τ ↔ u ∈ Ioo 0 t ∧ u < τ :=
      ⟨fun h ↦ ⟨⟨h.1, h.2.trans_le hτ.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    by_cases hu0 : u ∈ Ioo 0 t <;> by_cases huτ : u < τ <;> simp [hiff, hu0, huτ, fstar]
  have hF_meas : Measurable fun p : ℝ × ℝ ↦
      {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun q ↦ (ENNReal.ofReal q.1)⁻¹ ^ 2 * fstar q.2) p :=
    Measurable.indicator
      (((ENNReal.measurable_ofReal.comp measurable_fst).fun_inv.pow_const 2).mul
        (hfstar_meas.comp measurable_snd))
      (measurableSet_lt measurable_snd measurable_fst)
  have htonelli : ∫⁻ τ in Ioc s t, ∫⁻ u in Ioo 0 t,
        {p : ℝ × ℝ | p.2 < p.1}.indicator
          (fun p ↦ (ENNReal.ofReal p.1)⁻¹ ^ 2 * fstar p.2) (τ, u) =
      ∫⁻ u in Ioo 0 t,
        ((ENNReal.ofReal (max s u))⁻¹ - (ENNReal.ofReal t)⁻¹) * fstar u := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hiff : ∀ τ : ℝ, τ ∈ Ioc (max s u) t ↔ τ ∈ Ioc s t ∧ u < τ := fun τ ↦ by
      simp only [mem_Ioc, max_lt_iff]; tauto
    have hswap : ∫⁻ τ in Ioc s t,
          {p : ℝ × ℝ | p.2 < p.1}.indicator
            (fun p ↦ (ENNReal.ofReal p.1)⁻¹ ^ 2 * fstar p.2) (τ, u) =
        ∫⁻ τ in Ioc (max s u) t, (ENNReal.ofReal τ)⁻¹ ^ 2 * fstar u := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext τ
      by_cases h1 : τ ∈ Ioc s t <;> by_cases h2 : u < τ <;> simp [hiff, h1, h2]
    rw [hswap, lintegral_mul_const _ (by fun_prop),
      setLIntegral_inv_sq_Ioc (lt_max_of_lt_left hs) (max_le hst hu.2.le)]
  have hft : μ.maximalRearrangement f t = ∫⁻ u in Ioo 0 t, (ENNReal.ofReal t)⁻¹ * fstar u := by
    rw [lintegral_const_mul _ hfstar_meas, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← μ.ofReal_mul_maximalRearrangement f t, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]
  have hsum : (∫⁻ u in Ioo 0 t,
        ((ENNReal.ofReal (max s u))⁻¹ - (ENNReal.ofReal t)⁻¹) * fstar u) +
      ∫⁻ u in Ioo 0 t, (ENNReal.ofReal t)⁻¹ * fstar u =
      ∫⁻ u in Ioo 0 t, (ENNReal.ofReal (max s u))⁻¹ * fstar u := by
    have hm1 : Measurable fun u ↦
        ((ENNReal.ofReal (max s u))⁻¹ - (ENNReal.ofReal t)⁻¹) * fstar u :=
      (((ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id)).fun_inv).sub
        measurable_const).mul hfstar_meas
    rw [← lintegral_add_left hm1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← add_mul, tsub_add_cancel_of_le
      (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (max_le hst hu.2.le)))]
  have hsplit : ∫⁻ u in Ioo 0 t, (ENNReal.ofReal (max s u))⁻¹ * fstar u =
      μ.maximalRearrangement f s + ∫⁻ u in Ioc s t, fstar u * (ENNReal.ofReal u)⁻¹ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hs.le hst,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    congr 1
    · rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ by rw [max_eq_left hu.2]),
        lintegral_const_mul _ hfstar_meas, ← μ.ofReal_mul_maximalRearrangement f s, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_mul]
    · exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [max_eq_right hu.1.le, mul_comm]
  calc μ.maximalRearrangement f s + ∫⁻ τ in Ioc s t, fstar τ * (ENNReal.ofReal τ)⁻¹
      = (∫⁻ u in Ioo 0 t,
          ((ENNReal.ofReal (max s u))⁻¹ - (ENNReal.ofReal t)⁻¹) * fstar u) +
          ∫⁻ u in Ioo 0 t, (ENNReal.ofReal t)⁻¹ * fstar u := by
        rw [hsum, hsplit]
    _ = μ.maximalRearrangement f t +
          ∫⁻ τ in Ioc s t, μ.maximalRearrangement f τ * (ENNReal.ofReal τ)⁻¹ := by
        rw [← htonelli, ← hI_eq, ← hft, add_comm]

/-- **Logarithmic growth bound for rearrangements.** If `0 < s ≤ t`,
`μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞`, and `f**(τ) ≤ f*(τ) + W` on `(s, t]`, then
`f**(s) ≤ f**(t) + W * ENNReal.ofReal (Real.log (t / s))`. -/
theorem maximalRearrangement_le_add_mul_log_of_forall {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hsf : μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞) {W : ℝ≥0∞}
    (hW : ∀ τ ∈ Ioc s t,
      μ.maximalRearrangement (‖f ·‖ₑ) τ ≤ μ.decreasingRearrangement (‖f ·‖ₑ) τ + W) :
    μ.maximalRearrangement (‖f ·‖ₑ) s ≤
      μ.maximalRearrangement (‖f ·‖ₑ) t + W * ENNReal.ofReal (Real.log (t / s)) := by
  set g : α → ℝ≥0∞ := (‖f ·‖ₑ)
  set I := ∫⁻ τ in Ioc s t, μ.decreasingRearrangement g τ * (ENNReal.ofReal τ)⁻¹
  have hI_fin : I ≠ ∞ := by
    have hle : I ≤ ∫⁻ _ in Ioc s t, μ.decreasingRearrangement g s * (ENNReal.ofReal s)⁻¹ := by
      refine setLIntegral_mono measurable_const fun τ hτ ↦ mul_le_mul' ?_ ?_
      · exact μ.antitone_decreasingRearrangement g hτ.1.le
      · exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hτ.1.le)
    rw [setLIntegral_const, Real.volume_Ioc] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hsf.ne
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hs).ne')) ENNReal.ofReal_ne_top) hle
  have hlog : ∫⁻ τ in Ioc s t, (ENNReal.ofReal τ)⁻¹ = ENNReal.ofReal (Real.log (t / s)) := by
    have hcongr : ∫⁻ τ in Ioc s t, (ENNReal.ofReal τ)⁻¹ =
        ∫⁻ τ in Ioc s t, ENNReal.ofReal τ⁻¹ :=
      setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
        (ENNReal.ofReal_inv_of_pos (hs.trans hτ.1)).symm
    have hint : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume s t := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun τ hτ ↦ ?_)
      rw [uIcc_of_le hst] at hτ
      exact (hs.trans_le hτ.1).ne'
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun τ : ℝ ↦ τ⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact inv_nonneg.2 (hs.trans hτ.1).le
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hint) hnn,
      ← intervalIntegral.integral_of_le hst, integral_inv_of_pos hs (hs.trans_le hst)]
  have hm_meas : Measurable fun τ ↦
      μ.decreasingRearrangement g τ * (ENNReal.ofReal τ)⁻¹ :=
    (μ.measurable_decreasingRearrangement g).mul ENNReal.measurable_ofReal.fun_inv
  have hbound : μ.maximalRearrangement g s + I ≤
      (μ.maximalRearrangement g t + W * ENNReal.ofReal (Real.log (t / s))) + I := by
    calc μ.maximalRearrangement g s + I
        = μ.maximalRearrangement g t +
            ∫⁻ τ in Ioc s t, μ.maximalRearrangement g τ * (ENNReal.ofReal τ)⁻¹ :=
          maximalRearrangement_add_lintegral_decreasingRearrangement_div μ g hs hst
      _ ≤ μ.maximalRearrangement g t +
            ∫⁻ τ in Ioc s t, (μ.decreasingRearrangement g τ + W) * (ENNReal.ofReal τ)⁻¹ := by
          refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦ ?_)
          gcongr
          exact hW τ hτ
      _ = μ.maximalRearrangement g t +
            (I + W * ∫⁻ τ in Ioc s t, (ENNReal.ofReal τ)⁻¹) := by
          simp_rw [add_mul]
          rw [lintegral_add_left hm_meas, lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv]
      _ = (μ.maximalRearrangement g t + W * ENNReal.ofReal (Real.log (t / s))) + I := by
          rw [hlog]
          abel
  exact ENNReal.le_of_add_le_add_right hI_fin hbound

/-- Corollary of `maximalRearrangement_le_add_mul_log_of_forall` with `W = weakLinftyNorm f μ`. -/
theorem maximalRearrangement_le_add_weakLinftyNorm_mul_log {E : Type*} [ENorm E]
    (f : α → E) (μ : Measure α) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hsf : μ.decreasingRearrangement (‖f ·‖ₑ) s < ∞) :
    μ.maximalRearrangement (‖f ·‖ₑ) s ≤
      μ.maximalRearrangement (‖f ·‖ₑ) t +
        weakLinftyNorm f μ * ENNReal.ofReal (Real.log (t / s)) :=
  maximalRearrangement_le_add_mul_log_of_forall f μ hs hst hsf fun _ hτ ↦
    maximalRearrangement_le_decreasingRearrangement_add_weakLinftyNorm f μ (hs.trans hτ.1)

end LogRearrangement

section BennettDeVoreSharpley

private lemma bds_movingBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x : E} {R u : ℝ} (hx : x ∈ ball x₀ R) (hu : 0 ≤ u) :
    x ∈ closedBall (u • x₀ + (1 - u) • x) (u * R) := by
  rw [mem_closedBall, dist_eq_norm]
  have hsub : x - (u • x₀ + (1 - u) • x) = u • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hu, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mem_ball.1 hx).le hu

private lemma bds_movingBall_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x : E} {R u v : ℝ} (hx : x ∈ ball x₀ R) (huv : u ≤ v) :
    closedBall (u • x₀ + (1 - u) • x) (u * R) ⊆ closedBall (v • x₀ + (1 - v) • x) (v * R) := by
  refine closedBall_subset_closedBall' ?_
  have hsub : u • x₀ + (1 - u) • x - (v • x₀ + (1 - v) • x) = (v - u) • (x - x₀) := by module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 huv), ← dist_eq_norm]
  calc u * R + (v - u) * dist x x₀ ≤ u * R + (v - u) * R := by
        gcongr
        exact (mem_ball.1 hx).le
    _ = v * R := by ring

private lemma bds_movingBall_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x : E} {R u : ℝ} (hx : x ∈ ball x₀ R) (hu : u < 1) :
    closedBall (u • x₀ + (1 - u) • x) (u * R) ⊆ ball x₀ R := by
  intro y hy
  rw [mem_closedBall] at hy
  rw [mem_ball]
  have hsub : u • x₀ + (1 - u) • x - x₀ = (1 - u) • (x - x₀) := by module
  have hcent : dist (u • x₀ + (1 - u) • x) x₀ = (1 - u) * dist x x₀ := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.le), ← dist_eq_norm]
  have hdx : dist x x₀ < R := mem_ball.1 hx
  have h1u : 0 < 1 - u := sub_pos.2 hu
  calc dist y x₀ ≤ dist y (u • x₀ + (1 - u) • x) + dist (u • x₀ + (1 - u) • x) x₀ :=
        dist_triangle _ _ _
    _ ≤ u * R + (1 - u) * dist x x₀ := add_le_add hy hcent.le
    _ < u * R + (1 - u) * R := by gcongr
    _ = R := by ring

private lemma bds_continuousOn_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {x₀ x : E} {R a : ℝ}
    (hx : x ∈ ball x₀ R) (hR : 0 < R) (ha : 0 < a) :
    ContinuousOn
      (fun u ↦ μ.real (S ∩ closedBall (u • x₀ + (1 - u) • x) (u * R)) /
        μ.real (closedBall (u • x₀ + (1 - u) • x) (u * R)))
      (Icc a 1) := by
  set D : ℝ → Set E := fun u ↦ closedBall (u • x₀ + (1 - u) • x) (u * R)
  have hg_eq : EqOn (fun u ↦ μ.real (D u))
      (fun u ↦ (u * R) ^ finrank ℝ E * μ.real (ball 0 1)) (Icc a 1) := fun u hu ↦
    μ.addHaar_real_closedBall _ (mul_nonneg (ha.le.trans hu.1) hR.le)
  have hg_cont : ContinuousOn (fun u ↦ μ.real (D u)) (Icc a 1) :=
    (Continuous.continuousOn (by fun_prop)).congr hg_eq
  have hdiff_le : ∀ {u v : ℝ}, a ≤ u → u ≤ v →
      |μ.real (S ∩ D v) - μ.real (S ∩ D u)| ≤ |μ.real (D v) - μ.real (D u)| := by
    intro u v hau huv
    have hDsub : D u ⊆ D v := bds_movingBall_mono hx huv
    have hSsub : S ∩ D u ⊆ S ∩ D v := inter_subset_inter_right S hDsub
    have hSD_fin : μ (S ∩ D v) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
    have hS1 : μ.real (S ∩ D u) ≤ μ.real (S ∩ D v) := measureReal_mono hSsub hSD_fin
    have hD1 : μ.real (D u) ≤ μ.real (D v) := measureReal_mono hDsub measure_closedBall_lt_top.ne
    rw [abs_of_nonneg (sub_nonneg.2 hS1), abs_of_nonneg (sub_nonneg.2 hD1),
      ← measureReal_sdiff hSsub (hS.inter measurableSet_closedBall) hSD_fin,
      ← measureReal_sdiff hDsub measurableSet_closedBall measure_closedBall_lt_top.ne]
    exact measureReal_mono (fun z hz ↦ ⟨hz.1.2, fun hzu ↦ hz.2 ⟨hz.1.1, hzu⟩⟩)
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hnum_cont : ContinuousOn (fun u ↦ μ.real (S ∩ D u)) (Icc a 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    obtain ⟨δ, hδ, hgu⟩ := Metric.continuousOn_iff.1 hg_cont u hu ε hε
    refine ⟨δ, hδ, fun v hv hvu ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : |μ.real (S ∩ D v) - μ.real (S ∩ D u)| ≤ |μ.real (D v) - μ.real (D u)| := by
      rcases le_total u v with huv | hvu'
      · exact hdiff_le hu.1 huv
      · rw [abs_sub_comm (μ.real (S ∩ D v)), abs_sub_comm (μ.real (D v))]
        exact hdiff_le hv.1 hvu'
    exact hdist.trans_lt (by simpa only [Real.dist_eq] using hgu v hv hvu)
  refine hnum_cont.div hg_cont fun u hu ↦ ?_
  have huR : 0 < u * R := mul_pos (ha.trans_le hu.1) hR
  exact (ENNReal.toReal_pos (measure_closedBall_pos μ _ huR).ne'
    measure_closedBall_lt_top.ne).ne'

private lemma bds_exists_half_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hS_meas : MeasurableSet S) {x₀ x : E} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ ball x₀ R) (hS_sub : S ⊆ ball x₀ R)
    (hS_half : μ S < 2⁻¹ * μ (ball x₀ R))
    (hlim : Tendsto
      (fun u ↦ μ (S ∩ closedBall (u • x₀ + (1 - u) • x) (u * R)) /
        μ (closedBall (u • x₀ + (1 - u) • x) (u * R)))
      (𝓝[>] 0) (𝓝 1)) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      μ (S ∩ closedBall (u • x₀ + (1 - u) • x) (u * R)) =
        2⁻¹ * μ (closedBall (u • x₀ + (1 - u) • x) (u * R)) := by
  set D : ℝ → Set E := fun u ↦ closedBall (u • x₀ + (1 - u) • x) (u * R)
  set φ : ℝ → ℝ := fun u ↦ μ.real (S ∩ D u) / μ.real (D u)
  have hlim_real : Tendsto (fun u ↦ (μ (S ∩ D u) / μ (D u)).toReal) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 / 2 < (μ (S ∩ D u) / μ (D u)).toReal :=
    hlim_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨a, ha_gt, ha_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have ha_φ : 1 / 2 < φ a := by
    simpa only [φ, measureReal_def, ENNReal.toReal_div] using ha_gt
  have hD1_ae : D 1 =ᵐ[μ] ball x₀ R := by
    simpa only [D, one_smul, sub_self, zero_smul, add_zero, one_mul] using
      μ.addHaar_closedBall_ae_eq_ball x₀ R
  have hSD1_eq : μ.real (S ∩ D 1) = μ.real S := by
    rw [measureReal_def, measure_congr (Filter.EventuallyEqSet.inter .rfl hD1_ae),
      inter_eq_self_of_subset_left hS_sub, ← measureReal_def]
  have hD1_eq : μ.real (D 1) = μ.real (ball x₀ R) := by
    rw [measureReal_def, measure_congr hD1_ae, ← measureReal_def]
  have hB0 : 0 < μ.real (ball x₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos μ x₀ hR).ne' measure_ball_lt_top.ne
  have hφ1 : φ 1 < 1 / 2 := by
    simp only [φ, hSD1_eq, hD1_eq]
    have hlt_real : μ.real S < (2⁻¹ * μ (ball x₀ R)).toReal :=
      ENNReal.toReal_strict_mono
        (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne) hS_half
    rw [ENNReal.toReal_mul, show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num,
      ← measureReal_def] at hlt_real
    rw [div_lt_iff₀ hB0]
    linarith [hlt_real]
  have hcont : ContinuousOn φ (Icc a 1) :=
    bds_continuousOn_ratio hS_meas hx hR ha_Ioo.1
  have hmem : (1 / 2 : ℝ) ∈ Icc (φ 1) (φ a) := ⟨hφ1.le, ha_φ.le⟩
  obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc' ha_Ioo.2.le hcont hmem
  have hu_ne_1 : u ≠ 1 := fun h ↦ by linarith [h ▸ hu_eq, hφ1]
  have hu_pos : 0 < u := ha_Ioo.1.trans_le hu_Icc.1
  have hu_lt : u < 1 := lt_of_le_of_ne hu_Icc.2 hu_ne_1
  refine ⟨u, ⟨hu_pos, hu_lt⟩, ?_⟩
  have hDu_pos : 0 < μ.real (D u) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ (mul_pos hu_pos hR)).ne'
      measure_closedBall_lt_top.ne
  have hreal_eq : μ.real (S ∩ D u) = 2⁻¹ * μ.real (D u) := by
    have hdiv := (div_eq_iff hDu_pos.ne').1 hu_eq
    linarith
  have hSDu_top : μ (S ∩ D u) ≠ ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal hSDu_top, ← measureReal_def, hreal_eq,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

private lemma bds_sub_le_of_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ y : E} {R r : ℝ} (hr : 0 < r)
    (hB_sub : closedBall y r ⊆ ball x₀ R) {c : ℝ≥0∞} {S : Set E} (hS_meas : MeasurableSet S)
    (hS_le : ∀ z ∈ ball x₀ R \ S, ‖f z‖ₑ ≤ c)
    (h_half : μ (S ∩ closedBall y r) = 2⁻¹ * μ (closedBall y r)) :
    ∫⁻ z in S ∩ closedBall y (4 * r), (‖f z‖ₑ - c) ∂μ ≤
      (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
        TauCeti.bmoSeminorm f μ * μ (S ∩ closedBall y r) := by
  set n := finrank ℝ E
  set B : Set E := closedBall y r
  set Bstar : Set E := closedBall y (4 * r)
  set c_avg : F := ⨍ z in Bstar, f z ∂μ
  have hB_pos : μ B ≠ 0 := (measure_closedBall_pos μ y hr).ne'
  have hB_top : μ B ≠ ∞ := measure_closedBall_lt_top.ne
  have hBstar_pos : μ Bstar ≠ 0 := (measure_closedBall_pos μ y (by positivity)).ne'
  have hBstar_top : μ Bstar ≠ ∞ := measure_closedBall_lt_top.ne
  have hBstar_eq : μ Bstar = 4 ^ n * μ B := by
    dsimp only [Bstar, B]
    rw [μ.addHaar_closedBall y (by positivity), μ.addHaar_closedBall y hr.le,
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_four,
      ENNReal.ofReal_ofNat, mul_assoc]
  have hBs_eq : μ (B \ S) = 2⁻¹ * μ B := by
    have hdiff : B \ S = B \ (S ∩ B) := by ext z; simp
    rw [hdiff, measure_sdiff inter_subset_right
        (hS_meas.inter measurableSet_closedBall).nullMeasurableSet
        ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne,
      h_half,
      show μ B - 2⁻¹ * μ B = (2⁻¹ * μ B + 2⁻¹ * μ B) - 2⁻¹ * μ B by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]]
    exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top (by finiteness) hB_top)
  have hBs_pos : μ (B \ S) ≠ 0 := hBs_eq ▸ mul_ne_zero (by simp) hB_pos
  have hBs_top : μ (B \ S) ≠ ∞ := hBs_eq ▸ ENNReal.mul_ne_top (by simp) hB_top
  have hBstar_bs : μ Bstar = 2 * 4 ^ n * μ (B \ S) := by
    rw [hBstar_eq, hBs_eq, show 2 * 4 ^ n * (2⁻¹ * μ B) = (2 * 2⁻¹) * (4 ^ n * μ B) by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hBstar_sb : μ Bstar = 2 * 4 ^ n * μ (S ∩ B) := by
    rw [hBstar_eq, h_half, show 2 * 4 ^ n * (2⁻¹ * μ B) = (2 * 2⁻¹) * (4 ^ n * μ B) by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hint_bmo : ∫⁻ z in Bstar, ‖f z - c_avg‖ₑ ∂μ ≤ μ Bstar * TauCeti.bmoSeminorm f μ := by
    have hae : Bstar =ᵐ[μ] ball y (4 * r) := μ.addHaar_closedBall_ae_eq_ball y (4 * r)
    have havg_eq : c_avg = ⨍ z in ball y (4 * r), f z ∂μ := by
      simp only [c_avg, Measure.restrict_congr_set hae]
    have hlavg : ⨍⁻ z in Bstar, ‖f z - c_avg‖ₑ ∂μ ≤ TauCeti.bmoSeminorm f μ := by
      rw [Measure.restrict_congr_set hae, havg_eq]
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y (4 * r)
    rwa [setLAverage_eq, ENNReal.div_le_iff hBstar_pos hBstar_top, mul_comm] at hlavg
  have havg_sub : ‖c_avg‖ₑ - c ≤ 2 * 4 ^ n * TauCeti.bmoSeminorm f μ := by
    have hpt : ∀ z ∈ B \ S, ‖c_avg‖ₑ - c ≤ ‖f z - c_avg‖ₑ := fun z hz ↦ by
      refine tsub_le_iff_right.2 ?_
      calc ‖c_avg‖ₑ = ‖(c_avg - f z) + f z‖ₑ := by simp
        _ ≤ ‖f z - c_avg‖ₑ + ‖f z‖ₑ := by rw [← eNorm_sub_rev]; exact eNorm_add_le _ _
        _ ≤ ‖f z - c_avg‖ₑ + c := add_le_add le_rfl (hS_le z ⟨hB_sub hz.1, hz.2⟩)
    have hbound : μ (B \ S) * (‖c_avg‖ₑ - c) ≤
        μ (B \ S) * (2 * 4 ^ n * TauCeti.bmoSeminorm f μ) := calc
      μ (B \ S) * (‖c_avg‖ₑ - c) = ∫⁻ _ in B \ S, (‖c_avg‖ₑ - c) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in B \ S, ‖f z - c_avg‖ₑ ∂μ :=
          setLIntegral_mono' (measurableSet_closedBall.diff hS_meas) hpt
      _ ≤ ∫⁻ z in Bstar, ‖f z - c_avg‖ₑ ∂μ :=
          lintegral_mono_set (sdiff_subset.trans (closedBall_subset_closedBall (by linarith)))
      _ ≤ μ Bstar * TauCeti.bmoSeminorm f μ := hint_bmo
      _ = μ (B \ S) * (2 * 4 ^ n * TauCeti.bmoSeminorm f μ) := by rw [hBstar_bs]; ring
    exact (ENNReal.mul_le_mul_iff_right hBs_pos hBs_top).1 hbound
  calc ∫⁻ z in S ∩ Bstar, (‖f z‖ₑ - c) ∂μ
      ≤ ∫⁻ z in Bstar, (‖f z‖ₑ - c) ∂μ := lintegral_mono_set inter_subset_right
    _ ≤ ∫⁻ z in Bstar, (‖f z - c_avg‖ₑ + (‖c_avg‖ₑ - c)) ∂μ :=
        lintegral_mono fun z ↦ tsub_le_iff_right.2 <| calc
          ‖f z‖ₑ = ‖(f z - c_avg) + c_avg‖ₑ := by simp
          _ ≤ ‖f z - c_avg‖ₑ + ‖c_avg‖ₑ := eNorm_add_le _ _
          _ ≤ ‖f z - c_avg‖ₑ + (‖c_avg‖ₑ - c) + c := by
              rw [add_assoc]; exact add_le_add le_rfl le_tsub_add
    _ = (∫⁻ z in Bstar, ‖f z - c_avg‖ₑ ∂μ) + μ Bstar * (‖c_avg‖ₑ - c) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm (‖c_avg‖ₑ - c)]
    _ ≤ μ Bstar * TauCeti.bmoSeminorm f μ +
          μ Bstar * (2 * 4 ^ n * TauCeti.bmoSeminorm f μ) := by gcongr
    _ = (2 * 4 ^ n * (1 + 2 * 4 ^ n) : ℝ≥0∞) * TauCeti.bmoSeminorm f μ * μ (S ∩ B) := by
        rw [← mul_add, hBstar_sb]; ring

private theorem maximalRearrangement_indicator_ball_le_of_stronglyMeasurable
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hfm : StronglyMeasurable f) (x₀ : E) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (ht_half : ENNReal.ofReal t < 2⁻¹ * μ (ball x₀ R)) :
    μ.maximalRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t ≤
      μ.decreasingRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t +
        (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
          TauCeti.bmoSeminorm f μ := by
  set n := finrank ℝ E
  set C : ℝ≥0∞ := 2 * 4 ^ n * (1 + 2 * 4 ^ n)
  set g : E → ℝ≥0∞ := fun y ↦ ‖(ball x₀ R).indicator f y‖ₑ
  set c : ℝ≥0∞ := μ.decreasingRearrangement g t
  rcases eq_or_ne c ∞ with hc_top | _
  · rw [hc_top]
    simp
  rcases eq_or_ne (TauCeti.bmoSeminorm f μ) ∞ with htop | _
  · have hC0 : C ≠ 0 := by positivity
    rw [htop, ENNReal.mul_top hC0, add_top]
    exact le_top
  have hg_meas : Measurable g := (hfm.indicator measurableSet_ball).eNorm
  set S : Set E := {y | c < g y}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg_meas
  have hS_sub : S ⊆ ball x₀ R := fun y hy ↦ by
    by_contra hyn; simp [S, g, hyn] at hy
  have hS_le_t : μ S ≤ ENNReal.ofReal t := μ.measure_setOf_decreasingRearrangement_lt_le g t
  have hS_half : μ S < 2⁻¹ * μ (ball x₀ R) := hS_le_t.trans_lt ht_half
  have hS_le_outside : ∀ z ∈ ball x₀ R \ S, ‖f z‖ₑ ≤ c := fun z hz ↦ by
    have hgz : ¬ c < g z := hz.2
    simpa [g, hz.1] using not_lt.1 hgz
  set cent : E → ℝ → E := fun x u ↦ u • x₀ + (1 - u) • x
  set T : Set E := {x ∈ S | Tendsto
    (fun u ↦ μ (S ∩ closedBall (cent x u) (u * R)) / μ (closedBall (cent x u) (u * R)))
    (𝓝[>] 0) (𝓝 1)}
  have hT_sub : T ⊆ S := fun _ hx ↦ hx.1
  have hS_diff_T : μ (S \ T) = 0 := by
    have hae_T : ∀ᵐ x ∂μ.restrict S, x ∈ T := by
      filter_upwards [ae_restrict_mem hS_meas,
        IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μ) S 1] with x hxS hdens
      refine ⟨hxS, hdens (cent x) (fun u ↦ u * R) ?_ ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [zero_mul] using
            ((continuous_mul_const R).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact mul_pos hu hR
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        rw [one_mul]; exact bds_movingBall_mem (hS_sub hxS) hu.le
    have h0 : (μ.restrict S) Tᶜ = 0 := ae_iff.1 hae_T
    rwa [Measure.restrict_apply₀' hS_meas.nullMeasurableSet, ← sdiff_eq_compl_inter] at h0
  have h_u : ∀ x ∈ T, ∃ u ∈ Ioo (0 : ℝ) 1,
      μ (S ∩ closedBall (cent x u) (u * R)) = 2⁻¹ * μ (closedBall (cent x u) (u * R)) :=
    fun x hx ↦ bds_exists_half_density hS_meas hR (hS_sub hx.1) hS_sub hS_half hx.2
  classical
  choose u hu_mem hu_half using fun x : T ↦ h_u x.1 x.2
  let u0 : E → ℝ := fun x ↦ if hx : x ∈ T then u ⟨x, hx⟩ else 0
  have hu0_pos : ∀ x ∈ T, 0 < u0 x := fun x hx ↦ by simpa [u0, hx] using (hu_mem ⟨x, hx⟩).1
  have hu0_lt : ∀ x ∈ T, u0 x < 1 := fun x hx ↦ by simpa [u0, hx] using (hu_mem ⟨x, hx⟩).2
  have hu0_half : ∀ x ∈ T,
      μ (S ∩ closedBall (cent x (u0 x)) (u0 x * R)) =
        2⁻¹ * μ (closedBall (cent x (u0 x)) (u0 x * R)) := fun x hx ↦ by
    simpa [u0, hx] using hu_half ⟨x, hx⟩
  obtain ⟨U, hUT, hU_disj, hU_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T
      (fun x ↦ cent x (u0 x)) (fun x ↦ u0 x * R) R
      (fun x hx ↦ mul_le_of_le_one_left hR.le (hu0_lt x hx).le) 4 (by norm_num)
  have hU_count : U.Countable := hU_disj.countable_of_nonempty_interior fun y hy ↦
    ⟨cent y (u0 y), mem_interior_iff_mem_nhds.2
      (closedBall_mem_nhds _ (mul_pos (hu0_pos y (hUT hy)) hR))⟩
  have hT_cov : T ⊆ ⋃ y ∈ U, (S ∩ closedBall (cent y (u0 y)) (4 * (u0 y * R))) := fun x hxT ↦ by
    obtain ⟨y, hyU, hxy⟩ := hU_cov x hxT
    exact mem_biUnion hyU ⟨hxT.1, hxy (bds_movingBall_mem (hS_sub hxT.1) (hu0_pos x hxT).le)⟩
  have : Countable U := hU_count.to_subtype
  have hS_sub_int : ∫⁻ z in S, (‖f z‖ₑ - c) ∂μ ≤
      C * TauCeti.bmoSeminorm f μ * ENNReal.ofReal t := by
    have hST_eq : ∫⁻ z in S, (‖f z‖ₑ - c) ∂μ = ∫⁻ z in T, (‖f z‖ₑ - c) ∂μ := by
      have hsub_le : ∫⁻ z in S, (‖f z‖ₑ - c) ∂μ ≤
          (∫⁻ z in T, (‖f z‖ₑ - c) ∂μ) + ∫⁻ z in S \ T, (‖f z‖ₑ - c) ∂μ :=
        (lintegral_mono_set fun z hz ↦ by
          by_cases hzt : z ∈ T <;> [exact Or.inl hzt; exact Or.inr ⟨hz, hzt⟩]).trans
          (lintegral_union_le _ _ _)
      rw [setLIntegral_measure_zero _ _ hS_diff_T, add_zero] at hsub_le
      exact le_antisymm hsub_le (lintegral_mono_set hT_sub)
    have hsum_meas : (∑' y : U, μ (S ∩ closedBall (cent y.1 (u0 y.1)) (u0 y.1 * R))) ≤
        ENNReal.ofReal t := by
      rw [← measure_biUnion hU_count (hU_disj.mono fun _ ↦ inter_subset_right)
        fun _ _ ↦ hS_meas.inter measurableSet_closedBall]
      exact (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)).trans hS_le_t
    calc ∫⁻ z in S, (‖f z‖ₑ - c) ∂μ
        = ∫⁻ z in T, (‖f z‖ₑ - c) ∂μ := hST_eq
      _ ≤ ∫⁻ z in ⋃ y : U, (S ∩ closedBall (cent y.1 (u0 y.1)) (4 * (u0 y.1 * R))),
            (‖f z‖ₑ - c) ∂μ := lintegral_mono_set (by simpa only [biUnion_eq_iUnion] using hT_cov)
      _ ≤ ∑' y : U, ∫⁻ z in S ∩ closedBall (cent y.1 (u0 y.1)) (4 * (u0 y.1 * R)),
            (‖f z‖ₑ - c) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' y : U, C * TauCeti.bmoSeminorm f μ *
            μ (S ∩ closedBall (cent y.1 (u0 y.1)) (u0 y.1 * R)) := tsum_le_tsum fun y ↦
          bds_sub_le_of_ball (mul_pos (hu0_pos y.1 (hUT y.2)) hR)
            (bds_movingBall_subset_ball (hS_sub (hUT y.2).1) (hu0_lt y.1 (hUT y.2)))
            hS_meas hS_le_outside (hu0_half y.1 (hUT y.2))
      _ = C * TauCeti.bmoSeminorm f μ *
            ∑' y : U, μ (S ∩ closedBall (cent y.1 (u0 y.1)) (u0 y.1 * R)) := ENNReal.tsum_mul_left
      _ ≤ C * TauCeti.bmoSeminorm f μ * ENNReal.ofReal t := by gcongr
  have htot : ∫⁻ z, (g z - c) ∂μ = ∫⁻ z in S, (‖f z‖ₑ - c) ∂μ := by
    have hsub : ∫⁻ z, (g z - c) ∂μ = ∫⁻ z in S, (g z - c) ∂μ := by
      rw [← lintegral_indicator hS_meas]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ S
      · simp [hz]
      · have hle : g z ≤ c := not_lt.1 (hz : ¬ c < g z)
        simp [hz, tsub_eq_zero_of_le hle]
    rw [hsub]
    exact setLIntegral_congr_fun hS_meas fun z hz ↦ by simp [g, hS_sub hz]
  have hmul : ENNReal.ofReal t * μ.maximalRearrangement g t ≤
      ENNReal.ofReal t * (c + C * TauCeti.bmoSeminorm f μ) := by
    calc ENNReal.ofReal t * μ.maximalRearrangement g t
        = ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement g s :=
          μ.ofReal_mul_maximalRearrangement g t
      _ = (∫⁻ z, (g z - c) ∂μ) + ENNReal.ofReal t * c :=
          μ.lintegral_decreasingRearrangement_eq_lintegral_sub hg_meas.aemeasurable t
      _ ≤ C * TauCeti.bmoSeminorm f μ * ENNReal.ofReal t + ENNReal.ofReal t * c := by
          rw [htot]
          exact add_le_add hS_sub_int le_rfl
      _ = ENNReal.ofReal t * (c + C * TauCeti.bmoSeminorm f μ) := by ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).1 hmul

/-- **Local Bennett–DeVore–Sharpley inequality.** For a locally integrable function `f` on a
finite-dimensional normed space with additive Haar measure `μ`, any ball `B(x₀, R)` with `R > 0`,
and any `t > 0` with `ENNReal.ofReal t < 2⁻¹ * μ (ball x₀ R)`,
`μ.maximalRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t ≤`
`μ.decreasingRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t +`
`(2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E)) * TauCeti.bmoSeminorm f μ`. -/
theorem maximalRearrangement_indicator_ball_le_decreasingRearrangement_add_bmoSeminorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LocallyIntegrable f μ) (x₀ : E) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (ht_half : ENNReal.ofReal t < 2⁻¹ * μ (ball x₀ R)) :
    μ.maximalRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t ≤
      μ.decreasingRearrangement (‖(ball x₀ R).indicator f ·‖ₑ) t +
        (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
          TauCeti.bmoSeminorm f μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hball : ball x₀ R = univ := eq_univ_of_forall fun y ↦ by
      rw [mem_ball, Subsingleton.elim y x₀, dist_self]
      exact hR
    have hconst : (fun y : E ↦ ‖(ball x₀ R).indicator f y‖ₑ) =
        (univ : Set E).indicator fun _ ↦ ‖f x₀‖ₑ := by
      ext y
      rw [Subsingleton.elim y x₀, hball]
      simp
    have ht_univ : ENNReal.ofReal t < μ (univ : Set E) := by
      rw [← hball]
      exact ht_half.trans_le (mul_le_of_le_one_left' (by norm_num))
    rw [hconst, μ.maximalRearrangement_indicator, μ.decreasingRearrangement_indicator,
      ite_eq_right ht.not_ge, ite_eq_left ht_univ, min_eq_left ht_univ.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]
    exact le_self_add
  · set f₀ := hf.aestronglyMeasurable.mk f
    have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    have hind_ae : (‖(ball x₀ R).indicator f ·‖ₑ) =ᵐ[μ] (‖(ball x₀ R).indicator f₀ ·‖ₑ) := by
      filter_upwards [hf_ae] with y hy
      by_cases hyB : y ∈ ball x₀ R <;> simp [hyB, hy]
    rw [μ.maximalRearrangement_congr_ae hind_ae, μ.decreasingRearrangement_congr_ae hind_ae,
      TauCeti.bmoSeminorm_congr_ae hf_ae]
    exact maximalRearrangement_indicator_ball_le_of_stronglyMeasurable
      hf.aestronglyMeasurable.stronglyMeasurable_mk x₀ hR ht ht_half

/-- **Global Bennett–DeVore–Sharpley inequality.** On a nontrivial finite-dimensional real normed
space with additive Haar measure `μ`, every locally integrable function `f` satisfies
`f**(t) ≤ f*(t) + 2 * 4ⁿ * (1 + 2 * 4ⁿ) * ‖f‖_{BMO}` for all `t > 0`. The nontriviality assumption
`[Nontrivial E]` is necessary since a nonzero constant on a finite-measure space has vanishing BMO
seminorm while `f**(t) > 0 = f*(t)` for `t ≥ μ(univ)`. -/
theorem maximalRearrangement_le_decreasingRearrangement_add_bmoSeminorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LocallyIntegrable f μ) {t : ℝ} (ht : 0 < t) :
    μ.maximalRearrangement (‖f ·‖ₑ) t ≤
      μ.decreasingRearrangement (‖f ·‖ₑ) t +
        (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
          TauCeti.bmoSeminorm f μ := by
  set g : E → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ
  set gk : ℕ → E → ℝ≥0∞ := fun k x ↦ ‖(ball (0 : E) (k + 1 : ℝ)).indicator f x‖ₑ
  have hmono_k : Monotone gk := fun i j hij x ↦ by
    by_cases hxi : x ∈ ball (0 : E) (i + 1 : ℝ)
    · have hxj : x ∈ ball (0 : E) (j + 1 : ℝ) :=
        ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1) hxi
      simp [gk, hxi, hxj]
    · simp [gk, hxi]
  have hle_g : ∀ k : ℕ, gk k ≤ g := fun k x ↦ by
    by_cases hxk : x ∈ ball (0 : E) (k + 1 : ℝ) <;> simp [gk, g, hxk]
  have hiSup_dec : ∀ s : ℝ, μ.decreasingRearrangement g s =
      ⨆ k : ℕ, μ.decreasingRearrangement (gk k) s := fun s ↦ by
    refine le_antisymm ?_ (iSup_le fun k ↦ μ.decreasingRearrangement_mono (hle_g k) s)
    rw [μ.decreasingRearrangement_def]
    refine iSup₂_le fun c hc ↦ ?_
    have hset_mono : Monotone fun k : ℕ ↦ {x : E | c < gk k x} := fun i j hij x hx ↦
      lt_of_lt_of_le hx (hmono_k hij x)
    have hUnion : {x : E | c < g x} = ⋃ k : ℕ, {x : E | c < gk k x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        have hxB : x ∈ ball (0 : E) (k + 1 : ℝ) := by
          rw [mem_ball_zero_iff]
          linarith
        exact ⟨k, by simpa [gk, hxB] using hx⟩
      · rintro ⟨k, hk⟩
        exact lt_of_lt_of_le hk (hle_g k x)
    rw [hUnion, hset_mono.measure_iUnion] at hc
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hc
    exact le_iSup_of_le k (μ.lt_decreasingRearrangement_iff.2 hk).le
  have hiSup_max : μ.maximalRearrangement g t = ⨆ k : ℕ, μ.maximalRearrangement (gk k) t := by
    have hmul : ENNReal.ofReal t * μ.maximalRearrangement g t =
        ENNReal.ofReal t * ⨆ k : ℕ, μ.maximalRearrangement (gk k) t := by
      rw [μ.ofReal_mul_maximalRearrangement g t, ENNReal.mul_iSup]
      simp_rw [μ.ofReal_mul_maximalRearrangement]
      rw [← lintegral_iSup (fun k ↦ μ.measurable_decreasingRearrangement (gk k))
        (fun i j hij ↦ μ.decreasingRearrangement_mono (hmono_k hij))]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hiSup_dec s
    rw [mul_comm (ENNReal.ofReal t), mul_comm (ENNReal.ofReal t)] at hmul
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).1 hmul
  have hω_pos : 0 < (2⁻¹ * μ (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (mul_ne_zero (by simp) (measure_ball_pos μ 0 one_pos).ne')
      (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (t / (2⁻¹ * μ (ball (0 : E) 1)).toReal)
  have hk₀_half : ENNReal.ofReal t < 2⁻¹ * μ (ball (0 : E) (k₀ + 1 : ℝ)) := by
    have ht_lt : t < (k₀ + 1 : ℝ) * (2⁻¹ * μ (ball (0 : E) 1)).toReal := by
      have h1 : t / (2⁻¹ * μ (ball (0 : E) 1)).toReal < (k₀ + 1 : ℝ) := by linarith
      exact (div_lt_iff₀ hω_pos).1 h1
    have hpow : (k₀ + 1 : ℝ) ≤ (k₀ + 1 : ℝ) ^ finrank ℝ E := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k₀ + 1)
        (Nat.succ_le_of_lt finrank_pos)
    have hlt_real : t < ((k₀ + 1 : ℝ) ^ finrank ℝ E) * (2⁻¹ * μ (ball (0 : E) 1)).toReal :=
      ht_lt.trans_le (mul_le_mul_of_nonneg_right hpow hω_pos.le)
    calc ENNReal.ofReal t
        < ENNReal.ofReal (((k₀ + 1 : ℝ) ^ finrank ℝ E) * (2⁻¹ * μ (ball (0 : E) 1)).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt_real
      _ = ENNReal.ofReal ((k₀ + 1 : ℝ) ^ finrank ℝ E) * (2⁻¹ * μ (ball (0 : E) 1)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)]
      _ = 2⁻¹ * μ (ball (0 : E) (k₀ + 1 : ℝ)) := by
          rw [μ.addHaar_ball_of_pos 0 (by positivity : (0 : ℝ) < k₀ + 1)]
          ring
  rw [hiSup_max]
  refine iSup_le fun k ↦ ?_
  set m := max k k₀
  have hkm : μ.maximalRearrangement (gk k) t ≤ μ.maximalRearrangement (gk m) t :=
    μ.maximalRearrangement_mono (hmono_k (le_max_left k k₀)) t
  have hm_half : ENNReal.ofReal t < 2⁻¹ * μ (ball (0 : E) (m + 1 : ℝ)) := by
    have hm_le : (k₀ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (le_max_right k k₀) 1
    exact hk₀_half.trans_le (mul_le_mul_right (measure_mono (ball_subset_ball hm_le)) _)
  have hloc := maximalRearrangement_indicator_ball_le_decreasingRearrangement_add_bmoSeminorm
    hf (0 : E) (by positivity : (0 : ℝ) < m + 1) ht hm_half
  have hdec : μ.decreasingRearrangement (gk m) t ≤ μ.decreasingRearrangement g t :=
    μ.decreasingRearrangement_mono (hle_g m) t
  exact hkm.trans (hloc.trans (add_le_add hdec le_rfl))

/-- **Bennett–DeVore–Sharpley weak-`L^∞` BMO bound:** `weakLinftyNorm f μ ≤ C(n) * ‖f‖_{BMO}`
for every locally integrable function on a nontrivial finite-dimensional real normed space whose
decreasing rearrangement is finite on `(0, ∞)`. -/
theorem weakLinftyNorm_le_mul_bmoSeminorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LocallyIntegrable f μ)
    (hf_fin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) :
    weakLinftyNorm f μ ≤
      (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
        TauCeti.bmoSeminorm f μ :=
  weakLinftyNorm_le hf_fin fun _ ht ↦
    tsub_le_iff_left.2 (maximalRearrangement_le_decreasingRearrangement_add_bmoSeminorm hf ht)

/-- Every BMO function on a nontrivial finite-dimensional real normed space with finite
decreasing rearrangement on `(0, ∞)` belongs to weak-`L^∞`. -/
theorem MemWeakLinfty.of_memBMO
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : TauCeti.MemBMO f μ)
    (hf_fin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖f ·‖ₑ) t < ∞) :
    MemWeakLinfty f μ :=
  ⟨hf.locallyIntegrable.aestronglyMeasurable, hf_fin,
    (weakLinftyNorm_le_mul_bmoSeminorm hf.locallyIntegrable hf_fin).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hf.bmoSeminorm_lt_top)⟩

/-- Every integrable BMO function on a nontrivial finite-dimensional real normed space belongs
unconditionally to weak-`L^∞`. -/
theorem MemWeakLinfty.of_memBMO_of_integrable
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : TauCeti.MemBMO f μ) (hf_int : Integrable f μ) :
    MemWeakLinfty f μ :=
  MemWeakLinfty.of_memBMO hf fun _ ht ↦
    decreasingRearrangement_lt_top_of_integrable hf_int ht

/-- **Ball-localized Bennett–DeVore–Sharpley membership:** for every `f ∈ BMO(μ)` and every
nonempty ball `B(x₀, R)` (`R > 0`), the ball restriction `(ball x₀ R).indicator f` belongs to
weak-`L^∞` unconditionally without any global rearrangement finiteness assumption. -/
theorem MemWeakLinfty.indicator_ball_of_memBMO
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : TauCeti.MemBMO f μ) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    MemWeakLinfty ((ball x₀ R).indicator f) μ := by
  set g : E → F := (ball x₀ R).indicator f
  have hloc : LocallyIntegrable f μ := hf.locallyIntegrable
  have hg_intOn : IntegrableOn f (ball x₀ R) μ :=
    (hloc.integrableOn_isCompact (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  have hg_int : Integrable g μ := hg_intOn.integrable_indicator measurableSet_ball
  have hg_lint : ∫⁻ x, ‖g x‖ₑ ∂μ < ∞ := by
    simpa [hasFiniteIntegral_def] using hg_int.hasFiniteIntegral
  have hg_fin : ∀ t : ℝ, 0 < t → μ.decreasingRearrangement (‖g ·‖ₑ) t < ∞ := fun _ ht ↦
    decreasingRearrangement_lt_top_of_integrable hg_int ht
  set c_half : ℝ≥0∞ := 2⁻¹ * μ (ball x₀ R)
  have hc_pos : 0 < c_half :=
    ENNReal.mul_pos (by simp) (measure_ball_pos μ x₀ hR).ne'
  set C : ℝ≥0∞ := (2 * 4 ^ finrank ℝ E * (1 + 2 * 4 ^ finrank ℝ E) : ℝ≥0∞) *
    TauCeti.bmoSeminorm f μ
  set M : ℝ≥0∞ := max C (c_half⁻¹ * ∫⁻ x, ‖g x‖ₑ ∂μ)
  have hC_lt : C < ∞ := ENNReal.mul_lt_top (by finiteness) hf.bmoSeminorm_lt_top
  have hM_lt : M < ∞ :=
    max_lt hC_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hc_pos) hg_lint)
  refine ⟨hg_int.aestronglyMeasurable, hg_fin,
    (weakLinftyNorm_le hg_fin fun t ht ↦ ?_).trans_lt hM_lt⟩
  by_cases ht_half : ENNReal.ofReal t < c_half
  · refine (tsub_le_iff_left.2 ?_).trans (le_max_left _ _)
    simpa only [g, C] using
      maximalRearrangement_indicator_ball_le_decreasingRearrangement_add_bmoSeminorm
        hloc x₀ hR ht ht_half
  · have hle_t : c_half ≤ ENNReal.ofReal t := not_lt.1 ht_half
    have hinv_le : (ENNReal.ofReal t)⁻¹ ≤ c_half⁻¹ := ENNReal.inv_le_inv.2 hle_t
    have hmax_le : μ.maximalRearrangement (‖g ·‖ₑ) t ≤ c_half⁻¹ * ∫⁻ x, ‖g x‖ₑ ∂μ := by
      rw [μ.maximalRearrangement_of_pos _ ht]
      calc (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (‖g ·‖ₑ) s
          ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioi 0, μ.decreasingRearrangement (‖g ·‖ₑ) s := by
            gcongr
            exact Ioc_subset_Ioi_self
        _ = (ENNReal.ofReal t)⁻¹ * ∫⁻ x, ‖g x‖ₑ ∂μ := by
            rw [μ.lintegral_decreasingRearrangement hg_int.aestronglyMeasurable.eNorm]
        _ ≤ c_half⁻¹ * ∫⁻ x, ‖g x‖ₑ ∂μ := by gcongr
    exact (tsub_le_self.trans hmax_le).trans (le_max_right _ _)

end BennettDeVoreSharpley

section ConcentricAndJohnNirenberg

/-- **Concentric ball average drift in BMO for general radii.** If `0 < r ≤ R`, then
`‖⨍_{B(c, r)} b - ⨍_{B(c, R)} b‖ₑ ≤ 2ⁿ (log (R / r) / log 2 + 2) ‖b‖_{BMO}`. -/
theorem enorm_setAverage_ball_sub_setAverage_ball_le_log
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : E → F} (hb : AEStronglyMeasurable b μ) (c : E) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c R, b y ∂μ‖ₑ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * (Real.log (R / r) / Real.log 2 + 2)) *
        TauCeti.bmoSeminorm b μ := by
  set n := finrank ℝ E
  set j : ℕ := Nat.floor (Real.log (R / r) / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : 1 ≤ R / r := (one_le_div hr).2 hrR
  have hratio_nonneg : 0 ≤ Real.log (R / r) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hdiv) hlog2.le
  have hj_le : (j : ℝ) ≤ Real.log (R / r) / Real.log 2 := Nat.floor_le hratio_nonneg
  have hj_lt : Real.log (R / r) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : (2 : ℝ) ^ j ≤ R / r := by
    calc (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
      _ ≤ Real.exp (Real.log (R / r)) := Real.exp_le_exp.2 ((le_div_iff₀ hlog2).1 hj_le)
      _ = R / r := Real.exp_log (one_pos.trans_le hdiv)
  have hlt_pow : R / r < (2 : ℝ) ^ (j + 1) := by
    calc R / r = Real.exp (Real.log (R / r)) := (Real.exp_log (one_pos.trans_le hdiv)).symm
      _ < Real.exp (((j : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.2 ((div_lt_iff₀ hlog2).1 hj_lt)
      _ = (2 : ℝ) ^ (j + 1) := by rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log two_pos]
  have hr2j_le_R : 2 ^ j * r ≤ R := (le_div_iff₀ hr).1 hpow_le
  have hR_lt_2j1 : R < 2 * (2 ^ j * r) := by
    have h := (div_lt_iff₀ hr).1 hlt_pow; rw [pow_succ'] at h; linarith
  have hr2j : 0 < 2 ^ j * r := by positivity
  have htri (u v w : F) : ‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ := by
    simpa only [eDist_eq_eNorm_sub] using edist_triangle u v w
  have hstep : ∀ ρ : ℝ, 0 < ρ →
      ‖(⨍ y in ball c ρ, b y ∂μ) - ⨍ y in ball c (2 * ρ), b y ∂μ‖ₑ ≤
        2 ^ n * TauCeti.bmoSeminorm b μ := fun ρ hρ ↦ by
    have h0 : μ (ball c ρ) ≠ 0 := (measure_ball_pos μ c hρ).ne'
    have htop : μ (ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
    refine (TauCeti.enorm_setAverage_sub_le_of_subset
      (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)) h0 measure_ball_lt_top.ne hb.restrict _).trans
      ?_
    rw [μ.addHaar_ball_mul_of_pos c two_pos, μ.addHaar_ball_center c,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← μ.addHaar_ball_center c,
      ENNReal.mul_div_cancel_right h0 htop]
    gcongr
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ c (2 * ρ)
  have hind : ∀ k : ℕ, ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c (2 ^ k * r), b y ∂μ‖ₑ ≤
      k * 2 ^ n * TauCeti.bmoSeminorm b μ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ‖ₑ
          ≤ ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c (2 ^ k * r), b y ∂μ‖ₑ +
              ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) -
                ⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ‖ₑ := htri _ _ _
        _ ≤ k * 2 ^ n * TauCeti.bmoSeminorm b μ + 2 ^ n * TauCeti.bmoSeminorm b μ := by
            gcongr; rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]; exact hstep _ (by positivity)
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * 2 ^ n * TauCeti.bmoSeminorm b μ := by push_cast; ring
  have hlast : ‖(⨍ y in ball c (2 ^ j * r), b y ∂μ) - ⨍ y in ball c R, b y ∂μ‖ₑ ≤
      2 ^ n * TauCeti.bmoSeminorm b μ := by
    have h0 : μ (ball c (2 ^ j * r)) ≠ 0 := (measure_ball_pos μ c hr2j).ne'
    have hR0 : 0 < R := hr.trans_le hrR
    have hvol : μ (ball c R) ≤ 2 ^ n * μ (ball c (2 ^ j * r)) := by
      rw [μ.addHaar_ball_of_pos c hR0, μ.addHaar_ball_of_pos c hr2j, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_pow zero_le_two, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr; rw [← mul_pow]; exact pow_le_pow_left₀ hR0.le hR_lt_2j1.le n
    refine (TauCeti.enorm_setAverage_sub_le_of_subset
      (ball_subset_ball hr2j_le_R) h0 measure_ball_lt_top.ne hb.restrict _).trans ?_
    gcongr
    · exact ENNReal.div_le_of_le_mul hvol
    · exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ c R
  have hconst : ((j + 1 : ℕ) : ℝ≥0∞) * 2 ^ n ≤
      ENNReal.ofReal (2 ^ n * (Real.log (R / r) / Real.log 2 + 2)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_add_one, mul_comm ((j : ℝ) + 1) _]; gcongr; linarith
  calc ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c R, b y ∂μ‖ₑ
      ≤ ‖(⨍ y in ball c r, b y ∂μ) - ⨍ y in ball c (2 ^ j * r), b y ∂μ‖ₑ +
          ‖(⨍ y in ball c (2 ^ j * r), b y ∂μ) - ⨍ y in ball c R, b y ∂μ‖ₑ := htri _ _ _
    _ ≤ j * 2 ^ n * TauCeti.bmoSeminorm b μ + 2 ^ n * TauCeti.bmoSeminorm b μ :=
        add_le_add (hind j) hlast
    _ = ((j + 1 : ℕ) : ℝ≥0∞) * 2 ^ n * TauCeti.bmoSeminorm b μ := by push_cast; ring
    _ ≤ ENNReal.ofReal (2 ^ n * (Real.log (R / r) / Real.log 2 + 2)) *
          TauCeti.bmoSeminorm b μ := by gcongr

private theorem setLAverage_enorm_sub_setAverage_rpow_inv_le_of_bmoSeminorm_le
    {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → F} {A : ℝ} (hA : 0 < A) {C₀ : ℝ≥0}
    (hJN : ∀ {M : ℝ≥0} {σ : ℝ}, LocallyIntegrable f μ → TauCeti.bmoSeminorm f μ ≤ M →
      σ * M ≤ A → ∀ (x₀ : EuclideanSpace ℝ ι) (r : ℝ),
        ∫⁻ x in ball x₀ r, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖)) ∂μ ≤
          C₀ * μ (ball x₀ r))
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM0 : 0 < M) (hfM : TauCeti.bmoSeminorm f μ ≤ M)
    {q : ℝ} (hq : 1 ≤ q) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    (⨍⁻ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (((C₀ : ℝ) + 1) / A * q) * (M : ℝ≥0∞) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  set B := ball x₀ r; set c := ⨍ y in B, f y ∂μ; set σ := A / M
  have hσ : 0 < σ := div_pos hA (NNReal.coe_pos.2 hM0)
  have hint : ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ ≤ (C₀ + 1 : ℝ≥0) * μ B :=
    (hJN hf hfM (div_mul_cancel₀ A (NNReal.coe_ne_zero.2 hM0.ne')).le x₀ r).trans
      (by gcongr; exact_mod_cast le_self_add)
  set K : ℝ := (q / A) ^ q
  have hpt (x : EuclideanSpace ℝ ι) : ‖f x - c‖ₑ ^ q ≤
      ENNReal.ofReal (K * (M : ℝ) ^ q) * ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖f x - c‖ hq0.le hσ.ne'
    rw [abs_norm, abs_of_pos hσ] at h
    have hqσ : q / σ = q / A * M := by
      simp only [σ]; field_simp [hA.ne', NNReal.coe_ne_zero.2 hM0.ne']
    rwa [hqσ, Real.mul_rpow (by positivity) M.coe_nonneg] at h
  have havg : ⨍⁻ x in B, ‖f x - c‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (K * (M : ℝ) ^ q) * ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ x in B, ‖f x - c‖ₑ ^ q ∂μ
        ≤ ∫⁻ x in B, ENNReal.ofReal (K * (M : ℝ) ^ q) *
            ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ := lintegral_mono hpt
      _ ≤ ENNReal.ofReal (K * (M : ℝ) ^ q) * ((C₀ + 1 : ℝ≥0) * μ B) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      _ = ENNReal.ofReal (K * (M : ℝ) ^ q) * ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) * μ B := by ring
  have hC1 : (1 : ℝ≥0∞) ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_add_self
  have hrpow_C : (((C₀ + 1 : ℝ≥0) : ℝ≥0∞)) ^ (1 / q) ≤ ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.rpow_le_rpow_of_exponent_le hC1 (div_le_one hq0 |>.2 hq)).trans_eq (ENNReal.rpow_one _)
  calc (⨍⁻ x in B, ‖f x - c‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal (K * (M : ℝ) ^ q) * ((C₀ + 1 : ℝ≥0) : ℝ≥0∞)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow havg (by positivity)
    _ = ENNReal.ofReal (K * (M : ℝ) ^ q) ^ (1 / q) * (((C₀ + 1 : ℝ≥0) : ℝ≥0∞)) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ ENNReal.ofReal ((q / A * M) ^ q) ^ (1 / q) * ((C₀ + 1 : ℝ≥0) : ℝ≥0∞) := by
        gcongr; rw [← Real.mul_rpow (by positivity) M.coe_nonneg]
    _ = ENNReal.ofReal (q / A * M) * ENNReal.ofReal ((C₀ : ℝ) + 1) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
          ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one]
    _ = ENNReal.ofReal (((C₀ : ℝ) + 1) / A * q) * (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Linear-`q` John–Nirenberg inequality on `EuclideanSpace`.** There exists a dimension-dependent
constant `C > 0` such that for every `1 ≤ q`, locally integrable `f`, and ball `B(x₀, r)`,
`(⨍⁻ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
  ENNReal.ofReal (C * q) * TauCeti.bmoSeminorm f μ`. -/
theorem exists_const_setLAverage_enorm_sub_setAverage_rpow_le
    {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
        {f : EuclideanSpace ℝ ι → F}, LocallyIntegrable f μ → ∀ {q : ℝ}, 1 ≤ q →
        ∀ (x₀ : EuclideanSpace ℝ ι) (r : ℝ),
          (⨍⁻ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
            ENNReal.ofReal (C * q) * TauCeti.bmoSeminorm f μ := by
  obtain ⟨A, hA, C₀, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le (ι := ι)
  set C : ℝ := ((C₀ : ℝ) + 1) / A
  have hC : 0 < C := div_pos (add_pos_of_nonneg_of_pos C₀.coe_nonneg one_pos) hA
  refine ⟨C, hC, fun {F} _ _ _ {μ} _ {f} hf {q} hq x₀ r ↦ ?_⟩
  rcases eq_or_ne (TauCeti.bmoSeminorm f μ) ∞ with htop | htop
  · have hCq : 0 < C * q := mul_pos hC (one_pos.trans_le hq)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCq).ne']
    exact le_top
  set m := (TauCeti.bmoSeminorm f μ).toNNReal
  have hm : TauCeti.bmoSeminorm f μ = m := (ENNReal.coe_toNNReal htop).symm
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ ENNReal.ofReal (C * q) * ((m + ε : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (C * q) * (m : ℝ≥0∞))) := by
    have hc : Continuous fun ε : ℝ≥0 ↦ ((m + ε : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_const.add continuous_id)
    have h := hc.tendsto 0
    rw [add_zero] at h
    exact (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)).mono_left nhdsWithin_le_nhds
  rw [hm]
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  exact setLAverage_enorm_sub_setAverage_rpow_inv_le_of_bmoSeminorm_le hA
    (fun {M} {σ} hfl hMb hσM x r' ↦ hJN hfl hMb hσM x r') hf
    (add_pos_of_nonneg_of_pos zero_le hε) (by rw [hm]; exact_mod_cast le_self_add) hq x₀ r

end ConcentricAndJohnNirenberg

section Witnesses

-- Unbounded functions on `ℝ` with `f* ≡ ⊤` satisfy `weakLinftyNorm = ⊤` and `¬ MemWeakLinfty`.
example :
    weakLinftyNorm (fun x : ℝ ↦ Real.exp (x ^ 2)) volume = ⊤ ∧
    ¬ MemWeakLinfty (fun x : ℝ ↦ Real.exp (x ^ 2)) volume := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2)
  have htop : volume.decreasingRearrangement (‖f ·‖ₑ) 1 = ⊤ := by
    refine eq_top_iff.2 (le_of_forall_lt fun c hc ↦ volume.lt_decreasingRearrangement_iff.2 ?_)
    let R : ℝ := Real.sqrt (Real.log (c.toReal + 1)) + 1
    have hsub : Ioi R ⊆ {y : ℝ | c < ‖f y‖ₑ} := fun y (hy : R < y) ↦ by
      have hs_nn : 0 ≤ Real.sqrt (Real.log (c.toReal + 1)) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (Real.log (c.toReal + 1)) ^ 2 < y ^ 2 :=
        sq_lt_sq' (by linarith) (by linarith)
      have hsq_ge : Real.log (c.toReal + 1) < y ^ 2 := by
        by_cases hlog : 0 ≤ Real.log (c.toReal + 1)
        · rwa [Real.sq_sqrt hlog] at hsq
        · exact (not_le.1 hlog).trans_le (sq_nonneg y)
      have hc_lt : c.toReal < f y := calc
        c.toReal < c.toReal + 1 := lt_add_one _
        _ = Real.exp (Real.log (c.toReal + 1)) :=
          (Real.exp_log (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)).symm
        _ < Real.exp (y ^ 2) := Real.exp_lt_exp.2 hsq_ge
      rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hc.ne, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.exp_pos _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 hc_lt
    exact (eq_top_iff.2 (Real.volume_Ioi ▸ measure_mono hsub)).symm ▸ ENNReal.ofReal_lt_top
  have hw : weakLinftyNorm f volume = ⊤ := weakLinftyNorm_eq_top_of_eq_top one_pos htop
  exact ⟨hw, fun hm ↦ (hw ▸ hm.weakLinftyNorm_lt_top).false⟩

-- Unbounded membership witness in `W(ℝ) \ L^∞(ℝ)`.
example :
    let g : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun x ↦ -Real.log x)
    MemWeakLinfty g volume ∧ weakLinftyNorm g volume ≤ 1 ∧ ¬ MemLp g ⊤ volume := by
  intro g
  have hg_meas : Measurable g := measurable_id.log.neg.indicator measurableSet_Ioo
  have hdec_eq : ∀ s : ℝ, 0 < s →
      volume.decreasingRearrangement (‖g ·‖ₑ) s =
        if s < 1 then ENNReal.ofReal (-Real.log s) else 0 := by
    intro s hs
    by_cases hs1 : s < 1
    · rw [ite_eq_left hs1]
      refine le_antisymm ?_ (le_of_forall_lt fun c hc ↦ volume.lt_decreasingRearrangement_iff.2 ?_)
      · rw [volume.decreasingRearrangement_le_iff]
        have hsub : {y : ℝ | ENNReal.ofReal (-Real.log s) < ‖g y‖ₑ} ⊆ Ioo 0 s := fun y hy ↦ by
          rw [mem_ofPred_eq] at hy
          by_cases hyI : y ∈ Ioo (0 : ℝ) 1
          · have hneg : 0 < -Real.log y := neg_pos.2 (Real.log_neg hyI.1 hyI.2)
            dsimp only [g] at hy
            rw [indicator_of_mem hyI, Real.eNorm_eq_ofReal_abs, abs_of_pos hneg] at hy
            have hlt := (ENNReal.ofReal_lt_ofReal_iff hneg).1 hy
            exact ⟨hyI.1, (Real.log_lt_log_iff hyI.1 hs).1 (by linarith)⟩
          · simp [g, hyI] at hy
        exact (measure_mono hsub).trans (by rw [Real.volume_Ioo, sub_zero])
      · have hc_top : c ≠ ⊤ := hc.ne_top
        have hsub : Ioo 0 (Real.exp (-c.toReal)) ⊆ {y : ℝ | c < ‖g y‖ₑ} := fun y hy ↦ by
          have hyI : y ∈ Ioo (0 : ℝ) 1 :=
            ⟨hy.1, hy.2.trans_le (Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg))⟩
          have hneg : 0 < -Real.log y := neg_pos.2 (Real.log_neg hyI.1 hyI.2)
          have hlog : c.toReal < -Real.log y := by
            have := Real.log_lt_log hy.1 hy.2; rw [Real.log_exp] at this; linarith
          dsimp only [g]
          rw [mem_ofPred_eq, indicator_of_mem hyI, Real.eNorm_eq_ofReal_abs, abs_of_pos hneg,
            ← ENNReal.ofReal_toReal hc_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hneg).2 hlog
        have hcr : c.toReal < -Real.log s := by
          rw [← ENNReal.ofReal_toReal hc_top] at hc
          exact (ENNReal.ofReal_lt_ofReal_iff (neg_pos.2 (Real.log_neg hs hs1))).1 hc
        have hs_lt : ENNReal.ofReal s < ENNReal.ofReal (Real.exp (-c.toReal)) :=
          (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
            ((Real.exp_log hs).symm ▸ Real.exp_lt_exp.2 (by linarith))
        exact hs_lt.trans_le
          (by rw [← sub_zero (Real.exp _), ← Real.volume_Ioo]; exact measure_mono hsub)
    · rw [ite_eq_right hs1, ← le_zero_iff, volume.decreasingRearrangement_le_iff]
      have hsub : {y : ℝ | (0 : ℝ≥0∞) < ‖g y‖ₑ} ⊆ Ioo 0 1 := fun y hy ↦ by
        rw [mem_ofPred_eq] at hy; by_contra hyn; simp [g, hyn] at hy
      calc volume {y : ℝ | (0 : ℝ≥0∞) < ‖g y‖ₑ} ≤ volume (Ioo 0 1) := measure_mono hsub
        _ = 1 := by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal s := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (not_lt.1 hs1)
  have hfin : ∀ s : ℝ, 0 < s → volume.decreasingRearrangement (‖g ·‖ₑ) s < ∞ := fun s hs ↦ by
    rw [hdec_eq s hs]; split_ifs <;> simp [ENNReal.ofReal_lt_top]
  have hint_log : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (-Real.log s) ≤ ENNReal.ofReal (t * (1 - Real.log t)) := by
    intro t ht ht1
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Ioc (t / (n + 2 : ℝ)) t).indicator (fun s ↦ ENNReal.ofReal (-Real.log s))
    have hsup_eq :
        (Ioc (0 : ℝ) t).indicator (fun s ↦ ENNReal.ofReal (-Real.log s)) = ⨆ n : ℕ, fn n := by
      ext s; simp only [fn, indicator, mem_Ioc, iSup_apply]
      by_cases hs : 0 < s ∧ s ≤ t
      · obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
        have hsn : t / (n + 2 : ℝ) < s ∧ s ≤ t := ⟨by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
          have : t < s * (n + 2 : ℝ) := by nlinarith [(div_lt_iff₀ hs.1).1 hn]
          linarith, hs.2⟩
        rw [ite_eq_left hs]
        exact le_antisymm (le_iSup_of_le n (by rw [ite_eq_left hsn]))
          (iSup_le fun k ↦ by split_ifs <;> simp)
      · rw [ite_eq_right hs]
        exact le_antisymm (by simp) (iSup_le fun k ↦ by
          rw [ite_eq_right (fun hk ↦ hs ⟨lt_trans (by positivity) hk.1, hk.2⟩)])
    have hmono_fn : Monotone fn := fun i j hij s ↦ indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_left (div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr)))
      (fun _ ↦ by simp) s
    have hm_fn : ∀ n : ℕ, Measurable (fn n) := fun _ ↦
      measurable_id.log.neg.ennreal_ofReal.indicator measurableSet_Ioc
    rw [← lintegral_indicator measurableSet_Ioc, hsup_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hm_fn hmono_fn]
    refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    set a : ℝ := t / (n + 2 : ℝ); have ha : 0 < a := by positivity
    have hat : a ≤ t := div_le_self ht.le (by linarith)
    have hint_n : IntervalIntegrable (fun s : ℝ ↦ -Real.log s) volume a t :=
      ContinuousOn.intervalIntegrable (ContinuousOn.neg (ContinuousOn.log continuousOn_id
        fun s hs ↦ (ha.trans_le ((uIcc_of_le hat ▸ hs).1)).ne'))
    have hderiv : ∀ s ∈ uIcc a t,
        HasDerivAt (fun x : ℝ ↦ x * (1 - Real.log x)) (-Real.log s) s := fun s hs ↦ by
      have hs0 : s ≠ 0 := (ha.trans_le ((uIcc_of_le hat ▸ hs).1)).ne'
      convert (hasDerivAt_id' s).mul ((hasDerivAt_const s (1 : ℝ)).sub
        (Real.hasDerivAt_log hs0)) using 1; dsimp; field_simp [hs0]; ring
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a t)] fun s : ℝ ↦ -Real.log s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact neg_nonneg.2 (Real.log_nonpos (ha.trans hs.1).le (hs.2.trans ht1))
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hint_n) hnn,
      ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_n]
    have h_a_nn : 0 ≤ a * (1 - Real.log a) :=
      mul_nonneg ha.le (sub_nonneg.2 ((Real.log_nonpos ha.le (hat.trans ht1)).trans zero_le_one))
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hw_le : weakLinftyNorm g volume ≤ 1 := by
    refine weakLinftyNorm_le hfin fun t ht ↦ ?_
    rw [tsub_le_iff_left, hdec_eq t ht, volume.maximalRearrangement_of_pos _ ht]
    by_cases ht1 : t < 1
    · rw [ite_eq_left ht1, setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [hdec_eq s hs.1, ite_eq_left (hs.2.trans_lt ht1)]]
      calc (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, ENNReal.ofReal (-Real.log s)
          ≤ (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (t * (1 - Real.log t)) :=
            mul_le_mul_right (hint_log t ht ht1.le) _
        _ = ENNReal.ofReal (1 - Real.log t) := by
            rw [ENNReal.ofReal_mul ht.le, ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top, one_mul]
        _ = ENNReal.ofReal (-Real.log t) + 1 := by
            rw [sub_eq_add_neg, ENNReal.ofReal_add zero_le_one
              (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le)), ENNReal.ofReal_one, add_comm]
    · rw [ite_eq_right ht1, zero_add]
      have hle_ind : ∫⁻ s in Ioc 0 t, volume.decreasingRearrangement (‖g ·‖ₑ) s ≤
          ∫⁻ s in Ioc 0 t, (Ioc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (-Real.log u)) s :=
        setLIntegral_mono' measurableSet_Ioc fun s hs ↦ by
          rw [hdec_eq s hs.1]
          by_cases hs1 : s < 1
          · rw [ite_eq_left hs1, indicator_of_mem (mem_Ioc.2 ⟨hs.1, hs1.le⟩)]
          · rw [ite_eq_right hs1]; simp
      calc (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t, volume.decreasingRearrangement (‖g ·‖ₑ) s
          ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 t,
              (Ioc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (-Real.log u)) s := by gcongr
        _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ s,
              (Ioc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (-Real.log u)) s := by
            gcongr; exact Measure.restrict_le_self
        _ = (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioc 0 1, ENNReal.ofReal (-Real.log s) := by
            rw [lintegral_indicator measurableSet_Ioc]
        _ ≤ (ENNReal.ofReal t)⁻¹ * 1 := by gcongr; simpa using hint_log 1 zero_lt_one le_rfl
        _ ≤ 1⁻¹ * 1 := by gcongr; exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (not_lt.1 ht1)
        _ = 1 := by simp
  refine ⟨⟨hg_meas.aestronglyMeasurable, hfin, hw_le.trans_lt ENNReal.one_lt_top⟩, hw_le, ?_⟩
  intro hlp
  have htop : eLpNormEssSup g volume < ⊤ := by
    simpa [eLpNorm_exponent_top hlp.aestronglyMeasurable] using hlp.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup g volume).toReal; let s : ℝ := Real.exp (-(M + 1))
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.2
    (by linarith [ENNReal.toReal_nonneg (a := eLpNormEssSup g volume)])
  have hle := (volume.decreasingRearrangement_le_essSup (‖g ·‖ₑ) s).trans
    (eLpNormEssSup_eq_essSup_eNorm g volume).symm.le
  rw [hdec_eq s hs0, ite_eq_left hs1, ← ENNReal.ofReal_toReal htop.ne] at hle
  have hle_r := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  simp [s] at hle_r; linarith

end Witnesses

end PaperLib.MeasureTheory

end
