/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Capacity.ChoquetSubadditivity

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Comonotonicity and Comonotonic Additivity for the Choquet Integral

This module defines comonotonicity `MeasureTheory.IsComonotoneOn` on preordered codomains,
establishes its real-valued product characterization `(f ω - f ω') * (g ω - g ω') ≥ 0`, and proves
comonotonic additivity of both the extended-nonnegative (`ℝ≥0∞`) and real-valued (`ℝ`) Choquet
integrals for arbitrary normalized capacities, proved under standard Lean axioms.

## Main definitions

* `MeasureTheory.IsComonotoneOn`: comonotonicity of two functions on a domain set `A`.

## Main results

* `MeasureTheory.isComonotoneOn_def`, `MeasureTheory.isComonotoneOn_iff`: definitional and logical
  characterizations of comonotonicity on `A`.
* `MeasureTheory.IsComonotoneOn.symm`, `MeasureTheory.IsComonotoneOn.comp_monotone`: symmetry and
  preservation under monotone post-composition.
* `MeasureTheory.isComonotoneOn_iff_mul_nonneg`: real-valued product criterion.
* `MeasureTheory.choquetIntegralE_add_of_isComonotoneOn`: comonotonic additivity for
  extended-nonnegative measurable functions under any normalized capacity.
* `MeasureTheory.choquetSetIntegral_add_of_isComonotoneOn`: comonotonic additivity and
  Choquet-integrability closure for real-valued Choquet-integrable functions under any normalized
  capacity.

## References

* D. Schmeidler, *Integral Representation Without Additivity*, Proc. Amer. Math. Soc. **97**
  (1986), 255–261, `doi:10.1090/s0002-9939-1986-0835875-8`.
* D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, 1994,
  `doi:10.1007/978-94-017-2434-0`.
* T. Murofushi and M. Sugeno, *An interpretation of fuzzy measures and the Choquet integral as an
  integral with respect to a fuzzy measure*, Fuzzy Sets and Systems **29** (1989), 201–227,
  `doi:10.1016/0165-0114(89)90194-2`.

## Tags

Choquet integral, comonotonicity, comonotonic additivity, capacity
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

open ProbabilityTheory

section ComonotonicAdditivity

variable {Ω : Type*}

/-- Two functions `f : Ω → α` and `g : Ω → β` are **comonotonic** on `A` if they preserve strict
order comparisons jointly: `f ω < f ω' → g ω ≤ g ω'` and `g ω < g ω' → f ω ≤ f ω'` for all
`ω, ω' ∈ A`. -/
@[expose] def IsComonotoneOn {α β : Type*} [Preorder α] [Preorder β]
    (A : Set Ω) (f : Ω → α) (g : Ω → β) : Prop :=
  ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A → (f ω < f ω' → g ω ≤ g ω') ∧ (g ω < g ω' → f ω ≤ f ω')

/-- Definitional unfolding of `MeasureTheory.IsComonotoneOn`. -/
theorem isComonotoneOn_def {α β : Type*} [Preorder α] [Preorder β]
    (A : Set Ω) (f : Ω → α) (g : Ω → β) :
    IsComonotoneOn A f g ↔
      ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A →
        (f ω < f ω' → g ω ≤ g ω') ∧ (g ω < g ω' → f ω ≤ f ω') := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsComonotoneOn`. -/
@[simp, grind =] theorem isComonotoneOn_iff {α β : Type*} [Preorder α] [Preorder β]
    {A : Set Ω} {f : Ω → α} {g : Ω → β} :
    IsComonotoneOn A f g ↔
      ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A →
        (f ω < f ω' → g ω ≤ g ω') ∧ (g ω < g ω' → f ω ≤ f ω') := Iff.rfl

/-- Symmetry of `IsComonotoneOn`. -/
theorem IsComonotoneOn.symm {α β : Type*} [Preorder α] [Preorder β]
    {A : Set Ω} {f : Ω → α} {g : Ω → β} (h : IsComonotoneOn A f g) : IsComonotoneOn A g f :=
  fun _ _ hω hω' ↦ ⟨(h hω hω').2, (h hω hω').1⟩

/-- Monotone composition preserves `IsComonotoneOn` between linear orders. -/
theorem IsComonotoneOn.comp_monotone {α β α' β' : Type*} [LinearOrder α] [LinearOrder β]
    [Preorder α'] [Preorder β'] {A : Set Ω} {f : Ω → α} {g : Ω → β}
    (h : IsComonotoneOn A f g) {φ : α → α'} {ψ : β → β'}
    (hφ : Monotone φ) (hψ : Monotone ψ) :
    IsComonotoneOn A (fun ω ↦ φ (f ω)) (fun ω ↦ ψ (g ω)) := by
  intro ω ω' hω hω'
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · exact hψ ((h hω hω').1 (lt_of_not_ge fun hle ↦ (hφ hle).not_gt hlt))
  · exact hφ ((h hω hω').2 (lt_of_not_ge fun hle ↦ (hψ hle).not_gt hlt))

/-- For real-valued functions, `IsComonotoneOn A f g` is equivalent to
`(f ω - f ω') * (g ω - g ω') ≥ 0` for all `ω, ω' ∈ A`. -/
theorem isComonotoneOn_iff_mul_nonneg {A : Set Ω} {f g : Ω → ℝ} :
    IsComonotoneOn A f g ↔
      ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A → 0 ≤ (f ω - f ω') * (g ω - g ω') := by
  constructor
  · intro h ω ω' hω hω'
    rcases lt_trichotomy (f ω) (f ω') with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (sub_nonpos.mpr ((h hω hω').1 hlt))
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr ((h hω' hω).1 hgt))
  · intro h ω ω' hω hω'
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h hω hω') (sub_neg.mpr hlt))
    · exact sub_nonpos.mp (nonpos_of_mul_nonneg_left (h hω hω') (sub_neg.mpr hlt))

/-! ### Private Helpers for Tail Sets and Rescaling -/

private lemma comonotone_tail_union_or {A : Set Ω} {f g : Ω → ℝ}
    (hcom : IsComonotoneOn A f g) (t : ℝ) :
    {ω | t < f ω} ∩ A ⊆ {ω | t < g ω} ∩ A ∨ {ω | t < g ω} ∩ A ⊆ {ω | t < f ω} ∩ A := by
  by_contra hnot
  rw [not_or] at hnot
  rcases Set.not_subset.mp hnot.1 with ⟨ω₁, ⟨h1f, ha1⟩, h1g⟩
  rcases Set.not_subset.mp hnot.2 with ⟨ω₂, ⟨h2g, ha2⟩, h2f⟩
  have h1g' : g ω₁ ≤ t := not_lt.mp fun h ↦ h1g ⟨h, ha1⟩
  have h2f' : f ω₂ ≤ t := not_lt.mp fun h ↦ h2f ⟨h, ha2⟩
  exact (h1g'.trans_lt h2g).not_ge ((hcom ha2 ha1).1 (h2f'.trans_lt h1f))

/-- For comonotonic real functions `f, g` on `A` and a witness `ω₀ ∈ A`, truncating both below at
`-n` leaves `{t < f + g} ∩ A` unchanged once `-n < min (f ω₀) (g ω₀)` and
`-n + max (f ω₀) (g ω₀) < t`. -/
private lemma tail_add_max_neg_eq {A : Set Ω} {f g : Ω → ℝ}
    (hcom : IsComonotoneOn A f g) {ω₀ : Ω} (hω₀ : ω₀ ∈ A) {n : ℕ} {t : ℝ}
    (hnf : -(n : ℝ) < f ω₀) (hng : -(n : ℝ) < g ω₀)
    (htf : -(n : ℝ) + f ω₀ < t) (htg : -(n : ℝ) + g ω₀ < t) :
    {ω | t < max (f ω) (-(n : ℝ)) + max (g ω) (-(n : ℝ))} ∩ A = {ω | t < f ω + g ω} ∩ A := by
  ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_left fun ha ↦ ?_
  by_cases hf_ge : -(n : ℝ) ≤ f ω
  · by_cases hg_ge : -(n : ℝ) ≤ g ω
    · simp only [max_eq_left hf_ge, max_eq_left hg_ge]
    · have hg_lt : g ω < -(n : ℝ) := not_le.mp hg_ge
      have hf_le : f ω ≤ f ω₀ := (hcom ha hω₀).2 (hg_lt.trans hng)
      have hf_n_le : max (f ω) (-(n : ℝ)) ≤ f ω₀ := max_le hf_le hnf.le
      have hlt1 : ¬(t < max (f ω) (-(n : ℝ)) + max (g ω) (-(n : ℝ))) := by
        rw [max_eq_right hg_lt.le]; linarith
      have hlt2 : ¬(t < f ω + g ω) := by linarith
      simp only [hlt1, hlt2]
  · have hf_lt : f ω < -(n : ℝ) := not_le.mp hf_ge
    have hg_le : g ω ≤ g ω₀ := (hcom ha hω₀).1 (hf_lt.trans hnf)
    have hg_n_le : max (g ω) (-(n : ℝ)) ≤ g ω₀ := max_le hg_le hng.le
    have hlt1 : ¬(t < max (f ω) (-(n : ℝ)) + max (g ω) (-(n : ℝ))) := by
      rw [max_eq_right hf_lt.le]; linarith
    have hlt2 : ¬(t < f ω + g ω) := by linarith
    simp only [hlt1, hlt2]

private lemma integrableOn_comp_half_mul {S : Set ℝ} {φ : ℝ → ℝ} (hS : MeasurableSet S)
    (hpre : (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ⁻¹' S = S) (hφ : IntegrableOn φ S volume) :
    IntegrableOn (fun t ↦ φ ((2⁻¹ : ℝ) * t)) S volume := by
  have hscaled := (integrable_comp_mul_left_iff (Set.indicator S φ)
    (by norm_num : (2⁻¹ : ℝ) ≠ 0)).mpr ((integrable_indicator_iff hS).mpr hφ)
  have hind : (fun t ↦ Set.indicator S φ ((2⁻¹ : ℝ) * t)) =
      Set.indicator S (fun t ↦ φ ((2⁻¹ : ℝ) * t)) := by
    ext t
    by_cases ht : t ∈ S
    · have hm : (2⁻¹ : ℝ) * t ∈ S := by rwa [← hpre] at ht
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hm]
    · have hm : (2⁻¹ : ℝ) * t ∉ S := fun h ↦ ht (by rwa [← hpre])
      simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hm]
  rw [hind, integrable_indicator_iff hS] at hscaled
  exact hscaled

private lemma ofReal_lt_natCast_succ {M : ℕ} {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (M : ℝ)) :
    ENNReal.ofReal t < ((M + 1 : ℕ) : ℝ≥0∞) := by
  rw [show ((M + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((M + 1 : ℕ) : ℝ) from
    (ENNReal.ofReal_natCast (M + 1)).symm]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr (by push_cast; linarith [ht.2])

/-! ### Comonotonic Additivity for Extended-Nonnegative Functions -/

variable [MeasurableSpace Ω]

private lemma measurableSet_gt_interC {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | t < f ω} ∩ A) :=
  (hf measurableSet_Ioi).inter hA

private lemma antitone_tailC {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Measurable f) : Antitone (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  fun _ _ hst ↦ hμ.mono (measurableSet_gt_interC hA hf _) (measurableSet_gt_interC hA hf _)
    fun _ ⟨h, ha⟩ ↦ ⟨hst.trans_lt h, ha⟩

private lemma measurable_tailC {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  (antitone_tailC hμ hA hf).measurable

private lemma sum_range_tail_add_indicator_of_comonotone {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A E : Set Ω} {h : Ω → ℕ} (M : ℕ) (hM : ∀ ω ∈ A, h ω ≤ M)
    (hcom : ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A → ω ∈ E → ω' ∉ E → h ω' ≤ h ω) :
    ∑ k ∈ Finset.range (M + 1), μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A) =
      ∑ k ∈ Finset.range M, μ ({ω | k + 1 ≤ h ω} ∩ A) + μ (E ∩ A) := by
  let B : ℕ → Set Ω := fun k ↦ {ω | k + 1 ≤ h ω} ∩ A
  let C : ℕ → Set Ω := fun k ↦ {ω | k ≤ h ω} ∩ (E ∩ A)
  -- Step 1: Express each level-set value as `μ (B k) + (μ (C k) - μ (C (k + 1)))`.
  have hterm : ∀ k, μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A) =
      μ (B k) + (μ (C k) - μ (C (k + 1))) := fun k ↦ by
    by_cases hall : ∀ ω ∈ E ∩ A, k + 1 ≤ h ω
    · have hCk : C k = E ∩ A := by
        ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨Nat.le_trans (Nat.le_succ k) (hall ω h'), h'⟩⟩
      have hCk1 : C (k + 1) = E ∩ A := by
        ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hall ω h', h'⟩⟩
      have hSk : {ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A = B k := by
        ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_left fun ha ↦ ?_
        by_cases hωE : ω ∈ E
        · rw [Set.indicator_of_mem hωE, Pi.one_apply]
          have hk := hall ω ⟨hωE, ha⟩
          exact ⟨fun _ ↦ hk, fun h1 ↦ h1.trans (Nat.le_add_right _ _)⟩
        · rw [Set.indicator_of_notMem hωE, add_zero]
      rw [hSk, hCk, hCk1, sub_self, add_zero]
    · push Not at hall
      rcases hall with ⟨ω₀, ⟨hω₀E, hω₀A⟩, hlt⟩
      have hnotE : ∀ ω ∈ A, ω ∉ E → h ω ≤ k := fun ω ha hωE ↦
        (hcom hω₀A ha hω₀E hωE).trans (Nat.lt_succ_iff.mp hlt)
      have hBk : B k = C (k + 1) := by
        ext ω; simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨h1, ha⟩ ↦ ?_, fun ⟨h1, _, ha⟩ ↦ ⟨h1, ha⟩⟩
        by_cases hωE : ω ∈ E
        · exact ⟨h1, hωE, ha⟩
        · exact absurd h1 (Nat.not_le_of_lt (Nat.lt_succ_of_le (hnotE ω ha hωE)))
      have hSk : {ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A = C k := by
        ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro ⟨h1, ha⟩
          by_cases hωE : ω ∈ E
          · rw [Set.indicator_of_mem hωE, Pi.one_apply] at h1
            exact ⟨by omega, hωE, ha⟩
          · rw [Set.indicator_of_notMem hωE, add_zero] at h1
            exact absurd h1 (Nat.not_le_of_lt (Nat.lt_succ_of_le (hnotE ω ha hωE)))
        · intro ⟨h1, hωE, ha⟩
          rw [Set.indicator_of_mem hωE, Pi.one_apply]
          exact ⟨by omega, ha⟩
      rw [hSk, hBk]; ring
  -- Step 2: Telescope the `C`-differences and drop the empty top sets `B M` and `C (M + 1)`.
  have hBM : B M = ∅ := by
    ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun hle ha ↦ (Nat.lt_succ_of_le (hM ω ha)).not_ge hle
  have hCM : C (M + 1) = ∅ := by
    ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun hle _ ha ↦ (Nat.lt_succ_of_le (hM ω ha)).not_ge hle
  have hC0 : C 0 = E ∩ A := by
    ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.zero_le, true_and]
  calc ∑ k ∈ Finset.range (M + 1), μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A)
      = ∑ k ∈ Finset.range (M + 1), (μ (B k) + (μ (C k) - μ (C (k + 1)))) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ k ∈ Finset.range (M + 1), μ (B k) +
          ∑ k ∈ Finset.range (M + 1), (μ (C k) - μ (C (k + 1))) := Finset.sum_add_distrib
    _ = (∑ k ∈ Finset.range M, μ (B k) + μ (B M)) + (μ (C 0) - μ (C (M + 1))) := by
          rw [Finset.sum_range_succ, Finset.sum_range_sub' (fun k ↦ μ (C k)) (M + 1)]
    _ = ∑ k ∈ Finset.range M, μ ({ω | k + 1 ≤ h ω} ∩ A) + μ (E ∩ A) := by
          rw [hBM, hCM, hC0, hμ.map_empty, add_zero, sub_zero]

private lemma sum_range_tail_add_nat_of_comonotone {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} {h₁ h₂ : Ω → ℕ} (M₁ M₂ : ℕ) (hM₁ : ∀ ω ∈ A, h₁ ω ≤ M₁)
    (hM₂ : ∀ ω ∈ A, h₂ ω ≤ M₂) (hcom : IsComonotoneOn A h₁ h₂) :
    ∑ k ∈ Finset.range (M₁ + M₂), μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) =
      ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
        ∑ j ∈ Finset.range M₂, μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := by
  induction M₂ generalizing h₂ with
  | zero =>
    have hz : ∀ ω ∈ A, h₂ ω = 0 := fun ω ha ↦ Nat.eq_zero_of_le_zero (hM₂ ω ha)
    have hpt : ∀ k, μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) = μ ({ω | k + 1 ≤ h₁ ω} ∩ A) := fun k ↦ by
      congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun ha ↦ by rw [hz ω ha, add_zero]
    simp_rw [add_zero, hpt, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    let E : Set Ω := {ω | n + 1 ≤ h₂ ω}
    let h₂' : Ω → ℕ := fun ω ↦ min (h₂ ω) n
    have hM₂' : ∀ ω ∈ A, h₂' ω ≤ n := fun _ _ ↦ min_le_right _ _
    have hcom' : IsComonotoneOn A h₁ h₂' :=
      hcom.comp_monotone monotone_id (fun _ _ h ↦ min_le_min_right n h)
    have hcomE : ∀ ⦃ω ω' : Ω⦄, ω ∈ A → ω' ∈ A → ω ∈ E → ω' ∉ E →
        h₁ ω' + h₂' ω' ≤ h₁ ω + h₂' ω := by
      intro ω ω' hω hω' hEω hEω'
      have hlt : h₂ ω' < h₂ ω :=
        Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (not_le.mp hEω')) (Nat.lt_of_succ_le hEω)
      have hle2 : h₂' ω' ≤ h₂' ω := by
        rw [show h₂' ω = n from min_eq_right (Nat.le_of_succ_le hEω)]
        exact min_le_right _ _
      exact add_le_add ((hcom hω' hω).2 hlt) hle2
    have hsum_eq : ∀ ω ∈ A, h₁ ω + h₂ ω = (h₁ ω + h₂' ω) + E.indicator 1 ω := fun ω ha ↦ by
      rw [add_assoc]; congr 1
      by_cases hωE : ω ∈ E
      · have heq : h₂ ω = n + 1 := le_antisymm (hM₂ ω ha) hωE
        simp only [h₂', Set.indicator_of_mem hωE, Pi.one_apply,
          min_eq_right (Nat.le_of_succ_le hωE)]
        exact heq
      · have hlt : h₂ ω ≤ n := Nat.lt_succ_iff.mp (not_le.mp hωE)
        simp only [h₂', Set.indicator_of_notMem hωE, min_eq_left hlt, add_zero]
    have htail_eq : ∀ k, {ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A =
        {ω | k + 1 ≤ (h₁ ω + h₂' ω) + E.indicator 1 ω} ∩ A := fun k ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun ha ↦ by rw [hsum_eq ω ha]
    have htail2 : ∀ j ∈ Finset.range n,
        {ω | j + 1 ≤ h₂' ω} ∩ A = {ω | j + 1 ≤ h₂ ω} ∩ A := fun j hj ↦ by
      have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h₂', le_min_iff]
      exact ⟨fun ⟨⟨h, _⟩, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨⟨h, hj'⟩, ha⟩⟩
    have hstep1 := sum_range_tail_add_indicator_of_comonotone hμ (M₁ + n)
      (fun ω ha ↦ add_le_add (hM₁ ω ha) (hM₂' ω ha)) hcomE
    calc ∑ k ∈ Finset.range (M₁ + (n + 1)), μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A)
        = ∑ k ∈ Finset.range ((M₁ + n) + 1),
            μ ({ω | k + 1 ≤ (h₁ ω + h₂' ω) + E.indicator 1 ω} ∩ A) := by
          rw [show M₁ + (n + 1) = (M₁ + n) + 1 by omega]
          exact Finset.sum_congr rfl fun k _ ↦ congrArg μ (htail_eq k)
      _ = ∑ k ∈ Finset.range (M₁ + n), μ ({ω | k + 1 ≤ h₁ ω + h₂' ω} ∩ A) + μ (E ∩ A) := hstep1
      _ = (∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            ∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂' ω} ∩ A)) + μ (E ∩ A) := by
          rw [ih hM₂' hcom']
      _ = ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            (∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂ ω} ∩ A) +
              μ ({ω | n + 1 ≤ h₂ ω} ∩ A)) := by
          rw [Finset.sum_congr rfl fun j hj ↦ congrArg μ (htail2 j hj)]; ring
      _ = ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            ∑ j ∈ Finset.range (n + 1), μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := by
          rw [Finset.sum_range_succ]

private lemma choquetIntegralE_add_dyadic_of_comonotone {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {h₁ h₂ : Ω → ℕ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) (M₁ M₂ : ℕ) (hM₁ : ∀ ω ∈ A, h₁ ω ≤ M₁)
    (hM₂ : ∀ ω ∈ A, h₂ ω ≤ M₂) (hcom : IsComonotoneOn A h₁ h₂) :
    choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) =
      choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) +
        choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞)) := by
  have h12 : ∀ ω ∈ A, h₁ ω + h₂ ω ≤ M₁ + M₂ := fun ω ha ↦ add_le_add (hM₁ ω ha) (hM₂ ω ha)
  have hcast_eq : (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) = fun ω ↦ ((h₁ ω + h₂ ω : ℕ) : ℝ≥0∞) := by
    ext ω; push_cast; rfl
  rw [hcast_eq]
  change choquetIntegralE μ A (fun ω ↦ ((h₁ ω + h₂ ω : ℕ) : ℝ≥0∞)) =
    choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) + choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞))
  have hh12 : Measurable (fun ω ↦ h₁ ω + h₂ ω) := hh₁.add hh₂
  rw [choquetIntegralE_dyadicStep_eq_sum hμ hA hh12 (M₁ + M₂) h12,
    choquetIntegralE_dyadicStep_eq_sum hμ hA hh₁ M₁ hM₁,
    choquetIntegralE_dyadicStep_eq_sum hμ hA hh₂ M₂ hM₂]
  have hnn1 : ∀ k ∈ Finset.range (M₁ + M₂), 0 ≤ μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) := fun _ _ ↦
    hμ.nonneg ((hh12 measurableSet_Ici).inter hA)
  have hnn2 : ∀ k ∈ Finset.range M₁, 0 ≤ μ ({ω | k + 1 ≤ h₁ ω} ∩ A) := fun _ _ ↦
    hμ.nonneg ((hh₁ measurableSet_Ici).inter hA)
  have hnn3 : ∀ j ∈ Finset.range M₂, 0 ≤ μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := fun _ _ ↦
    hμ.nonneg ((hh₂ measurableSet_Ici).inter hA)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn1, ← ENNReal.ofReal_sum_of_nonneg hnn2,
    ← ENNReal.ofReal_sum_of_nonneg hnn3, ← ENNReal.ofReal_add
      (Finset.sum_nonneg hnn2) (Finset.sum_nonneg hnn3),
    sum_range_tail_add_nat_of_comonotone hμ M₁ M₂ hM₁ hM₂ hcom]

private lemma choquetIntegralE_add_bounded_of_comonotone {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (K : ℝ≥0∞) (hKf : ∀ ω ∈ A, f ω ≤ K) (hKg : ∀ ω ∈ A, g ω ≤ K)
    (hK : K ≠ ⊤) (hcom : IsComonotoneOn A f g) :
    choquetIntegralE μ A (fun ω ↦ f ω + g ω) =
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
  have hle : ∀ ε > (0 : ℝ),
      choquetIntegralE μ A (fun ω ↦ f ω + g ω) ≤
        choquetIntegralE μ A f + choquetIntegralE μ A g + ENNReal.ofReal ε ∧
      choquetIntegralE μ A f + choquetIntegralE μ A g ≤
        choquetIntegralE μ A (fun ω ↦ f ω + g ω) + ENNReal.ofReal ε := by
    intro ε hε
    -- Step 1: Choose dyadic resolution `m` with `K ≤ 2^m` and `2 * 2^{-m} ≤ ε`.
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, K ≤ (2 : ℝ≥0∞) ^ m ∧ 2 * ((2 : ℝ) ^ m)⁻¹ ≤ ε := by
      obtain ⟨m₁, hm₁⟩ := exists_nat_ge K.toReal
      obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 / ε)
      let m : ℕ := max m₁ m₂
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      refine ⟨m, ?_, ?_⟩
      · have hKr : K ≤ ENNReal.ofReal ((2 ^ m : ℕ) : ℝ) := by
          rw [← ENNReal.ofReal_toReal hK]
          refine ENNReal.ofReal_le_ofReal ?_
          exact hm₁.trans ((Nat.cast_le.mpr (le_max_left _ _)).trans (by exact_mod_cast hm_le_pow))
        simpa [ENNReal.ofReal_natCast, Nat.cast_pow] using hKr
      · have hm2_lt : 2 / ε < (2 : ℝ) ^ m :=
          (hm₂.trans_le (Nat.cast_le.mpr (le_max_right _ _))).trans_le hm_le_pow
        have hpos : (0 : ℝ) < 2 ^ m := by positivity
        rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hm2_lt
        linarith
    let δ : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ m
    let h₁ : Ω → ℕ := fun ω ↦ dyadicFloor m (f ω)
    let h₂ : Ω → ℕ := fun ω ↦ dyadicFloor m (g ω)
    have hh₁ : Measurable h₁ := (measurable_dyadicFloor m).comp hf
    have hh₂ : Measurable h₂ := (measurable_dyadicFloor m).comp hg
    have hcom_h : IsComonotoneOn A h₁ h₂ :=
      hcom.comp_monotone (monotone_dyadicFloor m) (monotone_dyadicFloor m)
    have hδ_ne : δ ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    have hδ_eq : δ = ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
      dsimp only [δ]
      rw [← ENNReal.inv_pow, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have h2δ : 2 * δ = ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) := by
      rw [hδ_eq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h2δ_le : ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) ≤
        ENNReal.ofReal ε := by
      calc ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A)
          ≤ ENNReal.ofReal ε * 1 := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal hm2) ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hμ.le_one hA)
        _ = ENNReal.ofReal ε := mul_one _
    -- Step 2: Apply exact comonotonic additivity to the dyadic floor step functions.
    have hm1' : Measurable (fun ω ↦ (h₁ ω : ℝ≥0∞)) := measurable_from_top.comp hh₁
    have hm2' : Measurable (fun ω ↦ (h₂ ω : ℝ≥0∞)) := measurable_from_top.comp hh₂
    have hm_sum : Measurable (fun ω ↦ δ * (h₁ ω + h₂ ω)) :=
      measurable_const.mul (hm1'.add hm2')
    have hfg_m : Measurable (fun ω ↦ f ω + g ω) := hf.add hg
    have h_dyadic := choquetIntegralE_add_dyadic_of_comonotone hμ hA hh₁ hh₂
      (2 ^ (2 * m)) (2 ^ (2 * m)) (fun ω _ ↦ dyadicFloor_le m (f ω))
      (fun ω _ ↦ dyadicFloor_le m (g ω)) hcom_h
    have h_mul := choquetIntegralE_const_mul hμ A hδ_ne (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω)
    have h_mul1 := choquetIntegralE_const_mul hμ A hδ_ne (fun ω ↦ (h₁ ω : ℝ≥0∞))
    have h_mul2 := choquetIntegralE_const_mul hμ A hδ_ne (fun ω ↦ (h₂ ω : ℝ≥0∞))
    have h_mono1 := choquetIntegralE_mono hμ hA (measurable_const.mul hm1') hf
      fun ω _ ↦ (mul_comm δ (h₁ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (f ω)
    have h_mono2 := choquetIntegralE_mono hμ hA (measurable_const.mul hm2') hg
      fun ω _ ↦ (mul_comm δ (h₂ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (g ω)
    have h_mono_sum := choquetIntegralE_mono hμ hA hm_sum hfg_m fun ω _ ↦ by
      have h1 := (mul_comm δ (h₁ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (f ω)
      have h2 := (mul_comm δ (h₂ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (g ω)
      calc δ * ((h₁ ω : ℝ≥0∞) + h₂ ω) = δ * h₁ ω + δ * h₂ ω := mul_add _ _ _
        _ ≤ f ω + g ω := add_le_add h1 h2
    -- Step 3: Sandwich both sides within `2 * δ * μ A ≤ ε`.
    refine ⟨?_, ?_⟩
    · have hfg_le : ∀ ω ∈ A, f ω + g ω ≤ (δ * (h₁ ω + h₂ ω)) + (2 * δ) := fun ω ha ↦ by
        have hf' := le_dyadicApprox_add m ((hKf ω ha).trans hm1)
        have hg' := le_dyadicApprox_add m ((hKg ω ha).trans hm1)
        calc f ω + g ω
            ≤ ((h₁ ω : ℝ≥0∞) * δ + δ) + ((h₂ ω : ℝ≥0∞) * δ + δ) := add_le_add hf' hg'
          _ = δ * (h₁ ω + h₂ ω) + 2 * δ := by ring
      have h_mono := choquetIntegralE_mono hμ hA hfg_m (hm_sum.add measurable_const) hfg_le
      have h_const := choquetIntegralE_add_const_le hμ hA hm_sum
        (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ m)⁻¹)
      rw [← h2δ] at h_const
      calc choquetIntegralE μ A (fun ω ↦ f ω + g ω)
          ≤ choquetIntegralE μ A (fun ω ↦ δ * (h₁ ω + h₂ ω) + 2 * δ) := h_mono
        _ ≤ choquetIntegralE μ A (fun ω ↦ δ * (h₁ ω + h₂ ω)) + 2 * δ * ENNReal.ofReal (μ A) :=
            h_const
        _ = δ * choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) +
              ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) := by rw [h_mul, h2δ]
        _ = choquetIntegralE μ A (fun ω ↦ δ * h₁ ω) + choquetIntegralE μ A (fun ω ↦ δ * h₂ ω) +
              ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) := by
            rw [h_dyadic, mul_add, h_mul1, h_mul2]
        _ ≤ choquetIntegralE μ A f + choquetIntegralE μ A g + ENNReal.ofReal ε :=
            add_le_add (add_le_add h_mono1 h_mono2) h2δ_le
    · have hδh1_m : Measurable (fun ω ↦ δ * (h₁ ω : ℝ≥0∞)) := measurable_const.mul hm1'
      have hδh2_m : Measurable (fun ω ↦ δ * (h₂ ω : ℝ≥0∞)) := measurable_const.mul hm2'
      have hf_m := choquetIntegralE_mono hμ hA hf (hδh1_m.add measurable_const) fun ω ha ↦ by
        simpa [mul_comm] using le_dyadicApprox_add m ((hKf ω ha).trans hm1)
      have hg_m := choquetIntegralE_mono hμ hA hg (hδh2_m.add measurable_const) fun ω ha ↦ by
        simpa [mul_comm] using le_dyadicApprox_add m ((hKg ω ha).trans hm1)
      have hf_c := choquetIntegralE_add_const_le hμ hA hδh1_m
        (by positivity : 0 ≤ ((2 : ℝ) ^ m)⁻¹)
      have hg_c := choquetIntegralE_add_const_le hμ hA hδh2_m
        (by positivity : 0 ≤ ((2 : ℝ) ^ m)⁻¹)
      rw [← hδ_eq] at hf_c hg_c
      calc choquetIntegralE μ A f + choquetIntegralE μ A g
          ≤ (choquetIntegralE μ A (fun ω ↦ δ * h₁ ω) + δ * ENNReal.ofReal (μ A)) +
              (choquetIntegralE μ A (fun ω ↦ δ * h₂ ω) + δ * ENNReal.ofReal (μ A)) :=
            add_le_add (hf_m.trans hf_c) (hg_m.trans hg_c)
        _ = δ * (choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) +
              choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞))) +
              ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) := by
            rw [h_mul1, h_mul2, ← h2δ]; ring
        _ = choquetIntegralE μ A (fun ω ↦ δ * (h₁ ω + h₂ ω)) +
              ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) := by
            rw [← h_dyadic, ← h_mul]
        _ ≤ choquetIntegralE μ A (fun ω ↦ f ω + g ω) + ENNReal.ofReal ε :=
            add_le_add h_mono_sum h2δ_le
  refine le_antisymm ?_ ?_
  · exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      simpa only [ENNReal.ofReal_coe_nnreal] using (hle (ε : ℝ) hε).1
  · exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      simpa only [ENNReal.ofReal_coe_nnreal] using (hle (ε : ℝ) hε).2

/-- **Comonotonic additivity (extended nonnegative form)**: for any normalized capacity `μ` and
measurable comonotonic `f, g : Ω → ℝ≥0∞` on `A`,
`(C)∫_A (f + g) dμ = (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetIntegralE_add_of_isComonotoneOn {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hcom : IsComonotoneOn A f g) :
    choquetIntegralE μ A (fun ω ↦ f ω + g ω) =
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
  -- Step 1: Truncate `f` and `g` at `M + 1`, preserving comonotonicity.
  have htrunc_eq : ∀ M : ℕ,
      choquetIntegralE μ A (fun ω ↦ min (f ω) ((M + 1 : ℕ) : ℝ≥0∞) +
        min (g ω) ((M + 1 : ℕ) : ℝ≥0∞)) =
      choquetIntegralE μ A (fun ω ↦ min (f ω) ((M + 1 : ℕ) : ℝ≥0∞)) +
        choquetIntegralE μ A (fun ω ↦ min (g ω) ((M + 1 : ℕ) : ℝ≥0∞)) := fun M ↦ by
    let K : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞)
    have hcomM : IsComonotoneOn A (fun ω ↦ min (f ω) K) (fun ω ↦ min (g ω) K) :=
      hcom.comp_monotone (fun _ _ h ↦ min_le_min_right K h) (fun _ _ h ↦ min_le_min_right K h)
    exact choquetIntegralE_add_bounded_of_comonotone hμ hA (hf.min measurable_const)
      (hg.min measurable_const) K (fun _ _ ↦ min_le_right _ _) (fun _ _ ↦ min_le_right _ _)
      (ENNReal.natCast_ne_top (M + 1)) hcomM
  have hIoi_eq : Set.Ioi (0 : ℝ) = ⋃ M : ℕ, Set.Ioc (0 : ℝ) (M : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun ht ↦ let ⟨M, hM⟩ := exists_nat_ge t; ⟨M, ht, hM⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hmon_set : Monotone (fun M : ℕ ↦ Set.Ioc (0 : ℝ) (M : ℝ)) :=
    fun _ _ hmn _ hx ↦ ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hmn)⟩
  have hchoquet_eq_iSup : ∀ φ : Ω → ℝ≥0∞, choquetIntegralE μ A φ =
      ⨆ M : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
        ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < φ ω} ∩ A)) := fun φ ↦ by
    rw [choquetIntegralE_def, hIoi_eq,
      setLIntegral_iUnion_of_directed
        (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < φ ω} ∩ A))) hmon_set.directed_le]
  -- Step 2: Prove `≤` by passing to the supremum over truncated domains `(0, M]`.
  have hle1 : choquetIntegralE μ A (fun ω ↦ f ω + g ω) ≤
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
    rw [hchoquet_eq_iSup]
    refine iSup_le fun M ↦ ?_
    let K : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞)
    let fM : Ω → ℝ≥0∞ := fun ω ↦ min (f ω) K
    let gM : Ω → ℝ≥0∞ := fun ω ↦ min (g ω) K
    have hfM : Measurable fM := hf.min measurable_const
    have hgM : Measurable gM := hg.min measurable_const
    have hIoc_le : ∀ t ∈ Set.Ioc (0 : ℝ) (M : ℝ),
        {ω | ENNReal.ofReal t < f ω + g ω} ∩ A ⊆
          {ω | ENNReal.ofReal t < fM ω + gM ω} ∩ A := fun t ht ω ⟨hlt, ha⟩ ↦ by
      refine ⟨?_, ha⟩
      have ht_lt_K : ENNReal.ofReal t < K := ofReal_lt_natCast_succ ht
      by_cases hft : K ≤ f ω
      · exact ht_lt_K.trans_le (le_trans (by simp [fM, min_eq_right hft]) le_self_add)
      · by_cases hgt : K ≤ g ω
        · exact ht_lt_K.trans_le (le_trans (by simp [gM, min_eq_right hgt]) le_add_self)
        · change ENNReal.ofReal t < fM ω + gM ω
          dsimp only [fM, gM]
          rwa [min_eq_left (not_le.mp hft).le, min_eq_left (not_le.mp hgt).le]
    calc ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
            ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + g ω} ∩ A))
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
            ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < fM ω + gM ω} ∩ A)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          exact hμ.mono ((hf.add hg measurableSet_Ioi).inter hA)
            ((hfM.add hgM measurableSet_Ioi).inter hA) (hIoc_le t ht)
      _ ≤ choquetIntegralE μ A (fun ω ↦ fM ω + gM ω) := by
          rw [choquetIntegralE_def]
          exact lintegral_mono_set Set.Ioc_subset_Ioi_self
      _ = choquetIntegralE μ A fM + choquetIntegralE μ A gM := htrunc_eq M
      _ ≤ choquetIntegralE μ A f + choquetIntegralE μ A g :=
          add_le_add (choquetIntegralE_mono hμ hA hfM hf fun _ _ ↦ min_le_left _ _)
            (choquetIntegralE_mono hμ hA hgM hg fun _ _ ↦ min_le_left _ _)
  -- Step 3: Prove `≥` by taking suprema over `(0, M]` and `(0, N]` jointly via `max M N`.
  have hle2 : choquetIntegralE μ A f + choquetIntegralE μ A g ≤
      choquetIntegralE μ A (fun ω ↦ f ω + g ω) := by
    let I : (Ω → ℝ≥0∞) → ℕ → ℝ≥0∞ := fun φ M ↦
      ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ), ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < φ ω} ∩ A))
    have hI_le_trunc : ∀ {φ : Ω → ℝ≥0∞}, Measurable φ → ∀ M : ℕ,
        I φ M ≤ choquetIntegralE μ A (fun ω ↦ min (φ ω) ((M + 1 : ℕ) : ℝ≥0∞)) := by
      intro φ hφ M
      calc I φ M
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
              ENNReal.ofReal
                (μ ({ω | ENNReal.ofReal t < min (φ ω) ((M + 1 : ℕ) : ℝ≥0∞)} ∩ A)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
            exact hμ.mono ((hφ measurableSet_Ioi).inter hA)
              (((hφ.min measurable_const) measurableSet_Ioi).inter hA)
              fun ω ⟨hlt, ha⟩ ↦ ⟨lt_min hlt (ofReal_lt_natCast_succ ht), ha⟩
        _ ≤ choquetIntegralE μ A (fun ω ↦ min (φ ω) ((M + 1 : ℕ) : ℝ≥0∞)) := by
            rw [choquetIntegralE_def]; exact lintegral_mono_set Set.Ioc_subset_Ioi_self
    have hbound : ∀ M : ℕ, I f M + I g M ≤ choquetIntegralE μ A (fun ω ↦ f ω + g ω) := fun M ↦ by
      let K : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞)
      have hsum_le := choquetIntegralE_mono hμ hA
        ((hf.min (measurable_const (a := K))).add (hg.min (measurable_const (a := K)))) (hf.add hg)
        fun _ _ ↦ add_le_add (min_le_left _ _) (min_le_left _ _)
      exact (add_le_add (hI_le_trunc hf M) (hI_le_trunc hg M)).trans
        ((htrunc_eq M).symm.trans_le hsum_le)
    rw [hchoquet_eq_iSup f, hchoquet_eq_iSup g, ENNReal.iSup_add]
    refine iSup_le fun M ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun N ↦ ?_
    exact (add_le_add (lintegral_mono_set (hmon_set (le_max_left M N)))
      (lintegral_mono_set (hmon_set (le_max_right M N)))).trans (hbound (max M N))
  exact le_antisymm hle1 hle2

/-! ### Comonotonic Additivity for Real-Valued Functions -/

private lemma choquetIntegrable_add_of_isComonotoneOn {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (hcom : IsComonotoneOn A f g) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) := by
  have hfg_m : Measurable (fun ω ↦ f ω + g ω) := hf.1.add hg.1
  refine ⟨hfg_m, ?_, ?_⟩
  · -- Upper tail integrability on `(0, ∞)` dominated by half-rescaled tails of `f` and `g`.
    have hpre : (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext t; simp
    have hscale : IntegrableOn
        (fun t ↦ μ ({ω | (2⁻¹ : ℝ) * t < f ω} ∩ A) + μ ({ω | (2⁻¹ : ℝ) * t < g ω} ∩ A))
        (Set.Ioi 0) volume :=
      (integrableOn_comp_half_mul measurableSet_Ioi hpre hf.2.1).add
        (integrableOn_comp_half_mul measurableSet_Ioi hpre hg.2.1)
    refine hscale.mono' (measurable_tailC hμ hA hfg_m).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_interC hA hfg_m t))]
    rcases comonotone_tail_union_or hcom ((2⁻¹ : ℝ) * t) with hsub | hsub
    · have hm : {ω | t < f ω + g ω} ∩ A ⊆ {ω | (2⁻¹ : ℝ) * t < g ω} ∩ A := fun ω ⟨hlt, ha⟩ ↦ by
        change t < f ω + g ω at hlt
        rcases lt_or_ge ((2⁻¹ : ℝ) * t) (f ω) with h1 | h1
        · exact hsub ⟨h1, ha⟩
        · exact ⟨by change (2⁻¹ : ℝ) * t < g ω; linarith, ha⟩
      have h1 := hμ.mono (measurableSet_gt_interC hA hfg_m t)
        (measurableSet_gt_interC hA hg.1 _) hm
      linarith [hμ.nonneg (measurableSet_gt_interC hA hf.1 ((2⁻¹ : ℝ) * t))]
    · have hm : {ω | t < f ω + g ω} ∩ A ⊆ {ω | (2⁻¹ : ℝ) * t < f ω} ∩ A := fun ω ⟨hlt, ha⟩ ↦ by
        change t < f ω + g ω at hlt
        rcases lt_or_ge ((2⁻¹ : ℝ) * t) (g ω) with h1 | h1
        · exact hsub ⟨h1, ha⟩
        · exact ⟨by change (2⁻¹ : ℝ) * t < f ω; linarith, ha⟩
      have h1 := hμ.mono (measurableSet_gt_interC hA hfg_m t)
        (measurableSet_gt_interC hA hf.1 _) hm
      linarith [hμ.nonneg (measurableSet_gt_interC hA hg.1 ((2⁻¹ : ℝ) * t))]
  · -- Lower tail integrability on `(-∞, 0)` dominated by half-rescaled shifted tails.
    have hpre : (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio 0 := by
      ext t; exact ⟨fun h ↦ neg_of_mul_neg_right h (by norm_num),
        fun h ↦ mul_neg_of_pos_of_neg (by norm_num) h⟩
    have hscale : IntegrableOn
        (fun t ↦ -((μ ({ω | (2⁻¹ : ℝ) * t < f ω} ∩ A) - μ A) +
          (μ ({ω | (2⁻¹ : ℝ) * t < g ω} ∩ A) - μ A)))
        (Set.Iio 0) volume :=
      ((integrableOn_comp_half_mul measurableSet_Iio hpre hf.2.2).add
        (integrableOn_comp_half_mul measurableSet_Iio hpre hg.2.2)).neg
    refine hscale.mono' ((measurable_tailC hμ hA hfg_m).sub_const (μ A)).aestronglyMeasurable ?_
    filter_upwards with t
    have hleA : μ ({ω | t < f ω + g ω} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interC hA hfg_m t) hA Set.inter_subset_right
    have hleAf : μ ({ω | (2⁻¹ : ℝ) * t < f ω} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interC hA hf.1 _) hA Set.inter_subset_right
    have hleAg : μ ({ω | (2⁻¹ : ℝ) * t < g ω} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interC hA hg.1 _) hA Set.inter_subset_right
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hleA)]
    rcases comonotone_tail_union_or hcom ((2⁻¹ : ℝ) * t) with hsub | hsub
    · have hm : {ω | (2⁻¹ : ℝ) * t < f ω} ∩ A ⊆ {ω | t < f ω + g ω} ∩ A := fun ω ⟨hfω, ha⟩ ↦ by
        have hgω : (2⁻¹ : ℝ) * t < g ω := (hsub ⟨hfω, ha⟩).1
        change (2⁻¹ : ℝ) * t < f ω at hfω
        exact ⟨by change t < f ω + g ω; linarith, ha⟩
      have h1 := hμ.mono (measurableSet_gt_interC hA hf.1 _)
        (measurableSet_gt_interC hA hfg_m t) hm
      linarith
    · have hm : {ω | (2⁻¹ : ℝ) * t < g ω} ∩ A ⊆ {ω | t < f ω + g ω} ∩ A := fun ω ⟨hgω, ha⟩ ↦ by
        have hfω : (2⁻¹ : ℝ) * t < f ω := (hsub ⟨hgω, ha⟩).1
        change (2⁻¹ : ℝ) * t < g ω at hgω
        exact ⟨by change t < f ω + g ω; linarith, ha⟩
      have h1 := hμ.mono (measurableSet_gt_interC hA hg.1 _)
        (measurableSet_gt_interC hA hfg_m t) hm
      linarith

private lemma choquetSetIntegral_add_of_isComonotoneOn_of_nonneg {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ} (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    (hg0 : ∀ ω ∈ A, 0 ≤ g ω) (hf : ChoquetIntegrable μ A f) (hg : ChoquetIntegrable μ A g)
    (hcom : IsComonotoneOn A f g) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) =
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  have hfg0 : ∀ ω ∈ A, 0 ≤ f ω + g ω := fun ω ha ↦ add_nonneg (hf0 ω ha) (hg0 ω ha)
  have hci := choquetIntegrable_add_of_isComonotoneOn hμ hA hf hg hcom
  refine ⟨hci, ?_⟩
  have hcomE : IsComonotoneOn A (fun ω ↦ ENNReal.ofReal (f ω)) (fun ω ↦ ENNReal.ofReal (g ω)) :=
    hcom.comp_monotone (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hF_m : Measurable (fun ω ↦ ENNReal.ofReal (f ω)) := ENNReal.measurable_ofReal.comp hf.1
  have hG_m : Measurable (fun ω ↦ ENNReal.ofReal (g ω)) := ENNReal.measurable_ofReal.comp hg.1
  have hFG_m : Measurable (fun ω ↦ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) := hF_m.add hG_m
  have hFG'_m : Measurable (fun ω ↦ ENNReal.ofReal (f ω + g ω)) :=
    ENNReal.measurable_ofReal.comp (hf.1.add hg.1)
  have haddE := choquetIntegralE_add_of_isComonotoneOn hμ hA hF_m hG_m hcomE
  have heq : choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) =
      choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω + g ω)) := by
    refine le_antisymm ?_ ?_
    · refine choquetIntegralE_mono hμ hA hFG_m hFG'_m fun ω ha ↦ ?_
      rw [ENNReal.ofReal_add (hf0 ω ha) (hg0 ω ha)]
    · refine choquetIntegralE_mono hμ hA hFG'_m hFG_m fun ω ha ↦ ?_
      rw [ENNReal.ofReal_add (hf0 ω ha) (hg0 ω ha)]
  change choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) =
    choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω)) +
      choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (g ω)) at haddE
  rw [heq, choquetIntegralE_ofReal hμ hA hci hfg0,
    choquetIntegralE_ofReal hμ hA hf hf0, choquetIntegralE_ofReal hμ hA hg hg0,
    ← ENNReal.ofReal_add (choquetSetIntegral_nonneg_of_isCapacity hμ hA hf.1 hf0)
      (choquetSetIntegral_nonneg_of_isCapacity hμ hA hg.1 hg0)] at haddE
  exact (ENNReal.ofReal_eq_ofReal_iff
    (choquetSetIntegral_nonneg_of_isCapacity hμ hA (hf.1.add hg.1) hfg0)
    (add_nonneg (choquetSetIntegral_nonneg_of_isCapacity hμ hA hf.1 hf0)
      (choquetSetIntegral_nonneg_of_isCapacity hμ hA hg.1 hg0))).mp haddE

private lemma choquetSetIntegral_add_of_isComonotoneOn_of_bddBelow {μ : Set Ω → ℝ}
    (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ}
    (hf : ChoquetIntegrable μ A f) (hg : ChoquetIntegrable μ A g) (hcom : IsComonotoneOn A f g)
    (M₁ M₂ : ℝ) (hM₁ : ∀ ω ∈ A, M₁ ≤ f ω) (hM₂ : ∀ ω ∈ A, M₂ ≤ g ω) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) =
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  let f' : Ω → ℝ := fun ω ↦ f ω + (-M₁)
  let g' : Ω → ℝ := fun ω ↦ g ω + (-M₂)
  have hf'0 : ∀ ω ∈ A, 0 ≤ f' ω := fun ω ha ↦ by dsimp only [f']; linarith [hM₁ ω ha]
  have hg'0 : ∀ ω ∈ A, 0 ≤ g' ω := fun ω ha ↦ by dsimp only [g']; linarith [hM₂ ω ha]
  have hf' : ChoquetIntegrable μ A f' :=
    (choquetIntegrable_add_const_iff hμ hA hf.1 (-M₁)).mpr hf
  have hg' : ChoquetIntegrable μ A g' :=
    (choquetIntegrable_add_const_iff hμ hA hg.1 (-M₂)).mpr hg
  have hcom' : IsComonotoneOn A f' g' :=
    hcom.comp_monotone (φ := fun x ↦ x + (-M₁)) (ψ := fun y ↦ y + (-M₂))
      (fun _ _ h ↦ by linarith) (fun _ _ h ↦ by linarith)
  obtain ⟨hsum', heq'⟩ :=
    choquetSetIntegral_add_of_isComonotoneOn_of_nonneg hμ hA hf'0 hg'0 hf' hg' hcom'
  have hsum_eq : (fun ω ↦ f' ω + g' ω) = fun ω ↦ (f ω + g ω) + (-(M₁ + M₂)) :=
    funext fun ω ↦ by dsimp only [f', g']; ring
  rw [hsum_eq] at hsum' heq'
  have hci : ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) :=
    (choquetIntegrable_add_const_iff hμ hA (hf.1.add hg.1) (-(M₁ + M₂))).mp hsum'
  rw [choquetSetIntegral_add_const_of_integrable hμ hA hci (-(M₁ + M₂)),
    choquetSetIntegral_add_const_of_integrable hμ hA hf (-M₁),
    choquetSetIntegral_add_const_of_integrable hμ hA hg (-M₂)] at heq'
  exact ⟨hci, by linarith⟩

/-- **Comonotonic additivity (real-valued form)**: for any normalized capacity `μ` and
Choquet-integrable comonotonic functions `f, g : Ω → ℝ` on `A`, `f + g` is Choquet integrable on
`A` and `(C)∫_A (f + g) dμ = (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetSetIntegral_add_of_isComonotoneOn {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (hcom : IsComonotoneOn A f g) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) =
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  have hci := choquetIntegrable_add_of_isComonotoneOn hμ hA hf hg hcom
  refine ⟨hci, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · have hz : ∀ φ : Ω → ℝ, choquetSetIntegral μ ∅ φ = 0 := fun φ ↦ by
      simp [choquetSetIntegral_def, choquetIntegral_def, hμ.map_empty]
    simp [hz]
  -- Step 1: Truncate `f` and `g` below at `-n`, where additivity holds by the bounded-below case.
  let f_n : ℕ → Ω → ℝ := fun n ω ↦ max (f ω) (-(n : ℝ))
  let g_n : ℕ → Ω → ℝ := fun n ω ↦ max (g ω) (-(n : ℝ))
  have hf_n_m : ∀ n, Measurable (f_n n) := fun _ ↦ hf.1.max measurable_const
  have hg_n_m : ∀ n, Measurable (g_n n) := fun _ ↦ hg.1.max measurable_const
  have heq_n : ∀ n : ℕ, choquetSetIntegral μ A (fun ω ↦ f_n n ω + g_n n ω) =
      choquetSetIntegral μ A (f_n n) + choquetSetIntegral μ A (g_n n) := fun n ↦ by
    have hcom_n : IsComonotoneOn A (f_n n) (g_n n) :=
      hcom.comp_monotone (fun _ _ h ↦ max_le_max_right _ h) (fun _ _ h ↦ max_le_max_right _ h)
    exact (choquetSetIntegral_add_of_isComonotoneOn_of_bddBelow hμ hA
      (hf.max_neg_nat hμ hA n) (hg.max_neg_nat hμ hA n) hcom_n (-(n : ℝ)) (-(n : ℝ))
      (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)).2
  -- Step 2: Show the truncated sum integrals converge via stabilization on `(0, ∞)` and DCT.
  have hIoi : Tendsto
      (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f_n n ω + g_n n ω} ∩ A))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f ω + g ω} ∩ A))) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|f ω₀| + |g ω₀| + 1)
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have hn_gt : |f ω₀| + |g ω₀| + 1 < n := hN₀.trans_le (Nat.cast_le.mpr hn)
    rw [tail_add_max_neg_eq hcom hω₀
      (by linarith [neg_abs_le (f ω₀), abs_nonneg (g ω₀)])
      (by linarith [neg_abs_le (g ω₀), abs_nonneg (f ω₀)])
      (by linarith [le_abs_self (f ω₀), abs_nonneg (g ω₀), ht0])
      (by linarith [le_abs_self (g ω₀), abs_nonneg (f ω₀), ht0])]
  have hIio : Tendsto
      (fun n : ℕ ↦ ∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f_n n ω + g_n n ω} ∩ A) - μ A))
      atTop (𝓝 (∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f ω + g ω} ∩ A) - μ A))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ -(μ ({ω | t < f ω + g ω} ∩ A) - μ A)) ?_ hci.2.2.neg ?_ ?_
    · exact fun n ↦
        ((measurable_tailC hμ hA ((hf_n_m n).add (hg_n_m n))).sub_const
          (μ A)).aestronglyMeasurable
    · intro n
      filter_upwards with t
      have h1 : μ ({ω | t < f_n n ω + g_n n ω} ∩ A) ≤ μ A :=
        hμ.mono (measurableSet_gt_interC hA ((hf_n_m n).add (hg_n_m n)) t) hA
          Set.inter_subset_right
      have h3 : μ ({ω | t < f ω + g ω} ∩ A) ≤ μ ({ω | t < f_n n ω + g_n n ω} ∩ A) :=
        hμ.mono (measurableSet_gt_interC hA (hf.1.add hg.1) t)
          (measurableSet_gt_interC hA ((hf_n_m n).add (hg_n_m n)) t)
          fun ω ⟨ht, ha⟩ ↦ by
            change t < f ω + g ω at ht
            exact ⟨lt_of_lt_of_le ht (add_le_add (le_max_left _ _) (le_max_left _ _)), ha⟩
      rw [Real.norm_of_nonpos (sub_nonpos.mpr h1)]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with t _
      obtain ⟨N, hN⟩ := exists_nat_gt (|f ω₀| + |g ω₀| + |t| + 1)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hn_gt : |f ω₀| + |g ω₀| + |t| + 1 < n := hN.trans_le (Nat.cast_le.mpr hn)
      rw [tail_add_max_neg_eq hcom hω₀
        (by linarith [neg_abs_le (f ω₀), abs_nonneg (g ω₀), abs_nonneg t])
        (by linarith [neg_abs_le (g ω₀), abs_nonneg (f ω₀), abs_nonneg t])
        (by linarith [le_abs_self (f ω₀), neg_abs_le t, abs_nonneg (g ω₀)])
        (by linarith [le_abs_self (g ω₀), neg_abs_le t, abs_nonneg (f ω₀)])]
  -- Step 3: Conclude by uniqueness of limits.
  have htend_sum : Tendsto (fun n : ℕ ↦ choquetSetIntegral μ A (fun ω ↦ f_n n ω + g_n n ω))
      atTop (𝓝 (choquetSetIntegral μ A (fun ω ↦ f ω + g ω))) := by
    have hfun : (fun n : ℕ ↦ choquetSetIntegral μ A (fun ω ↦ f_n n ω + g_n n ω)) =
        fun n : ℕ ↦ (∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f_n n ω + g_n n ω} ∩ A)) +
          ∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f_n n ω + g_n n ω} ∩ A) - μ A) :=
      funext fun n ↦ choquetSetIntegral_eq_strict_tail hμ hA ((hf_n_m n).add (hg_n_m n))
    rw [hfun, choquetSetIntegral_eq_strict_tail hμ hA hci.1]
    exact hIoi.add hIio
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ choquetSetIntegral μ A (f_n n) + choquetSetIntegral μ A (g_n n))
        atTop (𝓝 (choquetSetIntegral μ A f + choquetSetIntegral μ A g)) :=
    (tendsto_choquetSetIntegral_max_neg_nat hμ hA hf).add
      (tendsto_choquetSetIntegral_max_neg_nat hμ hA hg)
  have htend_lhs :
      Tendsto (fun n : ℕ ↦ choquetSetIntegral μ A (f_n n) + choquetSetIntegral μ A (g_n n))
        atTop (𝓝 (choquetSetIntegral μ A (fun ω ↦ f ω + g ω))) := by
    simpa only [heq_n] using htend_sum
  exact tendsto_nhds_unique htend_lhs htend_rhs

end ComonotonicAdditivity

end MeasureTheory

end
