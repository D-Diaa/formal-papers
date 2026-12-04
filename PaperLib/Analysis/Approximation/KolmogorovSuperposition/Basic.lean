/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.TietzeExtension

/-!
# Kolmogorov–Arnold Superposition Theorem (Kahane's Baire-Category Proof)

Formalizes Kahane's 1975 Baire-category proof of the Kolmogorov–Arnold superposition theorem:
for every dimension `m ≥ 1`, generic tuples of continuous monotone profiles on `[0, 1]` together
with `ℚ`-linearly independent positive weights yield a universal inner representation on `[0, 1]^m`,
extended by affine rescaling to arbitrary cubes `[a, b]^m` and by Tietze extension to finite
families of continuous functions on arbitrary compact subsets `K ⊆ ℝ^m`.

## Main declarations

* `Analysis.exists_linearIndependent_rat_pos`: existence of positive `ℚ`-linearly independent
  weights `μ : Fin m → ℝ` summing to at most `1` for every `m : ℕ`.
* `Analysis.kolmogorov_superposition_unitCube`: Kahane's universal inner representation on
  `[0, 1]^m` (`1 ≤ m`) with continuous monotone profiles `ψ₀` and `ℚ`-independent `μ`.
* `Analysis.kolmogorov_superposition_cube`: affine-rescaled Kolmogorov superposition on any
  nondegenerate compact cube `[a, b]^m` (`a < b`).
* `Analysis.kolmogorov_superposition_compact`: Tietze-extended Kolmogorov superposition for finite
  families `G : Fin r → C(K, ℝ)` on any compact `K ⊆ ℝ^m` with shared inner functions `ψ`.
-/

@[expose] public section

open scoped Topology

namespace Analysis

/-! ### 1. Positive `ℚ`-Linearly Independent Weights -/

section RatWeights

private lemma exists_linearIndependent_rat_pos_raw (k : ℕ) :
    ∃ ν : Fin k → ℝ, (∀ i, 0 < ν i) ∧ LinearIndependent ℚ ν := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, Fintype.linearIndependent_iff.mpr fun _ _ i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨ν, hpos, hli⟩ := ih
    let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range ν)
    have hcount : (S : Set ℝ).Countable := by
      let φ : (Fin k → ℚ) → ℝ := fun c ↦ ∑ i, (c i : ℝ) * ν i
      have hsub : (S : Set ℝ) ⊆ Set.range φ := fun y hy ↦ by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
        exact ⟨c, by simpa [φ, Rat.smul_def] using hc⟩
      exact (Set.countable_range φ).mono hsub
    have hnot : ∃ y : ℝ, y ∉ S := by
      by_contra h
      push Not at h
      exact Set.not_countable_univ ((Set.eq_univ_iff_forall.mpr h) ▸ hcount)
    obtain ⟨y, hy⟩ := hnot
    have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ S.zero_mem)
    have hny : -y ∉ S := fun hmem ↦ hy (by simpa using S.neg_mem hmem)
    let x : ℝ := |y|
    have hx0 : 0 < x := abs_pos.mpr hy0
    have hxS : x ∉ S := by
      rcases abs_cases y with ⟨hxy, _⟩ | ⟨hxy, _⟩
      · simpa [x, hxy] using hy
      · simpa [x, hxy] using hny
    refine ⟨Fin.snoc ν x, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hx0
      | cast j => simpa using hpos j
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hlast : c (Fin.last k) = 0 := by
        by_contra hne
        have hmul : (c (Fin.last k) : ℝ) * x = -(∑ i : Fin k, (c i.castSucc : ℝ) * ν i) := by
          have := hc
          simp only [Rat.smul_def] at this
          linarith
        have hneR : (c (Fin.last k) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
        have hx_eq : x = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • ν i := by
          calc
            x = (c (Fin.last k) : ℝ)⁻¹ * ((c (Fin.last k) : ℝ) * x) := by field_simp [hneR]
            _ = (-(c (Fin.last k))⁻¹ : ℚ) • ∑ i : Fin k, c i.castSucc • ν i := by
              rw [hmul]; simp [Rat.smul_def, mul_neg]
        exact hxS (hx_eq ▸ S.smul_mem _
          (S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
      have hfront : ∀ i : Fin k, c i.castSucc = 0 :=
        (Fintype.linearIndependent_iff.mp hli) _ (by simpa [hlast] using hc)
      exact Fin.lastCases hlast hfront

/-- Existence of positive `ℚ`-linearly independent weights `μ : Fin m → ℝ` summing to at most
`1`, for every dimension `m : ℕ`. -/
theorem exists_linearIndependent_rat_pos (m : ℕ) :
    ∃ μ : Fin m → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧ LinearIndependent ℚ μ := by
  obtain ⟨ν, hpos, hli⟩ := exists_linearIndependent_rat_pos_raw m
  set s : ℝ := 1 + ∑ i : Fin m, ν i
  have hs_pos : 0 < s := by
    have hsum : 0 ≤ ∑ i : Fin m, ν i := Finset.sum_nonneg fun i _ ↦ (hpos i).le
    linarith
  refine ⟨fun i ↦ ν i / s, fun i ↦ div_pos (hpos i) hs_pos, ?_, ?_⟩
  · rw [← Finset.sum_div, div_le_one hs_pos]
    linarith
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdiv : (∑ i : Fin m, (c i : ℝ) * ν i) / s = 0 := by
      simpa [Rat.smul_def, div_eq_mul_inv, mul_assoc, Finset.sum_mul] using hc
    have hsum0 : ∑ i : Fin m, c i • ν i = 0 := by
      simpa [Rat.smul_def] using (div_eq_zero_iff.mp hdiv).resolve_right hs_pos.ne'
    exact (Fintype.linearIndependent_iff.mp hli) c hsum0

end RatWeights

/-! ### 2. Kahane's Baire-Category Proof of Kolmogorov Superposition -/

noncomputable section

section KahaneGrid

private def gridLeft (m K : ℕ) (q : Fin (2 * m + 1)) (j : Fin (K + 1)) : ℝ :=
  max 0 (((((j : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ) /
    (((2 * m + 1) * K : ℕ) : ℝ))

private def gridRight (m K : ℕ) (q : Fin (2 * m + 1)) (j : Fin (K + 1)) : ℝ :=
  min 1 (((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) : ℤ) : ℝ)) /
    (((2 * m + 1) * K : ℕ) : ℝ))

private lemma gridLeft_le_gridRight (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin (K + 1)) :
    gridLeft m K q j ≤ gridRight m K q j := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  refine max_le (le_min zero_le_one (div_nonneg ?_ hden.le))
    (le_min ((div_le_one hden).mpr ?_) (div_le_div_of_nonneg_right ?_ hden.le))
  · exact_mod_cast (by positivity : (0 : ℤ) ≤ (j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ))
  · have hj : (j.val : ℝ) ≤ K := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hq : (q.val : ℝ) + 1 ≤ 2 * m + 1 := by exact_mod_cast q.isLt
    have hmul : ((j.val : ℝ) - 1) * (2 * m + 1) ≤ ((K : ℝ) - 1) * (2 * m + 1) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hj 1) (by positivity)
    push_cast; linarith
  · have hM : (1 : ℝ) ≤ 2 * m + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
    push_cast; linarith

private lemma gridLeft_mem_Icc (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin (K + 1)) : gridLeft m K q j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, (gridLeft_le_gridRight m hK q j).trans (min_le_left _ _)⟩

private lemma gridRight_mem_Icc (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin (K + 1)) : gridRight m K q j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(le_max_left _ _).trans (gridLeft_le_gridRight m hK q j), min_le_left _ _⟩

private lemma gridLeft_zero_eq_zero (m K : ℕ) (q : Fin (2 * m + 1)) :
    gridLeft m K q 0 = 0 := by
  have hden : (0 : ℝ) ≤ (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ hden)
  have hq : (q.val : ℝ) + 1 ≤ 2 * m + 1 := by exact_mod_cast q.isLt
  have h0 : ((0 : Fin (K + 1)) : ℤ) = 0 := rfl
  rw [h0]; push_cast; linarith

private lemma gridRight_last_eq_one (m : ℕ) {K : ℕ} (hK : 1 ≤ K) (q : Fin (2 * m + 1)) :
    gridRight m K q (Fin.last K) = 1 := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  refine min_eq_left ((one_le_div hden).mpr ?_)
  have hl : ((Fin.last K : Fin (K + 1)) : ℤ) = K := rfl
  rw [hl]; push_cast
  nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]

private lemma gridRight_castSucc_eq (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) :
    gridRight m K q j.castSucc =
      ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) : ℤ) : ℝ) /
        (((2 * m + 1) * K : ℕ) : ℝ)) := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  have hcs : (j.castSucc : ℤ) = j := rfl
  rw [gridRight, hcs]
  refine min_eq_right ((div_le_one hden).mpr ?_)
  have hj := j.isLt
  have hq := q.isLt
  exact_mod_cast (by nlinarith : j.val * (2 * m + 1) + q.val ≤ (2 * m + 1) * K)

private lemma gridLeft_succ_eq (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) :
    gridLeft m K q j.succ =
      ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ) /
        (((2 * m + 1) * K : ℕ) : ℝ)) := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  have hnum : (0 : ℝ) ≤ ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ)) := by
    exact_mod_cast (by positivity : (0 : ℤ) ≤ (j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1)
  have hcast : ((j.succ : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 =
      (j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 := by simp [Fin.val_succ]
  simpa [gridLeft, hcast] using max_eq_right (div_nonneg hnum hden.le)

private lemma gridRight_lt_gridLeft_succ (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) :
    gridRight m K q j.castSucc < gridLeft m K q j.succ := by
  rw [gridRight_castSucc_eq m hK q j, gridLeft_succ_eq m hK q j]
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff_of_pos_right hden]
  norm_cast; omega

private lemma gridLeft_mono (m K : ℕ) (q : Fin (2 * m + 1)) : Monotone (gridLeft m K q) := by
  intro j₁ j₂ hj
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have hjZ : (j₁.val : ℤ) ≤ (j₂.val : ℤ) := Int.ofNat_le.mpr hj
  have hmul : ((j₁.val : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) ≤
      ((j₂.val : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hjZ 1) (by positivity)
  exact_mod_cast (by linarith :
    ((j₁.val : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 ≤
      ((j₂.val : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1)

private lemma gridRight_sub_gridLeft_le (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin (K + 1)) :
    gridRight m K q j - gridLeft m K q j ≤ 1 / (K : ℝ) := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have h3 : ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) : ℤ) : ℝ) -
      ((((j : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ)) /
      (((2 * m + 1) * K : ℕ) : ℝ) ≤ 1 / (K : ℝ) := by
    rw [div_le_div_iff₀ hden hKpos]; push_cast
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
  calc
    gridRight m K q j - gridLeft m K q j
      ≤ ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) : ℤ) : ℝ) /
          (((2 * m + 1) * K : ℕ) : ℝ)) -
        (((((j : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ) /
          (((2 * m + 1) * K : ℕ) : ℝ)) :=
        sub_le_sub (min_le_right _ _) (le_max_right _ _)
    _ = ((((j : ℤ) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) : ℤ) : ℝ) -
          ((((j : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ)) /
          (((2 * m + 1) * K : ℕ) : ℝ) := (sub_div _ _ _).symm
    _ ≤ 1 / (K : ℝ) := h3

private lemma gridLeft_succ_sub_gridLeft_le (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) :
    gridLeft m K q j.succ - gridLeft m K q j.castSucc ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [gridLeft_succ_eq m hK q j]
  have h2 : (((((j.castSucc : ℤ) - 1) * ((2 * m + 1 : ℕ) : ℤ) + (q : ℤ) + 1 : ℤ) : ℝ) /
      (((2 * m + 1) * K : ℕ) : ℝ)) ≤ gridLeft m K q j.castSucc := le_max_right _ _
  refine (sub_le_sub_left h2 _).trans_eq ?_
  have hcs : (j.castSucc : ℤ) = j := rfl
  rw [hcs, ← sub_div]
  push_cast
  have hM : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hM, hKpos.ne']; ring

private lemma interval_or_gap_of_mem_Icc (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∃ j : Fin (K + 1), t ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j)) ∨
      (∃ j : Fin K, t ∈ Set.Ioo (gridRight m K q j.castSucc) (gridLeft m K q j.succ)) := by
  classical
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun j ↦ gridLeft m K q j ≤ t
  have h0 : (0 : Fin (K + 1)) ∈ S := by simp [S, gridLeft_zero_eq_zero, ht.1]
  let j₀ : Fin (K + 1) := S.max' ⟨0, h0⟩
  have hj₀_le : gridLeft m K q j₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  by_cases hright : t ≤ gridRight m K q j₀
  · exact Or.inl ⟨j₀, hj₀_le, hright⟩
  · push Not at hright
    have hj₀_lt : j₀.val < K := by
      by_contra hge
      have hj₀_isLt := j₀.isLt
      have hj₀_eq : j₀ = Fin.last K := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hj₀_eq, gridRight_last_eq_one m hK q] at hright
      linarith [ht.2]
    let j₁ : Fin K := ⟨j₀.val, hj₀_lt⟩
    have hsucc_not : j₁.succ ∉ S := fun hmem ↦ by
      have hlt : j₀ < j₁.succ := by rw [Fin.lt_def, Fin.val_succ]; simp [j₁]
      exact (not_le_of_gt hlt) (Finset.le_max' S j₁.succ hmem)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsucc_not
    exact Or.inr ⟨j₁, (Fin.ext rfl : j₁.castSucc = j₀) ▸ hright, hsucc_not⟩

private lemma gap_unique_index (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {q₁ q₂ : Fin (2 * m + 1)} {j₁ j₂ : Fin K} {t : ℝ}
    (ht₁ : t ∈ Set.Ioo (gridRight m K q₁ j₁.castSucc) (gridLeft m K q₁ j₁.succ))
    (ht₂ : t ∈ Set.Ioo (gridRight m K q₂ j₂.castSucc) (gridLeft m K q₂ j₂.succ)) :
    q₁ = q₂ := by
  have hden : (0 : ℝ) < (((2 * m + 1) * K : ℕ) : ℝ) := by positivity
  rw [gridRight_castSucc_eq m hK q₁ j₁, gridLeft_succ_eq m hK q₁ j₁] at ht₁
  rw [gridRight_castSucc_eq m hK q₂ j₂, gridLeft_succ_eq m hK q₂ j₂] at ht₂
  let n₁ : ℕ := j₁.val * (2 * m + 1) + q₁.val
  let n₂ : ℕ := j₂.val * (2 * m + 1) + q₂.val
  let u : ℝ := t * (((2 * m + 1) * K : ℕ) : ℝ)
  have hu_eq : u = t * ((2 * (m : ℝ) + 1) * (K : ℝ)) := by dsimp only [u]; push_cast; rfl
  have hu₁ : (n₁ : ℝ) < u ∧ u < ((n₁ + 1 : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ hden).mp ht₁.1
    have h2 := (lt_div_iff₀ hden).mp ht₁.2
    push_cast [n₁] at h1 h2 ⊢
    exact ⟨by linarith [hu_eq], by linarith [hu_eq]⟩
  have hu₂ : (n₂ : ℝ) < u ∧ u < ((n₂ + 1 : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ hden).mp ht₂.1
    have h2 := (lt_div_iff₀ hden).mp ht₂.2
    push_cast [n₂] at h1 h2 ⊢
    exact ⟨by linarith [hu_eq], by linarith [hu_eq]⟩
  have heq : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hleR : ((n₁ + 1 : ℕ) : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      linarith [hu₁.2, hu₂.1]
    · have hleR : ((n₂ + 1 : ℕ) : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      linarith [hu₂.2, hu₁.1]
  have hmod := congrArg (· % (2 * m + 1)) heq
  dsimp only [n₁, n₂] at hmod
  rw [Nat.mul_add_mod_of_lt q₁.isLt, Nat.mul_add_mod_of_lt q₂.isLt] at hmod
  exact Fin.ext hmod

private lemma card_good_indices_ge (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (y : Fin m → Set.Icc (0 : ℝ) 1) :
    m + 1 ≤ (Finset.univ.filter fun q : Fin (2 * m + 1) ↦
      ∀ i : Fin m, ∃ j : Fin (K + 1),
        (y i : ℝ) ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j)).card := by
  classical
  let good : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun q ↦
    ∀ i : Fin m, ∃ j : Fin (K + 1),
      (y i : ℝ) ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j)
  let bad : Fin m → Finset (Fin (2 * m + 1)) := fun i ↦ Finset.univ.filter fun q ↦
    ¬ ∃ j : Fin (K + 1), (y i : ℝ) ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j)
  have hbad_card : ∀ i : Fin m, (bad i).card ≤ 1 := fun i ↦
    Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
      obtain ⟨j₁, hj₁⟩ := (interval_or_gap_of_mem_Icc m hK q₁ (y i).2).resolve_left
        (Finset.mem_filter.mp hq₁).2
      obtain ⟨j₂, hj₂⟩ := (interval_or_gap_of_mem_Icc m hK q₂ (y i).2).resolve_left
        (Finset.mem_filter.mp hq₂).2
      exact gap_unique_index m hK hj₁ hj₂
  have hcomp : Finset.univ \ good ⊆ Finset.univ.biUnion bad := by
    intro q hq
    have hnot : ¬ ∀ i : Fin m, ∃ j : Fin (K + 1),
        (y i : ℝ) ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j) := by
      simpa [good] using (Finset.mem_sdiff.mp hq).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, not_exists.mpr hi⟩⟩
  have hbad_union : (Finset.univ \ good).card ≤ m :=
    (Finset.card_le_card hcomp).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun i _ ↦ hbad_card i).trans_eq (by simp)))
  have hsplit := Finset.card_sdiff_add_card_inter Finset.univ good
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsplit
  change m + 1 ≤ good.card
  omega

end KahaneGrid

section KahaneBaire

private abbrev KahaneSpace (m : ℕ) := Fin (2 * m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)

private def kahaneSet (m : ℕ) : Set (KahaneSpace m) :=
  {φ | ∀ q, Monotone (φ q) ∧ ∀ t, φ q t ∈ Set.Icc (0 : ℝ) 1}

private lemma continuous_eval_at {α : Type*} [TopologicalSpace α] [CompactSpace α] (t : α) :
    Continuous (fun f : C(α, ℝ) ↦ f t) :=
  continuous_iff_continuousAt.mpr fun f ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {g} hg ↦
      (ContinuousMap.dist_apply_le_dist (f := g) (g := f) t).trans_lt hg⟩

private lemma isClosed_kahaneSet (m : ℕ) : IsClosed (kahaneSet m) := by
  have heq : kahaneSet m =
      (⋂ q : Fin (2 * m + 1), ⋂ t₁ : Set.Icc (0 : ℝ) 1, ⋂ t₂ : Set.Icc (0 : ℝ) 1,
        {φ : KahaneSpace m | t₁ ≤ t₂ → φ q t₁ ≤ φ q t₂}) ∩
      (⋂ q : Fin (2 * m + 1), ⋂ t : Set.Icc (0 : ℝ) 1,
        {φ : KahaneSpace m | 0 ≤ φ q t ∧ φ q t ≤ 1}) := by
    ext φ
    simp only [kahaneSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Monotone,
      Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun q _ _ ht ↦ (h q).1 ht, fun q t ↦ (h q).2 t⟩,
      fun ⟨h1, h2⟩ q ↦ ⟨fun t₁ t₂ ht ↦ h1 q t₁ t₂ ht, fun t ↦ h2 q t⟩⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun q ↦ isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
    by_cases h : t₁ ≤ t₂
    · simp only [h, true_implies]
      exact isClosed_le ((continuous_eval_at t₁).comp (continuous_apply q))
        ((continuous_eval_at t₂).comp (continuous_apply q))
    · simp [h]
  · refine isClosed_iInter fun q ↦ isClosed_iInter fun t ↦ ?_
    exact IsClosed.inter
      (isClosed_le continuous_const ((continuous_eval_at t).comp (continuous_apply q)))
      (isClosed_le ((continuous_eval_at t).comp (continuous_apply q)) continuous_const)

private lemma nonempty_kahaneSet (m : ℕ) : (kahaneSet m).Nonempty :=
  ⟨0, fun _ ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

private instance instCompleteSpaceContinuousMapIcc : CompleteSpace C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ).completeSpace

private instance instCompleteSpaceKahaneSet (m : ℕ) : CompleteSpace (kahaneSet m) :=
  (isClosed_kahaneSet m).completeSpace_coe

private def kahaneBoxLeft (m : ℕ) (μ : Fin m → ℝ) {K : ℕ} (hK : 1 ≤ K) (φ : KahaneSpace m)
    (p : Fin (2 * m + 1) × (Fin m → Fin (K + 1))) : ℝ :=
  ∑ i : Fin m, μ i * φ p.1 ⟨gridLeft m K p.1 (p.2 i), gridLeft_mem_Icc m hK p.1 (p.2 i)⟩

private def kahaneBoxRight (m : ℕ) (μ : Fin m → ℝ) {K : ℕ} (hK : 1 ≤ K) (φ : KahaneSpace m)
    (p : Fin (2 * m + 1) × (Fin m → Fin (K + 1))) : ℝ :=
  ∑ i : Fin m, μ i * φ p.1 ⟨gridRight m K p.1 (p.2 i), gridRight_mem_Icc m hK p.1 (p.2 i)⟩

private lemma continuous_kahaneBoxLeft (m : ℕ) (μ : Fin m → ℝ) {K : ℕ} (hK : 1 ≤ K)
    (p : Fin (2 * m + 1) × (Fin m → Fin (K + 1))) :
    Continuous (fun φ : KahaneSpace m ↦ kahaneBoxLeft m μ hK φ p) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    ((continuous_eval_at _).comp (continuous_apply p.1))

private lemma continuous_kahaneBoxRight (m : ℕ) (μ : Fin m → ℝ) {K : ℕ} (hK : 1 ≤ K)
    (p : Fin (2 * m + 1) × (Fin m → Fin (K + 1))) :
    Continuous (fun φ : KahaneSpace m ↦ kahaneBoxRight m μ hK φ p) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    ((continuous_eval_at _).comp (continuous_apply p.1))

private def kahaneOpenSet (m : ℕ) (μ : Fin m → ℝ) (n : ℕ) : Set (kahaneSet m) :=
  ⋃ (K : ℕ) (hK : n + 1 ≤ K), {φ : kahaneSet m |
    ∀ p₁ p₂ : Fin (2 * m + 1) × (Fin m → Fin (K + 1)), p₁ ≠ p₂ →
      kahaneBoxRight m μ (by omega) φ.1 p₁ < kahaneBoxLeft m μ (by omega) φ.1 p₂ ∨
      kahaneBoxRight m μ (by omega) φ.1 p₂ < kahaneBoxLeft m μ (by omega) φ.1 p₁}

private lemma isOpen_kahaneOpenSet (m : ℕ) (μ : Fin m → ℝ) (n : ℕ) :
    IsOpen (kahaneOpenSet m μ n) := by
  refine isOpen_iUnion fun K ↦ isOpen_iUnion fun hK ↦ ?_
  have hK1 : 1 ≤ K := by omega
  have heq : {φ : kahaneSet m |
      ∀ p₁ p₂ : Fin (2 * m + 1) × (Fin m → Fin (K + 1)), p₁ ≠ p₂ →
        kahaneBoxRight m μ hK1 φ.1 p₁ < kahaneBoxLeft m μ hK1 φ.1 p₂ ∨
        kahaneBoxRight m μ hK1 φ.1 p₂ < kahaneBoxLeft m μ hK1 φ.1 p₁} =
      ⋂ p₁ : Fin (2 * m + 1) × (Fin m → Fin (K + 1)),
        ⋂ p₂ : Fin (2 * m + 1) × (Fin m → Fin (K + 1)),
          ⋂ _ : p₁ ≠ p₂, {φ : kahaneSet m |
            kahaneBoxRight m μ hK1 φ.1 p₁ < kahaneBoxLeft m μ hK1 φ.1 p₂ ∨
            kahaneBoxRight m μ hK1 φ.1 p₂ < kahaneBoxLeft m μ hK1 φ.1 p₁} := by
    ext φ; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun p₁ ↦ isOpen_iInter_of_finite fun p₂ ↦
    isOpen_iInter_of_finite fun _ ↦ IsOpen.union
      (isOpen_lt
        ((continuous_kahaneBoxRight m μ hK1 p₁).comp continuous_subtype_val)
        ((continuous_kahaneBoxLeft m μ hK1 p₂).comp continuous_subtype_val))
      (isOpen_lt
        ((continuous_kahaneBoxRight m μ hK1 p₂).comp continuous_subtype_val)
        ((continuous_kahaneBoxLeft m μ hK1 p₁).comp continuous_subtype_val))

private lemma exists_rat_btwn_notMem_finset (S : Finset ℚ) {a b : ℝ} (hab : a < b) :
    ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b ∧ r ∉ S := by
  classical
  let S' : Finset ℚ := S.filter fun r ↦ a < (r : ℝ)
  by_cases hS : S'.Nonempty
  · let m₀ : ℝ := min b (S'.inf' hS fun r ↦ (r : ℝ))
    have hm₀_gt : a < m₀ := lt_min hab ((Finset.lt_inf'_iff _).mpr fun r hr ↦
      (Finset.mem_filter.mp hr).2)
    obtain ⟨r, har, hrm⟩ := exists_rat_btwn hm₀_gt
    refine ⟨r, har, hrm.trans_le (min_le_left _ _), fun hrS ↦ ?_⟩
    have hle : m₀ ≤ (r : ℝ) := (min_le_right _ _).trans
      (Finset.inf'_le (fun s : ℚ ↦ (s : ℝ)) (Finset.mem_filter.mpr ⟨hrS, har⟩))
    linarith
  · obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    refine ⟨r, har, hrb, fun hrS ↦ ?_⟩
    exact (Finset.filter_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hS) hrS) har

private lemma exists_distinct_rat_grid (M K : ℕ) {η : ℝ} (w : Fin M → Fin (K + 1) → ℝ)
    (hw_nonneg : ∀ q j, 0 ≤ w q j) (hw_step : ∀ q (j : Fin K), η ≤ w q j.succ - w q j.castSucc)
    (hη : 0 < η) (hη_top : ∀ q j, w q j + η / 2 < 1) :
    ∃ v : Fin M → Fin (K + 1) → ℚ,
      (∀ q j, w q j < (v q j : ℝ) ∧ (v q j : ℝ) < w q j + η / 2) ∧
      (∀ q j, (v q j : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ q (j : Fin K), v q j.castSucc < v q j.succ) ∧
      (∀ q₁ j₁ q₂ j₂, (q₁, j₁) ≠ (q₂, j₂) → v q₁ j₁ ≠ v q₂ j₂) := by
  classical
  let N : ℕ := M * (K + 1)
  let e : Fin M × Fin (K + 1) ≃ Fin N := finProdFinEquiv
  have hbuild : ∀ k (hk : k ≤ N), ∃ f : Fin k → ℚ,
      (∀ p : Fin k, let pj := e.symm ⟨p.val, lt_of_lt_of_le p.isLt hk⟩
        w pj.1 pj.2 < (f p : ℝ) ∧ (f p : ℝ) < w pj.1 pj.2 + η / 2) ∧
      Function.Injective f := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun p ↦ p.elim0, fun p ↦ p.elim0⟩
    | succ k ih =>
      obtain ⟨f, hf_btwn, hf_inj⟩ := ih (Nat.le_of_succ_le hk)
      let S : Finset ℚ := Finset.univ.image f
      let pk := e.symm ⟨k, hk⟩
      obtain ⟨r, hr1, hr2, hrS⟩ :=
        exists_rat_btwn_notMem_finset S (by linarith [hη] : w pk.1 pk.2 < w pk.1 pk.2 + η / 2)
      refine ⟨Fin.snoc f r, ?_, ?_⟩
      · intro p
        induction p using Fin.lastCases with
        | last => simpa [pk] using ⟨hr1, hr2⟩
        | cast p' => simpa using hf_btwn p'
      · intro p₁ p₂ hp
        induction p₁ using Fin.lastCases with
        | last =>
          induction p₂ using Fin.lastCases with
          | last => rfl
          | cast p₂' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hp
            exact False.elim (hrS (Finset.mem_image.mpr ⟨p₂', Finset.mem_univ p₂', hp.symm⟩))
        | cast p₁' =>
          induction p₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hp
            exact False.elim (hrS (Finset.mem_image.mpr ⟨p₁', Finset.mem_univ p₁', hp⟩))
          | cast p₂' =>
            simp only [Fin.snoc_castSucc] at hp
            exact congrArg Fin.castSucc (hf_inj hp)
  obtain ⟨f, hf_btwn, hf_inj⟩ := hbuild N le_rfl
  let v : Fin M → Fin (K + 1) → ℚ := fun q j ↦ f (e (q, j))
  have hv_btwn : ∀ q j, w q j < (v q j : ℝ) ∧ (v q j : ℝ) < w q j + η / 2 := fun q j ↦ by
    simpa [v] using hf_btwn (e (q, j))
  refine ⟨v, hv_btwn, fun q j ↦ ?_, fun q j ↦ ?_, fun q₁ j₁ q₂ j₂ hne heq ↦ ?_⟩
  · exact ⟨(hw_nonneg q j).trans (hv_btwn q j).1.le, (hv_btwn q j).2.le.trans (hη_top q j).le⟩
  · have hlt : (v q j.castSucc : ℝ) < (v q j.succ : ℝ) := by
      linarith [(hv_btwn q j.castSucc).2, (hv_btwn q j.succ).1, hw_step q j, hη]
    exact Rat.cast_lt.mp hlt
  · exact hne (e.injective (Fin.ext (Fin.ext_iff.mp (hf_inj heq))))

private def gridRamp (m K : ℕ) (q : Fin (2 * m + 1)) (j : Fin K) (t : ℝ) : ℝ :=
  min 1 (max 0 ((t - gridRight m K q j.castSucc) /
    (gridLeft m K q j.succ - gridRight m K q j.castSucc)))

private lemma continuous_gridRamp (m K : ℕ) (q : Fin (2 * m + 1)) (j : Fin K) :
    Continuous (gridRamp m K q j) := by
  unfold gridRamp; fun_prop

private lemma monotone_gridRamp (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) : Monotone (gridRamp m K q j) := fun _ _ ht ↦
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right ht _)
    (sub_pos.mpr (gridRight_lt_gridLeft_succ m hK q j)).le))

private lemma gridRamp_eq_zero_of_le (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) {t : ℝ} (ht : t ≤ gridRight m K q j.castSucc) :
    gridRamp m K q j t = 0 := by
  have hpos := sub_pos.mpr (gridRight_lt_gridLeft_succ m hK q j)
  simp [gridRamp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hpos.le)]

private lemma gridRamp_eq_one_of_le (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (j : Fin K) {t : ℝ} (ht : gridLeft m K q j.succ ≤ t) :
    gridRamp m K q j t = 1 := by
  have hpos := sub_pos.mpr (gridRight_lt_gridLeft_succ m hK q j)
  have hdiv : 1 ≤ (t - gridRight m K q j.castSucc) /
      (gridLeft m K q j.succ - gridRight m K q j.castSucc) :=
    (one_le_div hpos).mpr (sub_le_sub_right ht _)
  simp [gridRamp, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]

private def gridPiecewise (m K : ℕ) (q : Fin (2 * m + 1))
    (v : Fin (K + 1) → ℝ) (t : ℝ) : ℝ :=
  v 0 + ∑ j : Fin K, (v j.succ - v j.castSucc) * gridRamp m K q j t

private lemma gridPiecewise_eq_of_mem_Icc (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (v : Fin (K + 1) → ℝ) (r : Fin (K + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (gridLeft m K q r) (gridRight m K q r)) :
    gridPiecewise m K q v t = v r := by
  let wDiff : ℕ → ℝ := fun j ↦
    if h : j < r.val ∧ j < K then
      v ⟨j + 1, Nat.succ_lt_succ h.2⟩ - v ⟨j, Nat.lt_succ_of_lt h.2⟩
    else 0
  have hsplit : ∀ j : Fin K, (v j.succ - v j.castSucc) * gridRamp m K q j t = wDiff j.val := by
    intro j
    by_cases hlt : j.val < r.val
    · have hle : gridLeft m K q j.succ ≤ t :=
        (gridLeft_mono m K q (Nat.succ_le_of_lt hlt)).trans ht.1
      rw [gridRamp_eq_one_of_le m hK q j hle, mul_one]
      simp [wDiff, hlt, j.isLt]
      rfl
    · have hle_r : r.val ≤ j.val := not_lt.mp hlt
      have hright_mono : gridRight m K q r ≤ gridRight m K q j.castSucc := by
        rcases eq_or_lt_of_le hle_r with heq | hlt'
        · rw [show j.castSucc = r from Fin.ext heq.symm]
        · let r' : Fin K := ⟨r.val, lt_trans hlt' j.isLt⟩
          have hr_le : r'.succ ≤ j.castSucc := by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; simp [r']; omega
          exact ((gridRight_lt_gridLeft_succ m hK q r').le.trans
            (gridLeft_mono m K q hr_le)).trans (gridLeft_le_gridRight m hK q j.castSucc)
      rw [gridRamp_eq_zero_of_le m hK q j (ht.2.trans hright_mono), mul_zero]
      simp [wDiff, hlt]
  have hsum_eq : ∑ j : Fin K, (v j.succ - v j.castSucc) * gridRamp m K q j t =
      ∑ j ∈ Finset.range K, wDiff j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit j
  rw [gridPiecewise, hsum_eq]
  have hr : r.val ≤ K := Nat.le_of_lt_succ r.isLt
  have hsum : ∀ n ≤ K, v 0 + ∑ j ∈ Finset.range n, wDiff j = v ⟨min n r.val, by omega⟩ := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.le_of_succ_le hn)]
      have hnK : n < K := by omega
      by_cases hlt : n < r.val
      · simp [wDiff, hlt, hnK, min_eq_left hlt.le]
      · simp [wDiff, hlt, min_eq_right (not_lt.mp hlt), min_eq_right (by omega : r.val ≤ n + 1)]
  simpa [min_eq_right hr] using hsum K le_rfl

private lemma monotone_gridPiecewise (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (v : Fin (K + 1) → ℝ) (hv : Monotone v) :
    Monotone (gridPiecewise m K q v) := fun _ _ ht ↦ by
  dsimp only [gridPiecewise]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (monotone_gridRamp m hK q j ht)
      (sub_nonneg.mpr (hv (Fin.castSucc_le_succ j))))

private lemma gridPiecewise_mem_Icc_on_gap (m : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin (2 * m + 1)) (v : Fin (K + 1) → ℝ) (hv : Monotone v) (r : Fin K) {t : ℝ}
    (ht : t ∈ Set.Icc (gridRight m K q r.castSucc) (gridLeft m K q r.succ)) :
    gridPiecewise m K q v t ∈ Set.Icc (v r.castSucc) (v r.succ) := by
  have hmono := monotone_gridPiecewise m hK q v hv
  have hleft := gridPiecewise_eq_of_mem_Icc m hK q v r.castSucc
    ⟨gridLeft_le_gridRight m hK q r.castSucc, le_rfl⟩
  have hright := gridPiecewise_eq_of_mem_Icc m hK q v r.succ
    ⟨le_rfl, gridLeft_le_gridRight m hK q r.succ⟩
  exact ⟨hleft ▸ hmono ht.1, hright ▸ hmono ht.2⟩

private lemma continuous_gridPiecewise (m K : ℕ) (q : Fin (2 * m + 1)) (v : Fin (K + 1) → ℝ) :
    Continuous (gridPiecewise m K q v) :=
  continuous_const.add (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_gridRamp m K q j))

private lemma dense_kahaneOpenSet {m : ℕ} (hm : 1 ≤ m) {μ : Fin m → ℝ}
    (hμ_li : LinearIndependent ℚ μ) (n : ℕ) : Dense (kahaneOpenSet m μ n) := by
  rw [Metric.dense_iff]
  intro φ ε hε
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have huc : ∀ q : Fin (2 * m + 1), ∃ δ > 0, ∀ s t : Set.Icc (0 : ℝ) 1,
      dist s t < δ → |φ.1 q s - φ.1 q t| < ε' / 4 := fun q ↦
    ContinuousMap.uniform_continuity (φ.1 q) (ε' / 4) (by positivity)
  choose δ₀ hδ₀_pos hδ₀_uc using huc
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ₀
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hδ₀_pos q
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hδ_pos
  let K : ℕ := max (n + 1) (K₀ + 1)
  have hK1 : 1 ≤ K := by omega
  have hKn : n + 1 ≤ K := le_max_left _ _
  have hK_step : 1 / (K : ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : K₀ + 1 ≤ K))).trans_lt hK₀
  let w : Fin (2 * m + 1) → Fin (K + 1) → ℝ := fun q j ↦
    (1 - ε' / 8) * φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩ +
      (ε' / 16) * ((j : ℝ) / (K : ℝ))
  let η : ℝ := (ε' / 16) / (K : ℝ)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  have hw_nonneg : ∀ q j, 0 ≤ w q j := fun q j ↦ add_nonneg
    (mul_nonneg (by linarith) ((φ.2 q).2 _).1) (mul_nonneg (by positivity) (by positivity))
  have hw_step : ∀ q (j : Fin K), η ≤ w q j.succ - w q j.castSucc := fun q j ↦ by
    have h1 : 0 ≤ (1 - ε' / 8) * (φ.1 q ⟨gridLeft m K q j.succ, gridLeft_mem_Icc m hK1 q j.succ⟩ -
        φ.1 q ⟨gridLeft m K q j.castSucc, gridLeft_mem_Icc m hK1 q j.castSucc⟩) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr ((φ.2 q).1 (gridLeft_mono m K q (Nat.le_succ _))))
    have hdiff : w q j.succ - w q j.castSucc =
        (1 - ε' / 8) * (φ.1 q ⟨gridLeft m K q j.succ, gridLeft_mem_Icc m hK1 q j.succ⟩ -
          φ.1 q ⟨gridLeft m K q j.castSucc, gridLeft_mem_Icc m hK1 q j.castSucc⟩) + η := by
      simp only [w, η, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]; ring
    linarith
  have hη_top : ∀ q j, w q j + η / 2 < 1 := fun q j ↦ by
    have hφ1 := ((φ.2 q).2 ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩).2
    have hjK : (j : ℝ) / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast j.is_le)
    have hη_le : η / 2 ≤ ε' / 32 := by
      dsimp only [η]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hφ1 (by linarith : 0 ≤ 1 - ε' / 8)
    have h2 := mul_le_mul_of_nonneg_left hjK (by positivity : 0 ≤ ε' / 16)
    dsimp only [w]; linarith
  obtain ⟨v, hv_btwn, hv_Icc, hv_strict, hv_distinct⟩ :=
    exists_distinct_rat_grid (2 * m + 1) K w hw_nonneg hw_step hη hη_top
  let φ'fun : KahaneSpace m := fun q ↦
    ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ gridPiecewise m K q (fun j ↦ (v q j : ℝ)) t.1,
      (continuous_gridPiecewise m K q _).comp continuous_subtype_val⟩
  have hφ'_mem : φ'fun ∈ kahaneSet m := fun q ↦ by
    have hv_mono : Monotone (fun j ↦ (v q j : ℝ)) :=
      Fin.monotone_iff_le_succ.mpr fun j ↦ (Rat.cast_le.mpr (hv_strict q j).le)
    refine ⟨fun t₁ t₂ ht ↦ monotone_gridPiecewise m hK1 q _ hv_mono ht, fun t ↦ ?_⟩
    have h0 := gridPiecewise_eq_of_mem_Icc m hK1 q (fun j ↦ (v q j : ℝ)) 0
      ⟨le_rfl, gridLeft_le_gridRight m hK1 q 0⟩
    have hK_eq : gridRight m K q (Fin.last K) = 1 := gridRight_last_eq_one m hK1 q
    have hlast := gridPiecewise_eq_of_mem_Icc m hK1 q (fun j ↦ (v q j : ℝ)) (Fin.last K)
      ⟨gridLeft_le_gridRight m hK1 q (Fin.last K), le_rfl⟩
    have hmono_t := monotone_gridPiecewise m hK1 q _ hv_mono
    have h0_le : (v q 0 : ℝ) ≤ gridPiecewise m K q (fun j ↦ (v q j : ℝ)) t.1 :=
      h0 ▸ hmono_t (by simpa [gridLeft_zero_eq_zero] using t.2.1)
    have h_le_last : gridPiecewise m K q (fun j ↦ (v q j : ℝ)) t.1 ≤ (v q (Fin.last K) : ℝ) :=
      hlast ▸ hmono_t (by simpa [hK_eq] using t.2.2)
    exact ⟨(hv_Icc q 0).1.trans h0_le, h_le_last.trans (hv_Icc q (Fin.last K)).2⟩
  let φ' : kahaneSet m := ⟨φ'fun, hφ'_mem⟩
  refine ⟨φ', ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    rw [Subtype.dist_eq, dist_pi_lt_iff hε'0]
    intro q
    rw [ContinuousMap.dist_lt_iff hε'0]
    intro t
    have hv_err : ∀ j : Fin (K + 1),
        |(v q j : ℝ) -
          φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩| < ε' / 4 := fun j ↦ by
      have hvw : |(v q j : ℝ) - w q j| < η / 2 := abs_sub_lt_iff.mpr
        ⟨by linarith [(hv_btwn q j).2], by linarith [(hv_btwn q j).1]⟩
      have hη_le : η / 2 ≤ ε' / 32 := by
        dsimp only [η]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        nlinarith
      have hφ_Icc := (φ.2 q).2 ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩
      have hjK1 : (j : ℝ) / (K : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast j.is_le)
      have hdiff : w q j - φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩ =
          -(ε' / 8) * φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩ +
            (ε' / 16) * ((j : ℝ) / (K : ℝ)) := by dsimp only [w]; ring
      have hwφ : |w q j - φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩| ≤ 3 * ε' / 16 := by
        rw [hdiff]
        have h1 : |-(ε' / 8) * φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩| ≤ ε' / 8 := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hφ_Icc.1]
          nlinarith [hφ_Icc.2]
        have h2 : |(ε' / 16) * ((j : ℝ) / (K : ℝ))| ≤ ε' / 16 := by
          rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
          nlinarith
        exact (abs_add_le _ _).trans (by linarith)
      linarith [abs_sub_le ((v q j : ℝ)) (w q j)
        (φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩)]
    have hlt_half : |φ'fun q t - φ.1 q t| < ε' / 2 := by
      rcases interval_or_gap_of_mem_Icc m hK1 q t.2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hdist : dist t ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩ < δ₀ q := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
          exact (sub_le_sub_right hj.2 _).trans_lt
            ((gridRight_sub_gridLeft_le m hK1 q j).trans_lt (hK_step.trans_le
              (Finset.inf'_le δ₀ (Finset.mem_univ q))))
        have huc_q := hδ₀_uc q t ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩ hdist
        rw [abs_sub_comm] at huc_q
        have hval : φ'fun q t = (v q j : ℝ) :=
          gridPiecewise_eq_of_mem_Icc m hK1 q (fun r ↦ (v q r : ℝ)) j hj
        rw [hval]
        linarith [abs_sub_le (v q j : ℝ) (φ.1 q ⟨gridLeft m K q j, gridLeft_mem_Icc m hK1 q j⟩)
          (φ.1 q t), hv_err j]
      · have hv_mono : Monotone (fun r ↦ (v q r : ℝ)) :=
          Fin.monotone_iff_le_succ.mpr fun r ↦ (Rat.cast_le.mpr (hv_strict q r).le)
        have hmem := gridPiecewise_mem_Icc_on_gap m hK1 q (fun r ↦ (v q r : ℝ)) hv_mono j
          ⟨hj.1.le, hj.2.le⟩
        have hφ_btwn : φ.1 q ⟨gridLeft m K q j.castSucc, gridLeft_mem_Icc m hK1 q j.castSucc⟩ ≤
            φ.1 q t ∧ φ.1 q t ≤
            φ.1 q ⟨gridLeft m K q j.succ, gridLeft_mem_Icc m hK1 q j.succ⟩ :=
          ⟨(φ.2 q).1 ((gridLeft_le_gridRight m hK1 q j.castSucc).trans hj.1.le),
            (φ.2 q).1 hj.2.le⟩
        have hdist : dist
            (⟨gridLeft m K q j.succ, gridLeft_mem_Icc m hK1 q j.succ⟩ : Set.Icc (0 : ℝ) 1)
            ⟨gridLeft m K q j.castSucc, gridLeft_mem_Icc m hK1 q j.castSucc⟩ < δ₀ q := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (gridLeft_mono m K q (Nat.le_succ _)))]
          exact (gridLeft_succ_sub_gridLeft_le m hK1 q j).trans_lt
            (hK_step.trans_le (Finset.inf'_le δ₀ (Finset.mem_univ q)))
        have hosc : φ.1 q ⟨gridLeft m K q j.succ, gridLeft_mem_Icc m hK1 q j.succ⟩ -
            φ.1 q ⟨gridLeft m K q j.castSucc, gridLeft_mem_Icc m hK1 q j.castSucc⟩ < ε' / 4 :=
          (le_abs_self _).trans_lt (hδ₀_uc q _ _ hdist)
        have hv_s := hv_err j.succ
        have hv_c := hv_err j.castSucc
        rw [abs_sub_lt_iff] at hv_s hv_c ⊢
        dsimp only [φ'fun, ContinuousMap.coe_mk]
        exact ⟨by linarith [hmem.2, hv_s.1, hφ_btwn.1], by linarith [hmem.1, hv_c.2, hφ_btwn.2]⟩
    rw [Real.dist_eq]
    exact hlt_half.trans (by linarith)
  · refine Set.mem_iUnion₂.mpr ⟨K, hKn, fun p₁ p₂ hp_ne ↦ ?_⟩
    have hL : ∀ p : Fin (2 * m + 1) × (Fin m → Fin (K + 1)),
        kahaneBoxLeft m μ hK1 φ'fun p = ∑ i : Fin m, μ i * (v p.1 (p.2 i) : ℝ) := fun p ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [φ'fun, ContinuousMap.coe_mk]
        rw [gridPiecewise_eq_of_mem_Icc m hK1 p.1 _ (p.2 i)
          ⟨le_rfl, gridLeft_le_gridRight m hK1 p.1 (p.2 i)⟩]
    have hR : ∀ p : Fin (2 * m + 1) × (Fin m → Fin (K + 1)),
        kahaneBoxRight m μ hK1 φ'fun p = ∑ i : Fin m, μ i * (v p.1 (p.2 i) : ℝ) := fun p ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [φ'fun, ContinuousMap.coe_mk]
        rw [gridPiecewise_eq_of_mem_Icc m hK1 p.1 _ (p.2 i)
          ⟨gridLeft_le_gridRight m hK1 p.1 (p.2 i), le_rfl⟩]
    change kahaneBoxRight m μ hK1 φ'fun p₁ < kahaneBoxLeft m μ hK1 φ'fun p₂ ∨
      kahaneBoxRight m μ hK1 φ'fun p₂ < kahaneBoxLeft m μ hK1 φ'fun p₁
    rw [hR p₁, hL p₂, hR p₂, hL p₁]
    apply lt_or_gt_of_ne
    intro heq_sum
    have hcomb : ∑ i : Fin m, (v p₁.1 (p₁.2 i) - v p₂.1 (p₂.2 i)) • μ i = 0 := by
      simp only [Rat.smul_def, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [mul_comm] using heq_sum
    have hpair : ∀ i : Fin m, (p₁.1, p₁.2 i) = (p₂.1, p₂.2 i) := fun i ↦ by
      by_contra hne_pair
      exact hv_distinct _ _ _ _ hne_pair
        (sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hμ_li) _ hcomb i))
    exact hp_ne (Prod.ext (Prod.ext_iff.mp (hpair ⟨0, hm⟩)).1
      (funext fun i ↦ (Prod.ext_iff.mp (hpair i)).2))

private lemma exists_kahane_universal {m : ℕ} (hm : 1 ≤ m) {μ : Fin m → ℝ}
    (hμ_li : LinearIndependent ℚ μ) :
    ∃ ψ₀ : kahaneSet m, ∀ n, ψ₀ ∈ kahaneOpenSet m μ n := by
  have hd : Dense (⋂ n : ℕ, kahaneOpenSet m μ n) :=
    dense_iInter_of_isOpen_nat (isOpen_kahaneOpenSet m μ) (dense_kahaneOpenSet hm hμ_li)
  have : Nonempty (kahaneSet m) := (nonempty_kahaneSet m).to_subtype
  obtain ⟨ψ₀, hψ₀⟩ := hd.nonempty
  exact ⟨ψ₀, Set.mem_iInter.mp hψ₀⟩

private lemma exists_continuous_const_on_disjoint_Icc {P : Type*} [Finite P]
    (L R : P → ℝ) (hdisj : ∀ p₁ p₂, p₁ ≠ p₂ → R p₁ < L p₂ ∨ R p₂ < L p₁)
    (c : P → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ p, |c p| ≤ C) :
    ∃ g : C(ℝ, ℝ), (∀ t, |g t| ≤ C) ∧ ∀ p, ∀ t ∈ Set.Icc (L p) (R p), g t = c p := by
  classical
  let J : P → Set ℝ := fun p ↦ Set.Icc (L p) (R p)
  let S : Set ℝ := ⋃ p, J p
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
  have hJ_disj : ∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (J p₁) (J p₂) := fun p₁ p₂ hne ↦
    Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ (hdisj p₁ p₂ hne).elim
      (fun h ↦ by linarith [ht₁.2, ht₂.1]) (fun h ↦ by linarith [ht₂.2, ht₁.1])
  let g₀Fun : S → ℝ := fun x ↦ c (Classical.choose (Set.mem_iUnion.mp x.2))
  have hg₀_eq : ∀ (x : S) (p : P), x.1 ∈ J p → g₀Fun x = c p := fun x p hx ↦ by
    have hpeq : Classical.choose (Set.mem_iUnion.mp x.2) = p := by
      by_contra hne
      exact (Set.disjoint_left.mp (hJ_disj _ _ hne))
        (Classical.choose_spec (Set.mem_iUnion.mp x.2)) hx
    simp [g₀Fun, hpeq]
  have hg₀_cont : Continuous g₀Fun := by
    rw [continuous_iff_continuousAt]
    intro x
    let p₀ : P := Classical.choose (Set.mem_iUnion.mp x.2)
    let badUnion : Set ℝ := ⋃ (p : P) (_ : p ≠ p₀), J p
    have hbad_closed : IsClosed badUnion :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
    let U : Set S := Subtype.val ⁻¹' badUnionᶜ
    have hxU : x ∈ U := by
      simp only [U, Set.mem_preimage, Set.mem_compl_iff, badUnion, Set.mem_iUnion]
      rintro ⟨p, hp, hxp⟩
      exact (Set.disjoint_left.mp (hJ_disj p p₀ hp)) hxp
        (Classical.choose_spec (Set.mem_iUnion.mp x.2))
    refine (continuousAt_const (y := c p₀)).congr (Filter.eventually_of_mem
      ((hbad_closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxU) fun y hy ↦ ?_)
    obtain ⟨p₁, hp₁⟩ := Set.mem_iUnion.mp y.2
    have hp₁_eq : p₁ = p₀ := by
      by_contra hne
      exact hy (Set.mem_iUnion.mpr ⟨p₁, Set.mem_iUnion.mpr ⟨hne, hp₁⟩⟩)
    exact (hg₀_eq y p₀ (hp₁_eq ▸ hp₁)).symm
  let g₀ : C(S, ℝ) := ⟨g₀Fun, hg₀_cont⟩
  obtain ⟨g, hg_mem, hg_ext⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    g₀ (t := Set.Icc (-C) C) (fun x ↦ abs_le.mp (hc (Classical.choose (Set.mem_iUnion.mp x.2))))
    ⟨0, neg_nonpos.mpr hC, hC⟩ hS_closed
  refine ⟨g, fun t ↦ abs_le.mpr (hg_mem t), fun p t ht ↦ ?_⟩
  have htS : t ∈ S := Set.mem_iUnion.mpr ⟨p, ht⟩
  calc
    g t = g.restrict S ⟨t, htS⟩ := rfl
    _ = g₀ ⟨t, htS⟩ := congrArg (fun f : C(S, ℝ) ↦ f ⟨t, htS⟩) hg_ext
    _ = c p := hg₀_eq ⟨t, htS⟩ p ht

private lemma kahane_approx_step {m : ℕ} (hm : 1 ≤ m) {μ : Fin m → ℝ}
    (hμ_pos : ∀ i, 0 < μ i) {ψ₀ : kahaneSet m} (hψ₀ : ∀ n, ψ₀ ∈ kahaneOpenSet m μ n)
    (f : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ)) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) :
    ∃ g : C(ℝ, ℝ),
      (∀ t, |g t| ≤ M / ((2 * m + 1 : ℕ) : ℝ)) ∧
      (∀ y : Fin m → Set.Icc (0 : ℝ) 1,
        |f y - ∑ q : Fin (2 * m + 1), g (∑ i : Fin m, μ i * ψ₀.1 q (y i))| ≤
          ((4 * m + 1 : ℝ) / (4 * m + 2 : ℝ)) * M) := by
  let W : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hW_pos : 0 < W := by positivity
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · exact ⟨0, fun _ ↦ by simp, fun y ↦ by simp [abs_nonpos_iff.mp (hf y)]⟩
  · obtain ⟨δ, hδ_pos, hδ_uc⟩ := ContinuousMap.uniform_continuity f (M / (2 * W)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
    obtain ⟨K, hKn, hK_disj⟩ := Set.mem_iUnion₂.mp (hψ₀ n)
    have hK1 : 1 ≤ K := by omega
    have hK_lt : 1 / (K : ℝ) < δ :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hKn)).trans_lt hn
    let P := Fin (2 * m + 1) × (Fin m → Fin (K + 1))
    let yPt : P → Fin m → Set.Icc (0 : ℝ) 1 := fun p i ↦
      ⟨gridLeft m K p.1 (p.2 i), gridLeft_mem_Icc m hK1 p.1 (p.2 i)⟩
    let c : P → ℝ := fun p ↦ (1 / W) * f (yPt p)
    have hc : ∀ p : P, |c p| ≤ M / W := fun p ↦ by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hW_pos), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf (yPt p)) hW_pos.le
    obtain ⟨g, hg_bound, hg_const⟩ := exists_continuous_const_on_disjoint_Icc
      (kahaneBoxLeft m μ hK1 ψ₀.1) (kahaneBoxRight m μ hK1 ψ₀.1)
      (fun p₁ p₂ hp ↦ hK_disj p₁ p₂ hp) c (div_nonneg hM_pos.le hW_pos.le) hc
    refine ⟨g, hg_bound, fun y ↦ ?_⟩
    let good : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun q ↦
      ∀ i : Fin m, ∃ j : Fin (K + 1),
        (y i : ℝ) ∈ Set.Icc (gridLeft m K q j) (gridRight m K q j)
    have hgood_card : m + 1 ≤ good.card := card_good_indices_ge m hK1 y
    have hgood_err : ∀ q ∈ good,
        |f y / W - g (∑ i : Fin m, μ i * ψ₀.1 q (y i))| ≤ M / (2 * W ^ 2) := by
      intro q hq
      choose α hα using (Finset.mem_filter.mp hq).2
      let p : P := (q, α)
      have hsum_mem : (∑ i : Fin m, μ i * ψ₀.1 q (y i)) ∈
          Set.Icc (kahaneBoxLeft m μ hK1 ψ₀.1 p) (kahaneBoxRight m μ hK1 ψ₀.1 p) :=
        ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((ψ₀.2 q).1 (hα i).1)
            (hμ_pos i).le,
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((ψ₀.2 q).1 (hα i).2)
            (hμ_pos i).le⟩
      rw [hg_const p _ hsum_mem]
      have hdist : dist y (yPt p) < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hα i).1)]
        exact (sub_le_sub_right (hα i).2 _).trans_lt
          ((gridRight_sub_gridLeft_le m hK1 q (α i)).trans_lt hK_lt)
      have hEq : f y / W - c p = (1 / W) * (f y - f (yPt p)) := by dsimp only [c]; ring
      rw [hEq, abs_mul, abs_of_pos (one_div_pos.mpr hW_pos)]
      exact (mul_le_mul_of_nonneg_left (hδ_uc hdist).le
        (one_div_nonneg.mpr hW_pos.le)).trans_eq (by ring)
    let bad : Finset (Fin (2 * m + 1)) := Finset.univ \ good
    have hsplit : f y - ∑ q : Fin (2 * m + 1), g (∑ i : Fin m, μ i * ψ₀.1 q (y i)) =
        (1 - (good.card : ℝ) / W) * f y +
          (∑ q ∈ good, (f y / W - g (∑ i : Fin m, μ i * ψ₀.1 q (y i)))) -
          (∑ q ∈ bad, g (∑ i : Fin m, μ i * ψ₀.1 q (y i))) := by
      have hpart := Finset.sum_sdiff (Finset.subset_univ good)
        (f := fun q ↦ g (∑ i : Fin m, μ i * ψ₀.1 q (y i)))
      have hconst_sum : ∑ _q ∈ good, (f y / W) = ((good.card : ℝ) / W) * f y := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [Finset.sum_sub_distrib, hconst_sum]
      linarith
    have hgood_le : good.card ≤ 2 * m + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ good
    have hbad_card : bad.card = (2 * m + 1) - good.card := by
      dsimp only [bad]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ good),
        Finset.card_univ, Fintype.card_fin]
    have h1_nonneg : 0 ≤ 1 - (good.card : ℝ) / W := by
      rw [sub_nonneg, div_le_one hW_pos]; dsimp only [W]; exact_mod_cast hgood_le
    have hterm1 : |(1 - (good.card : ℝ) / W) * f y| ≤ (1 - (good.card : ℝ) / W) * M := by
      rw [abs_mul, abs_of_nonneg h1_nonneg]; exact mul_le_mul_of_nonneg_left (hf y) h1_nonneg
    have hterm2 : |∑ q ∈ good, (f y / W - g (∑ i : Fin m, μ i * ψ₀.1 q (y i)))| ≤
        (good.card : ℝ) * (M / (2 * W ^ 2)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hgood_err).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hterm3 : |∑ q ∈ bad, g (∑ i : Fin m, μ i * ψ₀.1 q (y i))| ≤
        (bad.card : ℝ) * (M / W) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun q _ ↦ hg_bound _).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hbadR : (bad.card : ℝ) = W - (good.card : ℝ) := by
      rw [hbad_card]; dsimp only [W]; rw [Nat.cast_sub hgood_le]
    have hm_good : (m + 1 : ℝ) ≤ (good.card : ℝ) := by exact_mod_cast hgood_card
    have hW_eq : W = 2 * (m : ℝ) + 1 := by dsimp only [W]; push_cast; ring
    have hcomb_bound : (1 - (good.card : ℝ) / W) * M + (good.card : ℝ) * (M / (2 * W ^ 2)) +
        (bad.card : ℝ) * (M / W) ≤ ((4 * m + 1 : ℝ) / (4 * m + 2 : ℝ)) * M := by
      rw [hbadR]
      have hbad_le_m : W - (good.card : ℝ) ≤ (m : ℝ) := by linarith
      have hgood_le_W : (good.card : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hgood_le
      have h_id : (1 - (good.card : ℝ) / W) * M + (good.card : ℝ) * (M / (2 * W ^ 2)) +
          (W - (good.card : ℝ)) * (M / W) =
          (2 * (W - (good.card : ℝ)) / W + (good.card : ℝ) / (2 * W ^ 2)) * M := by
        field_simp [hW_pos.ne']; ring
      rw [h_id]
      refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
      have hA : 2 * (W - (good.card : ℝ)) / W ≤ 2 * (m : ℝ) / W :=
        div_le_div_of_nonneg_right (by linarith) hW_pos.le
      have hB : (good.card : ℝ) / (2 * W ^ 2) ≤ W / (2 * W ^ 2) :=
        div_le_div_of_nonneg_right hgood_le_W (by positivity)
      have hC : 2 * (m : ℝ) / W + W / (2 * W ^ 2) = (4 * m + 1 : ℝ) / (4 * m + 2 : ℝ) := by
        rw [hW_eq]; field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]; ring
      linarith
    rw [hsplit]
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans hcomb_bound)

/-- **Kolmogorov–Arnold superposition theorem on `[0, 1]^m`** (Kahane 1975 Baire-category
proof): for every `m ≥ 1`, there exist continuous monotone inner functions
`ψ₀ : Fin (2 * m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)` taking values in `[0, 1]` and `ℚ`-linearly
independent positive weights `μ : Fin m → ℝ` summing to at most `1` such that every
`f : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ)` admits a single continuous outer function `Φ : C(ℝ, ℝ)`
satisfying `f y = ∑ q, Φ (∑ i, μ i * ψ₀ q (y i))` for all `y`. -/
theorem kolmogorov_superposition_unitCube {m : ℕ} (hm : 1 ≤ m) :
    ∃ (ψ₀ : Fin (2 * m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (μ : Fin m → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧ (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧
      ∀ f : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ), ∃ Φ : C(ℝ, ℝ),
        ∀ y : Fin m → Set.Icc (0 : ℝ) 1,
          f y = ∑ q : Fin (2 * m + 1), Φ (∑ i : Fin m, μ i * ψ₀ q (y i)) := by
  obtain ⟨μ, hμ_pos, hμ_sum, hμ_li⟩ := exists_linearIndependent_rat_pos m
  obtain ⟨ψ₀, hψ₀⟩ := exists_kahane_universal hm hμ_li
  refine ⟨ψ₀.1, μ, fun q ↦ (ψ₀.2 q).1, fun q t ↦ (ψ₀.2 q).2 t, hμ_pos, hμ_sum, fun f ↦ ?_⟩
  let θ : ℝ := (4 * m + 1 : ℝ) / (4 * m + 2 : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let M₀ : ℝ := ‖f‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg f
  have hf_bound : ∀ y, |f y| ≤ M₀ := fun y ↦ by
    simpa [Real.norm_eq_abs, M₀] using f.norm_coe_le_norm y
  let composeSum : C(ℝ, ℝ) → C(Fin m → Set.Icc (0 : ℝ) 1, ℝ) := fun g ↦
    ⟨fun y ↦ ∑ q : Fin (2 * m + 1), g (∑ i : Fin m, μ i * ψ₀.1 q (y i)),
      continuous_finsetSum _ fun q _ ↦ g.continuous.comp
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
          ((ψ₀.1 q).continuous.comp (continuous_apply i)))⟩
  let Rem (r : ℕ) := {h : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ) // ∀ y, |h y| ≤ M₀ * θ ^ r}
  let advance : ∀ r, Rem r → C(ℝ, ℝ) × Rem (r + 1) := fun r rem ↦
    let hM_r : 0 ≤ M₀ * θ ^ r := mul_nonneg hM₀ (pow_nonneg hθ0 r)
    let hstep := kahane_approx_step hm hμ_pos hψ₀ rem.1 hM_r rem.2
    let g_r := Classical.choose hstep
    let hg_r := Classical.choose_spec hstep
    (g_r, ⟨rem.1 - composeSum g_r, fun y ↦ by
      have hpow : ((4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 2)) * (M₀ * θ ^ r) =
          M₀ * θ ^ (r + 1) := by dsimp only [θ]; ring
      simpa [composeSum, g_r] using (hg_r.2 y).trans_eq hpow⟩)
  let remSeq : (r : ℕ) → Rem r :=
    Nat.rec ⟨f, fun y ↦ by simpa using hf_bound y⟩ fun r prev ↦ (advance r prev).2
  let gSeq : ℕ → C(ℝ, ℝ) := fun r ↦ (advance r (remSeq r)).1
  have hgSeq_bound : ∀ r t, |gSeq r t| ≤ (M₀ / ((2 * m + 1 : ℕ) : ℝ)) * θ ^ r := fun r t ↦ by
    have hM_r : 0 ≤ M₀ * θ ^ r := mul_nonneg hM₀ (pow_nonneg hθ0 r)
    have hspec := (Classical.choose_spec
      (kahane_approx_step hm hμ_pos hψ₀ (remSeq r).1 hM_r (remSeq r).2)).1 t
    simpa [gSeq, advance, mul_div_assoc, mul_comm, mul_left_comm] using hspec
  have hsum_maj : Summable (fun r ↦ (M₀ / ((2 * m + 1 : ℕ) : ℝ)) * θ ^ r) :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left _
  have hΦ_cont : Continuous (fun t : ℝ ↦ ∑' r : ℕ, gSeq r t) :=
    continuous_tsum (fun r ↦ (gSeq r).continuous) hsum_maj fun r t ↦ by
      simpa [Real.norm_eq_abs] using hgSeq_bound r t
  let Φ : C(ℝ, ℝ) := ⟨fun t ↦ ∑' r : ℕ, gSeq r t, hΦ_cont⟩
  refine ⟨Φ, fun y ↦ ?_⟩
  have hrem_eq : ∀ N : ℕ,
      (remSeq N).1 y = f y - ∑ r ∈ Finset.range N, composeSum (gSeq r) y := fun N ↦ by
    induction N with
    | zero => simp [remSeq]
    | succ N ih => rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ← ih]; rfl
  have ht_summable : ∀ q : Fin (2 * m + 1),
      Summable (fun r : ℕ ↦ gSeq r (∑ i : Fin m, μ i * ψ₀.1 q (y i))) := fun q ↦
    Summable.of_norm_bounded hsum_maj fun r ↦ by
      simpa [Real.norm_eq_abs] using hgSeq_bound r _
  have hlim_sum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ q : Fin (2 * m + 1),
        ∑ r ∈ Finset.range N, gSeq r (∑ i : Fin m, μ i * ψ₀.1 q (y i)))
      Filter.atTop (nhds (∑ q : Fin (2 * m + 1), Φ (∑ i : Fin m, μ i * ψ₀.1 q (y i)))) :=
    tendsto_finsetSum _ fun q _ ↦ (ht_summable q).hasSum.tendsto_sum_nat
  have hlim_rem : Filter.Tendsto (fun N : ℕ ↦ (remSeq N).1 y) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul M₀)
    simpa [Real.norm_eq_abs] using (remSeq N).2 y
  have hlim_eq : Filter.Tendsto
      (fun N : ℕ ↦ ∑ q : Fin (2 * m + 1),
        ∑ r ∈ Finset.range N, gSeq r (∑ i : Fin m, μ i * ψ₀.1 q (y i)))
      Filter.atTop (nhds (f y)) := by
    have hsub : Filter.Tendsto (fun N : ℕ ↦ f y - (remSeq N).1 y) Filter.atTop (nhds (f y)) := by
      simpa using tendsto_const_nhds.sub hlim_rem
    refine hsub.congr fun N ↦ ?_
    rw [hrem_eq N, Finset.sum_comm]
    change f y - (f y - ∑ r ∈ Finset.range N, composeSum (gSeq r) y) =
      ∑ r ∈ Finset.range N, composeSum (gSeq r) y
    ring
  exact tendsto_nhds_unique hlim_eq hlim_sum

/-- **Kolmogorov–Arnold superposition theorem on arbitrary compact cubes `[a, b]^m`** (`a < b`,
`1 ≤ m`): obtained by affine rescaling `t ↦ (t - a) / (b - a)` from the unit-cube theorem. -/
theorem kolmogorov_superposition_cube {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ (ψ₀ : Fin (2 * m + 1) → C(Set.Icc a b, ℝ)) (μ : Fin m → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧ (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧
      ∀ f : C(Fin m → Set.Icc a b, ℝ), ∃ Φ : C(ℝ, ℝ),
        ∀ y : Fin m → Set.Icc a b,
          f y = ∑ q : Fin (2 * m + 1), Φ (∑ i : Fin m, μ i * ψ₀ q (y i)) := by
  obtain ⟨ψ₀u, μ, hmono, hrange, hμ_pos, hμ_sum, hrep⟩ := kolmogorov_superposition_unitCube hm
  have hba : 0 < b - a := sub_pos.mpr hab
  let fwd : Set.Icc a b → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨(t.1 - a) / (b - a), div_nonneg (sub_nonneg.mpr t.2.1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right t.2.2 a)⟩
  have hfwd_cont : Continuous fwd := Continuous.subtype_mk
    (((continuous_subtype_val.sub continuous_const).div_const _)) _
  have hfwd_mono : Monotone fwd := fun _ _ ht ↦
    div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr ht) a) hba.le
  let bwd : Set.Icc (0 : ℝ) 1 → Set.Icc a b := fun u ↦
    ⟨a + (b - a) * u.1, by nlinarith [u.2.1, hba], by nlinarith [u.2.2, hba]⟩
  have hbwd_cont : Continuous bwd := Continuous.subtype_mk
    (continuous_const.add (continuous_const.mul continuous_subtype_val)) _
  have hbwd_fwd : ∀ t : Set.Icc a b, bwd (fwd t) = t := fun t ↦ by
    ext; simp only [fwd, bwd]; field_simp [hba.ne']; ring
  let ψ₀ : Fin (2 * m + 1) → C(Set.Icc a b, ℝ) := fun q ↦
    ⟨fun t ↦ ψ₀u q (fwd t), (ψ₀u q).continuous.comp hfwd_cont⟩
  refine ⟨ψ₀, μ, fun q _ _ ht ↦ hmono q (hfwd_mono ht), fun q t ↦ hrange q (fwd t),
    hμ_pos, hμ_sum, fun f ↦ ?_⟩
  let fu : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u ↦ f (fun i ↦ bwd (u i)),
      f.continuous.comp (continuous_pi fun i ↦ hbwd_cont.comp (continuous_apply i))⟩
  obtain ⟨Φ, hΦ⟩ := hrep fu
  refine ⟨Φ, fun y ↦ ?_⟩
  simpa only [fu, ContinuousMap.coe_mk, hbwd_fwd, ψ₀] using hΦ (fun i ↦ fwd (y i))

/-- **Kolmogorov–Arnold superposition theorem on arbitrary compact sets `K ⊆ ℝ^m`** (`1 ≤ m`):
using Tietze extension onto an enclosing compact cube `[a, b]^m ⊇ K`, every finite family
`G : Fin r → C(K, ℝ)` is represented exactly by shared continuous monotone inner functions
`ψ : Fin (2 * m + 1) → Fin m → C(Set.Icc a b, ℝ)` (independent of `r`, `G`, and `k`) and
continuous outer functions `Ψ : Fin r → Fin (2 * m + 1) → C(ℝ, ℝ)`. -/
theorem kolmogorov_superposition_compact {m : ℕ} (hm : 1 ≤ m) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) :
    ∃ a b : ℝ, a < b ∧
      ∃ (hKB : K ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc a b))
        (ψ : Fin (2 * m + 1) → Fin m → C(Set.Icc a b, ℝ)),
        (∀ q i, Monotone (ψ q i)) ∧
        ∀ {r : ℕ} (G : Fin r → C(K, ℝ)), ∃ Ψ : Fin r → Fin (2 * m + 1) → C(ℝ, ℝ),
          ∀ (y : Fin m → ℝ) (hy : y ∈ K) (k : Fin r),
            G k ⟨y, hy⟩ = ∑ q : Fin (2 * m + 1),
              Ψ k q (∑ i : Fin m, ψ q i ⟨y i, hKB hy i (Set.mem_univ i)⟩) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let M : ℝ := max 1 R
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hab : -M < M := by linarith
  have hKB : K ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (-M) M) := fun y hy i _ ↦
    abs_le.mp ((norm_le_pi_norm y i).trans ((mem_closedBall_zero_iff.mp (hR hy)).trans
      (le_max_right _ _)))
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hrep⟩ := kolmogorov_superposition_cube hm hab
  let ψ : Fin (2 * m + 1) → Fin m → C(Set.Icc (-M) M, ℝ) := fun q i ↦
    ⟨fun t ↦ μ i * ψ₀ q t, continuous_const.mul (ψ₀ q).continuous⟩
  refine ⟨-M, M, hab, hKB, ψ, fun q i _ _ ht ↦ mul_le_mul_of_nonneg_left (hmono q ht)
    (hμ_pos i).le, fun {r} G ↦ ?_⟩
  have hK_closed : IsClosed K := hK.isClosed
  have hex : ∀ k : Fin r, ∃ Φ : C(ℝ, ℝ), ∀ y : Fin m → ℝ, ∀ hy : y ∈ K,
      G k ⟨y, hy⟩ = ∑ q : Fin (2 * m + 1),
        Φ (∑ i : Fin m, ψ q i ⟨y i, hKB hy i (Set.mem_univ i)⟩) := fun k ↦ by
    obtain ⟨Gext, hGext⟩ := (G k).exists_restrict_eq hK_closed
    let Gcube : C(Fin m → Set.Icc (-M) M, ℝ) :=
      ⟨fun y ↦ Gext (fun i ↦ (y i).1),
        Gext.continuous.comp
          (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩
    obtain ⟨Φ, hΦ⟩ := hrep Gcube
    refine ⟨Φ, fun y hy ↦ ?_⟩
    have hres : Gext y = G k ⟨y, hy⟩ := by
      simpa using congrArg (fun h : C(K, ℝ) ↦ h ⟨y, hy⟩) hGext
    simpa [Gcube, ψ, hres] using hΦ (fun i ↦ ⟨y i, hKB hy i (Set.mem_univ i)⟩)
  choose Φ hΦ using hex
  exact ⟨fun k _ ↦ Φ k, fun y hy k ↦ hΦ k y hy⟩

end KahaneBaire

end

end Analysis
