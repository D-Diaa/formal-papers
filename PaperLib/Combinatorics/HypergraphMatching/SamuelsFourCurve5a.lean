/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsFourThird

/-!
# Four-Variable `C_{4.5}` Low/Middle Curve (`Curve5a`)

This module establishes the coordinate-sorting symmetries fixing index `3` (`exists_perm_fix3_sort`,
`exists_perm_fix03_sort12`), the three-variable AM-GM bound `am_gm_three_sub_one`, and the full
`t ∈ (0, 2 / 3]` inequality `curve5a_bound` on `C_{4.5}`, corresponding.

## Main declarations

* `ProbabilityTheory.exists_perm_fix3_sort`, `ProbabilityTheory.exists_perm_fix03_sort12`
* `ProbabilityTheory.am_gm_three_sub_one`, `ProbabilityTheory.curve5a_bound`
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Permutation Helpers Fixing Index `3` -/

section PermHelpers

/-- Sorting the first three coordinates of `μ : Fin 4 → ℝ` via a permutation fixing `3`. -/
theorem exists_perm_fix3_sort (μ : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧
      μ (σ 0) ≤ μ (σ 1) ∧ μ (σ 1) ≤ μ (σ 2) ∧
      (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}).map
        (Equiv.finsetCongr σ.symm).toEmbedding =
      (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
  have hinv : ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 →
      C.map (Equiv.finsetCongr σ.symm).toEmbedding = C := by
    intro σ h3
    have h3s : σ.symm 3 = 3 := σ.symm_apply_eq.mpr h3.symm
    have h012 : ∀ τ : Equiv.Perm (Fin 4), τ 3 = 3 →
        Equiv.finsetCongr τ ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} := by
      intro τ hτ3
      ext x; simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
      have hx3 : ∀ y : Fin 4, y ∈ ({0, 1, 2} : Finset (Fin 4)) ↔ y ≠ 3 := by decide
      rw [hx3 x]
      constructor
      · rintro ⟨y, hy, rfl⟩ hEq
        exact ((hx3 y).mp hy) (τ.injective (hEq.trans hτ3.symm))
      · intro hx
        refine ⟨τ.symm x, (hx3 _).mpr fun hy ↦ hx ?_, τ.apply_symm_apply x⟩
        rw [← τ.apply_symm_apply x, hy, hτ3]
    ext S; simp only [C, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, by ext x; simp [Equiv.finsetCongr]⟩⟩
    · rintro ⟨R, hR, rfl⟩
      rcases hR with ⟨h3R, hne⟩ | rfl
      · left; refine ⟨?_, fun hEq ↦ hne ?_⟩
        · simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
          rintro ⟨y, hy, hy3⟩
          exact h3R ((σ.symm.injective (hy3.trans h3s.symm)) ▸ hy)
        · have := congrArg (Equiv.finsetCongr σ) hEq
          rw [h012 σ h3] at this
          have hid_R : Equiv.finsetCongr σ (Equiv.finsetCongr σ.symm R) = R := by
            ext x; simp [Equiv.finsetCongr]
          exact hid_R ▸ this
      · right; ext x
        simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding, mem_singleton]
        exact ⟨by rintro ⟨y, rfl, rfl⟩; exact h3s, fun hx ↦ ⟨3, rfl, hx ▸ h3s⟩⟩
    · rcases hS with ⟨h3S, hne⟩ | rfl
      · left; refine ⟨?_, fun hEq ↦ hne ?_⟩
        · simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
          rintro ⟨y, hy, hy3⟩
          exact h3S ((σ.injective (hy3.trans h3.symm)) ▸ hy)
        · have := congrArg (Equiv.finsetCongr σ.symm) hEq
          rw [h012 σ.symm h3s] at this
          have hid_S : Equiv.finsetCongr σ.symm (Equiv.finsetCongr σ S) = S := by
            ext x; simp [Equiv.finsetCongr]
          exact hid_S ▸ this
      · right; ext x
        simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding, mem_singleton]
        exact ⟨by rintro ⟨y, rfl, rfl⟩; exact h3, fun hx ↦ ⟨3, rfl, hx ▸ h3⟩⟩
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let s02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  rcases le_total (μ 0) (μ 1) with h01 | h10
  · rcases le_total (μ 1) (μ 2) with h12 | h21
    · exact ⟨1, rfl, h01, h12, hinv 1 rfl⟩
    · rcases le_total (μ 0) (μ 2) with h02 | h20
      · exact ⟨s12, by decide, by change μ 0 ≤ μ 2; exact h02,
          by change μ 2 ≤ μ 1; exact h21, hinv s12 (by decide)⟩
      · exact ⟨s02 * s12, by decide,
          by change μ 2 ≤ μ 0; exact h20, by change μ 0 ≤ μ 1; exact h01,
          hinv (s02 * s12) (by decide)⟩
  · rcases le_total (μ 0) (μ 2) with h02 | h20
    · exact ⟨s01, by decide, by change μ 1 ≤ μ 0; exact h10,
        by change μ 0 ≤ μ 2; exact h02, hinv s01 (by decide)⟩
    · rcases le_total (μ 1) (μ 2) with h12 | h21
      · exact ⟨s01 * s12, by decide,
          by change μ 1 ≤ μ 2; exact h12, by change μ 2 ≤ μ 0; exact h20,
          hinv (s01 * s12) (by decide)⟩
      · exact ⟨s02, by decide, by change μ 2 ≤ μ 1; exact h21,
          by change μ 1 ≤ μ 0; exact h10, hinv s02 (by decide)⟩

/-- Swapping coordinates `1` and `2` if needed while fixing `0` and `3`. -/
theorem exists_perm_fix03_sort12 (μ : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 3 = 3 ∧ μ (σ 1) ≤ μ (σ 2) ∧
      (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}).map
        (Equiv.finsetCongr σ.symm).toEmbedding =
      (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) ∧
      (univ.filter fun S : Finset (Fin 4) ↦
        (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3}).map
        (Equiv.finsetCongr σ.symm).toEmbedding =
      (univ.filter fun S : Finset (Fin 4) ↦
        (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3}) := by
  rcases le_total (μ 1) (μ 2) with h12 | h21
  · have hid_f : ∀ S : Finset (Fin 4),
        Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)).symm S = S := fun S ↦ by
      ext x; simp [Equiv.finsetCongr]
    refine ⟨1, rfl, rfl, h12, ?_, ?_⟩ <;>
      (ext S; simp only [mem_map, Equiv.coe_toEmbedding, hid_f];
       exact ⟨by rintro ⟨R, hR, rfl⟩; exact hR, fun hS ↦ ⟨S, hS, rfl⟩⟩)
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have h012 : Equiv.finsetCongr σ ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have h3 : Equiv.finsetCongr σ ({3} : Finset (Fin 4)) = {3} := by decide
    have h03 : Equiv.finsetCongr σ ({0, 3} : Finset (Fin 4)) = {0, 3} := by decide
    have h3m : ∀ R : Finset (Fin 4), 3 ∈ Equiv.finsetCongr σ R ↔ 3 ∈ R := fun R ↦ by
      simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨y, hy, hy3⟩
                have : y = 3 := by
                  rcases fin4_eq_cases y with rfl | rfl | rfl | rfl <;>
                    [exact absurd hy3 (by decide); exact absurd hy3 (by decide);
                     exact absurd hy3 (by decide); rfl]
                exact this ▸ hy,
        fun hR ↦ ⟨3, hR, by decide⟩⟩
    have hinv : ∀ R : Finset (Fin 4), Equiv.finsetCongr σ (Equiv.finsetCongr σ R) = R := fun R ↦ by
      ext x; simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [σ] using hz,
        fun hx ↦ ⟨σ x, ⟨x, hx, rfl⟩, by simp [σ]⟩⟩
    have hsym : σ.symm = σ := Equiv.symm_swap 1 2
    refine ⟨σ, by decide, by decide, by simpa [σ] using h21, ?_, ?_⟩
    · ext S; rw [hsym]; simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, hinv S⟩⟩
      · rintro ⟨R, hR, rfl⟩; rw [h3m]
        rcases hR with ⟨h3R, hne⟩ | rfl
        · exact Or.inl ⟨h3R, fun hEq ↦ hne (by rw [← hinv R, hEq, h012])⟩
        · exact Or.inr h3
      · rw [h3m]
        rcases hS with ⟨h3S, hne⟩ | rfl
        · exact Or.inl ⟨h3S, fun hEq ↦ hne (by rw [← hinv S, hEq, h012])⟩
        · exact Or.inr h3
    · ext S; rw [hsym]; simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, hinv S⟩⟩
      · rintro ⟨R, hR, rfl⟩; rw [h3m]
        rcases hR with ⟨h3R, hne⟩ | rfl | rfl
        · exact Or.inl ⟨h3R, fun hEq ↦ hne (by rw [← hinv R, hEq, h012])⟩
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h03)
      · rw [h3m]
        rcases hS with ⟨h3S, hne⟩ | rfl | rfl
        · exact Or.inl ⟨h3S, fun hEq ↦ hne (by rw [← hinv S, hEq, h012])⟩
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr h03)

/-- Three-term AM-GM inequality `a * c * (1 - a - c) ≤ u ^ 3` whenever `u ≥ 1 / 3`. -/
theorem am_gm_three_sub_one {a c u : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c)
    (hac1 : a + c ≤ 1) (hu_th : 1 / 3 ≤ u) : a * c * (1 - a - c) ≤ u ^ 3 := by
  let s := 1 - a - c
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hid : 4 * ((a + c + s) ^ 3 - 27 * a * c * s) =
      (2 * s - a - c) ^ 2 * (s + 4 * a + 4 * c) + 27 * s * (a - c) ^ 2 := by ring
  have hsum1 : a + c + s = 1 := by dsimp only [s]; ring
  have hnn : 0 ≤ 4 * (1 ^ 3 - 27 * a * c * s) := by rw [← hsum1, hid]; positivity
  have h27 : a * c * s ≤ 1 / 27 := by linarith
  have hu3 : (1 / 3 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_th 3
  have h127 : (1 / 3 : ℝ) ^ 3 = 1 / 27 := by norm_num
  dsimp only [s] at h27; linarith

end PermHelpers

/-! ### Low Subinterval `t ∈ (0, 1 / 2]` of `Curve5a` -/

section Curve5aLow

private lemma curve5a_lo_poly_nonneg {a b c d : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hsum : a + b + c + d < 1) :
    let e₁ := a + b + c
    let e₂ := a * b + a * c + b * c
    let e₃ := a * b * c
    0 ≤ d * (e₁ - 4 * e₂) + 12 * e₃ := by
  intro e₁ e₂ e₃
  let v : Fin 3 → ℝ := ![a, b, c]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort v
  let m : Fin 3 → ℝ := v ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort v
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> simp [v, ha0, hb0, hc0]
  have hm0 : 0 ≤ m 0 := hv0 (σ 0); have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide); have hs1 : m 0 + m 1 + m 2 = e₁ := by
    have h := Equiv.sum_comp σ v
    simpa [m, v, e₁, Fin.sum_univ_three, add_assoc] using h
  have hs2 : m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = e₂ := by
    have hsq : ∑ i, (m i) ^ 2 = ∑ i, (v i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (v i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsq
    dsimp only [e₁, e₂] at hs1 ⊢; nlinarith [hs1]
  have hs3 : m 0 * m 1 * m 2 = e₃ := by
    have hp : ∏ i, m i = ∏ i, v i := Equiv.prod_comp σ v
    simpa [m, v, Fin.prod_univ_three, e₃, mul_assoc] using hp
  let a₀ := m 0; let p := m 1 - m 0; let q := m 2 - m 1; let r := 1 - (m 0 + m 1 + m 2) - d
  have ha₀ : 0 ≤ a₀ := hm0; have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith [hs1]
  have hone : 3 * a₀ + 2 * p + q + d + r = 1 := by dsimp only [a₀, p, q, r]; ring
  have hid : d * (e₁ - 4 * e₂) + 12 * e₃ =
      ((m 1 + m 2) / 2) * (d - 2 * a₀) ^ 2 +
        (
        q * (r * d + (1 / 2 : ℝ) * d ^ 2) + d * q ^ 2 + p * (2 * r * d + d ^ 2) + a₀ * (3 * r * d
        + 2 * d ^ 2 + 12 * q * p + 12 * p ^ 2) + a₀ ^ 2 * (d + 10 * q + 20 * p) + 8 * a₀ ^ 3
        ) := by
    rw [← hs1, ← hs2, ← hs3]
    calc d * (m 0 + m 1 + m 2 - 4 * (m 0 * m 1 + m 0 * m 2 + m 1 * m 2)) + 12 * (m 0 * m 1 * m 2)
        = d * ((3 * a₀ + 2 * p + q) * (3 * a₀ + 2 * p + q + d + r) -
            4 * (a₀ * (a₀ + p) + a₀ * (a₀ + p + q) + (a₀ + p) * (a₀ + p + q))) +
          12 * (a₀ * (a₀ + p) * (a₀ + p + q)) := by
          rw [hone]; dsimp only [a₀, p, q]; ring
      _ = _ := by dsimp only [a₀, p, q]; ring
  have hm12_nn : 0 ≤ (m 1 + m 2) / 2 := by linarith
  rw [hid]; positivity

private lemma curve5a_lo_right_endpoint {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hd_half : μ 3 ≤ 1 / 2) (hsum : ∑ i, μ i < 1) :
    let t_hi := min (1 / 2 : ℝ) (1 - max (μ 0) (max (μ 1) (μ 2)))
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
          μ ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] := by
  intro t_hi
  rcases exists_perm_fix3_sort μ with ⟨σ, hσ3, h01, h12, hC_perm⟩
  let m := μ ∘ σ
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ hμ0 (σ i)
  have hm3 : m 3 = μ 3 := by change μ (σ 3) = μ 3; rw [hσ3]
  have hmax_eq : max (μ 0) (max (μ 1) (μ 2)) = m 2 := by
    have h02 : m 0 ≤ m 2 := h01.trans h12
    have hcov : ∀ j : Fin 4, j ≠ 3 → μ j ≤ m 2 := fun j hj ↦ by
      have hex : ∃ i : Fin 4, i ≠ 3 ∧ σ i = j :=
        ⟨σ.symm j, fun hEq ↦ hj (by rw [← σ.apply_symm_apply j, hEq, hσ3]),
          σ.apply_symm_apply j⟩
      rcases hex with ⟨i, hi3, rfl⟩
      rcases (fin4_eq_cases (i)) with rfl | rfl | rfl | rfl
      · exact h02
      · exact h12
      · exact le_rfl
      · contradiction
    have hle_m2 : max (μ 0) (max (μ 1) (μ 2)) ≤ m 2 :=
      max_le (hcov 0 (by decide)) (max_le (hcov 1 (by decide)) (hcov 2 (by decide)))
    have hm2_le : m 2 ≤ max (μ 0) (max (μ 1) (μ 2)) := by
      have hσ2_ne3 : σ 2 ≠ 3 := fun hEq ↦
        (by decide : (2 : Fin 4) ≠ 3) (σ.injective (hEq.trans hσ3.symm))
      rcases (fin4_eq_cases (σ 2)) with hE | hE | hE | hE
      · change μ (σ 2) ≤ _; rw [hE]; exact le_max_left _ _
      · change μ (σ 2) ≤ _; rw [hE]; exact (le_max_left _ _).trans (le_max_right _ _)
      · change μ (σ 2) ≤ _; rw [hE]; exact (le_max_right _ _).trans (le_max_right _ _)
      · exact absurd hE hσ2_ne3
    exact le_antisymm hle_m2 hm2_le
  let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
  have hw_perm : (![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] : Fin 4 → ℝ) ∘ σ =
      ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] := by
    ext i
    rcases (fin4_eq_cases (i)) with rfl | rfl | rfl | rfl
    · have hne : σ 0 ≠ 3 := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases (fin4_eq_cases (σ 0)) with h | h | h | h <;>
        [simp [h]; simp [h]; simp [h]; contradiction]
    · have hne : σ 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases (fin4_eq_cases (σ 1)) with h | h | h | h <;>
        [simp [h]; simp [h]; simp [h]; contradiction]
    · have hne : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases (fin4_eq_cases (σ 2)) with h | h | h | h <;>
        [simp [h]; simp [h]; simp [h]; contradiction]
    · simp [hσ3]
  have hsum_m : ∑ i, m i < 1 := by
    change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
  have hcl_m : clutterProb C m ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] =
      clutterProb C μ ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] := by
    have h := clutterProb_comp_perm C μ ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi] σ
    rwa [hC_perm, hw_perm] at h
  dsimp only [t_hi] at hcl_m ⊢
  rw [hmax_eq] at hcl_m ⊢
  rcases min_cases (1 / 2 : ℝ) (1 - m 2) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
  · rw [hEq] at hcl_m ⊢
    have hvec : (![1 - 1 / 2, 1 - 1 / 2, 1 - 1 / 2, 1 / 2] : Fin 4 → ℝ) =
        ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> norm_num
    rw [hvec] at hcl_m ⊢
    have hm_half : ∀ i, m i ≤ 1 / 2 := fun i ↦ by
      have hm2_le : μ (σ 2) ≤ 1 / 2 := by change m 2 ≤ 1 / 2; linarith
      rcases (fin4_eq_cases (i)) with rfl | rfl | rfl | rfl
      · change μ (σ 0) ≤ 1 / 2; linarith [h01, h12]
      · change μ (σ 1) ≤ 1 / 2; linarith [h12]
      · exact hm2_le
      · linarith [hm3]
    have hC41_sub : (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) ⊆ C := by
      have hd : ∀ S : Finset (Fin 4), #S ≤ 1 → (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} := by decide
      exact fun S hS ↦ mem_filter.mpr ⟨mem_univ _, hd S (mem_filter.mp hS).2⟩
    rcases vert4_half_bound hm0 hm_half hsum_m with ⟨T', hT', hle_v⟩
    refine ⟨T'.map σ.toEmbedding, by rwa [card_map], ?_⟩
    rw [← samuelsQSubset_comp_perm μ σ T', ← hcl_m]
    exact hle_v.trans (clutterProb_mono_subset hC41_sub
      (fun i ↦ by rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> norm_num) hm0
      (fun i ↦ by
        rcases (fin4_eq_cases (i)) with rfl | rfl | rfl | rfl <;>
          simpa using hm_half _))
  · rw [hEq] at hcl_m ⊢
    refine ⟨({2} : Finset (Fin 4)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
    rw [← samuelsQSubset_comp_perm μ σ {2}, ← hcl_m, clutterProb_c45_eq, samuelsQSubset_def]
    have hc_s : univ \ ({2} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
    have hw0 : (![1 - (1 - m 2), 1 - (1 - m 2), 1 - (1 - m 2), 1 - m 2] : Fin 4 → ℝ) 0 =
        1 - (1 - m 2) := rfl
    have hw1 : (![1 - (1 - m 2), 1 - (1 - m 2), 1 - (1 - m 2), 1 - m 2] : Fin 4 → ℝ) 1 =
        1 - (1 - m 2) := rfl
    have hw2 : (![1 - (1 - m 2), 1 - (1 - m 2), 1 - (1 - m 2), 1 - m 2] : Fin 4 → ℝ) 2 =
        1 - (1 - m 2) := rfl
    have hw3 : (![1 - (1 - m 2), 1 - (1 - m 2), 1 - (1 - m 2), 1 - m 2] : Fin 4 → ℝ) 3 =
        1 - m 2 := rfl
    rw [hw0, hw1, hw2, hw3]
    have hsub : 1 - (1 - m 2) = m 2 := by ring
    rw [hsub]
    have hm2_ge : 1 / 2 ≤ m 2 := by linarith
    have hm2_pos : 0 < m 2 := by linarith
    have hsum4 : m 0 + m 1 + m 2 + m 3 < 1 := by simpa [Fin.sum_univ_four, add_assoc] using hsum_m
    have h1m2_pos : 0 < 1 - m 2 := by linarith [hm0 0, hm0 1, hm0 3]
    have hm2_ne : m 2 ≠ 0 := hm2_pos.ne'
    rw [div_self hm2_ne]
    have h3_nn : 0 ≤ 1 - m 3 / (1 - m 2) :=
      sub_nonneg.mpr ((div_le_one h1m2_pos).mpr (by linarith [hm0 0, hm0 1]))
    have hab_le : m 0 * m 1 / m 2 ^ 2 ≤ m 0 * m 1 / (1 - m 2) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (hm0 0) (hm0 1)) (pow_pos h1m2_pos 2)
        (pow_le_pow_left₀ h1m2_pos.le (by linarith) 2)
    have hgap : (1 - m 0 / (1 - m 2)) * (1 - m 1 / (1 - m 2)) ≤ 1 - m 0 * m 1 / m 2 ^ 2 := by
      have hid : (1 - m 0 * m 1 / (1 - m 2) ^ 2) -
          (1 - m 0 / (1 - m 2)) * (1 - m 1 / (1 - m 2)) =
          (m 0 * (1 - m 2 - m 1) + m 1 * (1 - m 2 - m 0)) / (1 - m 2) ^ 2 := by
        have := h1m2_pos.ne'; field_simp; ring
      have hnn : 0 ≤ (m 0 * (1 - m 2 - m 1) + m 1 * (1 - m 2 - m 0)) / (1 - m 2) ^ 2 :=
        div_nonneg (by nlinarith [hm0 0, hm0 1, hm0 3]) (pow_pos h1m2_pos 2).le
      linarith
    have hrhs : (1 - m 3 / (1 - m 2)) * (1 - (m 0 / m 2) * (m 1 / m 2) * 1) +
        (m 3 / (1 - m 2)) * (1 - m 0 / m 2) * (1 - m 1 / m 2) * (1 - 1) =
        (1 - m 0 * m 1 / m 2 ^ 2) * (1 - m 3 / (1 - m 2)) := by ring
    rw [← mul_assoc, hrhs]
    exact mul_le_mul_of_nonneg_right hgap h3_nn

private lemma curve5a_lo_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht0 : 0 < t) (ht_half : t ≤ 1 / 2)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - t ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
          μ ![1 - t, 1 - t, 1 - t, t] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha_nn : 0 ≤ a := hμ0 0; have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
  by_cases hd0 : d = 0
  · refine ⟨{0, 2}, by decide, ?_⟩
    rw [clutterProb_c45_eq, samuelsQSubset_def]
    have hc_s : univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} := by decide
    rw [hc_s, prod_pair (by decide), sum_pair (by decide)]
    have hw0 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 1 - t := rfl
    have hw1 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
    have hw2 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
    have hw3 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
    have hd' : μ 3 = 0 := hd0
    rw [hw0, hw1, hw2, hw3, hd']
    simp only [zero_div, sub_zero, one_mul, zero_mul, add_zero, mul_one]
    have hu_pos : 0 < 1 - t := by linarith
    have hS_pos : 0 < 1 - (μ 0 + μ 2) := by linarith
    have ham := am_gm_three_sub_one ha_nn hc_nn (by linarith) (by linarith : 1 / 3 ≤ 1 - t)
    have hprod : (μ 0 / (1 - t)) * (μ 1 / (1 - t)) * (μ 2 / (1 - t)) ≤
        μ 1 / (1 - (μ 0 + μ 2)) := by
      have hl : (μ 0 / (1 - t)) * (μ 1 / (1 - t)) * (μ 2 / (1 - t)) =
          (μ 1 * (a * c)) / (1 - t) ^ 3 := by
        have := hu_pos.ne'; dsimp only [a, c]; field_simp
      rw [hl, div_le_div_iff₀ (pow_pos hu_pos 3) hS_pos]
      have hsub : 1 - (μ 0 + μ 2) = 1 - a - c := by dsimp only [a, c]; ring
      rw [hsub, mul_assoc]
      exact mul_le_mul_of_nonneg_left ham hb_nn
    linarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    let M := max a (max b c)
    let t_hi := min (1 / 2 : ℝ) (1 - M)
    have ht_le_hi : t ≤ t_hi := le_min ht_half
      (by have := max_le hμ_le.1 (max_le hμ_le.2.1 hμ_le.2.2.1); dsimp only [M]; linarith)
    let e₁ := a + b + c; let e₂ := a * b + a * c + b * c; let e₃ := a * b * c
    let A₁ := d * (e₁ - e₂)
    let B₂ := -d * e₂
    have hA₁_nn : 0 ≤ A₁ := by
      have h1a : 0 ≤ 1 - a := by linarith
      have h1b : 0 ≤ 1 - b := by linarith
      have h1c : 0 ≤ 1 - c := by linarith
      have hid : e₁ - e₂ = a * (1 - b) + b * (1 - c) + c * (1 - a) := by
        dsimp only [e₁, e₂]; ring
      dsimp only [A₁]; rw [hid]; positivity
    have hpf : ∀ x ∈ Set.Icc d t_hi,
        clutterProb C μ ![1 - x, 1 - x, 1 - x, x] =
          1 - invPowTerm A₁ 0 0 1 0 x - invPowTerm A₁ B₂ e₃ (-1) 1 x := by
      intro x hx
      have hx0 : x ≠ 0 := (hd_pos.trans_le hx.1).ne'
      have hu0 : 1 - x ≠ 0 := (by have := hx.2.trans (min_le_left _ _); linarith : 0 < 1 - x).ne'
      rw [clutterProb_c45_eq, invPowTerm_def, invPowTerm_def]
      have hw0 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 0 = 1 - x := rfl
      have hw1 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 1 = 1 - x := rfl
      have hw2 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 2 = 1 - x := rfl
      have hw3 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 3 = x := rfl
      rw [hw0, hw1, hw2, hw3]
      have hx_rw : 1 * x + 0 = x := by ring
      have hu_rw : -1 * x + 1 = 1 - x := by ring
      rw [hx_rw, hu_rw]; dsimp only [a, b, c, d, A₁, B₂, e₁, e₂, e₃]
      field_simp; ring
    have hd2 : ∀ x ∈ Set.Icc d t_hi,
        0 ≤ invPowTerm'' A₁ 0 0 1 0 x + invPowTerm'' A₁ B₂ e₃ (-1) 1 x := by
      intro x hx
      have hx_pos : 0 < x := hd_pos.trans_le hx.1
      have hx_half : x ≤ 1 / 2 := hx.2.trans (min_le_left _ _)
      let u := 1 - x
      have hu_half : 1 / 2 ≤ u := by dsimp only [u]; linarith
      have hu_pos : 0 < u := by linarith
      rw [invPowTerm''_def, invPowTerm''_def]
      have h1 : 1 * x + 0 = x := by ring
      have h2 : -1 * x + 1 = u := by dsimp only [u]; ring
      rw [h1, h2]
      have hpow_le : u ^ 2 / u ^ 5 ≤ 1 / x ^ 3 := by
        have hux : x ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hx_pos.le (by linarith) 3
        have hdiv : 1 / u ^ 3 ≤ 1 / x ^ 3 := one_div_le_one_div_of_le (pow_pos hx_pos 3) hux
        have heq : u ^ 2 / u ^ 5 = 1 / u ^ 3 := by field_simp
        rwa [heq]
      have hterm1 : (2 * A₁ * u ^ 2) / u ^ 5 ≤
          1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 := by
        have hl : (2 * A₁ * u ^ 2) / u ^ 5 = 2 * A₁ * (u ^ 2 / u ^ 5) := by ring
        have hr : 1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 = 2 * A₁ * (1 / x ^ 3) := by
          have := hx_pos.ne'; field_simp; ring
        rw [hl, hr]; exact mul_le_mul_of_nonneg_left hpow_le (by linarith)
      have h3e2 : 3 * e₂ ≤ e₁ := by
        have he1_le1 : e₁ ≤ 1 := by dsimp only [e₁]; linarith
        have hsq : 3 * e₂ ≤ e₁ ^ 2 := by
          have : e₁ ^ 2 - 3 * e₂ = ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) / 2 := by
            dsimp only [e₁, e₂]; ring
          linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
        have he1_nn : 0 ≤ e₁ := by dsimp only [e₁]; positivity
        nlinarith
      have hslope_nn : 0 ≤ 4 * A₁ * (u + 1 / 2) + 6 * B₂ := by
        have hge : 4 * d * (e₁ - e₂) - 6 * d * e₂ ≤ 4 * A₁ * (u + 1 / 2) + 6 * B₂ := by
          have : 1 ≤ u + 1 / 2 := by linarith
          dsimp only [A₁, B₂]; nlinarith
        have h410 : 0 ≤ d * (4 * e₁ - 10 * e₂) := by
          have he1_0 : 0 ≤ e₁ := by dsimp only [e₁]; positivity
          exact mul_nonneg hd_nn (by linarith)
        linarith
      have hc5 := curve5a_lo_poly_nonneg ha_nn hb_nn hc_nn hd_nn hsum4
      dsimp only at hc5
      have hnum_nn : 0 ≤ 4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * e₃ := by
        have hid : 4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * e₃ =
            (d * (e₁ - 4 * e₂) + 12 * e₃) + (u - 1 / 2) * (4 * A₁ * (u + 1 / 2) + 6 * B₂) := by
          dsimp only [A₁, B₂]; ring
        have hus : 0 ≤ u - 1 / 2 := by linarith
        rw [hid]; positivity
      have hdiv_nn : 0 ≤ (4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * e₃) / u ^ 5 :=
        div_nonneg hnum_nn (pow_pos hu_pos 5).le
      have hsplit : (-1) ^ 2 * (2 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * e₃) / u ^ 5 =
          (4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * e₃) / u ^ 5 - (2 * A₁ * u ^ 2) / u ^ 5 := by ring
      linarith
    have hconc := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0) (α₁ := 1) (β₁ := 0)
      (B₁ := A₁) (B₂ := B₂) (B₃ := e₃) (α₂ := -1) (β₂ := 1) hμ_le.2.2.2 ht_le_hi
      (fun x hx ↦ by have := hd_pos.trans_le hx.1; linarith)
      (fun x hx ↦ by have := hx.2.trans (min_le_left _ _); linarith) hd2
    dsimp only at hconc
    rw [← hpf d ⟨le_rfl, hμ_le.2.2.2.trans ht_le_hi⟩,
      ← hpf t_hi ⟨hμ_le.2.2.2.trans ht_le_hi, le_rfl⟩,
      ← hpf t ⟨hμ_le.2.2.2, ht_le_hi⟩] at hconc
    rcases le_total (clutterProb C μ ![1 - d, 1 - d, 1 - d, d])
        (clutterProb C μ ![1 - t_hi, 1 - t_hi, 1 - t_hi, t_hi]) with hle | hle
    · rw [min_eq_left hle] at hconc
      refine ⟨{3}, by decide, (le_of_eq ?_).trans hconc⟩
      rw [clutterProb_c45_eq, samuelsQSubset_def]
      have hc_s : univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 0 = 1 - d := rfl
      have hw1 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 1 = 1 - d := rfl
      have hw2 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 2 = 1 - d := rfl
      have hw3 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 3 = d := rfl
      rw [hw0, hw1, hw2, hw3]
      have hd_ne : μ 3 ≠ 0 := hd_pos.ne'
      dsimp only [d]; rw [div_self hd_ne]; ring
    · rw [min_eq_right hle] at hconc
      rcases curve5a_lo_right_endpoint hμ0 (hμ_le.2.2.2.trans ht_half) hsum with ⟨T, hT, hle_r⟩
      exact ⟨T, hT, hle_r.trans hconc⟩

end Curve5aLow

/-! ### Middle Subinterval `t ∈ [1 / 2, 2 / 3]` of `Curve5a` -/

section Curve5aMid

private noncomputable def c5aForm (t a c b d : ℝ) : ℝ :=
  let u := 1 - t
  let S := 1 - a - c
  ((t - d) * (u ^ 3 - a * b * c) + d * (u - a) * (u - b) * (u - c)) * S ^ 2 -
    t * u ^ 3 * (S - b) * (S - d)

private lemma c5aForm_quad_eq {t a c b d : ℝ} (hbd : b + d = 1 - a - c) :
    let u := 1 - t
    let S := 1 - a - c
    let α := (t - S) * u ^ 3 + S * u * (u - a) * (u - c)
    let γ := t * (u ^ 3 - S * a * c)
    let β := (2 * t - S) * (2 * u ^ 3 - S * a * c) + S * (2 * u - S) * (u - a) * (u - c) -
      t * u ^ 3 - α - γ
    c5aForm t a c b d = α * d ^ 2 + β * (b * d) + γ * b ^ 2 := by
  intro u S α γ β
  unfold c5aForm; dsimp only [α, β, γ, u, S]
  rw [← hbd]; ring

private lemma c5aForm_at_dt {t a b c : ℝ} (ht_half : 1 / 2 ≤ t) (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hsum_u : a + b + c ≤ 1 - t) : 0 ≤ c5aForm t a c b t := by
  let a₀ := a; let p := b - a; let q := c - b; let r := (1 - t) - (a + b + c); let h := 2 * t - 1
  have ha₀ : 0 ≤ a₀ := ha0; have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have ht0 : 0 ≤ t := by linarith
  have hu_eq : 1 - t = 3 * a₀ + 2 * p + q + r := by dsimp only [a₀, p, q, r]; ring
  have hone : 2 * (3 * a₀ + 2 * p + q + r) + h = 1 := by
    rw [← hu_eq]; dsimp only [h]; ring
  have hinner : 0 ≤ ((1 - t - a) * (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
      (1 - t) ^ 3 * (1 - a - c - b) * (1 - a - c - t)) := by
    have hid : (1 - t - a) * (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
        (1 - t) ^ 3 * (1 - a - c - b) * (1 - a - c - t) =
      h ^ 2 * r ^ 3 + 3 * h * r ^ 4 + 2 * r ^ 5 + q * (2 * h ^ 2 * r ^ 2 + 7 * h * r ^ 3 + 5 *
      r ^ 4) + q ^ 2 * (h ^ 2 * r + 5 * h * r ^ 2 + 4 * r ^ 3) + q ^ 3 * (h * r + r ^ 2) + p *
      (4 * h ^ 2 * r ^ 2 + 15 * h * r ^ 3 + 12 * r ^ 4 + q * (5 * h ^ 2 * r + 25 * h * r ^ 2 +
      23 * r ^ 3) + q ^ 2 * (h ^ 2 + 11 * h * r + 13 * r ^ 2) + q ^ 3 * (h + 2 * r)) + p ^ 2 *
      (5 * h ^ 2 * r + 26 * h * r ^ 2 + 27 * r ^ 3 + q * (3 * h ^ 2 + 28 * h * r + 38 * r ^ 2)
      + q ^ 2 * (6 * h + 14 * r) + q ^ 3) + p ^ 3 * (2 * h ^ 2 + 18 * h * r + 28 * r ^ 2 + q *
      (10 * h + 27 * r) + 5 * q ^ 2) + p ^ 4 * (4 * h + 13 * r + 7 * q) + 2 * p ^ 5 + a₀ * (6
      * h ^ 2 * r ^ 2 + 22 * h * r ^ 3 + 17 * r ^ 4 + q * (8 * h ^ 2 * r + 39 * h * r ^ 2 + 35
      * r ^ 3) + q ^ 2 * (2 * h ^ 2 + 20 * h * r + 24 * r ^ 2) + q ^ 3 * (3 * h + 7 * r) + q ^
      4 + p * (16 * h ^ 2 * r + 81 * h * r ^ 2 + 81 * r ^ 3 + q * (10 * h ^ 2 + 94 * h * r +
      126 * r ^ 2) + q ^ 2 * (25 * h + 61 * r) + 10 * q ^ 3) + p ^ 2 * (10 * h ^ 2 + 92 * h *
      r + 138 * r ^ 2 + q * (56 * h + 152 * r) + 40 * q ^ 2) + p ^ 3 * (32 * h + 100 * r + 62
      * q) + 26 * p ^ 4) + a₀ ^ 2 * (12 * h ^ 2 * r + 60 * h * r ^ 2 + 58 * r ^ 3 + q * (8 * h
      ^ 2 + 75 * h * r + 99 * r ^ 2) + q ^ 2 * (23 * h + 57 * r) + 12 * q ^ 3 + p * (16 * h ^
      2 + 147 * h * r + 213 * r ^ 2 + q * (97 * h + 261 * r) + 82 * q ^ 2) + p ^ 2 * (86 * h +
      258 * r + 176 * q) + 104 * p ^ 3) + a₀ ^ 3 * (8 * h ^ 2 + 74 * h * r + 104 * r ^ 2 + q *
      (53 * h + 141 * r) + 50 * q ^ 2 + p * (95 * h + 275 * r + 204 * q) + 184 * p ^ 2) + a₀ ^
      4 * (37 * h + 104 * r + 84 * q + 151 * p) + 47 * a₀ ^ 5 := by
      calc (1 - t - a) * (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
              (1 - t) ^ 3 * (1 - a - c - b) * (1 - a - c - t)
          = ((3 * a₀ + 2 * p + q + r) - a₀) * ((3 * a₀ + 2 * p + q + r) - (a₀ + p)) *
              ((3 * a₀ + 2 * p + q + r) - (a₀ + p + q)) *
              (2 * (3 * a₀ + 2 * p + q + r) + h - a₀ - (a₀ + p + q)) ^ 2 -
            (3 * a₀ + 2 * p + q + r) ^ 3 *
              (2 * (3 * a₀ + 2 * p + q + r) + h - a₀ - (a₀ + p + q) - (a₀ + p)) *
              (2 * (3 * a₀ + 2 * p + q + r) + h - a₀ - (a₀ + p + q) -
                ((3 * a₀ + 2 * p + q + r) + h)) := by
            rw [hone, hu_eq]; dsimp only [a₀, p, q, h]; ring
        _ = _ := by ring
    rw [hid]; positivity
  have hfac : c5aForm t a c b t = t *
      ((1 - t - a) * (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
        (1 - t) ^ 3 * (1 - a - c - b) * (1 - a - c - t)) := by
    unfold c5aForm; ring
  rw [hfac]; exact mul_nonneg ht0 hinner

private noncomputable def c5aTri1P1_s0 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₃ ^ 8 * ((475 / 729 : ℝ) * w₀ ^ 8 + (4970 / 729 : ℝ) * w₀ ^ 7 * v₀ + (7231 / 243 : ℝ) * w₀ ^
  6 * v₀ ^ 2 + (51788 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (74101 / 729 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (7226 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (34051 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (9632 / 729 : ℝ) *
  w₀ * v₀ ^ 7 + (368 / 243 : ℝ) * v₀ ^ 8) + z₂ * (z₃ ^ 7 * ((3908 / 729 : ℝ) * w₀ ^ 8 + (40672
  / 729 : ℝ) * w₀ ^ 7 * v₀ + (59120 / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (424684 / 729 : ℝ) * w₀ ^ 5
  * v₀ ^ 3 + (611972 / 729 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (181192 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 +
  (290024 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (84508 / 729 : ℝ) * w₀ * v₀ ^ 7 + (3392 / 243 : ℝ) *
  v₀ ^ 8))
private lemma c5aTri1P1_s0_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s0 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri1P1_s0; positivity
private noncomputable def c5aTri1P1_s1 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 2 * (z₃ ^ 6 * ((13312 / 729 : ℝ) * w₀ ^ 8 + (138758 / 729 : ℝ) * w₀ ^ 7 * v₀ + (202564 /
  243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (1465538 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (2134084 / 729 : ℝ) * w₀
  ^ 4 * v₀ ^ 4 + (641246 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1047892 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (314558 / 729 : ℝ) * w₀ * v₀ ^ 7 + (13204 / 243 : ℝ) * v₀ ^ 8)) + z₂ ^ 3 * (z₃ ^ 5 * ((8246 /
  243 : ℝ) * w₀ ^ 8 + (86450 / 243 : ℝ) * w₀ ^ 7 * v₀ + (127174 / 81 : ℝ) * w₀ ^ 6 * v₀ ^ 2 +
  (929282 / 243 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (456874 / 81 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1256134 / 243 :
  ℝ) * w₀ ^ 3 * v₀ ^ 5 + (233074 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (216070 / 243 : ℝ) * w₀ * v₀ ^ 7
  + (28324 / 243 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P1_s1_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s1 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri1P1_s1; positivity
private noncomputable def c5aTri1P1_s2 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 4 * (z₃ ^ 4 * ((3028 / 81 : ℝ) * w₀ ^ 8 + (32024 / 81 : ℝ) * w₀ ^ 7 * v₀ + (142751 / 81
  : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (351826 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (526321 / 81 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (490772 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (93035 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (88610 /
  81 : ℝ) * w₀ * v₀ ^ 7 + (4009 / 27 : ℝ) * v₀ ^ 8)) + z₂ ^ 5 * (z₃ ^ 3 * ((220 / 9 : ℝ) * w₀ ^
  8 + (7058 / 27 : ℝ) * w₀ ^ 7 * v₀ + (31834 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (79486 / 27 : ℝ) *
  w₀ ^ 5 * v₀ ^ 3 + (120686 / 27 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (114494 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 +
  (66454 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (2402 / 3 : ℝ) * w₀ * v₀ ^ 7 + (3022 / 27 : ℝ) * v₀ ^
  8))
private lemma c5aTri1P1_s2_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s2 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri1P1_s2; positivity
private noncomputable def c5aTri1P1_s3 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 6 * (z₃ ^ 2 * ((79 / 9 : ℝ) * w₀ ^ 8 + (856 / 9 : ℝ) * w₀ ^ 7 * v₀ + (1304 / 3 : ℝ) * w₀
  ^ 6 * v₀ ^ 2 + (9904 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (15266 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (14728
  / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + 968 * w₀ ^ 2 * v₀ ^ 6 + (2896 / 9 : ℝ) * w₀ * v₀ ^ 7 + (415 / 9
  : ℝ) * v₀ ^ 8)) + z₂ ^ 7 * (z₃ * ((4 / 3 : ℝ) * w₀ ^ 8 + (44 / 3 : ℝ) * w₀ ^ 7 * v₀ + 68 * w₀
  ^ 6 * v₀ ^ 2 + (524 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (820 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 268 * w₀ ^
  3 * v₀ ^ 5 + (484 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (164 / 3 : ℝ) * w₀ * v₀ ^ 7 + 8 * v₀ ^ 8)) +
  z₁ * (z₃ ^ 7 * ((3746 / 729 : ℝ) * w₀ ^ 8 + (39304 / 729 : ℝ) * w₀ ^ 7 * v₀ + (57212 / 243 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + (409114 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (583226 / 729 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (169540 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (263600 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (73330
  / 729 : ℝ) * w₀ * v₀ ^ 7 + (2720 / 243 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P1_s3_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s3 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s3; positivity
private noncomputable def c5aTri1P1_s4 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ * (z₃ ^ 6 * ((26570 / 729 : ℝ) * w₀ ^ 8 + (278614 / 729 : ℝ) * w₀ ^ 7 * v₀ + (407039
  / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (2933425 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (4234616 / 729 : ℝ) *
  w₀ ^ 4 * v₀ ^ 4 + (1254328 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (2005685 / 729 : ℝ) * w₀ ^ 2 * v₀ ^
  6 + (582721 / 729 : ℝ) * w₀ * v₀ ^ 7 + (23252 / 243 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 2 * (z₃ ^ 5
  * ((8453 / 81 : ℝ) * w₀ ^ 8 + (9914 / 9 : ℝ) * w₀ ^ 7 * v₀ + (394547 / 81 : ℝ) * w₀ ^ 6 * v₀
  ^ 2 + (958886 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1405451 / 81 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1274342 /
  81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (232679 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (210746 / 81 : ℝ) * w₀ * v₀
  ^ 7 + (2968 / 9 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P1_s4_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s4 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s4; positivity
private noncomputable def c5aTri1P1_s5 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ ^ 3 * (z₃ ^ 4 * ((12679 / 81 : ℝ) * w₀ ^ 8 + (135464 / 81 : ℝ) * w₀ ^ 7 * v₀ +
  (202258 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (1496258 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (743650 / 27 :
  ℝ) * w₀ ^ 4 * v₀ ^ 4 + (2065484 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1161454 / 81 : ℝ) * w₀ ^ 2 *
  v₀ ^ 6 + (362794 / 81 : ℝ) * w₀ * v₀ ^ 7 + (48143 / 81 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 4 * (z₃
  ^ 3 * ((3520 / 27 : ℝ) * w₀ ^ 8 + (12767 / 9 : ℝ) * w₀ ^ 7 * v₀ + (174529 / 27 : ℝ) * w₀ ^ 6
  * v₀ ^ 2 + (437947 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (221801 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (69923
  / 3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + 13437 * w₀ ^ 2 * v₀ ^ 6 + (38927 / 9 : ℝ) * w₀ * v₀ ^ 7 + (16085
  / 27 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P1_s5_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s5 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s5; positivity
private noncomputable def c5aTri1P1_s6 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ ^ 5 * (z₃ ^ 2 * ((515 / 9 : ℝ) * w₀ ^ 8 + (5770 / 9 : ℝ) * w₀ ^ 7 * v₀ + (8981 / 3 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + 7681 * w₀ ^ 5 * v₀ ^ 3 + (107344 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (34612 /
  3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (61339 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (6763 / 3 : ℝ) * w₀ * v₀ ^ 7 +
  (961 / 3 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 6 * (z₃ * ((31 / 3 : ℝ) * w₀ ^ 8 + (371 / 3 : ℝ) * w₀
  ^ 7 * v₀ + (1816 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (4835 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (7748 / 3 :
  ℝ) * w₀ ^ 4 * v₀ ^ 4 + 2571 * w₀ ^ 3 * v₀ ^ 5 + (4684 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + 531 * w₀ *
  v₀ ^ 7 + (233 / 3 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 7 * (2 * w₀ ^ 7 * v₀ + 16 * w₀ ^ 6 * v₀ ^ 2 +
  54 * w₀ ^ 5 * v₀ ^ 3 + 100 * w₀ ^ 4 * v₀ ^ 4 + 110 * w₀ ^ 3 * v₀ ^ 5 + 72 * w₀ ^ 2 * v₀ ^ 6 +
  26 * w₀ * v₀ ^ 7 + 4 * v₀ ^ 8))
private lemma c5aTri1P1_s6_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s6 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s6; positivity
private noncomputable def c5aTri1P1_s7 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₃ ^ 6 * ((12736 / 729 : ℝ) * w₀ ^ 8 + (268543 / 1458 : ℝ) * w₀ ^ 7 * v₀ + (195814
  / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (2798875 / 1458 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1989031 / 729 : ℝ) *
  w₀ ^ 4 * v₀ ^ 4 + (1149535 / 486 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (884560 / 729 : ℝ) * w₀ ^ 2 * v₀ ^
  6 + (483577 / 1458 : ℝ) * w₀ * v₀ ^ 7 + (8677 / 243 : ℝ) * v₀ ^ 8)) + z₁ ^ 2 * (z₂ * (z₃ ^ 5
  * ((1885 / 18 : ℝ) * w₀ ^ 8 + (89852 / 81 : ℝ) * w₀ ^ 7 * v₀ + (793099 / 162 : ℝ) * w₀ ^ 6 *
  v₀ ^ 2 + (957160 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (924053 / 54 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1233908
  / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1315973 / 162 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (190960 / 81 : ℝ) * w₀
  * v₀ ^ 7 + (7594 / 27 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P1_s7_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s7 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s7; positivity
private noncomputable def c5aTri1P1_s8 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 2 * (z₃ ^ 4 * ((39511 / 162 : ℝ) * w₀ ^ 8 + (423979 / 162 : ℝ) * w₀ ^ 7 * v₀ +
  (949028 / 81 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (4658309 / 162 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (13768567 / 324
  : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (6288515 / 162 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (3469345 / 162 : ℝ) * w₀ ^ 2
  * v₀ ^ 6 + (1055305 / 162 : ℝ) * w₀ * v₀ ^ 7 + (269825 / 324 : ℝ) * v₀ ^ 8))) + z₁ ^ 2 * (z₂
  ^ 3 * (z₃ ^ 3 * ((2518 / 9 : ℝ) * w₀ ^ 8 + (82819 / 27 : ℝ) * w₀ ^ 7 * v₀ + (378220 / 27 : ℝ)
  * w₀ ^ 6 * v₀ ^ 2 + (210491 / 6 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (2862103 / 54 : ℝ) * w₀ ^ 4 * v₀ ^ 4
  + (1340870 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (254261 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (482267 / 54 :
  ℝ) * w₀ * v₀ ^ 7 + (64847 / 54 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P1_s8_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s8 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s8; positivity
private noncomputable def c5aTri1P1_s9 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 4 * (z₃ ^ 2 * ((5749 / 36 : ℝ) * w₀ ^ 8 + (32681 / 18 : ℝ) * w₀ ^ 7 * v₀ +
  (102461 / 12 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (395111 / 18 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1224619 / 36 :
  ℝ) * w₀ ^ 4 * v₀ ^ 4 + (65455 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (229987 / 12 : ℝ) * w₀ ^ 2 * v₀ ^
  6 + (37579 / 6 : ℝ) * w₀ * v₀ ^ 7 + 876 * v₀ ^ 8))) + z₁ ^ 2 * (z₂ ^ 5 * (z₃ * ((112 / 3 : ℝ)
  * w₀ ^ 8 + 461 * w₀ ^ 7 * v₀ + (6880 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (36923 / 6 : ℝ) * w₀ ^ 5 *
  v₀ ^ 3 + (19771 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 9826 * w₀ ^ 3 * v₀ ^ 5 + 5939 * w₀ ^ 2 * v₀ ^ 6
  + (4009 / 2 : ℝ) * w₀ * v₀ ^ 7 + (1741 / 6 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P1_s9_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s9 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P1_s9; positivity
private noncomputable def c5aTri1P1_s10 (z₁ z₂ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 6 * ((3 / 4 : ℝ) * w₀ ^ 8 + (41 / 2 : ℝ) * w₀ ^ 7 * v₀ + (543 / 4 : ℝ) * w₀ ^
  6 * v₀ ^ 2 + (851 / 2 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + 756 * w₀ ^ 4 * v₀ ^ 4 + (1617 / 2 : ℝ) * w₀ ^
  3 * v₀ ^ 5 + (2071 / 4 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (367 / 2 : ℝ) * w₀ * v₀ ^ 7 + (111 / 4 : ℝ) *
  v₀ ^ 8))
private lemma c5aTri1P1_s10_nn {z₁ z₂ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P1_s10 z₁ z₂ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri1P1_s10; positivity
private noncomputable def c5aTri1P1 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  c5aTri1P1_s0 z₂ z₃ v₀ w₀ + c5aTri1P1_s1 z₂ z₃ v₀ w₀ + c5aTri1P1_s2 z₂ z₃ v₀ w₀ +
  c5aTri1P1_s3 z₁ z₂ z₃ v₀ w₀ + c5aTri1P1_s4 z₁ z₂ z₃ v₀ w₀ + c5aTri1P1_s5 z₁ z₂ z₃ v₀ w₀ +
  c5aTri1P1_s6 z₁ z₂ z₃ v₀ w₀ + c5aTri1P1_s7 z₁ z₂ z₃ v₀ w₀ + c5aTri1P1_s8 z₁ z₂ z₃ v₀ w₀ +
  c5aTri1P1_s9 z₁ z₂ z₃ v₀ w₀ + c5aTri1P1_s10 z₁ z₂ v₀ w₀

private lemma c5aTri1P1_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₃ : 0 ≤ z₃)
    (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) : 0 ≤ c5aTri1P1 z₁ z₂ z₃ v₀ w₀ := by
  unfold c5aTri1P1; ring_nf
  have h0 := c5aTri1P1_s0_nn hz₂ hz₃ hv₀ hw₀; have h1 := c5aTri1P1_s1_nn hz₂ hz₃ hv₀ hw₀
  have h2 := c5aTri1P1_s2_nn hz₂ hz₃ hv₀ hw₀; have h3 := c5aTri1P1_s3_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h4 := c5aTri1P1_s4_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h5 := c5aTri1P1_s5_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h6 := c5aTri1P1_s6_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h7 := c5aTri1P1_s7_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h8 := c5aTri1P1_s8_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h9 := c5aTri1P1_s9_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h10 := c5aTri1P1_s10_nn hz₁ hz₂ hv₀ hw₀
  linarith


private noncomputable def c5aTri1P2_s0 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₃ ^ 5 * ((32411 / 972 : ℝ) * w₀ ^ 8 + (344321 / 972 : ℝ) * w₀ ^ 7 * v₀ + (504037 /
  324 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (3605003 / 972 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1704425 / 324 : ℝ) * w₀
  ^ 4 * v₀ ^ 4 + (4409071 / 972 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (746387 / 324 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (600901 / 972 : ℝ) * w₀ * v₀ ^ 7 + (31169 / 486 : ℝ) * v₀ ^ 8)) + z₁ ^ 3 * (z₂ * (z₃ ^ 4 *
  ((53159 / 324 : ℝ) * w₀ ^ 8 + (7049 / 4 : ℝ) * w₀ ^ 7 * v₀ + (848033 / 108 : ℝ) * w₀ ^ 6 * v₀
  ^ 2 + (171733 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1499345 / 54 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (8035369 /
  324 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (4293979 / 324 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (69293 / 18 : ℝ) * w₀ *
  v₀ ^ 7 + (148693 / 324 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P2_s0_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s0 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s0; positivity
private noncomputable def c5aTri1P2_s1 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₂ ^ 2 * (z₃ ^ 3 * ((7988 / 27 : ℝ) * w₀ ^ 8 + (87671 / 27 : ℝ) * w₀ ^ 7 * v₀ +
  (398945 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (3966239 / 108 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (5923031 / 108
  : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (2730353 / 54 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (506555 / 18 : ℝ) * w₀ ^ 2 *
  v₀ ^ 6 + (310993 / 36 : ℝ) * w₀ * v₀ ^ 7 + (120515 / 108 : ℝ) * v₀ ^ 8))) + z₁ ^ 3 * (z₂ ^ 3
  * (z₃ ^ 2 * ((4277 / 18 : ℝ) * w₀ ^ 8 + (16243 / 6 : ℝ) * w₀ ^ 7 * v₀ + (152425 / 12 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + (1168919 / 36 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (448924 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (426772 / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (984259 / 36 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (315319 / 36 : ℝ)
  * w₀ * v₀ ^ 7 + (10750 / 9 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P2_s1_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s1 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s1; positivity
private noncomputable def c5aTri1P2_s2 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₂ ^ 4 * (z₃ * ((919 / 12 : ℝ) * w₀ ^ 8 + (11339 / 12 : ℝ) * w₀ ^ 7 * v₀ + (56189 /
  12 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (24977 / 2 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (119405 / 6 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (78333 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (140309 / 12 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (11666 / 3
  : ℝ) * w₀ * v₀ ^ 7 + (6637 / 12 : ℝ) * v₀ ^ 8))) + z₁ ^ 3 * (z₂ ^ 5 * ((17 / 4 : ℝ) * w₀ ^ 8
  + (313 / 4 : ℝ) * w₀ ^ 7 * v₀ + (931 / 2 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (5537 / 4 : ℝ) * w₀ ^ 5 *
  v₀ ^ 3 + (4757 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (9923 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (3111 / 2 : ℝ)
  * w₀ ^ 2 * v₀ ^ 6 + (2163 / 4 : ℝ) * w₀ * v₀ ^ 7 + (321 / 4 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P2_s2_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s2 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s2; positivity
private noncomputable def c5aTri1P2_s3 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 4 * (z₃ ^ 4 * ((4199 / 108 : ℝ) * w₀ ^ 8 + (135421 / 324 : ℝ) * w₀ ^ 7 * v₀ + (2394311 /
  1296 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (953851 / 216 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (8111041 / 1296 : ℝ) *
  w₀ ^ 4 * v₀ ^ 4 + 5372 * w₀ ^ 3 * v₀ ^ 5 + (1166995 / 432 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (153575 /
  216 : ℝ) * w₀ * v₀ ^ 7 + (91627 / 1296 : ℝ) * v₀ ^ 8)) + z₁ ^ 4 * (z₂ * (z₃ ^ 3 * ((8113 / 54
  : ℝ) * w₀ ^ 8 + (118501 / 72 : ℝ) * w₀ ^ 7 * v₀ + (59457 / 8 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (145861
  / 8 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (641171 / 24 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (5181173 / 216 : ℝ) * w₀ ^
  3 * v₀ ^ 5 + (2779577 / 216 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (89965 / 24 : ℝ) * w₀ * v₀ ^ 7 + (96701
  / 216 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P2_s3_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s3 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s3; positivity
private noncomputable def c5aTri1P2_s4 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 4 * (z₂ ^ 2 * (z₃ ^ 2 * ((27877 / 144 : ℝ) * w₀ ^ 8 + (158123 / 72 : ℝ) * w₀ ^ 7 * v₀ +
  (490721 / 48 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (232582 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (5632711 / 144 :
  ℝ) * w₀ ^ 4 * v₀ ^ 4 + (875581 / 24 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (985159 / 48 : ℝ) * w₀ ^ 2 * v₀
  ^ 6 + (76421 / 12 : ℝ) * w₀ * v₀ ^ 7 + (9989 / 12 : ℝ) * v₀ ^ 8))) + z₁ ^ 4 * (z₂ ^ 3 * (z₃ *
  ((737 / 8 : ℝ) * w₀ ^ 8 + (8967 / 8 : ℝ) * w₀ ^ 7 * v₀ + (65815 / 12 : ℝ) * w₀ ^ 6 * v₀ ^ 2 +
  (346579 / 24 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (272285 / 12 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (527371 / 24 : ℝ)
  * w₀ ^ 3 * v₀ ^ 5 + (154523 / 12 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (100525 / 24 : ℝ) * w₀ * v₀ ^ 7 +
  (13919 / 24 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P2_s4_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s4 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s4; positivity
private noncomputable def c5aTri1P2_s5 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 4 * (z₂ ^ 4 * ((157 / 16 : ℝ) * w₀ ^ 8 + (1215 / 8 : ℝ) * w₀ ^ 7 * v₀ + 843 * w₀ ^ 6 *
  v₀ ^ 2 + (19265 / 8 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (32165 / 8 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (32761 / 8 :
  ℝ) * w₀ ^ 3 * v₀ ^ 5 + (5025 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (6839 / 8 : ℝ) * w₀ * v₀ ^ 7 +
  (1985 / 16 : ℝ) * v₀ ^ 8)) + z₁ ^ 5 * (z₃ ^ 3 * ((6073 / 216 : ℝ) * w₀ ^ 8 + (133009 / 432 :
  ℝ) * w₀ ^ 7 * v₀ + (594131 / 432 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (1427545 / 432 : ℝ) * w₀ ^ 5 * v₀ ^
  3 + (2024951 / 432 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1731835 / 432 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (862385 /
  432 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (222235 / 432 : ℝ) * w₀ * v₀ ^ 7 + (21011 / 432 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P2_s5_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s5 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s5; positivity
private noncomputable def c5aTri1P2_s6 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 5 * (z₂ * (z₃ ^ 2 * ((11429 / 144 : ℝ) * w₀ ^ 8 + (32239 / 36 : ℝ) * w₀ ^ 7 * v₀ +
  (98945 / 24 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (123007 / 12 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (136510 / 9 : ℝ) *
  w₀ ^ 4 * v₀ ^ 4 + (164647 / 12 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (533093 / 72 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (26005 / 12 : ℝ) * w₀ * v₀ ^ 7 + (12473 / 48 : ℝ) * v₀ ^ 8))) + z₁ ^ 5 * (z₂ ^ 2 * (z₃ *
  ((1511 / 24 : ℝ) * w₀ ^ 8 + (36181 / 48 : ℝ) * w₀ ^ 7 * v₀ + (174293 / 48 : ℝ) * w₀ ^ 6 * v₀
  ^ 2 + (451261 / 48 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (695585 / 48 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (658487 /
  48 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (125117 / 16 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (117943 / 48 : ℝ) * w₀ * v₀
  ^ 7 + (5207 / 16 : ℝ) * v₀ ^ 8)))
private lemma c5aTri1P2_s6_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s6 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s6; positivity
private noncomputable def c5aTri1P2_s7 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 5 * (z₂ ^ 3 * ((187 / 16 : ℝ) * w₀ ^ 8 + (1315 / 8 : ℝ) * w₀ ^ 7 * v₀ + (6955 / 8 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + (19231 / 8 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (15635 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (31081 / 8 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (18605 / 8 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (6165 / 8 : ℝ) * w₀ *
  v₀ ^ 7 + (1737 / 16 : ℝ) * v₀ ^ 8)) + z₁ ^ 6 * (z₃ ^ 2 * ((6983 / 576 : ℝ) * w₀ ^ 8 + (4925 /
  36 : ℝ) * w₀ ^ 7 * v₀ + (7459 / 12 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (108517 / 72 : ℝ) * w₀ ^ 5 * v₀ ^
  3 + (617695 / 288 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (5489 / 3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (7215 / 8 : ℝ)
  * w₀ ^ 2 * v₀ ^ 6 + (5443 / 24 : ℝ) * w₀ * v₀ ^ 7 + (3857 / 192 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P2_s7_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s7 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s7; positivity
private noncomputable def c5aTri1P2_s8 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 6 * (z₂ * (z₃ * ((699 / 32 : ℝ) * w₀ ^ 8 + (776 / 3 : ℝ) * w₀ ^ 7 * v₀ + (14719 / 12 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + (37327 / 12 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (224053 / 48 : ℝ) * w₀ ^ 4 * v₀ ^
  4 + (25601 / 6 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (6964 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (8207 / 12 : ℝ) *
  w₀ * v₀ ^ 7 + (2639 / 32 : ℝ) * v₀ ^ 8))) + z₁ ^ 6 * (z₂ ^ 2 * ((475 / 64 : ℝ) * w₀ ^ 8 +
  (395 / 4 : ℝ) * w₀ ^ 7 * v₀ + (8071 / 16 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + 1356 * w₀ ^ 5 * v₀ ^ 3 +
  (68685 / 32 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (8295 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (19235 / 16 : ℝ) * w₀
  ^ 2 * v₀ ^ 6 + (767 / 2 : ℝ) * w₀ * v₀ ^ 7 + (3299 / 64 : ℝ) * v₀ ^ 8))
private lemma c5aTri1P2_s8_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s8 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s8; positivity
private noncomputable def c5aTri1P2_s9 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 7 * (z₃ * ((265 / 96 : ℝ) * w₀ ^ 8 + (1577 / 48 : ℝ) * w₀ ^ 7 * v₀ + (7375 / 48 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + (6055 / 16 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (3253 / 6 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (22171 / 48 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (10801 / 48 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (877 / 16 : ℝ) * w₀
  * v₀ ^ 7 + (141 / 32 : ℝ) * v₀ ^ 8) + z₂ * ((73 / 32 : ℝ) * w₀ ^ 8 + (237 / 8 : ℝ) * w₀ ^ 7 *
  v₀ + (591 / 4 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (3093 / 8 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (9481 / 16 : ℝ) *
  w₀ ^ 4 * v₀ ^ 4 + (4399 / 8 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (605 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (719 /
  8 : ℝ) * w₀ * v₀ ^ 7 + (349 / 32 : ℝ) * v₀ ^ 8)) + z₁ ^ 8 * ((15 / 64 : ℝ) * w₀ ^ 8 + (25 / 8
  : ℝ) * w₀ ^ 7 * v₀ + (247 / 16 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (313 / 8 : ℝ) * w₀ ^ 5 * v₀ ^ 3 +
  (1817 / 32 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (387 / 8 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (371 / 16 : ℝ) * w₀ ^ 2
  * v₀ ^ 6 + (43 / 8 : ℝ) * w₀ * v₀ ^ 7 + (23 / 64 : ℝ) * v₀ ^ 8)
private lemma c5aTri1P2_s9_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri1P2_s9 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri1P2_s9; positivity
private noncomputable def c5aTri1P2 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  c5aTri1P2_s0 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s1 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s2 z₁ z₂ z₃ v₀ w₀ +
  c5aTri1P2_s3 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s4 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s5 z₁ z₂ z₃ v₀ w₀ +
  c5aTri1P2_s6 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s7 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2_s8 z₁ z₂ z₃ v₀ w₀ +
  c5aTri1P2_s9 z₁ z₂ z₃ v₀ w₀

private lemma c5aTri1P2_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₃ : 0 ≤ z₃)
    (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) : 0 ≤ c5aTri1P2 z₁ z₂ z₃ v₀ w₀ := by
  unfold c5aTri1P2; ring_nf
  have h0 := c5aTri1P2_s0_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h1 := c5aTri1P2_s1_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h2 := c5aTri1P2_s2_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h3 := c5aTri1P2_s3_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h4 := c5aTri1P2_s4_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h5 := c5aTri1P2_s5_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h6 := c5aTri1P2_s6_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h7 := c5aTri1P2_s7_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h8 := c5aTri1P2_s8_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h9 := c5aTri1P2_s9_nn hz₁ hz₂ hz₃ hv₀ hw₀
  linarith


private lemma c5aTri1_disc_parts {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hz₃ : 0 ≤ z₃) (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) :
    0 ≤ c5aTri1P1 z₁ z₂ z₃ v₀ w₀ ∧ 0 ≤ c5aTri1P2 z₁ z₂ z₃ v₀ w₀ := by
  exact ⟨c5aTri1P1_nn hz₁ hz₂ hz₃ hv₀ hw₀, c5aTri1P2_nn hz₁ hz₂ hz₃ hv₀ hw₀⟩

private lemma c5aTri1_disc_id (z₁ z₂ z₃ v₀ w₀ : ℝ) :
    let Z := z₁ + z₂ + z₃
    let U := (v₀ + w₀) * Z
    let T := (2 * v₀ + w₀) * Z
    let ONE := (3 * v₀ + 2 * w₀) * Z
    let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₃)
    let C := (v₀ + w₀) * ((1 / 2 : ℝ) * z₁ + z₂ + (1 / 3 : ℝ) * z₃)
    let S := ONE - A - C
    let α := (T - S) * U ^ 3 + S * U * (U - A) * (U - C)
    let γ := T * (U ^ 3 - S * A * C)
    let β := (2 * T - S) * (2 * U ^ 3 - S * A * C) + S * (2 * U - S) * (U - A) * (U - C) -
      T * U ^ 3 - α - γ
    4 * α * γ - β ^ 2 = c5aTri1P1 z₁ z₂ z₃ v₀ w₀ + c5aTri1P2 z₁ z₂ z₃ v₀ w₀ := by
  intro Z U T ONE A C S α γ β
  dsimp only [α, β, γ, S, A, C, U, T, ONE, Z]
  unfold c5aTri1P1 c5aTri1P1_s0 c5aTri1P1_s1 c5aTri1P1_s2 c5aTri1P1_s3 c5aTri1P1_s4
  unfold c5aTri1P1_s5 c5aTri1P1_s6 c5aTri1P1_s7 c5aTri1P1_s8 c5aTri1P1_s9 c5aTri1P1_s10
  unfold c5aTri1P2 c5aTri1P2_s0 c5aTri1P2_s1 c5aTri1P2_s2 c5aTri1P2_s3 c5aTri1P2_s4
  unfold c5aTri1P2_s5 c5aTri1P2_s6 c5aTri1P2_s7 c5aTri1P2_s8 c5aTri1P2_s9; ring

private lemma c5a_sum_tri1_nonneg {t a c b d : ℝ} (ht_half : 1 / 2 ≤ t) (ht_23 : t ≤ 2 / 3)
    (ha0 : 0 ≤ a) (ha2c : 1 - t ≤ a + 2 * c) (h2ac : 2 * a + c ≤ 1 - t)
    (hbd : b + d = 1 - a - c) : 0 ≤ c5aForm t a c b d := by
  let u := 1 - t; let S := 1 - a - c
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  let v₀ := 2 * t - 1; let w₀ := 2 - 3 * t
  let z₁ := 2 * (u - 2 * a - c) / u; let z₂ := (a + 2 * c - u) / u; let z₃ := 3 * a / u
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; linarith
  have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith
  have hz₁ : 0 ≤ z₁ := div_nonneg (by dsimp only [u]; linarith) hu_pos.le
  have hz₂ : 0 ≤ z₂ := div_nonneg (by dsimp only [u]; linarith) hu_pos.le
  have hz₃ : 0 ≤ z₃ := div_nonneg (by linarith) hu_pos.le
  have hz_sum : z₁ + z₂ + z₃ = 1 := by dsimp only [z₁, z₂, z₃]; have := hu_pos.ne'; field_simp; ring
  have hu_vw : (v₀ + w₀) * (z₁ + z₂ + z₃) = u := by rw [hz_sum]; dsimp only [v₀, w₀, u]; ring
  have ht_vw : (2 * v₀ + w₀) * (z₁ + z₂ + z₃) = t := by rw [hz_sum]; dsimp only [v₀, w₀]; ring
  have hone_vw : (3 * v₀ + 2 * w₀) * (z₁ + z₂ + z₃) = 1 := by rw [hz_sum]; dsimp only [v₀, w₀]; ring
  have ha_vw : (v₀ + w₀) * ((1 / 3 : ℝ) * z₃) = a := by
    have hvw : v₀ + w₀ = u := by dsimp only [v₀, w₀, u]; ring
    rw [hvw]; dsimp only [z₃]; have := hu_pos.ne'; field_simp
  have hc_vw : (v₀ + w₀) * ((1 / 2 : ℝ) * z₁ + z₂ + (1 / 3 : ℝ) * z₃) = c := by
    have hvw : v₀ + w₀ = u := by dsimp only [v₀, w₀, u]; ring
    rw [hvw]; dsimp only [z₁, z₂, z₃]; have := hu_pos.ne'; field_simp; ring
  let α := (t - S) * u ^ 3 + S * u * (u - a) * (u - c)
  let γ := t * (u ^ 3 - S * a * c)
  let β := (2 * t - S) * (2 * u ^ 3 - S * a * c) + S * (2 * u - S) * (u - a) * (u - c) -
      t * u ^ 3 - α - γ
  have hα : 0 ≤ α := by
    let g_α_0 : ℝ := z₃ ^ 4 * ((7 / 27 : ℝ) * w₀ ^ 4 + (40 / 27 : ℝ) * w₀ ^ 3 * v₀ + (26 / 9 :
    ℝ) * w₀ ^ 2 * v₀ ^ 2 + (64 / 27 : ℝ) * w₀ * v₀ ^ 3 + (19 / 27 : ℝ) * v₀ ^ 4) + z₂ * (z₃ ^ 3
    * ((25 / 27 : ℝ) * w₀ ^ 4 + (142 / 27 : ℝ) * w₀ ^ 3 * v₀ + (92 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 +
    (226 / 27 : ℝ) * w₀ * v₀ ^ 3 + (67 / 27 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃ ^ 2 * (w₀ ^ 4 + (52
    / 9 : ℝ) * w₀ ^ 3 * v₀ + (34 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (28 / 3 : ℝ) * w₀ * v₀ ^ 3 + (25
    / 9 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * (z₃ * ((1 / 3 : ℝ) * w₀ ^ 4 + 2 * w₀ ^ 3 * v₀ + 4 * w₀ ^ 2 *
    v₀ ^ 2 + (10 / 3 : ℝ) * w₀ * v₀ ^ 3 + v₀ ^ 4))
    have hg_α_0 : 0 ≤ g_α_0 := by dsimp only [g_α_0]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_α_1 : ℝ := z₁ * (z₃ ^ 3 * ((59 / 54 : ℝ) * w₀ ^ 4 + (169 / 27 : ℝ) * w₀ ^ 3 * v₀ +
    (110 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (271 / 27 : ℝ) * w₀ * v₀ ^ 3 + (161 / 54 : ℝ) * v₀ ^ 4) +
    z₂ * (z₃ ^ 2 * ((5 / 2 : ℝ) * w₀ ^ 4 + (265 / 18 : ℝ) * w₀ ^ 3 * v₀ + (175 / 6 : ℝ) * w₀ ^
    2 * v₀ ^ 2 + (145 / 6 : ℝ) * w₀ * v₀ ^ 3 + (65 / 9 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃ * ((4 / 3
    : ℝ) * w₀ ^ 4 + (26 / 3 : ℝ) * w₀ ^ 3 * v₀ + 18 * w₀ ^ 2 * v₀ ^ 2 + (46 / 3 : ℝ) * w₀ * v₀
    ^ 3 + (14 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * ((1 / 2 : ℝ) * w₀ ^ 3 * v₀ + (3 / 2 : ℝ) * w₀ ^ 2
    * v₀ ^ 2 + (3 / 2 : ℝ) * w₀ * v₀ ^ 3 + (1 / 2 : ℝ) * v₀ ^ 4))
    have hg_α_1 : 0 ≤ g_α_1 := by dsimp only [g_α_1]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_α_2 : ℝ := z₁ ^ 2 * (z₃ ^ 2 * ((5 / 3 : ℝ) * w₀ ^ 4 + (173 / 18 : ℝ) * w₀ ^ 3 * v₀ +
    (113 / 6 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (31 / 2 : ℝ) * w₀ * v₀ ^ 3 + (83 / 18 : ℝ) * v₀ ^ 4) + z₂
    * (z₃ * ((25 / 12 : ℝ) * w₀ ^ 4 + 13 * w₀ ^ 3 * v₀ + (53 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (67 /
    3 : ℝ) * w₀ * v₀ ^ 3 + (27 / 4 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * ((1 / 4 : ℝ) * w₀ ^ 4 + (5 / 2 :
    ℝ) * w₀ ^ 3 * v₀ + 6 * w₀ ^ 2 * v₀ ^ 2 + (11 / 2 : ℝ) * w₀ * v₀ ^ 3 + (7 / 4 : ℝ) * v₀ ^
    4)) + z₁ ^ 3 * (z₃ * ((13 / 12 : ℝ) * w₀ ^ 4 + (19 / 3 : ℝ) * w₀ ^ 3 * v₀ + (25 / 2 : ℝ) *
    w₀ ^ 2 * v₀ ^ 2 + (31 / 3 : ℝ) * w₀ * v₀ ^ 3 + (37 / 12 : ℝ) * v₀ ^ 4) + z₂ * ((1 / 2 : ℝ)
    * w₀ ^ 4 + (7 / 2 : ℝ) * w₀ ^ 3 * v₀ + (15 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (13 / 2 : ℝ) * w₀ *
    v₀ ^ 3 + 2 * v₀ ^ 4)) + z₁ ^ 4 * ((1 / 4 : ℝ) * w₀ ^ 4 + (3 / 2 : ℝ) * w₀ ^ 3 * v₀ + 3 * w₀
    ^ 2 * v₀ ^ 2 + (5 / 2 : ℝ) * w₀ * v₀ ^ 3 + (3 / 4 : ℝ) * v₀ ^ 4)
    have hg_α_2 : 0 ≤ g_α_2 := by dsimp only [g_α_2]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    have hid : α = g_α_0 + g_α_1 + g_α_2 := by
      let Z := z₁ + z₂ + z₃
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₃)
      let C := (v₀ + w₀) * ((1 / 2 : ℝ) * z₁ + z₂ + (1 / 3 : ℝ) * z₃)
      calc α = (T - (ONE - A - C)) * U ^ 3 + (ONE - A - C) * U * (U - A) * (U - C) := by
            dsimp only [Z, U, T, ONE, A, C, α, S]
            rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw]
        _ = _ := by
            dsimp only [g_α_0, g_α_1, g_α_2, Z, U, T, ONE, A, C]
            clear_value z₁ z₂ z₃ v₀ w₀; ring
    linarith
  have hγ : 0 ≤ γ := by
    let g_γ_0 : ℝ := z₃ ^ 4 * ((23 / 27 : ℝ) * w₀ ^ 4 + (112 / 27 : ℝ) * w₀ ^ 3 * v₀ + (65 / 9
    : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (146 / 27 : ℝ) * w₀ * v₀ ^ 3 + (40 / 27 : ℝ) * v₀ ^ 4) + z₂ * (z₃
    ^ 3 * ((89 / 27 : ℝ) * w₀ ^ 4 + (430 / 27 : ℝ) * w₀ ^ 3 * v₀ + (247 / 9 : ℝ) * w₀ ^ 2 * v₀
    ^ 2 + (548 / 27 : ℝ) * w₀ * v₀ ^ 3 + (148 / 27 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃ ^ 2 * ((46 /
    9 : ℝ) * w₀ ^ 4 + (223 / 9 : ℝ) * w₀ ^ 3 * v₀ + (386 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (287 / 9
    : ℝ) * w₀ * v₀ ^ 3 + (26 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * (z₃ * ((11 / 3 : ℝ) * w₀ ^ 4 + 18 *
    w₀ ^ 3 * v₀ + (95 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + 24 * w₀ * v₀ ^ 3 + (20 / 3 : ℝ) * v₀ ^ 4)) +
    z₂ ^ 4 * (w₀ ^ 4 + 5 * w₀ ^ 3 * v₀ + 9 * w₀ ^ 2 * v₀ ^ 2 + 7 * w₀ * v₀ ^ 3 + 2 * v₀ ^ 4)
    have hg_γ_0 : 0 ≤ g_γ_0 := by dsimp only [g_γ_0]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_γ_1 : ℝ := z₁ * (z₃ ^ 3 * ((187 / 54 : ℝ) * w₀ ^ 4 + (457 / 27 : ℝ) * w₀ ^ 3 * v₀ +
    (533 / 18 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (602 / 27 : ℝ) * w₀ * v₀ ^ 3 + (166 / 27 : ℝ) * v₀ ^ 4)
    + z₂ * (z₃ ^ 2 * ((187 / 18 : ℝ) * w₀ ^ 4 + (913 / 18 : ℝ) * w₀ ^ 3 * v₀ + (1595 / 18 : ℝ)
    * w₀ ^ 2 * v₀ ^ 2 + (1199 / 18 : ℝ) * w₀ * v₀ ^ 3 + (55 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃
    * (11 * w₀ ^ 4 + (325 / 6 : ℝ) * w₀ ^ 3 * v₀ + (287 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (437 / 6 :
    ℝ) * w₀ * v₀ ^ 3 + (61 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * (4 * w₀ ^ 4 + 20 * w₀ ^ 3 * v₀ + 36 *
    w₀ ^ 2 * v₀ ^ 2 + 28 * w₀ * v₀ ^ 3 + 8 * v₀ ^ 4))
    have hg_γ_1 : 0 ≤ g_γ_1 := by dsimp only [g_γ_1]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_γ_2 : ℝ := z₁ ^ 2 * (z₃ ^ 2 * ((193 / 36 : ℝ) * w₀ ^ 4 + (949 / 36 : ℝ) * w₀ ^ 3 * v₀
    + (1673 / 36 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (1271 / 36 : ℝ) * w₀ * v₀ ^ 3 + (59 / 6 : ℝ) * v₀ ^
    4) + z₂ * (z₃ * ((133 / 12 : ℝ) * w₀ ^ 4 + (219 / 4 : ℝ) * w₀ ^ 3 * v₀ + (1165 / 12 : ℝ) *
    w₀ ^ 2 * v₀ ^ 2 + (297 / 4 : ℝ) * w₀ * v₀ ^ 3 + (125 / 6 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (6 * w₀
    ^ 4 + 30 * w₀ ^ 3 * v₀ + 54 * w₀ ^ 2 * v₀ ^ 2 + 42 * w₀ * v₀ ^ 3 + 12 * v₀ ^ 4)) + z₁ ^ 3 *
    (z₃ * ((15 / 4 : ℝ) * w₀ ^ 4 + (223 / 12 : ℝ) * w₀ ^ 3 * v₀ + (397 / 12 : ℝ) * w₀ ^ 2 * v₀
    ^ 2 + (305 / 12 : ℝ) * w₀ * v₀ ^ 3 + (43 / 6 : ℝ) * v₀ ^ 4) + z₂ * (4 * w₀ ^ 4 + 20 * w₀ ^
    3 * v₀ + 36 * w₀ ^ 2 * v₀ ^ 2 + 28 * w₀ * v₀ ^ 3 + 8 * v₀ ^ 4)) + z₁ ^ 4 * (w₀ ^ 4 + 5 * w₀
    ^ 3 * v₀ + 9 * w₀ ^ 2 * v₀ ^ 2 + 7 * w₀ * v₀ ^ 3 + 2 * v₀ ^ 4)
    have hg_γ_2 : 0 ≤ g_γ_2 := by dsimp only [g_γ_2]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    have hid : γ = g_γ_0 + g_γ_1 + g_γ_2 := by
      let Z := z₁ + z₂ + z₃
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₃)
      let C := (v₀ + w₀) * ((1 / 2 : ℝ) * z₁ + z₂ + (1 / 3 : ℝ) * z₃)
      calc γ = T * (U ^ 3 - (ONE - A - C) * A * C) := by
            dsimp only [Z, U, T, ONE, A, C, γ, S]
            rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw]
        _ = _ := by
            dsimp only [g_γ_0, g_γ_1, g_γ_2, Z, U, T, ONE, A, C]
            clear_value z₁ z₂ z₃ v₀ w₀; ring
    linarith
  have hdisc : 0 ≤ 4 * α * γ - β ^ 2 := by
    rcases c5aTri1_disc_parts hz₁ hz₂ hz₃ hv₀ hw₀ with ⟨hp1, hp2⟩
    have hid := c5aTri1_disc_id z₁ z₂ z₃ v₀ w₀
    dsimp only at hid
    rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw] at hid
    linarith
  have hq := quad_nonneg_of_disc_nonneg (p := b) (q := d) hα hγ hdisc
  rw [c5aForm_quad_eq hbd]; exact hq

private noncomputable def c5aTri2P1_s0 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₃ ^ 8 * (3 * w₀ ^ 8 + 26 * w₀ ^ 7 * v₀ + 93 * w₀ ^ 6 * v₀ ^ 2 + 180 * w₀ ^ 5 * v₀ ^ 3 + 205
  * w₀ ^ 4 * v₀ ^ 4 + 138 * w₀ ^ 3 * v₀ ^ 5 + 51 * w₀ ^ 2 * v₀ ^ 6 + 8 * w₀ * v₀ ^ 7) + z₂ *
  (z₃ ^ 7 * ((56 / 3 : ℝ) * w₀ ^ 8 + (464 / 3 : ℝ) * w₀ ^ 7 * v₀ + 536 * w₀ ^ 6 * v₀ ^ 2 +
  (3040 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (3400 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 752 * w₀ ^ 3 * v₀ ^ 5 +
  (824 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (128 / 3 : ℝ) * w₀ * v₀ ^ 7)) + z₂ ^ 2 * (z₃ ^ 6 * ((140 /
  3 : ℝ) * w₀ ^ 8 + (1160 / 3 : ℝ) * w₀ ^ 7 * v₀ + (4060 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (7832 / 3
  : ℝ) * w₀ ^ 5 * v₀ ^ 3 + 3020 * w₀ ^ 4 * v₀ ^ 4 + 2120 * w₀ ^ 3 * v₀ ^ 5 + 860 * w₀ ^ 2 * v₀
  ^ 6 + (520 / 3 : ℝ) * w₀ * v₀ ^ 7 + (32 / 3 : ℝ) * v₀ ^ 8))
private lemma c5aTri2P1_s0_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s0 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri2P1_s0; positivity
private noncomputable def c5aTri2P1_s1 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 3 * (z₃ ^ 5 * ((632 / 9 : ℝ) * w₀ ^ 8 + (16144 / 27 : ℝ) * w₀ ^ 7 * v₀ + (58568 / 27 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + (118256 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (16120 / 3 : ℝ) * w₀ ^ 4 * v₀ ^
  4 + (36752 / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (50264 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (12368 / 27 : ℝ)
  * w₀ * v₀ ^ 7 + (1216 / 27 : ℝ) * v₀ ^ 8)) + z₂ ^ 4 * (z₃ ^ 4 * ((5602 / 81 : ℝ) * w₀ ^ 8 +
  (49340 / 81 : ℝ) * w₀ ^ 7 * v₀ + (20662 / 9 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (391808 / 81 : ℝ) * w₀ ^
  5 * v₀ ^ 3 + (18682 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (405548 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 +
  (198154 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (53464 / 81 : ℝ) * w₀ * v₀ ^ 7 + (6032 / 81 : ℝ) * v₀ ^
  8))
private lemma c5aTri2P1_s1_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s1 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri2P1_s1; positivity
private noncomputable def c5aTri2P1_s2 (z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 5 * (z₃ ^ 3 * ((10568 / 243 : ℝ) * w₀ ^ 8 + (97136 / 243 : ℝ) * w₀ ^ 7 * v₀ + (42520 /
  27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (844160 / 243 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (126712 / 27 : ℝ) * w₀ ^ 4
  * v₀ ^ 4 + (965680 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (166648 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (144352 / 243 : ℝ) * w₀ * v₀ ^ 7 + (17728 / 243 : ℝ) * v₀ ^ 8)) + z₂ ^ 6 * (z₃ ^ 2 * ((13636
  / 729 : ℝ) * w₀ ^ 8 + (133592 / 729 : ℝ) * w₀ ^ 7 * v₀ + (186412 / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2
  + (1307480 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1869196 / 729 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (558200 /
  243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (918508 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (281960 / 729 : ℝ) * w₀ *
  v₀ ^ 7 + (12352 / 243 : ℝ) * v₀ ^ 8))
private lemma c5aTri2P1_s2_nn {z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s2 z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri2P1_s2; positivity
private noncomputable def c5aTri2P1_s3 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₂ ^ 7 * (z₃ * ((4232 / 729 : ℝ) * w₀ ^ 8 + (43408 / 729 : ℝ) * w₀ ^ 7 * v₀ + (62936 / 243 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + (455824 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (669464 / 729 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (204496 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (342872 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (106864 / 729 : ℝ) * w₀ * v₀ ^ 7 + (4736 / 243 : ℝ) * v₀ ^ 8)) + z₂ ^ 8 * ((475 / 729 : ℝ) *
  w₀ ^ 8 + (4970 / 729 : ℝ) * w₀ ^ 7 * v₀ + (7231 / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (51788 / 729 :
  ℝ) * w₀ ^ 5 * v₀ ^ 3 + (74101 / 729 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (7226 / 81 : ℝ) * w₀ ^ 3 * v₀ ^
  5 + (34051 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (9632 / 729 : ℝ) * w₀ * v₀ ^ 7 + (368 / 243 : ℝ) *
  v₀ ^ 8) + z₁ * (z₃ ^ 7 * (20 * w₀ ^ 8 + 168 * w₀ ^ 7 * v₀ + 588 * w₀ ^ 6 * v₀ ^ 2 + 1120 * w₀
  ^ 5 * v₀ ^ 3 + 1260 * w₀ ^ 4 * v₀ ^ 4 + 840 * w₀ ^ 3 * v₀ ^ 5 + 308 * w₀ ^ 2 * v₀ ^ 6 + 48 *
  w₀ * v₀ ^ 7))
private lemma c5aTri2P1_s3_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s3 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s3; positivity
private noncomputable def c5aTri2P1_s4 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ * (z₃ ^ 6 * ((308 / 3 : ℝ) * w₀ ^ 8 + (2552 / 3 : ℝ) * w₀ ^ 7 * v₀ + 2968 * w₀ ^ 6 *
  v₀ ^ 2 + (17068 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (19540 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 4496 * w₀ ^
  3 * v₀ ^ 5 + (5312 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (1004 / 3 : ℝ) * w₀ * v₀ ^ 7 + 16 * v₀ ^ 8)))
  + z₁ * (z₂ ^ 2 * (z₃ ^ 5 * (228 * w₀ ^ 8 + (5776 / 3 : ℝ) * w₀ ^ 7 * v₀ + (20732 / 3 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + (41312 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + 16620 * w₀ ^ 4 * v₀ ^ 4 + 12368 * w₀ ^
  3 * v₀ ^ 5 + (16436 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (3872 / 3 : ℝ) * w₀ * v₀ ^ 7 + (352 / 3 : ℝ)
  * v₀ ^ 8)))
private lemma c5aTri2P1_s4_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s4 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s4; positivity
private noncomputable def c5aTri2P1_s5 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ ^ 3 * (z₃ ^ 4 * ((7972 / 27 : ℝ) * w₀ ^ 8 + (69520 / 27 : ℝ) * w₀ ^ 7 * v₀ + (259168
  / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (179876 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (76196 / 3 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (543368 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (260984 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (68924 /
  27 : ℝ) * w₀ * v₀ ^ 7 + (7552 / 27 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 4 * (z₃ ^ 3 * ((18812 / 81 :
  ℝ) * w₀ ^ 8 + (56920 / 27 : ℝ) * w₀ ^ 7 * v₀ + (24604 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (482336 /
  27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (214436 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1612648 / 81 : ℝ) * w₀ ^ 3
  * v₀ ^ 5 + (823084 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (77968 / 27 : ℝ) * w₀ * v₀ ^ 7 + (28192 / 81
  : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P1_s5_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s5 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s5; positivity
private noncomputable def c5aTri2P1_s6 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ ^ 5 * (z₃ ^ 2 * ((9460 / 81 : ℝ) * w₀ ^ 8 + (10120 / 9 : ℝ) * w₀ ^ 7 * v₀ + (125096
  / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (288260 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (1219700 / 81 : ℝ) * w₀ ^
  4 * v₀ ^ 4 + (1078720 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (584240 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (177068 / 81 : ℝ) * w₀ * v₀ ^ 7 + (22960 / 81 : ℝ) * v₀ ^ 8))) + z₁ * (z₂ ^ 6 * (z₃ * ((29036
  / 729 : ℝ) * w₀ ^ 8 + (294688 / 729 : ℝ) * w₀ ^ 7 * v₀ + (423620 / 243 : ℝ) * w₀ ^ 6 * v₀ ^ 2
  + (3046816 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (4449284 / 729 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1352704 /
  243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (2259332 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (702016 / 729 : ℝ) * w₀
  * v₀ ^ 7 + (31040 / 243 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P1_s6_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s6 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s6; positivity
private noncomputable def c5aTri2P1_s7 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ * (z₂ ^ 7 * ((3908 / 729 : ℝ) * w₀ ^ 8 + (40672 / 729 : ℝ) * w₀ ^ 7 * v₀ + (59120 / 243 :
  ℝ) * w₀ ^ 6 * v₀ ^ 2 + (424684 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (611972 / 729 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (181192 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (290024 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (84508
  / 729 : ℝ) * w₀ * v₀ ^ 7 + (3392 / 243 : ℝ) * v₀ ^ 8)) + z₁ ^ 2 * (z₃ ^ 6 * (56 * w₀ ^ 8 +
  466 * w₀ ^ 7 * v₀ + 1628 * w₀ ^ 6 * v₀ ^ 2 + 3118 * w₀ ^ 5 * v₀ ^ 3 + 3560 * w₀ ^ 4 * v₀ ^ 4
  + 2446 * w₀ ^ 3 * v₀ ^ 5 + 956 * w₀ ^ 2 * v₀ ^ 6 + 178 * w₀ * v₀ ^ 7 + 8 * v₀ ^ 8)) + z₁ ^ 2
  * (z₂ * (z₃ ^ 5 * (248 * w₀ ^ 8 + (6248 / 3 : ℝ) * w₀ ^ 7 * v₀ + (22256 / 3 : ℝ) * w₀ ^ 6 *
  v₀ ^ 2 + (43936 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + 17480 * w₀ ^ 4 * v₀ ^ 4 + (38504 / 3 : ℝ) * w₀ ^
  3 * v₀ ^ 5 + (16768 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (3856 / 3 : ℝ) * w₀ * v₀ ^ 7 + 112 * v₀ ^
  8)))
private lemma c5aTri2P1_s7_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s7 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s7; positivity
private noncomputable def c5aTri2P1_s8 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 2 * (z₃ ^ 4 * ((1424 / 3 : ℝ) * w₀ ^ 8 + (36914 / 9 : ℝ) * w₀ ^ 7 * v₀ + 15140
  * w₀ ^ 6 * v₀ ^ 2 + (280822 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (353156 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (92282 / 3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (131500 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (11438 / 3 : ℝ) * w₀
  * v₀ ^ 7 + 412 * v₀ ^ 8))) + z₁ ^ 2 * (z₂ ^ 3 * (z₃ ^ 3 * ((13328 / 27 : ℝ) * w₀ ^ 8 +
  (119552 / 27 : ℝ) * w₀ ^ 7 * v₀ + (459680 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (990032 / 27 : ℝ) *
  w₀ ^ 5 * v₀ ^ 3 + (1306208 / 27 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1080160 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5
  + (60640 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (51184 / 9 : ℝ) * w₀ * v₀ ^ 7 + (18320 / 27 : ℝ) * v₀ ^
  8)))
private lemma c5aTri2P1_s8_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s8 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s8; positivity
private noncomputable def c5aTri2P1_s9 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 4 * (z₃ ^ 2 * ((24344 / 81 : ℝ) * w₀ ^ 8 + (230582 / 81 : ℝ) * w₀ ^ 7 * v₀ +
  (936116 / 81 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (2128474 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (2966032 / 81 :
  ℝ) * w₀ ^ 4 * v₀ ^ 4 + (2594602 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1391204 / 81 : ℝ) * w₀ ^ 2 *
  v₀ ^ 6 + (417734 / 81 : ℝ) * w₀ * v₀ ^ 7 + (53696 / 81 : ℝ) * v₀ ^ 8))) + z₁ ^ 2 * (z₂ ^ 5 *
  (z₃ * ((9304 / 81 : ℝ) * w₀ ^ 8 + (93512 / 81 : ℝ) * w₀ ^ 7 * v₀ + (400240 / 81 : ℝ) * w₀ ^ 6
  * v₀ ^ 2 + (318032 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (462536 / 27 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (140264 / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (702080 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (218272 / 81 : ℝ)
  * w₀ * v₀ ^ 7 + (29024 / 81 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P1_s9_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s9 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P1_s9; positivity
private noncomputable def c5aTri2P1_s10 (z₁ z₂ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 2 * (z₂ ^ 6 * ((13312 / 729 : ℝ) * w₀ ^ 8 + (138758 / 729 : ℝ) * w₀ ^ 7 * v₀ + (202564 /
  243 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (1465538 / 729 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (2134084 / 729 : ℝ) * w₀
  ^ 4 * v₀ ^ 4 + (641246 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1047892 / 729 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (314558 / 729 : ℝ) * w₀ * v₀ ^ 7 + (13204 / 243 : ℝ) * v₀ ^ 8))
private lemma c5aTri2P1_s10_nn {z₁ z₂ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P1_s10 z₁ z₂ v₀ w₀ := by intro h0 h1 h2 h3; unfold c5aTri2P1_s10; positivity
private noncomputable def c5aTri2P1 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  c5aTri2P1_s0 z₂ z₃ v₀ w₀ + c5aTri2P1_s1 z₂ z₃ v₀ w₀ + c5aTri2P1_s2 z₂ z₃ v₀ w₀ +
  c5aTri2P1_s3 z₁ z₂ z₃ v₀ w₀ + c5aTri2P1_s4 z₁ z₂ z₃ v₀ w₀ + c5aTri2P1_s5 z₁ z₂ z₃ v₀ w₀ +
  c5aTri2P1_s6 z₁ z₂ z₃ v₀ w₀ + c5aTri2P1_s7 z₁ z₂ z₃ v₀ w₀ + c5aTri2P1_s8 z₁ z₂ z₃ v₀ w₀ +
  c5aTri2P1_s9 z₁ z₂ z₃ v₀ w₀ + c5aTri2P1_s10 z₁ z₂ v₀ w₀

private lemma c5aTri2P1_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₃ : 0 ≤ z₃)
    (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) : 0 ≤ c5aTri2P1 z₁ z₂ z₃ v₀ w₀ := by
  unfold c5aTri2P1; ring_nf
  have h0 := c5aTri2P1_s0_nn hz₂ hz₃ hv₀ hw₀; have h1 := c5aTri2P1_s1_nn hz₂ hz₃ hv₀ hw₀
  have h2 := c5aTri2P1_s2_nn hz₂ hz₃ hv₀ hw₀; have h3 := c5aTri2P1_s3_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h4 := c5aTri2P1_s4_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h5 := c5aTri2P1_s5_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h6 := c5aTri2P1_s6_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h7 := c5aTri2P1_s7_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h8 := c5aTri2P1_s8_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h9 := c5aTri2P1_s9_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h10 := c5aTri2P1_s10_nn hz₁ hz₂ hv₀ hw₀
  linarith


private noncomputable def c5aTri2P2_s0 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₃ ^ 5 * (90 * w₀ ^ 8 + 754 * w₀ ^ 7 * v₀ + 2674 * w₀ ^ 6 * v₀ ^ 2 + 5250 * w₀ ^ 5
  * v₀ ^ 3 + 6230 * w₀ ^ 4 * v₀ ^ 4 + 4550 * w₀ ^ 3 * v₀ ^ 5 + 1974 * w₀ ^ 2 * v₀ ^ 6 + 454 *
  w₀ * v₀ ^ 7 + 40 * v₀ ^ 8)) + z₁ ^ 3 * (z₂ * (z₃ ^ 4 * ((1022 / 3 : ℝ) * w₀ ^ 8 + (8762 / 3 :
  ℝ) * w₀ ^ 7 * v₀ + (32074 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (65570 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 +
  27290 * w₀ ^ 4 * v₀ ^ 4 + 21274 * w₀ ^ 3 * v₀ ^ 5 + 10074 * w₀ ^ 2 * v₀ ^ 6 + (7894 / 3 : ℝ)
  * w₀ * v₀ ^ 7 + (860 / 3 : ℝ) * v₀ ^ 8))) + z₁ ^ 3 * (z₂ ^ 2 * (z₃ ^ 3 * ((4724 / 9 : ℝ) * w₀
  ^ 8 + (41908 / 9 : ℝ) * w₀ ^ 7 * v₀ + 17716 * w₀ ^ 6 * v₀ ^ 2 + (113380 / 3 : ℝ) * w₀ ^ 5 *
  v₀ ^ 3 + (445124 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (365740 / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (184012 /
  9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (51700 / 9 : ℝ) * w₀ * v₀ ^ 7 + (6184 / 9 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P2_s0_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s0 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s0; positivity
private noncomputable def c5aTri2P2_s1 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₂ ^ 3 * (z₃ ^ 2 * ((11116 / 27 : ℝ) * w₀ ^ 8 + (103636 / 27 : ℝ) * w₀ ^ 7 * v₀ +
  (414820 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (931612 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + 47580 * w₀ ^ 4 *
  v₀ ^ 4 + (1114156 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (197812 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (177380
  / 27 : ℝ) * w₀ * v₀ ^ 7 + (2528 / 3 : ℝ) * v₀ ^ 8))) + z₁ ^ 3 * (z₂ ^ 4 * (z₃ * ((14738 / 81
  : ℝ) * w₀ ^ 8 + (48862 / 27 : ℝ) * w₀ ^ 7 * v₀ + (622522 / 81 : ℝ) * w₀ ^ 6 * v₀ ^ 2 +
  (1475986 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (2139878 / 81 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (1944910 / 81 :
  ℝ) * w₀ ^ 3 * v₀ ^ 5 + (1083134 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (338054 / 81 : ℝ) * w₀ * v₀ ^ 7
  + (15088 / 27 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P2_s1_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s1 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s1; positivity
private noncomputable def c5aTri2P2_s2 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 3 * (z₂ ^ 5 * ((8246 / 243 : ℝ) * w₀ ^ 8 + (86450 / 243 : ℝ) * w₀ ^ 7 * v₀ + (127174 /
  81 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (929282 / 243 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (456874 / 81 : ℝ) * w₀ ^ 4
  * v₀ ^ 4 + (1256134 / 243 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (233074 / 81 : ℝ) * w₀ ^ 2 * v₀ ^ 6 +
  (216070 / 243 : ℝ) * w₀ * v₀ ^ 7 + (28324 / 243 : ℝ) * v₀ ^ 8)) + z₁ ^ 4 * (z₃ ^ 4 * (92 * w₀
  ^ 8 + 784 * w₀ ^ 7 * v₀ + 2851 * w₀ ^ 6 * v₀ ^ 2 + 5794 * w₀ ^ 5 * v₀ ^ 3 + 7205 * w₀ ^ 4 *
  v₀ ^ 4 + 5612 * w₀ ^ 3 * v₀ ^ 5 + 2669 * w₀ ^ 2 * v₀ ^ 6 + 706 * w₀ * v₀ ^ 7 + 79 * v₀ ^ 8))
  + z₁ ^ 4 * (z₂ * (z₃ ^ 3 * (280 * w₀ ^ 8 + (7376 / 3 : ℝ) * w₀ ^ 7 * v₀ + (27796 / 3 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + 19608 * w₀ ^ 5 * v₀ ^ 3 + (76540 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (62720 / 3 :
  ℝ) * w₀ ^ 3 * v₀ ^ 5 + 10532 * w₀ ^ 2 * v₀ ^ 6 + (8936 / 3 : ℝ) * w₀ * v₀ ^ 7 + (1084 / 3 :
  ℝ) * v₀ ^ 8)))
private lemma c5aTri2P2_s2_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s2 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s2; positivity
private noncomputable def c5aTri2P2_s3 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 4 * (z₂ ^ 2 * (z₃ ^ 2 * ((2864 / 9 : ℝ) * w₀ ^ 8 + 2920 * w₀ ^ 7 * v₀ + (34570 / 3 : ℝ)
  * w₀ ^ 6 * v₀ ^ 2 + (230140 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (104782 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (90256 / 3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (143666 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (14308 / 3 : ℝ) * w₀
  * v₀ ^ 7 + 614 * v₀ ^ 8))) + z₁ ^ 4 * (z₂ ^ 3 * (z₃ * ((1544 / 9 : ℝ) * w₀ ^ 8 + (45472 / 27
  : ℝ) * w₀ ^ 7 * v₀ + (191228 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (450376 / 27 : ℝ) * w₀ ^ 5 * v₀ ^
  3 + (216844 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (590800 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (329764 / 27 :
  ℝ) * w₀ ^ 2 * v₀ ^ 6 + (103496 / 27 : ℝ) * w₀ * v₀ ^ 7 + (13988 / 27 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P2_s3_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s3 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s3; positivity
private noncomputable def c5aTri2P2_s4 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 4 * (z₂ ^ 4 * ((3028 / 81 : ℝ) * w₀ ^ 8 + (32024 / 81 : ℝ) * w₀ ^ 7 * v₀ + (142751 / 81
  : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (351826 / 81 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (526321 / 81 : ℝ) * w₀ ^ 4 *
  v₀ ^ 4 + (490772 / 81 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (93035 / 27 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (88610 /
  81 : ℝ) * w₀ * v₀ ^ 7 + (4009 / 27 : ℝ) * v₀ ^ 8)) + z₁ ^ 5 * (z₃ ^ 3 * (60 * w₀ ^ 8 + 522 *
  w₀ ^ 7 * v₀ + 1950 * w₀ ^ 6 * v₀ ^ 2 + 4098 * w₀ ^ 5 * v₀ ^ 3 + 5310 * w₀ ^ 4 * v₀ ^ 4 + 4350
  * w₀ ^ 3 * v₀ ^ 5 + 2202 * w₀ ^ 2 * v₀ ^ 6 + 630 * w₀ * v₀ ^ 7 + 78 * v₀ ^ 8)) + z₁ ^ 5 * (z₂
  * (z₃ ^ 2 * (132 * w₀ ^ 8 + (3574 / 3 : ℝ) * w₀ ^ 7 * v₀ + (13894 / 3 : ℝ) * w₀ ^ 6 * v₀ ^ 2
  + (30442 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (41170 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 11742 * w₀ ^ 3 * v₀
  ^ 5 + (18634 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + 1858 * w₀ * v₀ ^ 7 + (722 / 3 : ℝ) * v₀ ^ 8)))
private lemma c5aTri2P2_s4_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s4 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s4; positivity
private noncomputable def c5aTri2P2_s5 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 5 * (z₂ ^ 2 * (z₃ * ((868 / 9 : ℝ) * w₀ ^ 8 + (8366 / 9 : ℝ) * w₀ ^ 7 * v₀ + (11558 / 3
  : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (26930 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (115874 / 9 : ℝ) * w₀ ^ 4 * v₀ ^
  4 + (34958 / 3 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (58550 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + 2050 * w₀ * v₀ ^
  7 + (838 / 3 : ℝ) * v₀ ^ 8))) + z₁ ^ 5 * (z₂ ^ 3 * ((220 / 9 : ℝ) * w₀ ^ 8 + (7058 / 27 : ℝ)
  * w₀ ^ 7 * v₀ + (31834 / 27 : ℝ) * w₀ ^ 6 * v₀ ^ 2 + (79486 / 27 : ℝ) * w₀ ^ 5 * v₀ ^ 3 +
  (120686 / 27 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (114494 / 27 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + (66454 / 27 : ℝ)
  * w₀ ^ 2 * v₀ ^ 6 + (2402 / 3 : ℝ) * w₀ * v₀ ^ 7 + (3022 / 27 : ℝ) * v₀ ^ 8)) + z₁ ^ 6 * (z₃
  ^ 2 * (23 * w₀ ^ 8 + 204 * w₀ ^ 7 * v₀ + 780 * w₀ ^ 6 * v₀ ^ 2 + 1684 * w₀ ^ 5 * v₀ ^ 3 +
  2250 * w₀ ^ 4 * v₀ ^ 4 + 1908 * w₀ ^ 3 * v₀ ^ 5 + 1004 * w₀ ^ 2 * v₀ ^ 6 + 300 * w₀ * v₀ ^ 7
  + 39 * v₀ ^ 8))
private lemma c5aTri2P2_s5_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s5 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s5; positivity
private noncomputable def c5aTri2P2_s6 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 6 * (z₂ * (z₃ * (30 * w₀ ^ 8 + (844 / 3 : ℝ) * w₀ ^ 7 * v₀ + (3416 / 3 : ℝ) * w₀ ^ 6 *
  v₀ ^ 2 + (7804 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (11020 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + (9860 / 3 :
  ℝ) * w₀ ^ 3 * v₀ ^ 5 + (5464 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + 572 * w₀ * v₀ ^ 7 + 78 * v₀ ^ 8)))
  + z₁ ^ 6 * (z₂ ^ 2 * ((79 / 9 : ℝ) * w₀ ^ 8 + (856 / 9 : ℝ) * w₀ ^ 7 * v₀ + (1304 / 3 : ℝ) *
  w₀ ^ 6 * v₀ ^ 2 + (9904 / 9 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (15266 / 9 : ℝ) * w₀ ^ 4 * v₀ ^ 4 +
  (14728 / 9 : ℝ) * w₀ ^ 3 * v₀ ^ 5 + 968 * w₀ ^ 2 * v₀ ^ 6 + (2896 / 9 : ℝ) * w₀ * v₀ ^ 7 +
  (415 / 9 : ℝ) * v₀ ^ 8))
private lemma c5aTri2P2_s6_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s6 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s6; positivity
private noncomputable def c5aTri2P2_s7 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  z₁ ^ 7 * (z₃ * (4 * w₀ ^ 8 + 36 * w₀ ^ 7 * v₀ + 140 * w₀ ^ 6 * v₀ ^ 2 + 308 * w₀ ^ 5 * v₀ ^ 3
  + 420 * w₀ ^ 4 * v₀ ^ 4 + 364 * w₀ ^ 3 * v₀ ^ 5 + 196 * w₀ ^ 2 * v₀ ^ 6 + 60 * w₀ * v₀ ^ 7 +
  8 * v₀ ^ 8) + z₂ * ((4 / 3 : ℝ) * w₀ ^ 8 + (44 / 3 : ℝ) * w₀ ^ 7 * v₀ + 68 * w₀ ^ 6 * v₀ ^ 2
  + (524 / 3 : ℝ) * w₀ ^ 5 * v₀ ^ 3 + (820 / 3 : ℝ) * w₀ ^ 4 * v₀ ^ 4 + 268 * w₀ ^ 3 * v₀ ^ 5 +
  (484 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 6 + (164 / 3 : ℝ) * w₀ * v₀ ^ 7 + 8 * v₀ ^ 8))
private lemma c5aTri2P2_s7_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} : 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c5aTri2P2_s7 z₁ z₂ z₃ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c5aTri2P2_s7; positivity
private noncomputable def c5aTri2P2 (z₁ z₂ z₃ v₀ w₀ : ℝ) : ℝ :=
  c5aTri2P2_s0 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2_s1 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2_s2 z₁ z₂ z₃ v₀ w₀ +
  c5aTri2P2_s3 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2_s4 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2_s5 z₁ z₂ z₃ v₀ w₀ +
  c5aTri2P2_s6 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2_s7 z₁ z₂ z₃ v₀ w₀

private lemma c5aTri2P2_nn {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₃ : 0 ≤ z₃)
    (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) : 0 ≤ c5aTri2P2 z₁ z₂ z₃ v₀ w₀ := by
  unfold c5aTri2P2; ring_nf
  have h0 := c5aTri2P2_s0_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h1 := c5aTri2P2_s1_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h2 := c5aTri2P2_s2_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h3 := c5aTri2P2_s3_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h4 := c5aTri2P2_s4_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h5 := c5aTri2P2_s5_nn hz₁ hz₂ hz₃ hv₀ hw₀
  have h6 := c5aTri2P2_s6_nn hz₁ hz₂ hz₃ hv₀ hw₀; have h7 := c5aTri2P2_s7_nn hz₁ hz₂ hz₃ hv₀ hw₀
  linarith


private lemma c5aTri2_disc_parts {z₁ z₂ z₃ v₀ w₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hz₃ : 0 ≤ z₃) (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) :
    0 ≤ c5aTri2P1 z₁ z₂ z₃ v₀ w₀ ∧ 0 ≤ c5aTri2P2 z₁ z₂ z₃ v₀ w₀ := by
  exact ⟨c5aTri2P1_nn hz₁ hz₂ hz₃ hv₀ hw₀, c5aTri2P2_nn hz₁ hz₂ hz₃ hv₀ hw₀⟩

private lemma c5aTri2_disc_id (z₁ z₂ z₃ v₀ w₀ : ℝ) :
    let Z := z₁ + z₂ + z₃
    let U := (v₀ + w₀) * Z
    let T := (2 * v₀ + w₀) * Z
    let ONE := (3 * v₀ + 2 * w₀) * Z
    let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₂ + z₃)
    let C := (v₀ + w₀) * (z₁ + (1 / 3 : ℝ) * z₂ + z₃)
    let S := ONE - A - C
    let α := (T - S) * U ^ 3 + S * U * (U - A) * (U - C)
    let γ := T * (U ^ 3 - S * A * C)
    let β := (2 * T - S) * (2 * U ^ 3 - S * A * C) + S * (2 * U - S) * (U - A) * (U - C) -
      T * U ^ 3 - α - γ
    4 * α * γ - β ^ 2 = c5aTri2P1 z₁ z₂ z₃ v₀ w₀ + c5aTri2P2 z₁ z₂ z₃ v₀ w₀ := by
  intro Z U T ONE A C S α γ β
  dsimp only [α, β, γ, S, A, C, U, T, ONE, Z]
  unfold c5aTri2P1 c5aTri2P1_s0 c5aTri2P1_s1 c5aTri2P1_s2 c5aTri2P1_s3 c5aTri2P1_s4
  unfold c5aTri2P1_s5 c5aTri2P1_s6 c5aTri2P1_s7 c5aTri2P1_s8 c5aTri2P1_s9 c5aTri2P1_s10
  unfold c5aTri2P2 c5aTri2P2_s0 c5aTri2P2_s1 c5aTri2P2_s2 c5aTri2P2_s3 c5aTri2P2_s4
  unfold c5aTri2P2_s5 c5aTri2P2_s6 c5aTri2P2_s7; ring

private lemma c5a_sum_tri2_nonneg {t a c b d : ℝ} (ht_half : 1 / 2 ≤ t) (ht_23 : t ≤ 2 / 3)
    (hac : a ≤ c) (hcu : c ≤ 1 - t) (h2ac : 1 - t ≤ 2 * a + c)
    (hbd : b + d = 1 - a - c) : 0 ≤ c5aForm t a c b d := by
  let u := 1 - t; let S := 1 - a - c
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  let v₀ := 2 * t - 1; let w₀ := 2 - 3 * t
  let z₁ := (c - a) / u; let z₂ := (3 / 2 : ℝ) * (u - c) / u
  let z₃ := ((2 * a + c - u) / 2) / u
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; linarith
  have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith
  have hz₁ : 0 ≤ z₁ := div_nonneg (by linarith) hu_pos.le
  have hz₂ : 0 ≤ z₂ := div_nonneg (by dsimp only [u]; linarith) hu_pos.le
  have hz₃ : 0 ≤ z₃ := div_nonneg (by dsimp only [u]; linarith) hu_pos.le
  have hz_sum : z₁ + z₂ + z₃ = 1 := by dsimp only [z₁, z₂, z₃]; have := hu_pos.ne'; field_simp; ring
  have hu_vw : (v₀ + w₀) * (z₁ + z₂ + z₃) = u := by rw [hz_sum]; dsimp only [v₀, w₀, u]; ring
  have ht_vw : (2 * v₀ + w₀) * (z₁ + z₂ + z₃) = t := by rw [hz_sum]; dsimp only [v₀, w₀]; ring
  have hone_vw : (3 * v₀ + 2 * w₀) * (z₁ + z₂ + z₃) = 1 := by rw [hz_sum]; dsimp only [v₀, w₀]; ring
  have ha_vw : (v₀ + w₀) * ((1 / 3 : ℝ) * z₂ + z₃) = a := by
    have hvw : v₀ + w₀ = u := by dsimp only [v₀, w₀, u]; ring
    rw [hvw]; dsimp only [z₂, z₃]; have := hu_pos.ne'; field_simp; ring
  have hc_vw : (v₀ + w₀) * (z₁ + (1 / 3 : ℝ) * z₂ + z₃) = c := by
    have hvw : v₀ + w₀ = u := by dsimp only [v₀, w₀, u]; ring
    rw [hvw]; dsimp only [z₁, z₂, z₃]; have := hu_pos.ne'; field_simp; ring
  let α := (t - S) * u ^ 3 + S * u * (u - a) * (u - c)
  let γ := t * (u ^ 3 - S * a * c)
  let β := (2 * t - S) * (2 * u ^ 3 - S * a * c) + S * (2 * u - S) * (u - a) * (u - c) -
      t * u ^ 3 - α - γ
  have hα : 0 ≤ α := by
    let g_α_0 : ℝ := z₃ ^ 4 * (w₀ ^ 4 + 4 * w₀ ^ 3 * v₀ + 6 * w₀ ^ 2 * v₀ ^ 2 + 4 * w₀ * v₀ ^ 3
    + v₀ ^ 4) + z₂ * (z₃ ^ 3 * ((8 / 3 : ℝ) * w₀ ^ 4 + (32 / 3 : ℝ) * w₀ ^ 3 * v₀ + 16 * w₀ ^ 2
    * v₀ ^ 2 + (32 / 3 : ℝ) * w₀ * v₀ ^ 3 + (8 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃ ^ 2 * (2 * w₀
    ^ 4 + (76 / 9 : ℝ) * w₀ ^ 3 * v₀ + (40 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (28 / 3 : ℝ) * w₀ * v₀
    ^ 3 + (22 / 9 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * (z₃ * ((16 / 27 : ℝ) * w₀ ^ 4 + (88 / 27 : ℝ) * w₀
    ^ 3 * v₀ + (56 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (136 / 27 : ℝ) * w₀ * v₀ ^ 3 + (40 / 27 : ℝ) *
    v₀ ^ 4)) + z₂ ^ 4 * ((7 / 27 : ℝ) * w₀ ^ 4 + (40 / 27 : ℝ) * w₀ ^ 3 * v₀ + (26 / 9 : ℝ) *
    w₀ ^ 2 * v₀ ^ 2 + (64 / 27 : ℝ) * w₀ * v₀ ^ 3 + (19 / 27 : ℝ) * v₀ ^ 4)
    have hg_α_0 : 0 ≤ g_α_0 := by dsimp only [g_α_0]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_α_1 : ℝ := z₁ * (z₃ ^ 3 * (3 * w₀ ^ 4 + 12 * w₀ ^ 3 * v₀ + 18 * w₀ ^ 2 * v₀ ^ 2 + 12
    * w₀ * v₀ ^ 3 + 3 * v₀ ^ 4) + z₂ * (z₃ ^ 2 * (5 * w₀ ^ 4 + (62 / 3 : ℝ) * w₀ ^ 3 * v₀ + 32
    * w₀ ^ 2 * v₀ ^ 2 + 22 * w₀ * v₀ ^ 3 + (17 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 * (z₃ * ((7 / 3 :
    ℝ) * w₀ ^ 4 + (104 / 9 : ℝ) * w₀ ^ 3 * v₀ + (62 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + 16 * w₀ * v₀ ^
    3 + (41 / 9 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * ((25 / 27 : ℝ) * w₀ ^ 4 + (142 / 27 : ℝ) * w₀ ^ 3 *
    v₀ + (92 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (226 / 27 : ℝ) * w₀ * v₀ ^ 3 + (67 / 27 : ℝ) * v₀ ^
    4)) + z₁ ^ 2 * (z₃ ^ 2 * (3 * w₀ ^ 4 + 12 * w₀ ^ 3 * v₀ + 18 * w₀ ^ 2 * v₀ ^ 2 + 12 * w₀ *
    v₀ ^ 3 + 3 * v₀ ^ 4) + z₂ * (z₃ * ((8 / 3 : ℝ) * w₀ ^ 4 + 12 * w₀ ^ 3 * v₀ + 20 * w₀ ^ 2 *
    v₀ ^ 2 + (44 / 3 : ℝ) * w₀ * v₀ ^ 3 + 4 * v₀ ^ 4)) + z₂ ^ 2 * (w₀ ^ 4 + (52 / 9 : ℝ) * w₀ ^
    3 * v₀ + (34 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (28 / 3 : ℝ) * w₀ * v₀ ^ 3 + (25 / 9 : ℝ) * v₀ ^
    4))
    have hg_α_1 : 0 ≤ g_α_1 := by dsimp only [g_α_1]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_α_2 : ℝ := z₁ ^ 3 * (z₃ * (w₀ ^ 4 + 4 * w₀ ^ 3 * v₀ + 6 * w₀ ^ 2 * v₀ ^ 2 + 4 * w₀ *
    v₀ ^ 3 + v₀ ^ 4) + z₂ * ((1 / 3 : ℝ) * w₀ ^ 4 + 2 * w₀ ^ 3 * v₀ + 4 * w₀ ^ 2 * v₀ ^ 2 + (10
    / 3 : ℝ) * w₀ * v₀ ^ 3 + v₀ ^ 4))
    have hg_α_2 : 0 ≤ g_α_2 := by dsimp only [g_α_2]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    have hid : α = g_α_0 + g_α_1 + g_α_2 := by
      let Z := z₁ + z₂ + z₃
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₂ + z₃)
      let C := (v₀ + w₀) * (z₁ + (1 / 3 : ℝ) * z₂ + z₃)
      calc α = (T - (ONE - A - C)) * U ^ 3 + (ONE - A - C) * U * (U - A) * (U - C) := by
            dsimp only [Z, U, T, ONE, A, C, α, S]
            rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw]
        _ = _ := by
            dsimp only [g_α_0, g_α_1, g_α_2, Z, U, T, ONE, A, C]
            clear_value z₁ z₂ z₃ v₀ w₀; ring
    linarith
  have hγ : 0 ≤ γ := by
    let g_γ_0 : ℝ := z₃ ^ 4 * (w₀ ^ 4 + 4 * w₀ ^ 3 * v₀ + 5 * w₀ ^ 2 * v₀ ^ 2 + 2 * w₀ * v₀ ^
    3) + z₂ * (z₃ ^ 3 * ((8 / 3 : ℝ) * w₀ ^ 4 + (32 / 3 : ℝ) * w₀ ^ 3 * v₀ + (40 / 3 : ℝ) * w₀
    ^ 2 * v₀ ^ 2 + (16 / 3 : ℝ) * w₀ * v₀ ^ 3)) + z₂ ^ 2 * (z₃ ^ 2 * ((34 / 9 : ℝ) * w₀ ^ 4 +
    (148 / 9 : ℝ) * w₀ ^ 3 * v₀ + (218 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (128 / 9 : ℝ) * w₀ * v₀ ^ 3
    + (8 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * (z₃ * ((80 / 27 : ℝ) * w₀ ^ 4 + (376 / 27 : ℝ) * w₀ ^ 3
    * v₀ + (208 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (440 / 27 : ℝ) * w₀ * v₀ ^ 3 + (112 / 27 : ℝ) * v₀
    ^ 4)) + z₂ ^ 4 * ((23 / 27 : ℝ) * w₀ ^ 4 + (112 / 27 : ℝ) * w₀ ^ 3 * v₀ + (65 / 9 : ℝ) * w₀
    ^ 2 * v₀ ^ 2 + (146 / 27 : ℝ) * w₀ * v₀ ^ 3 + (40 / 27 : ℝ) * v₀ ^ 4)
    have hg_γ_0 : 0 ≤ g_γ_0 := by dsimp only [g_γ_0]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_γ_1 : ℝ := z₁ * (z₃ ^ 3 * (3 * w₀ ^ 4 + 12 * w₀ ^ 3 * v₀ + 15 * w₀ ^ 2 * v₀ ^ 2 + 6 *
    w₀ * v₀ ^ 3) + z₂ * (z₃ ^ 2 * ((23 / 3 : ℝ) * w₀ ^ 4 + (98 / 3 : ℝ) * w₀ ^ 3 * v₀ + (139 /
    3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (76 / 3 : ℝ) * w₀ * v₀ ^ 3 + 4 * v₀ ^ 4)) + z₂ ^ 2 * (z₃ * ((77
    / 9 : ℝ) * w₀ ^ 4 + (356 / 9 : ℝ) * w₀ ^ 3 * v₀ + (577 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (394 /
    9 : ℝ) * w₀ * v₀ ^ 3 + (32 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 3 * ((89 / 27 : ℝ) * w₀ ^ 4 + (430 /
    27 : ℝ) * w₀ ^ 3 * v₀ + (247 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + (548 / 27 : ℝ) * w₀ * v₀ ^ 3 +
    (148 / 27 : ℝ) * v₀ ^ 4))
    have hg_γ_1 : 0 ≤ g_γ_1 := by dsimp only [g_γ_1]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    let g_γ_2 : ℝ := z₁ ^ 2 * (z₃ ^ 2 * (4 * w₀ ^ 4 + 17 * w₀ ^ 3 * v₀ + 24 * w₀ ^ 2 * v₀ ^ 2 +
    13 * w₀ * v₀ ^ 3 + 2 * v₀ ^ 4) + z₂ * (z₃ * ((26 / 3 : ℝ) * w₀ ^ 4 + 40 * w₀ ^ 3 * v₀ +
    (194 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + 44 * w₀ * v₀ ^ 3 + (32 / 3 : ℝ) * v₀ ^ 4)) + z₂ ^ 2 *
    ((46 / 9 : ℝ) * w₀ ^ 4 + (223 / 9 : ℝ) * w₀ ^ 3 * v₀ + (386 / 9 : ℝ) * w₀ ^ 2 * v₀ ^ 2 +
    (287 / 9 : ℝ) * w₀ * v₀ ^ 3 + (26 / 3 : ℝ) * v₀ ^ 4)) + z₁ ^ 3 * (z₃ * (3 * w₀ ^ 4 + 14 *
    w₀ ^ 3 * v₀ + 23 * w₀ ^ 2 * v₀ ^ 2 + 16 * w₀ * v₀ ^ 3 + 4 * v₀ ^ 4) + z₂ * ((11 / 3 : ℝ) *
    w₀ ^ 4 + 18 * w₀ ^ 3 * v₀ + (95 / 3 : ℝ) * w₀ ^ 2 * v₀ ^ 2 + 24 * w₀ * v₀ ^ 3 + (20 / 3 :
    ℝ) * v₀ ^ 4)) + z₁ ^ 4 * (w₀ ^ 4 + 5 * w₀ ^ 3 * v₀ + 9 * w₀ ^ 2 * v₀ ^ 2 + 7 * w₀ * v₀ ^ 3
    + 2 * v₀ ^ 4)
    have hg_γ_2 : 0 ≤ g_γ_2 := by dsimp only [g_γ_2]; clear_value z₁ z₂ z₃ v₀ w₀; positivity
    have hid : γ = g_γ_0 + g_γ_1 + g_γ_2 := by
      let Z := z₁ + z₂ + z₃
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ + w₀) * ((1 / 3 : ℝ) * z₂ + z₃)
      let C := (v₀ + w₀) * (z₁ + (1 / 3 : ℝ) * z₂ + z₃)
      calc γ = T * (U ^ 3 - (ONE - A - C) * A * C) := by
            dsimp only [Z, U, T, ONE, A, C, γ, S]
            rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw]
        _ = _ := by
            dsimp only [g_γ_0, g_γ_1, g_γ_2, Z, U, T, ONE, A, C]
            clear_value z₁ z₂ z₃ v₀ w₀; ring
    linarith
  have hdisc : 0 ≤ 4 * α * γ - β ^ 2 := by
    rcases c5aTri2_disc_parts hz₁ hz₂ hz₃ hv₀ hw₀ with ⟨hp1, hp2⟩
    have hid := c5aTri2_disc_id z₁ z₂ z₃ v₀ w₀
    dsimp only at hid
    rw [hu_vw, ht_vw, hone_vw, ha_vw, hc_vw] at hid
    linarith
  have hq := quad_nonneg_of_disc_nonneg (p := b) (q := d) hα hγ hdisc
  rw [c5aForm_quad_eq hbd]; exact hq

/-- **Curve-5a Bound**: along `w = ![1 - t, 1 - t, 1 - t, t]` (`t ∈ (0, 2 / 3]`) on
`C_{4.5} = {S : (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}}`, `clutterProb C_{4.5} μ w` is bounded
below by `samuelsQSubset μ T` for some proper subset `T`. -/
theorem curve5a_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht0 : 0 < t) (ht_23 : t ≤ 2 / 3)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - t ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
          μ ![1 - t, 1 - t, 1 - t, t] := by
  by_cases ht_half : t ≤ 1 / 2
  · exact curve5a_lo_bound ht0 ht_half hμ0 hμ_le hsum
  · push Not at ht_half
    rcases exists_perm_fix3_sort μ with ⟨σ, hσ3, h01, h12, hC_perm⟩
    let m := μ ∘ σ
    let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
    have hw_perm : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) ∘ σ = ![1 - t, 1 - t, 1 - t, t] := by
      ext i
      rcases (fin4_eq_cases (i)) with rfl | rfl | rfl | rfl
      · have hne : σ 0 ≠ 3 := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
        rcases (fin4_eq_cases (σ 0)) with h | h | h | h <;>
          [simp [h]; simp [h]; simp [h]; contradiction]
      · have hne : σ 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
        rcases (fin4_eq_cases (σ 1)) with h | h | h | h <;>
          [simp [h]; simp [h]; simp [h]; contradiction]
      · have hne : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
        rcases (fin4_eq_cases (σ 2)) with h | h | h | h <;>
          [simp [h]; simp [h]; simp [h]; contradiction]
      · simp [hσ3]
    have hcl_m : clutterProb C m ![1 - t, 1 - t, 1 - t, t] =
        clutterProb C μ ![1 - t, 1 - t, 1 - t, t] := by
      have h := clutterProb_comp_perm C μ ![1 - t, 1 - t, 1 - t, t] σ
      rwa [hC_perm, hw_perm] at h
    refine ⟨({0, 2} : Finset (Fin 4)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
    rw [← samuelsQSubset_comp_perm μ σ {0, 2}, ← hcl_m, clutterProb_c45_eq, samuelsQSubset_def]
    have hc_s : univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} := by decide
    rw [hc_s, prod_pair (by decide), sum_pair (by decide)]
    have hw0 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 1 - t := rfl
    have hw1 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
    have hw2 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
    have hw3 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
    rw [hw0, hw1, hw2, hw3]
    let a := m 0; let b := m 1; let c := m 2; let d := m 3
    have ha0 : 0 ≤ a := hμ0 (σ 0); have hb0 : 0 ≤ b := hμ0 (σ 1)
    have hc0 : 0 ≤ c := hμ0 (σ 2); have hd0 : 0 ≤ d := hμ0 (σ 3)
    have hcu : c ≤ 1 - t := by
      have hne : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases (fin4_eq_cases (σ 2)) with h | h | h | h
      · change μ (σ 2) ≤ 1 - t; rw [h]; exact hμ_le.1
      · change μ (σ 2) ≤ 1 - t; rw [h]; exact hμ_le.2.1
      · change μ (σ 2) ≤ 1 - t; rw [h]; exact hμ_le.2.2.1
      · contradiction
    have hdt : d ≤ t := by change μ (σ 3) ≤ t; rw [hσ3]; exact hμ_le.2.2.2
    have hsum_m : a + b + c + d < 1 := by
      have hs : ∑ i, m i = ∑ i, μ i := Equiv.sum_comp σ μ
      rw [Fin.sum_univ_four] at hs; dsimp only [a, b, c, d]; linarith
    have hu_pos : 0 < 1 - t := by linarith
    have hS_pos : 0 < 1 - a - c := by linarith
    -- Establish `0 ≤ c5aForm t a c b d` by affine push in `d ∈ [0, min t (1 - a - c - b)]`:
    have hd_0 : 0 ≤ c5aForm t a c b 0 := by
      have hfac : c5aForm t a c b 0 =
          t * b * (1 - a - c) * ((1 - t) ^ 3 - a * c * (1 - a - c)) := by
        unfold c5aForm; ring
      have ham := am_gm_three_sub_one ha0 hc0 (by linarith) (by linarith : 1 / 3 ≤ 1 - t)
      rw [hfac]; exact mul_nonneg (mul_nonneg (mul_nonneg ht0.le hb0) hS_pos.le) (by linarith)
    have hd_hi : 0 ≤ c5aForm t a c b (min t (1 - a - c - b)) := by
      rcases min_cases t (1 - a - c - b) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
      · rw [hEq]; exact c5aForm_at_dt ht_half.le ha0 h01 h12 (by linarith)
      · rw [hEq]
        have hbc : b ≤ c := h12
        have ha2c : 1 - t ≤ a + 2 * c := by linarith [hbc, hle]
        by_cases h2 : 2 * a + c ≤ 1 - t
        · exact c5a_sum_tri1_nonneg ht_half.le ht_23 ha0 ha2c h2 (by ring)
        · exact c5a_sum_tri2_nonneg ht_half.le ht_23 (h01.trans h12) hcu (by linarith) (by ring)
    let L₀ := c5aForm t a c b 0
    let L₁ := c5aForm t a c b 1 - L₀
    have hlin : ∀ z, c5aForm t a c b z = L₀ + L₁ * z := fun z ↦ by
      dsimp only [L₀, L₁, c5aForm]; ring
    have hform_nn : 0 ≤ c5aForm t a c b d := by
      rw [hlin d]
      exact affine_nonneg_of_endpoints (b := min t (1 - a - c - b)) hd0
        (le_min hdt (by linarith)) (by rw [← hlin 0]; exact hd_0)
        (by rw [← hlin (min t (1 - a - c - b))]; exact hd_hi)
    have hdenom_pos : 0 < t * (1 - t) ^ 3 * (1 - a - c) ^ 2 := by positivity
    have hrel : ((1 - d / t) * (1 - (a / (1 - t)) * (b / (1 - t)) * (c / (1 - t))) +
          (d / t) * (1 - a / (1 - t)) * (1 - b / (1 - t)) * (1 - c / (1 - t))) -
        (1 - b / (1 - (a + c))) * (1 - d / (1 - (a + c))) =
        c5aForm t a c b d / (t * (1 - t) ^ 3 * (1 - a - c) ^ 2) := by
      have ht_ne : t ≠ 0 := ht0.ne'
      have hu_ne : 1 - t ≠ 0 := hu_pos.ne'
      have hS_ne : 1 - a - c ≠ 0 := hS_pos.ne'
      have hS2 : 1 - (a + c) = 1 - a - c := by ring
      rw [hS2]; unfold c5aForm; field_simp
    have hdiv_nn := div_nonneg hform_nn hdenom_pos.le
    dsimp only [a, b, c, d] at hrel; linarith

end Curve5aMid

end ProbabilityTheory
