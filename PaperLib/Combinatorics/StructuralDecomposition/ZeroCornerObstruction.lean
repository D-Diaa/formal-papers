/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.BinaryMatrixMinor

/-!
# Zero-Corner `3 × 3` Obstruction for Minimal Non-Regular Binary Matrices

This module completes Step 2 of Gerards's (1989) proof of Tutte's excluded-minor theorem for
regular matrices: every minimal non-regular binary matrix `A` is equivalent to an
`(m' + 3) × (n' + 3)` binary matrix `A'` admitting a normalized `ZeroCornerConfig` whose leading
`3 × 3` submatrix is `!![0, 1, 1; 1, 1, 0; 1, 0, 1]` and whose row-0-deleted and column-0-deleted
submatrices are totally unimodular.

## Main results

- `Matrix.not_isMinimalNonTU_zero_corner_of_four_le`: rules out minimal non-TU zero-corner
  obstructions of size `≥ 4` via the Ferrers/chain-matrix argument.
- `Matrix.ZeroCornerConfig`: normalized zero-corner `3 × 3` obstruction structure.
- `Matrix.exists_zero_corner_three_by_three`: Step 2 main theorem.
-/

@[expose] public section

open Set Function Matrix

namespace Matrix

/-! ### 1. Ferrers / Chain-Matrix Obstruction for Size `≥ 4` -/

section FerrersObstruction

/-- A `(k + 1) × (k + 1)` minimal non-TU matrix with `k ≥ 3` and `N 0 0 = 0` cannot have every
nonzero entry of `N[1.., 1..]` bordered by nonzero entries in row `0` and column `0`. -/
theorem not_isMinimalNonTU_zero_corner_of_four_le {k : ℕ} (hk : 3 ≤ k)
    {N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hmin : N.IsMinimalNonTU) (h00 : N 0 0 = 0)
    (hborder : ∀ (i j : Fin k), N i.succ j.succ ≠ 0 → N 0 j.succ ≠ 0 ∧ N i.succ 0 ≠ 0) :
    False := by
  classical
  have hmin_props : ∀ (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ), M.IsMinimalNonTU →
      |M.det| = 2 ∧ |(M.submatrix Fin.succ Fin.succ).det| = 1 := by
    clear hmin h00 hborder
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    intro M hM
    refine ⟨(hM.abs_det_eq_two_and_minors).1, ?_⟩
    have h := (hM.abs_det_eq_two_and_minors).2 0 0
    have hsub : M.submatrix (0 : Fin (k' + 2)).succAbove (0 : Fin (k' + 2)).succAbove =
        M.submatrix Fin.succ Fin.succ := by
      ext i j; simp
    rwa [hsub] at h
  have hDdet : |(N.submatrix Fin.succ Fin.succ).det| = 1 := (hmin_props N hmin).2
  have hrow_ne : ∀ i : Fin k, ∃ j : Fin k, N i.succ j.succ ≠ 0 := by
    intro i; by_contra h; push Not at h
    have h0 : (N.submatrix Fin.succ Fin.succ).det = 0 :=
      det_eq_zero_of_row_eq_zero i (fun j ↦ h j)
    rw [h0] at hDdet; norm_num at hDdet
  have hcol_ne : ∀ j : Fin k, ∃ i : Fin k, N i.succ j.succ ≠ 0 := by
    intro j; by_contra h; push Not at h
    have h0 : (N.submatrix Fin.succ Fin.succ).det = 0 :=
      det_eq_zero_of_column_eq_zero j (fun i ↦ h i)
    rw [h0] at hDdet; norm_num at hDdet
  have hrow0_ne : ∀ j : Fin k, N 0 j.succ ≠ 0 := fun j ↦
    let ⟨i, hi⟩ := hcol_ne j; (hborder i j hi).1
  have hcol0_ne : ∀ i : Fin k, N i.succ 0 ≠ 0 := fun i ↦
    let ⟨j, hj⟩ := hrow_ne i; (hborder i j hj).2
  have hSignN : N.IsSignMatrix := hmin.1
  let r : Fin (k + 1) → SignType :=
    Fin.cases 1 (fun i ↦ if N i.succ 0 = 1 then 1 else -1)
  let c : Fin (k + 1) → SignType :=
    Fin.cases 1 (fun j ↦ if N 0 j.succ = 1 then 1 else -1)
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [r]
    | succ i' => dsimp only [r]; simp only [Fin.cases_succ]; split_ifs <;> decide
  have hc_ne : ∀ j, c j ≠ 0 := fun j ↦ by
    cases j using Fin.cases with
    | zero => simp [c]
    | succ j' => dsimp only [c]; simp only [Fin.cases_succ]; split_ifs <;> decide
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    of fun i j ↦ (r i : ℤ) * N i j * (c j : ℤ)
  have hMmin : M.IsMinimalNonTU := hmin.mul_row_col_sign r c hr_ne hc_ne
  have hM00 : M 0 0 = 0 := by simp [M, h00]
  have hM0j : ∀ j : Fin k, M 0 j.succ = 1 := fun j ↦ by
    have hsq := hSignN.sq_eq_one_of_ne_zero (hrow0_ne j)
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [M, r, c, h]
  have hMi0 : ∀ i : Fin k, M i.succ 0 = 1 := fun i ↦ by
    have hsq := hSignN.sq_eq_one_of_ne_zero (hcol0_ne i)
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [M, r, c, h]
  let D : Matrix (Fin k) (Fin k) ℤ := M.submatrix Fin.succ Fin.succ
  have hD_det : |D.det| = 1 := (hmin_props M hMmin).2
  have hM_det : |M.det| = 2 := (hmin_props M hMmin).1
  have hD_sign : ∀ i j : Fin k, D i j = 0 ∨ D i j = 1 ∨ D i j = -1 := fun i j ↦
    (mem_signRange_iff _).mp (hMmin.1 i.succ j.succ)
  have hD_row_ne : ∀ i : Fin k, ∃ j : Fin k, D i j ≠ 0 := by
    intro i; by_contra h; push Not at h
    have h0 : D.det = 0 := det_eq_zero_of_row_eq_zero i h
    rw [h0] at hD_det; simp at hD_det
  have hD_row_same : ∀ (i j₁ j₂ : Fin k), D i j₁ ≠ 0 → D i j₂ ≠ 0 → D i j₁ = D i j₂ := by
    intro i j₁ j₂ h1 h2
    have hm := hMmin.proper_submatrix_mem (Fin.cons 0 (fun _ : Fin 1 ↦ i.succ))
      (Fin.cons j₁.succ (fun _ : Fin 1 ↦ j₂.succ)) (by omega)
    rw [det_fin_two] at hm
    simp only [submatrix_apply, Fin.cons_zero, Fin.cons_one, hM0j, one_mul] at hm
    change D i j₂ - D i j₁ ∈ Set.range (SignType.cast : SignType → ℤ) at hm
    rw [mem_signRange_iff] at hm
    rcases hD_sign i j₁ with hd1 | hd1 | hd1 <;>
      rcases hD_sign i j₂ with hd2 | hd2 | hd2 <;> simp_all
  have hD_col_same : ∀ (i₁ i₂ j : Fin k), D i₁ j ≠ 0 → D i₂ j ≠ 0 → D i₁ j = D i₂ j := by
    intro i₁ i₂ j h1 h2
    have hm := hMmin.proper_submatrix_mem (Fin.cons i₁.succ (fun _ : Fin 1 ↦ i₂.succ))
      (Fin.cons 0 (fun _ : Fin 1 ↦ j.succ)) (by omega)
    rw [det_fin_two] at hm
    simp only [submatrix_apply, Fin.cons_zero, Fin.cons_one, hMi0, one_mul, mul_one] at hm
    change D i₂ j - D i₁ j ∈ Set.range (SignType.cast : SignType → ℤ) at hm
    rw [mem_signRange_iff] at hm
    rcases hD_sign i₁ j with hd1 | hd1 | hd1 <;>
      rcases hD_sign i₂ j with hd2 | hd2 | hd2 <;> simp_all
  have h3_cond : ∀ (i₁ i₂ j₁ j₂ : Fin k),
      D i₁ j₂ + D i₂ j₁ - D i₁ j₁ - D i₂ j₂ ∈ Set.range (SignType.cast : SignType → ℤ) := by
    intro i₁ i₂ j₁ j₂
    let f3 : Fin 3 → Fin (k + 1) := ![0, i₁.succ, i₂.succ]
    let g3 : Fin 3 → Fin (k + 1) := ![0, j₁.succ, j₂.succ]
    have hm := hMmin.proper_submatrix_mem f3 g3 (by omega)
    have hdet3 : (M.submatrix f3 g3).det = D i₁ j₂ + D i₂ j₁ - D i₁ j₁ - D i₂ j₂ := by
      rw [det_fin_three]
      simp only [D, submatrix_apply, f3, g3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hM00, hM0j, hMi0]
      ring
    rwa [hdet3] at hm
  let P : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ j, D i j = 1
  let Q : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ j, D i j = -1
  have hPQ_cover : ∀ i : Fin k, i ∈ P ∨ i ∈ Q := fun i ↦ by
    obtain ⟨j, hj⟩ := hD_row_ne i
    rcases hD_sign i j with h | h | h
    · exact (hj h).elim
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩
  have hP_nonneg : ∀ i ∈ P, ∀ j : Fin k, D i j = 0 ∨ D i j = 1 := by
    intro i hi j
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j₀, hj₀⟩ := hi
    rcases hD_sign i j with h | h | h
    · left; exact h
    · right; exact h
    · exfalso; have := hD_row_same i j₀ j (by omega) (by omega); omega
  have hQ_nonpos : ∀ i ∈ Q, ∀ j : Fin k, D i j = 0 ∨ D i j = -1 := by
    intro i hi j
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j₀, hj₀⟩ := hi
    rcases hD_sign i j with h | h | h
    · left; exact h
    · exfalso; have := hD_row_same i j₀ j (by omega) (by omega); omega
    · right; exact h
  have hex_colP : P.Nonempty → ∃ jP : Fin k,
      (∀ i ∈ P, D i jP = 1) ∧ (∀ i ∈ Q, D i jP = 0) := by
    intro hPne
    let suppP (i : Fin k) : Finset (Fin k) := Finset.univ.filter fun j ↦ D i j = 1
    obtain ⟨i₀, hi₀, hmin_card⟩ := P.exists_min_image (fun i ↦ (suppP i).card) hPne
    have hne0 : (suppP i₀).Nonempty := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      obtain ⟨j, hj⟩ := hi₀
      exact ⟨j, by simp [suppP, hj]⟩
    obtain ⟨jP, hjP⟩ := hne0
    have hDi₀jP : D i₀ jP = 1 := by simpa [suppP] using hjP
    refine ⟨jP, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_contra hne1
      have hDijP0 : D i jP = 0 := (hP_nonneg i hi jP).resolve_right hne1
      have hnot_sub : ¬ suppP i ⊆ suppP i₀ := fun hsub ↦ by
        have hlt : (suppP i).card < (suppP i₀).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
            ⟨jP, hjP, by simp [suppP, hDijP0]⟩)
        have hle := hmin_card i hi
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨j₂, hj₂_in, hj₂_not⟩ := hnot_sub
      have hDij₂ : D i j₂ = 1 := by simpa [suppP] using hj₂_in
      have hDi₀j₂ : D i₀ j₂ = 0 :=
        (hP_nonneg i₀ hi₀ j₂).resolve_right (by simpa [suppP] using hj₂_not)
      have h3 := (mem_signRange_iff _).mp (h3_cond i₀ i jP j₂)
      simp [hDi₀jP, hDi₀j₂, hDijP0, hDij₂] at h3
    · rcases hQ_nonpos i hi jP with h0 | hm1
      · exact h0
      · exfalso; have := hD_col_same i₀ i jP (by omega) (by omega); omega
  have hex_colQ : Q.Nonempty → ∃ jQ : Fin k,
      (∀ i ∈ Q, D i jQ = -1) ∧ (∀ i ∈ P, D i jQ = 0) := by
    intro hQne
    let suppQ (i : Fin k) : Finset (Fin k) := Finset.univ.filter fun j ↦ D i j = -1
    obtain ⟨i₀, hi₀, hmin_card⟩ := Q.exists_min_image (fun i ↦ (suppQ i).card) hQne
    have hne0 : (suppQ i₀).Nonempty := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      obtain ⟨j, hj⟩ := hi₀
      exact ⟨j, by simp [suppQ, hj]⟩
    obtain ⟨jQ, hjQ⟩ := hne0
    have hDi₀jQ : D i₀ jQ = -1 := by simpa [suppQ] using hjQ
    refine ⟨jQ, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_contra hnem1
      have hDijQ0 : D i jQ = 0 := (hQ_nonpos i hi jQ).resolve_right hnem1
      have hnot_sub : ¬ suppQ i ⊆ suppQ i₀ := fun hsub ↦ by
        have hlt : (suppQ i).card < (suppQ i₀).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
            ⟨jQ, hjQ, by simp [suppQ, hDijQ0]⟩)
        have hle := hmin_card i hi
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨j₂, hj₂_in, hj₂_not⟩ := hnot_sub
      have hDij₂ : D i j₂ = -1 := by simpa [suppQ] using hj₂_in
      have hDi₀j₂ : D i₀ j₂ = 0 :=
        (hQ_nonpos i₀ hi₀ j₂).resolve_right (by simpa [suppQ] using hj₂_not)
      have h3 := (mem_signRange_iff _).mp (h3_cond i₀ i jQ j₂)
      simp [hDi₀jQ, hDi₀j₂, hDijQ0, hDij₂] at h3
    · rcases hP_nonneg i hi jQ with h0 | hp1
      · exact h0
      · exfalso; have := hD_col_same i₀ i jQ (by omega) (by omega); omega
  by_cases hPne : P.Nonempty
  · obtain ⟨jP, hjPP, hjPQ⟩ := hex_colP hPne
    by_cases hQne : Q.Nonempty
    · obtain ⟨jQ, hjQQ, hjQP⟩ := hex_colQ hQne
      have hjPQ_ne : jP ≠ jQ := fun h ↦ by
        obtain ⟨i, hi⟩ := hPne
        have h1 := hjPP i hi; have h2 := hjQP i hi
        rw [h] at h1; omega
      let v : Fin (k + 1) → ℤ := fun t ↦
        if t = 0 then 1 else if t = jP.succ then -1 else if t = jQ.succ then 1 else 0
      have hMv : M *ᵥ v = 0 := by
        ext r
        simp only [mulVec, dotProduct, Pi.zero_apply]
        have hsum : ∑ t : Fin (k + 1), M r t * v t =
            M r 0 * v 0 + M r jP.succ * v jP.succ + M r jQ.succ * v jQ.succ := by
          have h0_ne_P : (0 : Fin (k + 1)) ≠ jP.succ := (Fin.succ_ne_zero jP).symm
          have h0_ne_Q : (0 : Fin (k + 1)) ≠ jQ.succ := (Fin.succ_ne_zero jQ).symm
          have hP_ne_Q : jP.succ ≠ jQ.succ := fun h ↦ hjPQ_ne (Fin.succ_injective k h)
          rw [← Finset.sum_subset (s₁ := {0, jP.succ, jQ.succ}) (Finset.subset_univ _)]
          · simp [h0_ne_P, h0_ne_Q, hP_ne_Q, add_assoc]
          · intro t _ ht
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            simp [v, ht.1, ht.2.1, ht.2.2]
        rw [hsum]
        have hv0 : v 0 = 1 := by simp [v]
        have hvP : v jP.succ = -1 := by simp [v, Fin.succ_ne_zero]
        have hvQ : v jQ.succ = 1 := by
          simp [v, Fin.succ_ne_zero, (Fin.succ_injective k).ne hjPQ_ne.symm]
        rw [hv0, hvP, hvQ]
        cases r using Fin.cases with
        | zero => simp [hM00, hM0j]
        | succ i =>
          rcases hPQ_cover i with hi | hi
          · have h1 : M i.succ jP.succ = 1 := hjPP i hi
            have h2 : M i.succ jQ.succ = 0 := hjQP i hi
            simp [hMi0, h1, h2]
          · have h1 : M i.succ jP.succ = 0 := hjPQ i hi
            have h2 : M i.succ jQ.succ = -1 := hjQQ i hi
            simp [hMi0, h1, h2]
      have hdet0 : M.det = 0 := by
        have hmul : (M.adjugate * M) *ᵥ v = 0 := by
          rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
        rw [adjugate_mul, smul_mulVec, one_mulVec] at hmul
        simpa [v] using congr_fun hmul 0
      rw [hdet0] at hM_det; norm_num at hM_det
    · have hallP : ∀ i : Fin k, i ∈ P := fun i ↦
        (hPQ_cover i).resolve_right (fun h ↦ hQne ⟨i, h⟩)
      let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
        M.updateCol 0 (fun r ↦ M r 0 + (-1 : ℤ) • M r jP.succ)
      have hM'det : M'.det = M.det :=
        det_updateCol_add_smul_self M (Fin.succ_ne_zero jP).symm (-1)
      have hcol0 : ∀ i : Fin k, M' i.succ 0 = 0 := fun i ↦ by
        simp [M', hMi0 i, show M i.succ jP.succ = 1 from hjPP i (hallP i)]
      have h00' : M' 0 0 = -1 := by simp [M', hM00, hM0j]
      have hsubD : M'.submatrix Fin.succ Fin.succ = D := by
        ext i j; simp [M', D, Fin.succ_ne_zero]
      have hM'exp : M'.det = (-1 : ℤ) * D.det := by
        rw [det_succ_column_zero M', Fin.sum_univ_succ]
        have hrest : ∑ i : Fin k, (-1 : ℤ) ^ (i.succ : ℕ) * M' i.succ 0 *
            (M'.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hcol0 i]
        rw [hrest, h00']
        have hsub0 : M'.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = D := by
          rw [← hsubD]; ext i j; simp
        rw [hsub0]; simp
      rw [← hM'det, hM'exp, abs_mul] at hM_det
      simp [hD_det] at hM_det
  · have hQne : Q.Nonempty := by
      have i0 : Fin k := ⟨0, by omega⟩
      exact ⟨i0, (hPQ_cover i0).resolve_left (fun h ↦ hPne ⟨i0, h⟩)⟩
    obtain ⟨jQ, hjQQ, _⟩ := hex_colQ hQne
    have hallQ : ∀ i : Fin k, i ∈ Q := fun i ↦
      (hPQ_cover i).resolve_left (fun h ↦ hPne ⟨i, h⟩)
    let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      M.updateCol 0 (fun r ↦ M r 0 + (1 : ℤ) • M r jQ.succ)
    have hM'det : M'.det = M.det :=
      det_updateCol_add_smul_self M (Fin.succ_ne_zero jQ).symm 1
    have hcol0 : ∀ i : Fin k, M' i.succ 0 = 0 := fun i ↦ by
      simp [M', hMi0 i, show M i.succ jQ.succ = -1 from hjQQ i (hallQ i)]
    have h00' : M' 0 0 = 1 := by simp [M', hM00, hM0j]
    have hsubD : M'.submatrix Fin.succ Fin.succ = D := by
      ext i j; simp [M', D, Fin.succ_ne_zero]
    have hM'exp : M'.det = D.det := by
      rw [det_succ_column_zero M', Fin.sum_univ_succ]
      have hrest : ∑ i : Fin k, (-1 : ℤ) ^ (i.succ : ℕ) * M' i.succ 0 *
          (M'.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hcol0 i]
      rw [hrest, h00']
      have hsub0 : M'.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = D := by
        rw [← hsubD]; ext i j; simp
      rw [hsub0]; simp
    rw [← hM'det, hM'exp] at hM_det
    omega

/-- Structure of a `3 × 3` minimal non-TU matrix with `(0, 0)` entry equal to `0`. -/
lemma zero_corner_three_by_three_structure {N : Matrix (Fin 3) (Fin 3) ℤ}
    (hmin : N.IsMinimalNonTU) (h00 : N 0 0 = 0) :
    N 0 1 ≠ 0 ∧ N 0 2 ≠ 0 ∧ N 1 0 ≠ 0 ∧ N 2 0 ≠ 0 ∧
      ((N 1 1 ≠ 0 ∧ N 2 2 ≠ 0 ∧ N 1 2 = 0 ∧ N 2 1 = 0) ∨
       (N 1 2 ≠ 0 ∧ N 2 1 ≠ 0 ∧ N 1 1 = 0 ∧ N 2 2 = 0)) := by
  have hS : ∀ i j : Fin 3, N i j = 0 ∨ N i j = 1 ∨ N i j = -1 := fun i j ↦
    (mem_signRange_iff _).mp (hmin.1 i j)
  have hdet2 : |N.det| = 2 := (hmin.abs_det_eq_two_and_minors).1
  have hr0 := hmin.row_sum_zmod_two 0
  have hr1 := hmin.row_sum_zmod_two 1
  have hr2 := hmin.row_sum_zmod_two 2
  have hc0 := hmin.col_sum_zmod_two 0
  have hc1 := hmin.col_sum_zmod_two 1
  have hc2 := hmin.col_sum_zmod_two 2
  rw [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
  have h01_02 : N 0 1 ≠ 0 ∧ N 0 2 ≠ 0 := by
    rcases hS 0 1 with h1 | h1 | h1 <;> rcases hS 0 2 with h2 | h2 | h2
    · exfalso
      have h0 : N.det = 0 := det_eq_zero_of_row_eq_zero 0 (fun j ↦ by fin_cases j <;> assumption)
      rw [h0] at hdet2; simp at hdet2
    · simp [h00, h1, h2] at hr0
    · simp [h00, h1, h2] at hr0
    · simp [h00, h1, h2] at hr0
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simp [h00, h1, h2] at hr0
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have h10_20 : N 1 0 ≠ 0 ∧ N 2 0 ≠ 0 := by
    rcases hS 1 0 with h1 | h1 | h1 <;> rcases hS 2 0 with h2 | h2 | h2
    · exfalso
      have h0 : N.det = 0 := det_eq_zero_of_column_eq_zero 0
        (fun i ↦ by fin_cases i <;> assumption)
      rw [h0] at hdet2; simp at hdet2
    · simp [h00, h1, h2] at hc0
    · simp [h00, h1, h2] at hc0
    · simp [h00, h1, h2] at hc0
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simp [h00, h1, h2] at hc0
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  refine ⟨h01_02.1, h01_02.2, h10_20.1, h10_20.2, ?_⟩
  have hcast : ∀ i j : Fin 3, ((N i j : ZMod 2) = 1 ↔ N i j ≠ 0) ∧
      ((N i j : ZMod 2) = 0 ↔ N i j = 0) := fun i j ↦ by
    rcases hS i j with h | h | h <;> simp [h]
  have hz10 : (N 1 0 : ZMod 2) = 1 := (hcast 1 0).1.mpr h10_20.1
  have hz20 : (N 2 0 : ZMod 2) = 1 := (hcast 2 0).1.mpr h10_20.2
  have hz01 : (N 0 1 : ZMod 2) = 1 := (hcast 0 1).1.mpr h01_02.1
  have hz02 : (N 0 2 : ZMod 2) = 1 := (hcast 0 2).1.mpr h01_02.2
  rw [hz10] at hr1; rw [hz20] at hr2; rw [hz01] at hc1; rw [hz02] at hc2
  have hz : (((N 1 1 : ZMod 2) = 1 ∧ (N 2 2 : ZMod 2) = 1 ∧
        (N 1 2 : ZMod 2) = 0 ∧ (N 2 1 : ZMod 2) = 0) ∨
      ((N 1 2 : ZMod 2) = 1 ∧ (N 2 1 : ZMod 2) = 1 ∧
        (N 1 1 : ZMod 2) = 0 ∧ (N 2 2 : ZMod 2) = 0)) :=
    (by decide : ∀ a b c d : ZMod 2,
      1 + a + b = 0 → 1 + c + d = 0 → 1 + a + c = 0 → 1 + b + d = 0 →
      (a = 1 ∧ d = 1 ∧ b = 0 ∧ c = 0) ∨ (b = 1 ∧ c = 1 ∧ a = 0 ∧ d = 0))
      (N 1 1 : ZMod 2) (N 1 2 : ZMod 2) (N 2 1 : ZMod 2) (N 2 2 : ZMod 2) hr1 hr2 hc1 hc2
  rcases hz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨(hcast 1 1).1.mp h1, (hcast 2 2).1.mp h2,
      (hcast 1 2).2.mp h3, (hcast 2 1).2.mp h4⟩
  · exact Or.inr ⟨(hcast 1 2).1.mp h1, (hcast 2 1).1.mp h2,
      (hcast 1 1).2.mp h3, (hcast 2 2).2.mp h4⟩

end FerrersObstruction

/-! ### 2. Step 2 Main Theorem: Zero-Corner `3 × 3` Obstruction -/

section ZeroCornerTheorem

/-- A normalized zero-corner `3 × 3` obstruction configuration for an `(m + 3) × (n + 3)` binary
matrix `A`. -/
structure ZeroCornerConfig {m n : ℕ} (A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)) where
  /-- The `{0, ±1}` signing of `A`. -/
  B : Matrix (Fin (m + 3)) (Fin (n + 3)) ℤ
  hSign : B.IsSigning A
  hRowTU : (B.submatrix Fin.succ id).IsTotallyUnimodular
  hColTU : (B.submatrix id Fin.succ).IsTotallyUnimodular
  h00 : B 0 0 = 0
  h01 : B 0 1 = 1
  h02 : B 0 2 = 1
  h10 : B 1 0 = 1
  h11 : B 1 1 = 1
  h12 : B 1 2 = 0
  h20 : B 2 0 = 1
  h21 : B 2 1 = 0
  h22 : B 2 2 = 1

/-- Transposing a `ZeroCornerConfig` gives a `ZeroCornerConfig` for `Aᵀ`. -/
def ZeroCornerConfig.transpose {m n : ℕ} {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (cfg : ZeroCornerConfig A) : ZeroCornerConfig Aᵀ where
  B := cfg.Bᵀ
  hSign := cfg.hSign.transpose
  hRowTU := by simpa using cfg.hColTU.transpose
  hColTU := by simpa using cfg.hRowTU.transpose
  h00 := cfg.h00
  h01 := cfg.h10
  h02 := cfg.h20
  h10 := cfg.h01
  h11 := cfg.h11
  h12 := cfg.h21
  h20 := cfg.h02
  h21 := cfg.h12
  h22 := cfg.h22

private lemma fin_zero_ne_two (m : ℕ) : (0 : Fin (m + 3)) ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv

private lemma fin_one_ne_two (m : ℕ) : (1 : Fin (m + 3)) ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv

/-- Construct a permutation of `Fin (m + 3)` fixing `0` and sending `1 ↦ x`, `2 ↦ y` for distinct
nonzero elements `x, y`. -/
private lemma exists_perm_zero_one_two {m : ℕ} {x y : Fin (m + 3)}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin (m + 3)), σ 0 = 0 ∧ σ 1 = x ∧ σ 2 = y := by
  let σ₁ : Equiv.Perm (Fin (m + 3)) := Equiv.swap 1 x
  have hσ₁_0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hx0.symm
  have hσ₁_1 : σ₁ 1 = x := Equiv.swap_apply_left 1 x
  let z : Fin (m + 3) := σ₁.symm y
  have hz0 : z ≠ 0 := fun h ↦
    hy0 (by rw [← σ₁.apply_symm_apply y, show σ₁.symm y = 0 from h, hσ₁_0])
  have hz1 : z ≠ 1 := fun h ↦
    hxy (by rw [← σ₁.apply_symm_apply y, show σ₁.symm y = 1 from h, hσ₁_1])
  let σ₂ : Equiv.Perm (Fin (m + 3)) := Equiv.swap 2 z
  let σ : Equiv.Perm (Fin (m + 3)) := σ₂.trans σ₁
  refine ⟨σ, ?_, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = 0
    rw [Equiv.swap_apply_of_ne_of_ne (fin_zero_ne_two m) hz0.symm, hσ₁_0]
  · change σ₁ (σ₂ 1) = x
    rw [Equiv.swap_apply_of_ne_of_ne (fin_one_ne_two m) hz1.symm, hσ₁_1]
  · change σ₁ (σ₂ 2) = y
    rw [Equiv.swap_apply_left 2 z]
    exact σ₁.apply_symm_apply y

/-- **Step 2 of Gerards's Proof**: every minimal non-regular binary matrix `A` is equivalent to an
`(m' + 3) × (n' + 3)` binary matrix `A'` admitting a normalized `ZeroCornerConfig`. -/
theorem exists_zero_corner_three_by_three {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hmin : IsMinimalNonRegular A) :
    ∃ (m' n' : ℕ) (A' : Matrix (Fin (m' + 3)) (Fin (n' + 3)) (ZMod 2)),
      IsBinaryMatrixEquiv A A' ∧ Nonempty (ZeroCornerConfig A') := by
  classical
  have hm_pos := hmin.pos_rows
  have hn_pos := hmin.pos_cols
  cases m with
  | zero => omega
  | succ m1 =>
    cases n with
    | zero => omega
    | succ n1 =>
      let P (k : ℕ) : Prop :=
        ∃ (A₁ : Matrix (Fin (m1 + 1)) (Fin (n1 + 1)) (ZMod 2))
          (B₁ : Matrix (Fin (m1 + 1)) (Fin (n1 + 1)) ℤ)
          (f : Fin (k + 1) → Fin (m1 + 1)) (g : Fin (k + 1) → Fin (n1 + 1)),
          IsBinaryMatrixEquiv A A₁ ∧ B₁.IsSigning A₁ ∧ B₁ 0 0 = 0 ∧
          (B₁.submatrix Fin.succ id).IsTotallyUnimodular ∧
          (B₁.submatrix id Fin.succ).IsTotallyUnimodular ∧
          Injective f ∧ Injective g ∧ f 0 = 0 ∧ g 0 = 0 ∧
          (B₁.submatrix f g).IsMinimalNonTU
      have hP_ex : ∃ k : ℕ, P k := by
        obtain ⟨A₁, B₁, heq, hS₁, h00₁, hRow₁, hCol₁⟩ := exists_zero_corner_almostTU hmin
        have hnotTU : ¬ B₁.IsTotallyUnimodular := fun h ↦
          (hmin.of_equiv heq).1 ⟨B₁, h, hS₁⟩
        obtain ⟨k, f, g, hf, hg, hminN⟩ := exists_min_nonTU_submatrix hS₁.1 hnotTU
        have h0f : ∃ r₀, f r₀ = 0 := by
          by_contra hno; push Not at hno
          have hsub : B₁.submatrix f g =
              (B₁.submatrix Fin.succ id).submatrix (fun a ↦ (f a).pred (hno a)) g := by
            ext a b; simp [Fin.succ_pred]
          have hmem := (isTotallyUnimodular_iff _).mp hRow₁ (k + 1)
            (fun a ↦ (f a).pred (hno a)) g
          rw [← hsub] at hmem; exact hminN.2.1 hmem
        have h0g : ∃ c₀, g c₀ = 0 := by
          by_contra hno; push Not at hno
          have hsub : B₁.submatrix f g =
              (B₁.submatrix id Fin.succ).submatrix f (fun b ↦ (g b).pred (hno b)) := by
            ext a b; simp [Fin.succ_pred]
          have hmem := (isTotallyUnimodular_iff _).mp hCol₁ (k + 1) f
            (fun b ↦ (g b).pred (hno b))
          rw [← hsub] at hmem; exact hminN.2.1 hmem
        obtain ⟨r₀, hr₀⟩ := h0f
        obtain ⟨c₀, hc₀⟩ := h0g
        let σ := Equiv.swap (0 : Fin (k + 1)) r₀
        let τ := Equiv.swap (0 : Fin (k + 1)) c₀
        exact ⟨k, A₁, B₁, f ∘ σ, g ∘ τ, heq, hS₁, h00₁, hRow₁, hCol₁,
          hf.comp σ.injective, hg.comp τ.injective,
          by simp [σ, hr₀], by simp [τ, hc₀],
          by simpa [submatrix_submatrix] using hminN.submatrix_perm σ τ⟩
      have hspec := Nat.find_spec hP_ex
      have hmin_find : ∀ k < Nat.find hP_ex, ¬ P k := fun k hk ↦ Nat.find_min hP_ex hk
      generalize hk₀_def : Nat.find hP_ex = k₀ at hspec hmin_find
      obtain ⟨A₁, B₁, f, g, heq, hS₁, h00₁, hRow₁, hCol₁, hf, hg, hf0, hg0, hminN⟩ := hspec
      have hk₀_eq : k₀ = 2 := by
        cases k₀ with
        | zero =>
          have hdet : (B₁.submatrix f g).det = B₁ (f 0) (g 0) := by simp
          exact (hminN.2.1 (hdet.symm ▸ hS₁.1 (f 0) (g 0))).elim
        | succ k1 =>
          cases k1 with
          | zero =>
            have hdet : (B₁.submatrix f g).det = -(B₁ 0 (g 1) * B₁ (f 1) 0) := by
              rw [det_fin_two]; simp [hf0, hg0, h00₁]
            exfalso; apply hminN.2.1; rw [hdet]
            rcases (mem_signRange_iff _).mp (hS₁.1 0 (g 1)) with h1' | h1' | h1' <;>
              rcases (mem_signRange_iff _).mp (hS₁.1 (f 1) 0) with h2' | h2' | h2' <;>
              rw [mem_signRange_iff] <;> simp [h1', h2']
          | succ k2 =>
            cases k2 with
            | zero => rfl
            | succ k3 =>
              exfalso
              by_cases hborder : ∀ (a b : Fin (k3 + 3)),
                  (B₁.submatrix f g) a.succ b.succ ≠ 0 →
                    (B₁.submatrix f g) 0 b.succ ≠ 0 ∧ (B₁.submatrix f g) a.succ 0 ≠ 0
              · exact not_isMinimalNonTU_zero_corner_of_four_le (by omega) hminN
                  (by simpa [hf0, hg0] using h00₁) hborder
              · push Not at hborder
                obtain ⟨a₀, b₀, hab₀, hzero_edge⟩ := hborder
                simp only [submatrix_apply, hf0, hg0] at hab₀ hzero_edge
                let p := f a₀.succ
                let q := g b₀.succ
                have hp0 : p ≠ 0 := fun h ↦ Fin.succ_ne_zero a₀ (hf (h.trans hf0.symm))
                have hq0 : q ≠ 0 := fun h ↦ Fin.succ_ne_zero b₀ (hg (h.trans hg0.symm))
                have hApq : A₁ p q = 1 := (hS₁.ne_zero_iff p q).mp hab₀
                let B₂ := B₁.realPivot p q
                have hp_pred : (p.pred hp0).succ = p := Fin.succ_pred p hp0
                have hq_pred : (q.pred hq0).succ = q := Fin.succ_pred q hq0
                have hB₂Row : (B₂.submatrix Fin.succ id).IsTotallyUnimodular := by
                  have hsub : B₂.submatrix Fin.succ id =
                      (B₁.submatrix Fin.succ id).realPivot (p.pred hp0) q := by
                    have h := realPivot_submatrix B₁ Fin.succ id (Fin.succ_injective m1)
                      injective_id (p.pred hp0) q
                    simpa [hp_pred, B₂] using h
                  rw [hsub]
                  exact hRow₁.realPivot (by simpa [hp_pred] using hab₀)
                have hB₂Col : (B₂.submatrix id Fin.succ).IsTotallyUnimodular := by
                  have hsub : B₂.submatrix id Fin.succ =
                      (B₁.submatrix id Fin.succ).realPivot p (q.pred hq0) := by
                    have h := realPivot_submatrix B₁ id Fin.succ injective_id
                      (Fin.succ_injective n1) p (q.pred hq0)
                    simpa [hq_pred, B₂] using h
                  rw [hsub]
                  exact hCol₁.realPivot (by simpa [hq_pred] using hab₀)
                have hB₂00 : B₂ 0 0 = 0 := by
                  rw [show B₂ = B₁.realPivot p q from rfl,
                    realPivot_apply_ne _ hp0.symm hq0.symm, h00₁]
                  by_cases h0q : B₁ 0 q = 0
                  · simp [h0q]
                  · have hp0_val : B₁ p 0 = 0 := hzero_edge h0q
                    simp [hp0_val]
                have hB₂Sign : B₂.IsSigning (A₁.binPivot p q) := by
                  refine ⟨fun i j ↦ ?_, fun i j ↦ realPivot_mod_two hS₁ hab₀ i j⟩
                  cases i using Fin.cases with
                  | zero =>
                    cases j using Fin.cases with
                    | zero => rw [hB₂00]; exact ⟨0, rfl⟩
                    | succ j' => exact hB₂Col.isSignMatrix 0 j'
                  | succ i' => exact hB₂Row.isSignMatrix i' j
                let f' : Fin (k3 + 3) → Fin (m1 + 1) := f ∘ a₀.succ.succAbove
                let g' : Fin (k3 + 3) → Fin (n1 + 1) := g ∘ b₀.succ.succAbove
                have hf'_avoid : ∀ i, f' i ≠ p := fun i h ↦ Fin.succAbove_ne a₀.succ i (hf h)
                have hg'_avoid : ∀ j, g' j ≠ q := fun j h ↦ Fin.succAbove_ne b₀.succ j (hg h)
                have hdet_pivot := det_submatrix_realPivot_avoid B₁
                  (hS₁.1.sq_eq_one_of_ne_zero hab₀) f' g' hf'_avoid hg'_avoid
                have hrange_f : Set.range (Fin.cons p f') = Set.range f := by
                  ext x; simp only [Set.mem_range]; constructor
                  · rintro ⟨i, rfl⟩
                    cases i using Fin.cases with
                    | zero => exact ⟨a₀.succ, rfl⟩
                    | succ i' => exact ⟨a₀.succ.succAbove i', rfl⟩
                  · rintro ⟨i, rfl⟩
                    by_cases hi : i = a₀.succ
                    · exact ⟨0, by simp [hi, p]⟩
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
                      exact ⟨j.succ, by simp [f', hj]⟩
                have hrange_g : Set.range (Fin.cons q g') = Set.range g := by
                  ext x; simp only [Set.mem_range]; constructor
                  · rintro ⟨i, rfl⟩
                    cases i using Fin.cases with
                    | zero => exact ⟨b₀.succ, rfl⟩
                    | succ i' => exact ⟨b₀.succ.succAbove i', rfl⟩
                  · rintro ⟨i, rfl⟩
                    by_cases hi : i = b₀.succ
                    · exact ⟨0, by simp [hi, q]⟩
                    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
                      exact ⟨j.succ, by simp [g', hj]⟩
                have hcons_f_inj : Injective (Fin.cons p f') := fun i j hij ↦ by
                  cases i using Fin.cases with
                  | zero =>
                    cases j using Fin.cases with
                    | zero => rfl
                    | succ j' => exact (hf'_avoid j' hij.symm).elim
                  | succ i' =>
                    cases j using Fin.cases with
                    | zero => exact (hf'_avoid i' hij).elim
                    | succ j' => exact congrArg Fin.succ (Fin.succAbove_right_injective (hf hij))
                have hcons_g_inj : Injective (Fin.cons q g') := fun i j hij ↦ by
                  cases i using Fin.cases with
                  | zero =>
                    cases j using Fin.cases with
                    | zero => rfl
                    | succ j' => exact (hg'_avoid j' hij.symm).elim
                  | succ i' =>
                    cases j using Fin.cases with
                    | zero => exact (hg'_avoid i' hij).elim
                    | succ j' => exact congrArg Fin.succ (Fin.succAbove_right_injective (hg hij))
                have habs2 : |(B₂.submatrix f' g').det| = 2 := by
                  have h1 := abs_det_submatrix_eq_of_range_eq B₁ hcons_f_inj hcons_g_inj
                    hrange_f hrange_g
                  have h2 : |(B₂.submatrix f' g').det| =
                      |(B₁.submatrix (Fin.cons p f') (Fin.cons q g')).det| := by
                    rw [show B₂ = B₁.realPivot p q from rfl, hdet_pivot]
                    rcases mul_self_eq_one_iff.mp (hS₁.1.sq_eq_one_of_ne_zero hab₀) with hp | hp <;>
                      simp [p, q, hp]
                  rw [h2, h1, (hminN.abs_det_eq_two_and_minors).1]
                have hnotTU_sub : ¬ (B₂.submatrix f' g').IsTotallyUnimodular := fun hTU ↦ by
                  have hm := (isTotallyUnimodular_iff _).mp hTU (k3 + 3) id id
                  rw [submatrix_id_id, mem_signRange_iff_abs_le_one] at hm
                  omega
                obtain ⟨k_sub, fs, gs, hfs, hgs, hminSub⟩ :=
                  exists_min_nonTU_submatrix (fun a b ↦ hB₂Sign.1 (f' a) (g' b)) hnotTU_sub
                have hk_lt : k_sub < k3 + 3 := by
                  have hle : k_sub + 1 ≤ k3 + 3 := by
                    simpa using Fintype.card_le_of_injective fs hfs
                  omega
                let f2 := f' ∘ fs
                let g2 := g' ∘ gs
                have hf2 : Injective f2 := (hf.comp Fin.succAbove_right_injective).comp hfs
                have hg2 : Injective g2 := (hg.comp Fin.succAbove_right_injective).comp hgs
                have hmin2 : (B₂.submatrix f2 g2).IsMinimalNonTU := hminSub
                have h0f2 : ∃ r₀, f2 r₀ = 0 := by
                  by_contra hno; push Not at hno
                  have hsub : B₂.submatrix f2 g2 =
                      (B₂.submatrix Fin.succ id).submatrix (fun a ↦ (f2 a).pred (hno a)) g2 := by
                    ext a b; simp [Fin.succ_pred]
                  have hmem := (isTotallyUnimodular_iff _).mp hB₂Row (k_sub + 1)
                    (fun a ↦ (f2 a).pred (hno a)) g2
                  rw [← hsub] at hmem; exact hmin2.2.1 hmem
                have h0g2 : ∃ c₀, g2 c₀ = 0 := by
                  by_contra hno; push Not at hno
                  have hsub : B₂.submatrix f2 g2 =
                      (B₂.submatrix id Fin.succ).submatrix f2 (fun b ↦ (g2 b).pred (hno b)) := by
                    ext a b; simp [Fin.succ_pred]
                  have hmem := (isTotallyUnimodular_iff _).mp hB₂Col (k_sub + 1) f2
                    (fun b ↦ (g2 b).pred (hno b))
                  rw [← hsub] at hmem; exact hmin2.2.1 hmem
                obtain ⟨r₀, hr₀⟩ := h0f2
                obtain ⟨c₀, hc₀⟩ := h0g2
                let σ := Equiv.swap (0 : Fin (k_sub + 1)) r₀
                let τ := Equiv.swap (0 : Fin (k_sub + 1)) c₀
                exact hmin_find k_sub hk_lt ⟨A₁.binPivot p q, B₂, f2 ∘ σ, g2 ∘ τ,
                  .trans heq (.pivot A₁ p q hApq), hB₂Sign, hB₂00, hB₂Row, hB₂Col,
                  hf2.comp σ.injective, hg2.comp τ.injective,
                  by simp [σ, hr₀], by simp [τ, hc₀],
                  by simpa [submatrix_submatrix] using hmin2.submatrix_perm σ τ⟩
      subst hk₀_eq
      have hm_ge3 : 3 ≤ m1 + 1 := by simpa using Fintype.card_le_of_injective f hf
      have hn_ge3 : 3 ≤ n1 + 1 := by simpa using Fintype.card_le_of_injective g hg
      let m' := m1 + 1 - 3
      let n' := n1 + 1 - 3
      have hm_eq : m' + 3 = m1 + 1 := by omega
      have hn_eq : n' + 3 = n1 + 1 := by omega
      let em : Fin (m' + 3) ≃ Fin (m1 + 1) := finCongr hm_eq
      let en : Fin (n' + 3) ≃ Fin (n1 + 1) := finCongr hn_eq
      have hem0 : em 0 = 0 := Fin.ext rfl
      have hen0 : en 0 = 0 := Fin.ext rfl
      have hstruct := zero_corner_three_by_three_structure hminN (by simpa [hf0, hg0] using h00₁)
      let g_ord : Fin 3 → Fin (n1 + 1) :=
        if B₁ (f 1) (g 1) ≠ 0 then g else g ∘ Equiv.swap 1 2
      have hg_ord_inj : Injective g_ord := by
        dsimp only [g_ord]; split_ifs
        · exact hg
        · exact hg.comp (Equiv.swap (1 : Fin 3) 2).injective
      have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have hg_ord0 : g_ord 0 = 0 := by
        dsimp only [g_ord]; split_ifs
        · exact hg0
        · simp [hsw0, hg0]
      have hdiag : B₁ (f 0) (g_ord 0) = 0 ∧ B₁ (f 0) (g_ord 1) ≠ 0 ∧ B₁ (f 0) (g_ord 2) ≠ 0 ∧
          B₁ (f 1) (g_ord 0) ≠ 0 ∧ B₁ (f 2) (g_ord 0) ≠ 0 ∧
          B₁ (f 1) (g_ord 1) ≠ 0 ∧ B₁ (f 2) (g_ord 2) ≠ 0 ∧
          B₁ (f 1) (g_ord 2) = 0 ∧ B₁ (f 2) (g_ord 1) = 0 := by
        obtain ⟨h01, h02, h10, h20, hcases⟩ := hstruct
        simp only [submatrix_apply] at h01 h02 h10 h20 hcases
        dsimp only [g_ord]
        split_ifs with h11
        · rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨_, _, h3, _⟩
          · exact ⟨by simpa [hf0, hg0] using h00₁, h01, h02, h10, h20, h1, h2, h3, h4⟩
          · exact (h11 h3).elim
        · rcases hcases with ⟨h1, _, _, _⟩ | ⟨h1, h2, h3, h4⟩
          · exact (h11 h1).elim
          · refine ⟨by simpa [hf0, hg0, hsw0] using h00₁, by simpa using h02, by simpa using h01,
              by simpa [hsw0] using h10, by simpa [hsw0] using h20, by simpa using h1,
              by simpa using h2, by simpa using h3, by simpa using h4⟩
      have hNdiag_min : (B₁.submatrix f g_ord).IsMinimalNonTU := by
        dsimp only [g_ord]; split_ifs
        · exact hminN
        · simpa [submatrix_submatrix] using hminN.submatrix_perm 1 (Equiv.swap 1 2)
      let x1 : Fin (m' + 3) := em.symm (f 1)
      let x2 : Fin (m' + 3) := em.symm (f 2)
      let y1 : Fin (n' + 3) := en.symm (g_ord 1)
      let y2 : Fin (n' + 3) := en.symm (g_ord 2)
      have hx10 : x1 ≠ 0 := fun h ↦ by
        have : f 1 = 0 := by rw [← em.apply_symm_apply (f 1), show em.symm (f 1) = 0 from h, hem0]
        exact (by decide : (1 : Fin 3) ≠ 0) (hf (this.trans hf0.symm))
      have hx20 : x2 ≠ 0 := fun h ↦ by
        have : f 2 = 0 := by rw [← em.apply_symm_apply (f 2), show em.symm (f 2) = 0 from h, hem0]
        exact (by decide : (2 : Fin 3) ≠ 0) (hf (this.trans hf0.symm))
      have hx12 : x1 ≠ x2 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (hf (em.symm.injective h))
      have hy10 : y1 ≠ 0 := fun h ↦ by
        have : g_ord 1 = 0 := by
          rw [← en.apply_symm_apply (g_ord 1), show en.symm (g_ord 1) = 0 from h, hen0]
        exact (by decide : (1 : Fin 3) ≠ 0) (hg_ord_inj (this.trans hg_ord0.symm))
      have hy20 : y2 ≠ 0 := fun h ↦ by
        have : g_ord 2 = 0 := by
          rw [← en.apply_symm_apply (g_ord 2), show en.symm (g_ord 2) = 0 from h, hen0]
        exact (by decide : (2 : Fin 3) ≠ 0) (hg_ord_inj (this.trans hg_ord0.symm))
      have hy12 : y1 ≠ y2 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (hg_ord_inj (en.symm.injective h))
      obtain ⟨σm, hσm0, hσm1, hσm2⟩ := exists_perm_zero_one_two hx10 hx20 hx12
      obtain ⟨σn, hσn0, hσn1, hσn2⟩ := exists_perm_zero_one_two hy10 hy20 hy12
      let eR : Fin (m' + 3) ≃ Fin (m1 + 1) := σm.trans em
      let eC : Fin (n' + 3) ≃ Fin (n1 + 1) := σn.trans en
      have heR0 : eR 0 = 0 := by simp [eR, hσm0, hem0]
      have heR1 : eR 1 = f 1 := by simp [eR, hσm1, x1]
      have heR2 : eR 2 = f 2 := by simp [eR, hσm2, x2]
      have heC0 : eC 0 = 0 := by simp [eC, hσn0, hen0]
      have heC1 : eC 1 = g_ord 1 := by simp [eC, hσn1, y1]
      have heC2 : eC 2 = g_ord 2 := by simp [eC, hσn2, y2]
      let A₂ : Matrix (Fin (m' + 3)) (Fin (n' + 3)) (ZMod 2) := A₁.submatrix eR eC
      let B₂ : Matrix (Fin (m' + 3)) (Fin (n' + 3)) ℤ := B₁.submatrix eR eC
      have hB₂Sign : B₂.IsSigning A₂ := hS₁.submatrix eR eC
      have hB₂RowTU : (B₂.submatrix Fin.succ id).IsTotallyUnimodular := by
        have hsub : B₂.submatrix Fin.succ id =
            (B₁.submatrix Fin.succ id).submatrix
              (fun i ↦ (eR i.succ).pred
                (fun h ↦ Fin.succ_ne_zero i (eR.injective (h.trans heR0.symm)))) eC := by
          ext i j; simp [B₂, Fin.succ_pred]
        rw [hsub]; exact hRow₁.submatrix _ _
      have hB₂ColTU : (B₂.submatrix id Fin.succ).IsTotallyUnimodular := by
        have hsub : B₂.submatrix id Fin.succ =
            (B₁.submatrix id Fin.succ).submatrix eR
              (fun j ↦ (eC j.succ).pred
                (fun h ↦ Fin.succ_ne_zero j (eC.injective (h.trans heC0.symm)))) := by
          ext i j; simp [B₂, Fin.succ_pred]
        rw [hsub]; exact hCol₁.submatrix _ _
      let r1 : Fin (m' + 3) → SignType := fun i ↦
        if i = 1 then (if B₂ 1 0 = 1 then 1 else -1)
        else if i = 2 then (if B₂ 2 0 = 1 then 1 else -1)
        else 1
      let c1 : Fin (n' + 3) → SignType := fun j ↦
        if j = 1 then (if B₂ 0 1 = 1 then 1 else -1)
        else if j = 2 then (if B₂ 0 2 = 1 then 1 else -1)
        else 1
      have hr1_ne : ∀ i, r1 i ≠ 0 := fun i ↦ by dsimp only [r1]; split_ifs <;> decide
      have hc1_ne : ∀ j, c1 j ≠ 0 := fun j ↦ by dsimp only [c1]; split_ifs <;> decide
      let B₃ : Matrix (Fin (m' + 3)) (Fin (n' + 3)) ℤ :=
        of fun i j ↦ (r1 i : ℤ) * B₂ i j * (c1 j : ℤ)
      have hB₃Sign : B₃.IsSigning A₂ := hB₂Sign.mul_row_col_sign r1 c1 hr1_ne hc1_ne
      have hB₃RowTU : (B₃.submatrix Fin.succ id).IsTotallyUnimodular := by
        have hsub : B₃.submatrix Fin.succ id =
            of fun i j ↦ (r1 i.succ : ℤ) * (B₂.submatrix Fin.succ id i j) * (c1 j : ℤ) := rfl
        rw [hsub]
        exact hB₂RowTU.mul_row_col_sign (fun i ↦ r1 i.succ) c1
      have hB₃ColTU : (B₃.submatrix id Fin.succ).IsTotallyUnimodular := by
        have hsub : B₃.submatrix id Fin.succ =
            of fun i j ↦ (r1 i : ℤ) * (B₂.submatrix id Fin.succ i j) * (c1 j.succ : ℤ) := rfl
        rw [hsub]
        exact hB₂ColTU.mul_row_col_sign r1 (fun j ↦ c1 j.succ)
      have h00_3 : B₃ 0 0 = 0 := by simp [B₃, B₂, heR0, heC0, h00₁]
      have h01_3 : B₃ 0 1 = 1 := by
        have hne : B₂ 0 1 ≠ 0 := by simpa [B₂, heR0, heC1, hf0] using hdiag.2.1
        rcases mul_self_eq_one_iff.mp (hB₂Sign.1.sq_eq_one_of_ne_zero hne) with h | h <;>
          simp [B₃, r1, c1, h, fin_zero_ne_two]
      have h02_3 : B₃ 0 2 = 1 := by
        have hne : B₂ 0 2 ≠ 0 := by simpa [B₂, heR0, heC2, hf0] using hdiag.2.2.1
        rcases mul_self_eq_one_iff.mp (hB₂Sign.1.sq_eq_one_of_ne_zero hne) with h | h <;>
          simp [B₃, r1, c1, h, fin_zero_ne_two, (fin_one_ne_two _).symm]
      have h10_3 : B₃ 1 0 = 1 := by
        have hne : B₂ 1 0 ≠ 0 := by simpa [B₂, heR1, heC0, hg_ord0] using hdiag.2.2.2.1
        rcases mul_self_eq_one_iff.mp (hB₂Sign.1.sq_eq_one_of_ne_zero hne) with h | h <;>
          simp [B₃, r1, c1, h, fin_zero_ne_two]
      have h20_3 : B₃ 2 0 = 1 := by
        have hne : B₂ 2 0 ≠ 0 := by simpa [B₂, heR2, heC0, hg_ord0] using hdiag.2.2.2.2.1
        rcases mul_self_eq_one_iff.mp (hB₂Sign.1.sq_eq_one_of_ne_zero hne) with h | h <;>
          simp [B₃, r1, c1, h, fin_zero_ne_two, (fin_one_ne_two _).symm]
      have h12_3 : B₃ 1 2 = 0 := by
        have hz : B₂ 1 2 = 0 := by simpa [B₂, heR1, heC2] using hdiag.2.2.2.2.2.2.2.1
        simp [B₃, hz]
      have h21_3 : B₃ 2 1 = 0 := by
        have hz : B₂ 2 1 = 0 := by simpa [B₂, heR2, heC1] using hdiag.2.2.2.2.2.2.2.2
        simp [B₃, hz]
      have h11_22 : (B₃ 1 1 = 1 ∧ B₃ 2 2 = 1) ∨ (B₃ 1 1 = -1 ∧ B₃ 2 2 = -1) := by
        let emb3R : Fin 3 → Fin (m' + 3) := ![0, 1, 2]
        let emb3C : Fin 3 → Fin (n' + 3) := ![0, 1, 2]
        have hsub3 : B₂.submatrix emb3R emb3C = B₁.submatrix f g_ord := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [B₂, emb3R, emb3C, heR0, heR1, heR2, heC0, heC1, heC2, hf0, hg_ord0]
        have h3min : (B₃.submatrix emb3R emb3C).IsMinimalNonTU := by
          have h3eq : B₃.submatrix emb3R emb3C =
              of fun i j ↦ (r1 (emb3R i) : ℤ) * (B₁.submatrix f g_ord i j) *
                (c1 (emb3C j) : ℤ) := by
            rw [← hsub3]; rfl
          rw [h3eq]
          exact hNdiag_min.mul_row_col_sign (fun i ↦ r1 (emb3R i)) (fun j ↦ c1 (emb3C j))
            (fun i ↦ hr1_ne _) (fun j ↦ hc1_ne _)
        have hdet2 : |(B₃.submatrix emb3R emb3C).det| = 2 :=
          (h3min.abs_det_eq_two_and_minors).1
        have hdet_eq : (B₃.submatrix emb3R emb3C).det = -(B₃ 1 1 + B₃ 2 2) := by
          rw [det_fin_three]
          simp [emb3R, emb3C, h00_3, h01_3, h02_3, h10_3, h20_3, h12_3, h21_3]
          ring
        rw [hdet_eq] at hdet2
        rcases (mem_signRange_iff _).mp (hB₃Sign.1 1 1) with h1 | h1 | h1 <;>
          rcases (mem_signRange_iff _).mp (hB₃Sign.1 2 2) with h2 | h2 | h2 <;>
          simp [h1, h2] at hdet2 ⊢
      rcases h11_22 with ⟨h11, h22⟩ | ⟨h11, h22⟩
      · exact ⟨m', n', A₂, .trans heq (.reindex A₁ eR eC),
          ⟨⟨B₃, hB₃Sign, hB₃RowTU, hB₃ColTU,
            h00_3, h01_3, h02_3, h10_3, h11, h12_3, h20_3, h21_3, h22⟩⟩⟩
      · let rf : Fin (m' + 3) → SignType := Fin.cases 1 (fun _ ↦ -1)
        let cf : Fin (n' + 3) → SignType := Fin.cases (-1) (fun _ ↦ 1)
        have hrf : ∀ i, rf i ≠ 0 := fun i ↦ by cases i using Fin.cases <;> simp [rf]
        have hcf : ∀ j, cf j ≠ 0 := fun j ↦ by cases j using Fin.cases <;> simp [cf]
        let B₄ : Matrix (Fin (m' + 3)) (Fin (n' + 3)) ℤ :=
          of fun i j ↦ (rf i : ℤ) * B₃ i j * (cf j : ℤ)
        have hrf0 : (rf 0 : ℤ) = 1 := rfl
        have hrf1 : (rf 1 : ℤ) = -1 := rfl
        have hrf2 : (rf 2 : ℤ) = -1 := rfl
        have hcf0 : (cf 0 : ℤ) = -1 := rfl
        have hcf1 : (cf 1 : ℤ) = 1 := rfl
        have hcf2 : (cf 2 : ℤ) = 1 := rfl
        refine ⟨m', n', A₂, .trans heq (.reindex A₁ eR eC), ⟨⟨B₄,
          hB₃Sign.mul_row_col_sign rf cf hrf hcf,
          hB₃RowTU.mul_row_col_sign (fun i ↦ rf i.succ) cf,
          hB₃ColTU.mul_row_col_sign rf (fun j ↦ cf j.succ),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
        all_goals
          simp only [B₄, of_apply, hrf0, hrf1, hrf2, hcf0, hcf1, hcf2,
            h00_3, h01_3, h02_3, h10_3, h11, h12_3, h20_3, h21_3, h22]
          decide

end ZeroCornerTheorem

end Matrix
