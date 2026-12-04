/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylDensity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylLocalized

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hoffman--Wielandt Inequality for Real Symmetric Matrices

Establishes the real symmetric Hoffman--Wielandt inequality
`∑ k, (λ_k(A) - λ_k(B))² ≤ Tr((A - B)²)` under standard Lean axioms via Abel summation over doubly
stochastic
matrices `P_{ij} = (Q_{ij})²` arising from `exists_orthogonal_diag_realIncreasingEigenvalues`,
together with coordinate-space difference and growth bounds for the quadratic localization weight
`c ↦ (A / 2) * ∑ k, (λ_k(c) - classicalIncLoc N k)²`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

private lemma fin_eq_sum_increments {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (i : Fin N) :
    x i = x ⟨0, hN⟩ +
      ∑ r : Fin (N - 1), if r.val < i.val then
        x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩
      else 0 := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then x ⟨k, hk⟩ else 0
  have hg : ∀ k, (hk : k < N) → g k = x ⟨k, hk⟩ := fun k hk ↦ by simp [g, hk]
  have htel : ∀ m : ℕ, g m - g 0 = ∑ r ∈ Finset.range m, (g (r + 1) - g r) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  by_cases hN1 : N = 1
  · subst hN1
    have hi0 : i = ⟨0, hN⟩ := Subsingleton.elim _ _
    subst hi0
    simp
  have hsum : ∑ r : Fin (N - 1),
      (if r.val < i.val then x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩ else 0) =
      ∑ r ∈ Finset.range i.val, (g (r + 1) - g r) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r : Fin (N - 1) ↦ r.val)
      (fun m ↦ if hm : m < N - 1 then ⟨m, hm⟩ else ⟨0, by omega⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr hr)
      (fun m hm ↦ by
        have hm' : m < i.val := Finset.mem_range.mp hm
        have hi : i.val < N := i.isLt
        have hmN : m < N - 1 := by omega
        simp [hmN, hm'])
      (fun r _ ↦ by ext; simp [r.isLt])
      (fun m hm ↦ by
        have hm' : m < i.val := Finset.mem_range.mp hm
        have hi : i.val < N := i.isLt
        have hmN : m < N - 1 := by omega
        simp [hmN])
      (fun r _ ↦ by
        have hr1 : r.val + 1 < N := by omega
        have hr0 : r.val < N := by omega
        rw [hg _ hr1, hg _ hr0])
  rw [hsum, ← htel i.val, hg i.val i.isLt, hg 0 hN]
  ring

/-- **Rearrangement / Abel-summation inequality for doubly stochastic matrices**: for any
`P : Fin N → Fin N → ℝ` with nonnegative entries and row/column sums equal to `1`, and any
nondecreasing `λ, μ : Fin N → ℝ`, `∑ i, ∑ j, P i j * λ i * μ j ≤ ∑ k, λ k * μ k`. -/
theorem sum_doubly_stochastic_mul_le {N : ℕ} {P : Fin N → Fin N → ℝ}
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j : Fin N, P i j = 1)
    (hcol : ∀ j, ∑ i : Fin N, P i j = 1)
    {x y : Fin N → ℝ} (hx : Monotone x) (hy : Monotone y) :
    ∑ i : Fin N, ∑ j : Fin N, P i j * x i * y j ≤ ∑ k : Fin N, x k * y k := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  let x₀ : ℝ := x ⟨0, hN⟩
  let y₀ : ℝ := y ⟨0, hN⟩
  let dx : Fin (N - 1) → ℝ := fun r ↦ x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩
  let dy : Fin (N - 1) → ℝ := fun s ↦ y ⟨s.val + 1, by omega⟩ - y ⟨s.val, by omega⟩
  have hdx_nn : ∀ r, 0 ≤ dx r := fun r ↦
    sub_nonneg.mpr (hx (show (⟨r.val, by omega⟩ : Fin N) ≤ ⟨r.val + 1, by omega⟩ by
      rw [Fin.le_def]; dsimp; omega))
  have hdy_nn : ∀ s, 0 ≤ dy s := fun s ↦
    sub_nonneg.mpr (hy (show (⟨s.val, by omega⟩ : Fin N) ≤ ⟨s.val + 1, by omega⟩ by
      rw [Fin.le_def]; dsimp; omega))
  have hexp (Q : Fin N → Fin N → ℝ) (hQr : ∀ i, ∑ j, Q i j = 1)
      (hQc : ∀ j, ∑ i, Q i j = 1) :
      ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i - x₀) * (y j - y₀) =
        ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
          dx r * dy s * (∑ i : Fin N, ∑ j : Fin N,
            if r.val < i.val ∧ s.val < j.val then Q i j else 0) := by
    have hpt (i j : Fin N) :
        Q i j * (x i - x₀) * (y j - y₀) =
          ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
            dx r * dy s * (if r.val < i.val ∧ s.val < j.val then Q i j else 0) := by
      have hxi : x i - x₀ = ∑ r : Fin (N - 1), if r.val < i.val then dx r else 0 := by
        linarith [fin_eq_sum_increments hN x i]
      have hyj : y j - y₀ = ∑ s : Fin (N - 1), if s.val < j.val then dy s else 0 := by
        linarith [fin_eq_sum_increments hN y j]
      rw [hxi, hyj, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hr : r.val < i.val <;> by_cases hs : s.val < j.val <;>
        simp [hr, hs, mul_comm]
    simp_rw [hpt]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hswap1 : ∀ f : Fin N → Fin N → Fin (N - 1) → Fin (N - 1) → ℝ,
        ∑ i, ∑ j, ∑ r, ∑ s, f i j r s = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s := fun f ↦ by
      calc ∑ i, ∑ j, ∑ r, ∑ s, f i j r s
          = ∑ i, ∑ r, ∑ j, ∑ s, f i j r s :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ i, ∑ j, ∑ s, f i j r s := Finset.sum_comm
        _ = ∑ r, ∑ i, ∑ s, ∑ j, f i j r s :=
            Finset.sum_congr rfl fun r _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    have hmain := hswap1 fun i j r s ↦
      dx r * dy s * (if r.val < i.val ∧ s.val < j.val then Q i j else 0)
    rw [← Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [hmain]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  let I : Fin N → Fin N → ℝ := fun i j ↦ if i = j then 1 else 0
  have hIr : ∀ i, ∑ j : Fin N, I i j = 1 := fun i ↦ by simp [I]
  have hIc : ∀ j, ∑ i : Fin N, I i j = 1 := fun j ↦ by simp [I]
  have hshift (Q : Fin N → Fin N → ℝ) (hQr : ∀ i, ∑ j, Q i j = 1)
      (hQc : ∀ j, ∑ i, Q i j = 1) :
      ∑ i : Fin N, ∑ j : Fin N, Q i j * x i * y j =
        ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i - x₀) * (y j - y₀) +
          y₀ * ∑ i : Fin N, x i + x₀ * ∑ j : Fin N, y j - (N : ℝ) * x₀ * y₀ := by
    have hsplit (i j : Fin N) :
        Q i j * x i * y j =
          Q i j * (x i - x₀) * (y j - y₀) + Q i j * (x i * y₀) +
            Q i j * (x₀ * y j) - Q i j * (x₀ * y₀) := by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i * y₀) = y₀ * ∑ i : Fin N, x i := by
      calc ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i * y₀)
          = ∑ i : Fin N, (∑ j : Fin N, Q i j) * (x i * y₀) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ i : Fin N, x i * y₀ := by simp_rw [hQr, one_mul]
        _ = y₀ * ∑ i : Fin N, x i := by rw [← Finset.sum_mul, mul_comm]
    have h2 : ∑ i : Fin N, ∑ j : Fin N, Q i j * (x₀ * y j) = x₀ * ∑ j : Fin N, y j := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin N, ∑ i : Fin N, Q i j * (x₀ * y j)
          = ∑ j : Fin N, (∑ i : Fin N, Q i j) * (x₀ * y j) :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ j : Fin N, x₀ * y j := by simp_rw [hQc, one_mul]
        _ = x₀ * ∑ j : Fin N, y j := (Finset.mul_sum _ _ _).symm
    have h3 : ∑ i : Fin N, ∑ j : Fin N, Q i j * (x₀ * y₀) = (N : ℝ) * x₀ * y₀ := by
      calc ∑ i : Fin N, ∑ j : Fin N, Q i j * (x₀ * y₀)
          = ∑ i : Fin N, (∑ j : Fin N, Q i j) * (x₀ * y₀) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ _i : Fin N, x₀ * y₀ := by simp_rw [hQr, one_mul]
        _ = (N : ℝ) * x₀ * y₀ := by simp [mul_assoc]
    rw [h1, h2, h3]
  have hI_sum : ∑ i : Fin N, ∑ j : Fin N, I i j * x i * y j = ∑ k : Fin N, x k * y k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [I]
  rw [← hI_sum, hshift P hrow hcol, hshift I hIr hIc, hexp P hrow hcol, hexp I hIr hIc]
  have hblock (r s : Fin (N - 1)) :
      ∑ i : Fin N, ∑ j : Fin N, (if r.val < i.val ∧ s.val < j.val then P i j else 0) ≤
        ∑ i : Fin N, ∑ j : Fin N, (if r.val < i.val ∧ s.val < j.val then I i j else 0) := by
    have hI_eval :
        ∑ i : Fin N, ∑ j : Fin N, (if r.val < i.val ∧ s.val < j.val then I i j else 0) =
          ∑ k : Fin N, if r.val < k.val ∧ s.val < k.val then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hr : r.val < i.val
      · simp only [hr, true_and]
        rw [Finset.sum_eq_single i]
        · by_cases hs : s.val < i.val <;> simp [I, hs]
        · intro j _ hji; by_cases hs : s.val < j.val <;> simp [I, hji.symm, hs]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp [hr]
    rw [hI_eval]
    rcases le_total r.val s.val with hrs | hsr
    · have hdom : ∑ i : Fin N, ∑ j : Fin N,
          (if r.val < i.val ∧ s.val < j.val then P i j else 0) ≤
          ∑ j : Fin N, if s.val < j.val then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hs : s.val < j.val
        · simp only [hs, and_true, ↓reduceIte]
          calc ∑ i : Fin N, (if r.val < i.val then P i j else 0)
              ≤ ∑ i : Fin N, P i j := Finset.sum_le_sum fun i _ ↦ by
                split_ifs <;> linarith [hP_nn i j]
            _ = 1 := hcol j
        · simp [hs]
      refine hdom.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases hs : s.val < k.val
      · have hr : r.val < k.val := lt_of_le_of_lt hrs hs
        simp [hr, hs]
      · simp [hs]
    · have hdom : ∑ i : Fin N, ∑ j : Fin N,
          (if r.val < i.val ∧ s.val < j.val then P i j else 0) ≤
          ∑ i : Fin N, if r.val < i.val then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hr : r.val < i.val
        · simp only [hr, true_and, ↓reduceIte]
          calc ∑ j : Fin N, (if s.val < j.val then P i j else 0)
              ≤ ∑ j : Fin N, P i j := Finset.sum_le_sum fun j _ ↦ by
                split_ifs <;> linarith [hP_nn i j]
            _ = 1 := hrow i
        · simp [hr]
      refine hdom.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases hr : r.val < k.val
      · have hs : s.val < k.val := lt_of_le_of_lt hsr hr
        simp [hr, hs]
      · simp [hr]
  have hsum_le :
      ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
          dx r * dy s * (∑ i : Fin N, ∑ j : Fin N,
            if r.val < i.val ∧ s.val < j.val then P i j else 0) ≤
        ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
          dx r * dy s * (∑ i : Fin N, ∑ j : Fin N,
            if r.val < i.val ∧ s.val < j.val then I i j else 0) :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hblock r s) (mul_nonneg (hdx_nn r) (hdy_nn s))
  linarith

/-- Frobenius norm squared of a real symmetric matrix equals the sum of its squared eigenvalues. -/
theorem trace_sq_eq_sum_realIncreasingEigenvalues_sq {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ k : Fin N, (realIncreasingEigenvalues A hA k) ^ 2 := by
  obtain ⟨U, hU⟩ := exists_orthogonal_diag_realIncreasingEigenvalues A hA
  have hUtU : U.1ᵀ * U.1 = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  set ev := realIncreasingEigenvalues A hA
  rw [sq, hU]
  calc (U.1 * Matrix.diagonal ev * U.1ᵀ * (U.1 * Matrix.diagonal ev * U.1ᵀ)).trace
      = (U.1 * Matrix.diagonal ev * (U.1ᵀ * U.1) * Matrix.diagonal ev * U.1ᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U.1 * Matrix.diagonal ev * Matrix.diagonal ev * U.1ᵀ).trace := by
        rw [hUtU, Matrix.mul_one]
    _ = (U.1ᵀ * (U.1 * Matrix.diagonal ev * Matrix.diagonal ev)).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((U.1ᵀ * U.1) * Matrix.diagonal ev * Matrix.diagonal ev).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal ev * Matrix.diagonal ev).trace := by rw [hUtU, one_mul]
    _ = ∑ k : Fin N, (ev k) ^ 2 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ (sq (ev k)).symm

/-- **Von Neumann trace inequality** for real symmetric matrices:
`Tr(A B) ≤ ∑ k, λ_k(A) * λ_k(B)` with eigenvalues in nondecreasing order. -/
theorem trace_mul_le_sum_realIncreasingEigenvalues {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace ≤
      ∑ k : Fin N, realIncreasingEigenvalues A hA k * realIncreasingEigenvalues B hB k := by
  obtain ⟨U, hU⟩ := exists_orthogonal_diag_realIncreasingEigenvalues A hA
  obtain ⟨V, hV⟩ := exists_orthogonal_diag_realIncreasingEigenvalues B hB
  set x := realIncreasingEigenvalues A hA
  set y := realIncreasingEigenvalues B hB
  set Q : Matrix (Fin N) (Fin N) ℝ := U.1ᵀ * V.1
  have hQU : Q ∈ Matrix.unitaryGroup (Fin N) ℝ := (U⁻¹ * V).2
  have hQQt : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hQU
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQU
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have htr : (A * B).trace = ∑ i : Fin N, ∑ j : Fin N, (Q i j) ^ 2 * x i * y j := by
    rw [hU, hV]
    have h1 : (U.1 * Matrix.diagonal x * U.1ᵀ * (V.1 * Matrix.diagonal y * V.1ᵀ)).trace =
        (Matrix.diagonal x * Q * Matrix.diagonal y * Qᵀ).trace := by
      have hQt : Qᵀ = V.1ᵀ * U.1 := by simp [Q, Matrix.transpose_mul]
      calc (U.1 * Matrix.diagonal x * U.1ᵀ * (V.1 * Matrix.diagonal y * V.1ᵀ)).trace
          = (V.1ᵀ * (U.1 * Matrix.diagonal x * U.1ᵀ * V.1 * Matrix.diagonal y)).trace := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (Matrix.diagonal x * (U.1ᵀ * V.1) * Matrix.diagonal y * (V.1ᵀ * U.1)).trace := by
            rw [show V.1ᵀ * (U.1 * Matrix.diagonal x * U.1ᵀ * V.1 * Matrix.diagonal y) =
                (V.1ᵀ * U.1) * (Matrix.diagonal x * (U.1ᵀ * V.1) * Matrix.diagonal y) by
              simp only [Matrix.mul_assoc]]
            exact Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal x * Q * Matrix.diagonal y * Qᵀ).trace := by
            simp only [Q, hQt]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hleft : (Matrix.diagonal x * Q * Matrix.diagonal y) i j = x i * Q i j * y j := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have : (∑ a, (∑ b, Matrix.diagonal x i b * Q b a) * Matrix.diagonal y a j) =
        (Matrix.diagonal x * Q * Matrix.diagonal y) i j := by
      simp [Matrix.mul_apply]
    rw [this, hleft]
    ring
  rw [htr]
  refine sum_doubly_stochastic_mul_le (P := fun i j ↦ (Q i j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun i ↦ ?_) (fun j ↦ ?_)
    (monotone_realIncreasingEigenvalues A hA) (monotone_realIncreasingEigenvalues B hB)
  · have h := congr_fun (congr_fun hQQt i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa only [sq] using h
  · have h := congr_fun (congr_fun hQtQ j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa only [sq] using h

/-- **Hoffman--Wielandt inequality** for real symmetric matrices:
`∑ k, (λ_k(A) - λ_k(B))² ≤ Tr((A - B)²)`. -/
theorem hoffman_wielandt_realSym {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin N,
        (realIncreasingEigenvalues A hA k - realIncreasingEigenvalues B hB k) ^ 2 ≤
      ((A - B) ^ 2).trace := by
  have htr_sub : ((A - B) ^ 2).trace = (A ^ 2).trace + (B ^ 2).trace - 2 * (A * B).trace := by
    have hsq : (A - B) ^ 2 = A ^ 2 - A * B - B * A + B ^ 2 := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
    ring
  have hexp : ∑ k : Fin N,
      (realIncreasingEigenvalues A hA k - realIncreasingEigenvalues B hB k) ^ 2 =
      (∑ k : Fin N, (realIncreasingEigenvalues A hA k) ^ 2) +
        (∑ k : Fin N, (realIncreasingEigenvalues B hB k) ^ 2) -
        2 * ∑ k : Fin N, realIncreasingEigenvalues A hA k * realIncreasingEigenvalues B hB k := by
    have hpt (k : Fin N) :
        (realIncreasingEigenvalues A hA k - realIncreasingEigenvalues B hB k) ^ 2 =
          (realIncreasingEigenvalues A hA k) ^ 2 + (realIncreasingEigenvalues B hB k) ^ 2 -
            2 * (realIncreasingEigenvalues A hA k * realIncreasingEigenvalues B hB k) := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, htr_sub, trace_sq_eq_sum_realIncreasingEigenvalues_sq A hA,
    trace_sq_eq_sum_realIncreasingEigenvalues_sq B hB]
  linarith [trace_mul_le_sum_realIncreasingEigenvalues A B hA hB]

/-- Frobenius squared norm on `SymCoord N`: `Tr((realSymOfCoord c)²)`. -/
def symFrobSq {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∑ i : Fin N, (c.1 i) ^ 2) +
    2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2

/-- Definitional expansion of `ProbabilityTheory.symFrobSq`. -/
theorem symFrobSq_def {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symFrobSq c =
      (∑ i : Fin N, (c.1 i) ^ 2) +
        2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 := (rfl)

/-- `symFrobSq c` equals `Tr((realSymOfCoord c)²)`. -/
theorem symFrobSq_eq_trace_sq {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symFrobSq c = (realSymOfCoord c ^ 2).trace := by
  rw [symFrobSq_def, trace_sq_realSymOfCoord]

/-- `symFrobSq c` is nonnegative. -/
theorem symFrobSq_nonneg {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ symFrobSq c := by
  rw [symFrobSq_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Coordinate-space Hoffman--Wielandt inequality. -/
theorem hoffman_wielandt_symCoord {N : ℕ}
    (a b : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ∑ k : Fin N,
        (realIncreasingEigenvalues (realSymOfCoord a) (isHermitian_realSymOfCoord a) k -
          realIncreasingEigenvalues (realSymOfCoord b) (isHermitian_realSymOfCoord b) k) ^ 2 ≤
      symFrobSq (a - b) := by
  have hsub : realSymOfCoord (a - b) = realSymOfCoord a - realSymOfCoord b := by
    have h1 : a - b = a + (-1 : ℝ) • b := by ext i <;> simp [sub_eq_add_neg]
    rw [h1, realSymOfCoord_add, realSymOfCoord_smul]
    simp [sub_eq_add_neg]
  rw [symFrobSq_eq_trace_sq, hsub]
  exact hoffman_wielandt_realSym _ _ (isHermitian_realSymOfCoord a) (isHermitian_realSymOfCoord b)

/-- Matrix-coordinate quadratic localization weight
`W_A(c) = (A / 2) * ∑ k, (λ_k(c) - classicalIncLoc N k)²`. -/
def matLocWeight (N : ℕ) (A : ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (A / 2) * ∑ k : Fin N,
    (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
      classicalIncLoc N k) ^ 2

/-- Definitional expansion of `ProbabilityTheory.matLocWeight`. -/
theorem matLocWeight_def (N : ℕ) (A : ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    matLocWeight N A c =
      (A / 2) * ∑ k : Fin N,
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
          classicalIncLoc N k) ^ 2 := (rfl)

/-- Continuity of `matLocWeight N A`. -/
theorem continuous_matLocWeight (N : ℕ) (A : ℝ) :
    Continuous (matLocWeight N A) := by
  have heq : matLocWeight N A = fun c ↦
      (A / 2) * ∑ k : Fin N,
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
          classicalIncLoc N k) ^ 2 := funext (matLocWeight_def N A)
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (((continuous_apply k).comp (continuous_realIncreasingEigenvalues N)).sub continuous_const).pow
      2)

/-- Exact difference bound for `matLocWeight N A` from Hoffman--Wielandt and Cauchy--Schwarz. -/
theorem abs_matLocWeight_sub_le {N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (c h : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |matLocWeight N A (c + h) - matLocWeight N A c| ≤
      A * Real.sqrt (symFrobSq h) *
          Real.sqrt (∑ k : Fin N,
            (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
              classicalIncLoc N k) ^ 2) +
        (A / 2) * symFrobSq h := by
  set x := realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  set y := realIncreasingEigenvalues (realSymOfCoord (c + h)) (isHermitian_realSymOfCoord (c + h))
  set γ := classicalIncLoc N
  have hhw : ∑ k : Fin N, (y k - x k) ^ 2 ≤ symFrobSq h := by
    have := hoffman_wielandt_symCoord (c + h) c
    simpa only [add_sub_cancel_left] using this
  have hdiff : matLocWeight N A (c + h) - matLocWeight N A c =
      A * (∑ k : Fin N, (y k - x k) * (x k - γ k)) +
        (A / 2) * ∑ k : Fin N, (y k - x k) ^ 2 := by
    rw [matLocWeight_def, matLocWeight_def]
    have hpt (k : Fin N) :
        (y k - γ k) ^ 2 - (x k - γ k) ^ 2 =
          2 * ((y k - x k) * (x k - γ k)) + (y k - x k) ^ 2 := by ring
    calc (A / 2) * ∑ k, (y k - γ k) ^ 2 - (A / 2) * ∑ k, (x k - γ k) ^ 2
        = (A / 2) * ∑ k, ((y k - γ k) ^ 2 - (x k - γ k) ^ 2) := by
          rw [← mul_sub, Finset.sum_sub_distrib]
      _ = (A / 2) * ∑ k, (2 * ((y k - x k) * (x k - γ k)) + (y k - x k) ^ 2) := by
          simp_rw [hpt]
      _ = (A / 2) * (2 * (∑ k, (y k - x k) * (x k - γ k)) + ∑ k, (y k - x k) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = A * (∑ k, (y k - x k) * (x k - γ k)) + (A / 2) * ∑ k, (y k - x k) ^ 2 := by ring
  have hcs : |∑ k : Fin N, (y k - x k) * (x k - γ k)| ≤
      Real.sqrt (∑ k : Fin N, (y k - x k) ^ 2) *
        Real.sqrt (∑ k : Fin N, (x k - γ k) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ y k - x k) (fun k ↦ x k - γ k)
    have hnn1 : 0 ≤ ∑ k : Fin N, (y k - x k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ k : Fin N, (x k - γ k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact Real.abs_le_sqrt hsq
  have hsqrt_hw : Real.sqrt (∑ k : Fin N, (y k - x k) ^ 2) ≤ Real.sqrt (symFrobSq h) :=
    Real.sqrt_le_sqrt hhw
  rw [hdiff]
  calc |A * (∑ k, (y k - x k) * (x k - γ k)) + (A / 2) * ∑ k, (y k - x k) ^ 2|
      ≤ |A * (∑ k, (y k - x k) * (x k - γ k))| + |(A / 2) * ∑ k, (y k - x k) ^ 2| :=
        abs_add_le _ _
    _ = A * |∑ k, (y k - x k) * (x k - γ k)| + (A / 2) * ∑ k, (y k - x k) ^ 2 := by
        have hnn : 0 ≤ ∑ k : Fin N, (y k - x k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [abs_mul A _, abs_of_nonneg hA, abs_mul (A / 2) _,
          abs_of_nonneg (by positivity : 0 ≤ A / 2), abs_of_nonneg hnn]
    _ ≤ A * (Real.sqrt (∑ k, (y k - x k) ^ 2) * Real.sqrt (∑ k, (x k - γ k) ^ 2)) +
          (A / 2) * symFrobSq h := by
        refine add_le_add (mul_le_mul_of_nonneg_left hcs hA)
          (mul_le_mul_of_nonneg_left hhw (by positivity))
    _ ≤ A * Real.sqrt (symFrobSq h) * Real.sqrt (∑ k, (x k - γ k) ^ 2) +
          (A / 2) * symFrobSq h := by
        rw [mul_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA) le_rfl
        exact mul_le_mul_of_nonneg_right hsqrt_hw (Real.sqrt_nonneg _)

/-- Quadratic growth bound for `matLocWeight N A` under perturbations:
`matLocWeight N A (c + h) ≤ 2 * matLocWeight N A c + A * symFrobSq h`. -/
theorem matLocWeight_add_le {N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (c h : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    matLocWeight N A (c + h) ≤ 2 * matLocWeight N A c + A * symFrobSq h := by
  set x := realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  set y := realIncreasingEigenvalues (realSymOfCoord (c + h)) (isHermitian_realSymOfCoord (c + h))
  set γ := classicalIncLoc N
  have hhw : ∑ k : Fin N, (y k - x k) ^ 2 ≤ symFrobSq h := by
    have := hoffman_wielandt_symCoord (c + h) c
    simpa only [add_sub_cancel_left] using this
  have hpt (k : Fin N) : (y k - γ k) ^ 2 ≤ 2 * (x k - γ k) ^ 2 + 2 * (y k - x k) ^ 2 := by
    nlinarith [sq_nonneg ((x k - γ k) - (y k - x k))]
  rw [matLocWeight_def, matLocWeight_def]
  calc (A / 2) * ∑ k, (y k - γ k) ^ 2
      ≤ (A / 2) * ∑ k, (2 * (x k - γ k) ^ 2 + 2 * (y k - x k) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity)
    _ = A * ∑ k, (x k - γ k) ^ 2 + A * ∑ k, (y k - x k) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * ((A / 2) * ∑ k, (x k - γ k) ^ 2) + A * symFrobSq h := by
        have := mul_le_mul_of_nonneg_left hhw hA
        linarith

/-- Global quadratic growth bound `∑ k, (λ_k(c) - γ_k)² ≤ 2 * symFrobSq c + 8 * N`. -/
theorem sum_eigenvalue_sub_classical_sq_le {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ∑ k : Fin N,
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
          classicalIncLoc N k) ^ 2 ≤
      2 * symFrobSq c + 8 * (N : ℝ) := by
  have htr : ∑ k : Fin N,
      (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k) ^ 2 =
      symFrobSq c := by
    rw [symFrobSq_eq_trace_sq,
      trace_sq_eq_sum_realIncreasingEigenvalues_sq _ (isHermitian_realSymOfCoord c)]
  have hpt (k : Fin N) :
      (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
        classicalIncLoc N k) ^ 2 ≤
      2 * (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k) ^ 2 +
        8 := by
    have hγ := classicalIncLoc_mem_Ioo N k
    have hγsq : (classicalIncLoc N k) ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
    nlinarith [sq_nonneg (realIncreasingEigenvalues (realSymOfCoord c)
      (isHermitian_realSymOfCoord c) k + classicalIncLoc N k)]
  calc ∑ k : Fin N,
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c) k -
          classicalIncLoc N k) ^ 2
      ≤ ∑ k : Fin N,
          (2 * (realIncreasingEigenvalues (realSymOfCoord c)
            (isHermitian_realSymOfCoord c) k) ^ 2 + 8) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = 2 * symFrobSq c + 8 * (N : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

end ProbabilityTheory
