/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.OrthogonalHaar

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Exact Product-of-Betas Law for Truncated Orthogonal Gram Determinants

This module proves under standard Lean axioms the exact distribution of the truncated Gram
determinant `((truncBlock hk R)ᵀ * truncBlock hk R).det` for `R ~ haarProbMeasure (n + l)` as the
product of `k` independent `ProbabilityTheory.betaMeasure ((n - j) / 2) (l / 2)` random variables
(`j = 0, ..., k - 1`), establishes almost-sure `(0, 1)` bounds, square invertibility, and the
`l = 0` boundary identity, and verifies concrete low-dimensional witnesses on `O(3)` and `O(2)`.

## Main results

- `Matrix.OrthogonalGroup.map_det_truncBlock_haarProbMeasure`: exact product-of-Betas law
  for `((truncBlock hk R)ᵀ * truncBlock hk R).det` when `k ≤ n` and `1 ≤ l`.
- `Matrix.OrthogonalGroup.det_truncBlock_nonneg`,
  `Matrix.OrthogonalGroup.ae_det_truncBlock_pos`,
  `Matrix.OrthogonalGroup.ae_det_truncBlock_lt_one`,
  `Matrix.OrthogonalGroup.ae_det_truncBlock_mem_Ioo`,
  `Matrix.OrthogonalGroup.ae_det_topLeftSubblock_ne_zero`: nonnegativity, strict `(0, 1)`
  bounds, and almost-sure invertibility of the square top-left `n × n` block.
- `Matrix.OrthogonalGroup.truncBlock_transpose_mul_eq_one_of_zero`,
  `Matrix.OrthogonalGroup.det_truncBlock_eq_one_of_zero`,
  `Matrix.OrthogonalGroup.map_det_truncBlock_haarProbMeasure_zero`: `l = 0` boundary
  identities.
- `Matrix.OrthogonalGroup.map_det_truncBlock_two_one_one`,
  `Matrix.OrthogonalGroup.integral_det_truncBlock_two_one_one`,
  `Matrix.OrthogonalGroup.map_det_topLeftSubblock_sq_two_one`,
  `Matrix.OrthogonalGroup.integral_det_topLeftSubblock_sq_two_one`,
  `Matrix.OrthogonalGroup.det_truncBlock_two_zero`: low-dimensional and boundary
  witnesses.

## References

- R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, John Wiley & Sons, New York, 1982,
  doi:10.1002/9780470316559.
- P. J. Forrester, *Log-Gases and Random Matrices* (LMS-34), Princeton University Press, Princeton,
  2010, doi:10.1515/9781400835416.
- E. S. Meckes, *The Random Matrix Theory of the Classical Compact Groups*, Cambridge University
  Press, Cambridge, 2019, doi:10.1017/9781108303453.
- K. Życzkowski and H.-J. Sommers, *Truncations of random unitary matrices*, J. Phys. A **33**
  (2000), 2045–2057, doi:10.1088/0305-4470/33/10/307.

## Tags

orthogonal group, Haar measure, Gram determinant, Beta distribution, random matrices
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set ProbabilityTheory

namespace Matrix.OrthogonalGroup

private lemma det_transpose_mul_of_block {m k : ℕ} {r₀ s₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (b : Fin k → ℝ) (T : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ)
    (h00 : B 0 0 = r₀) (hs0 : ∀ i : Fin m, B i.succ 0 = 0)
    (h0s : ∀ j : Fin k, B 0 j.succ = s₀ * b j)
    (hss : ∀ (i : Fin m) (j : Fin k), B i.succ j.succ = T i j) :
    (Bᵀ * B).det = r₀ ^ 2 * (Tᵀ * T).det := by
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  have he0 : ∀ i0 : Fin 1, e (Sum.inl i0) = 0 := fun i0 ↦ by
    fin_cases i0; exact Fin.ext (by simp [e])
  have hej : ∀ j : Fin k, e (Sum.inr j) = j.succ := fun j ↦ Fin.ext (by simp [e])
  let A₁₂ : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j ↦ r₀⁻¹ * s₀ * b j
  let A₂₁ : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ ↦ r₀ * s₀ * b i
  let A₂₂ : Matrix (Fin k) (Fin k) ℝ := Tᵀ * T + Matrix.of (fun i j ↦ s₀ ^ 2 * b i * b j)
  let D : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ r₀ ^ 2) 0 0 1
  let M_blk : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) A₁₂ A₂₁ A₂₂
  have hD_mul : D * M_blk =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ r₀ ^ 2)
        ((Matrix.diagonal fun _ : Fin 1 ↦ r₀ ^ 2) * A₁₂) A₂₁ A₂₂ := by
    dsimp [D, M_blk]; rw [Matrix.fromBlocks_multiply]; simp
  have hblocks : Matrix.reindex e.symm e.symm (Bᵀ * B) = D * M_blk := by
    rw [hD_mul]; ext p q; rcases p with i0 | i <;> rcases q with j0 | j
    · fin_cases i0; fin_cases j0
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he0,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h00, hs0, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
      ring
    · fin_cases i0
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he0, hej,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h00, hs0, h0s, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A₁₂, Matrix.of_apply]
      field_simp [hr₀]
    · fin_cases j0
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he0, hej,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h00, hs0, h0s, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₂₁, A₂₁, Matrix.of_apply]
      ring
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hej,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, h0s, hss,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply, A₂₂]
      ring
  have hschur : A₂₂ - A₂₁ * A₁₂ = Tᵀ * T := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      A₂₂, A₂₁, A₁₂, Matrix.add_apply, Matrix.of_apply]
    have hmul : (r₀ * s₀ * b i) * (r₀⁻¹ * s₀ * b j) = s₀ ^ 2 * b i * b j := by
      field_simp [hr₀]
    rw [hmul, add_sub_cancel_right]
  have hdetD : D.det = r₀ ^ 2 := by
    simp only [D, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_one, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  rw [← Matrix.det_reindex_self e.symm (Bᵀ * B), hblocks, Matrix.det_mul, hdetD,
    Matrix.det_fromBlocks_one₁₁, hschur]

private def shiftTop (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) : Equiv.Perm (Fin m) where
  toFun x :=
    if h1 : x.val + 1 < n then ⟨x.val + 1, Nat.lt_of_lt_of_le h1 hnm⟩
    else if _ : x.val + 1 = n then ⟨0, Nat.lt_of_lt_of_le hn hnm⟩ else x
  invFun x :=
    if _ : x.val = 0 then ⟨n - 1, by omega⟩
    else if _ : x.val < n then ⟨x.val - 1, by have := x.isLt; omega⟩ else x
  left_inv x := by
    have := x.isLt
    ext; dsimp only
    split_ifs <;> simp_all <;> omega
  right_inv x := by
    have := x.isLt
    ext; dsimp only
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]
      split_ifs <;> simp_all
    · by_cases h1 : x.val < n
      · simp only [h0, ↓reduceDIte, h1]
        split_ifs <;> simp_all <;> omega
      · simp only [h0, ↓reduceDIte, h1]
        split_ifs <;> simp_all <;> omega

private lemma shiftTop_symm_succ (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (i : Fin (n - 1)) :
    (shiftTop n m hn hnm).symm ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
  have hi : i.val < n - 1 := i.isLt
  ext; change ((shiftTop n m hn hnm).invFun ⟨i.val + 1, by omega⟩).val = i.val
  dsimp only [shiftTop]
  split_ifs <;> simp_all
  omega

private lemma topRows_split_mul_transpose {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    let x₀ : Fin n → ℝ := fun i ↦
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨0, by omega⟩
    let M : Matrix (Fin n) (Fin (n + l - 1)) ℝ := Matrix.of fun i q ↦
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨q.val + 1, by omega⟩
    M * Mᵀ = 1 - Matrix.vecMulVec x₀ x₀ := by
  intro x₀ M
  have hRRt := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2
  let e_split : Fin ((n + l - 1) + 1) ≃ Fin (n + l) :=
    finCongr (by omega : (n + l - 1) + 1 = n + l)
  ext i j
  have hij := congrFun (congrFun hRRt (Fin.castAdd l i)) (Fin.castAdd l j)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e_split, Fin.sum_univ_succ] at hij
  have h0 : e_split 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hs : ∀ q : Fin (n + l - 1), e_split q.succ = ⟨q.val + 1, by omega⟩ :=
    fun q ↦ Fin.ext (by simp [e_split])
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, M, Matrix.of_apply, x₀]
  simp only [h0, hs, Matrix.transpose_apply, Matrix.one_apply, Fin.castAdd_inj] at hij
  linarith

private lemma exists_orth_diag_decomp {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ)
    (hr₂ : (∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
      (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2) ∈ Set.Ioo (0 : ℝ) 1) :
    let x₀ : Fin n → ℝ := fun i ↦
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨0, by omega⟩
    let M : Matrix (Fin n) (Fin (n + l - 1)) ℝ := Matrix.of fun i q ↦
      (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨q.val + 1, by omega⟩
    let r₀ := Real.sqrt (∑ i : Fin n, (x₀ i) ^ 2)
    let s₀ := Real.sqrt (1 - ∑ i : Fin n, (x₀ i) ^ 2)
    ∃ (U : Matrix.orthogonalGroup (Fin n) ℝ)
      (V : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ),
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀ = r₀ • (Pi.single ⟨0, hn⟩ (1 : ℝ)) ∧
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M =
        Matrix.diagonal (Function.update 1 ⟨0, hn⟩ s₀) *
          (V : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ).submatrix
            (Fin.castLE (by omega : n ≤ n + l - 1)) id := by
  intro x₀ M r₀ s₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr₂.1
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (sub_pos.mpr hr₂.2)
  have hr₀_sq : r₀ ^ 2 = ∑ i : Fin n, (x₀ i) ^ 2 := Real.sq_sqrt hr₂.1.le
  have hs₀_sq : s₀ ^ 2 = 1 - ∑ i : Fin n, (x₀ i) ^ 2 := Real.sq_sqrt (sub_pos.mpr hr₂.2).le
  have hx₀_norm : ‖WithLp.toLp 2 x₀‖ = r₀ := by rw [EuclideanSpace.norm_eq]; simp [r₀, x₀]
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨r₀⁻¹ • WithLp.toLp 2 x₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
        hx₀_norm, inv_mul_cancel₀ hr₀_pos.ne']⟩
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq (Matrix.orthogonalGroup (Fin n) ℝ) e₀ u
  have hU_mulVec : (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ) = r₀⁻¹ • x₀ := by
    have h1 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (z : EuclideanSpace ℝ (Fin n)).ofLp) hU
    change (actSphere U e₀ : EuclideanSpace ℝ (Fin n)).ofLp = r₀⁻¹ • x₀ at h1
    rw [coe_actSphere, toLinearIsometryEquiv_apply, WithLp.ofLp_toLp] at h1
    simpa [e₀, EuclideanSpace.single] using h1
  have hUtU := (Matrix.mem_orthogonalGroup_iff' _ _).mp U.2
  have hUt_mulVec : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀ = r₀ • Pi.single ⟨0, hn⟩ (1 : ℝ) := by
    have hx₀_eq : x₀ = r₀ • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ)) := by
      rw [hU_mulVec, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    calc (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀
        = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ
            (r₀ • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ))) :=
          congrArg (fun v ↦ (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ v) hx₀_eq
      _ = r₀ • (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = r₀ • Pi.single ⟨0, hn⟩ (1 : ℝ) := by rw [hUtU, Matrix.one_mulVec]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Function.update 1 ⟨0, hn⟩ s₀⁻¹)
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Function.update 1 ⟨0, hn⟩ s₀)
  have hDinv_D : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi, mul_inv_cancel₀ hs₀_pos.ne']
  have hMMt : M * Mᵀ = 1 - Matrix.vecMulVec x₀ x₀ := topRows_split_mul_transpose hn hl R
  have hUM_prod : ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M) *
      ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M)ᵀ =
      Matrix.diagonal (Function.update 1 ⟨0, hn⟩ (s₀ ^ 2)) := by
    have hvec : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (1 - Matrix.vecMulVec x₀ x₀) *
        (U : Matrix (Fin n) (Fin n) ℝ) =
        1 - Matrix.vecMulVec ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀)
          ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUtU]
      congr 1; ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change (U : Matrix (Fin n) (Fin n) ℝ) q a * (x₀ q * x₀ p) *
          (U : Matrix (Fin n) (Fin n) ℝ) p b =
        (U : Matrix (Fin n) (Fin n) ℝ) q a * x₀ q *
          ((U : Matrix (Fin n) (Fin n) ℝ) p b * x₀ p)
      ac_rfl
    calc ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M)ᵀ
        = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (M * Mᵀ) * (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc M]; simp only [Matrix.mul_assoc]
      _ = 1 - Matrix.vecMulVec ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀)
            ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀) := by rw [hMMt, hvec]
      _ = Matrix.diagonal (Function.update 1 ⟨0, hn⟩ (s₀ ^ 2)) := by
          rw [hUt_mulVec]; ext a b
          by_cases ha : a = ⟨0, hn⟩ <;> by_cases hb : b = ⟨0, hn⟩
          · subst ha; subst hb
            simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
              Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Matrix.diagonal_apply_eq,
              Function.update_self, hs₀_sq, ← sq, hr₀_sq]
          · subst ha
            simp only [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hb), Matrix.vecMulVec_apply,
              Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hb, smul_eq_mul, mul_zero,
              sub_zero, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
          · subst hb
            simp only [Matrix.sub_apply, Matrix.one_apply_ne ha, Matrix.vecMulVec_apply,
              Pi.smul_apply, Pi.single_eq_of_ne ha, smul_eq_mul, mul_zero, zero_mul, sub_zero,
              Matrix.diagonal_apply_ne _ ha]
          · by_cases hab : a = b
            · subst hab
              simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
                Pi.smul_apply, Pi.single_eq_of_ne ha, smul_eq_mul, mul_zero, sub_zero,
                Matrix.diagonal_apply_eq, Function.update_of_ne ha, Pi.one_apply]
            · simp only [Matrix.sub_apply, Matrix.one_apply_ne hab, Matrix.vecMulVec_apply,
                Pi.smul_apply, Pi.single_eq_of_ne ha, smul_eq_mul, mul_zero, zero_mul, sub_zero,
                Matrix.diagonal_apply_ne _ hab]
  let W : Matrix (Fin n) (Fin (n + l - 1)) ℝ := D * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M)
  have hWWt : W * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc W * Wᵀ = D * (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M) *
          ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M)ᵀ) * Dᵀ := by
          dsimp [W]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ * M)]
          simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal (Function.update 1 ⟨0, hn⟩ (s₀ ^ 2)) * D := by
          rw [hUM_prod, Matrix.diagonal_transpose]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i; by_cases hi : i = ⟨0, hn⟩
          · subst hi; simp; field_simp [hs₀_pos.ne']
          · simp [hi]
  obtain ⟨Vmat, hVmat_orth, hVmat_sub⟩ :=
    Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq W
      (Fin.castLE_injective (by omega : n ≤ n + l - 1)) hWWt
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hVmat_orth
  refine ⟨U, ⟨Vmat, (Matrix.mem_orthogonalGroup_iff _ _).mpr hVmat_orth⟩, hUt_mulVec, ?_⟩
  calc (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M
      = (Dinv * D) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M) := by rw [hDinv_D, Matrix.one_mul]
    _ = Dinv * W := by dsimp [W]; rw [Matrix.mul_assoc]
    _ = Dinv * Vmat.submatrix (Fin.castLE (by omega : n ≤ n + l - 1)) id := by rw [hVmat_sub]

private lemma exists_det_truncBlock_mul_fromBlocksTail_eq {n k l : ℕ} [NeZero (n + l)]
    (hk1 : k + 1 ≤ n) (hl : 1 ≤ l) (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ)
    (hr₂ : (∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
      (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ g : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ,
      ∀ H : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ,
        ((truncBlock hk1 (R * fromBlocksTail (n + l) (g * H)))ᵀ *
          truncBlock hk1 (R * fromBlocksTail (n + l) (g * H))).det =
          (∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
            (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2) *
          ((truncBlock (by omega : k ≤ n - 1)
              (congrEquiv (by omega : n + l - 1 = (n - 1) + l) H))ᵀ *
            truncBlock (by omega : k ≤ n - 1)
              (congrEquiv (by omega : n + l - 1 = (n - 1) + l) H)).det := by
  have hn : 1 ≤ n := by omega
  obtain ⟨U, V, hUt_mulVec, hUM_eq⟩ := exists_orth_diag_decomp hn hl R hr₂
  set r₂ := ∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
    (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2
  set r₀ := Real.sqrt r₂
  set s₀ := Real.sqrt (1 - r₂)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr₂.1
  have hr₀_sq : r₀ ^ 2 = r₂ := Real.sq_sqrt hr₂.1.le
  set x₀ : Fin n → ℝ := fun i ↦
    (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨0, by omega⟩
  set M : Matrix (Fin n) (Fin (n + l - 1)) ℝ := Matrix.of fun i q ↦
    (R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ) (Fin.castAdd l i) ⟨q.val + 1, by omega⟩
  let σ : Equiv.Perm (Fin (n + l - 1)) := shiftTop n (n + l - 1) hn (by omega)
  let P : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ :=
    ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  refine ⟨V⁻¹ * P⁻¹, fun H ↦ ?_⟩
  let H' : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ := P⁻¹ * H
  have hH'_entry : ∀ a b : Fin (n + l - 1),
      (H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) a b =
        (H : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) (σ.symm a) b := fun a b ↦ by
    have hPinv : ((P⁻¹ : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ) :
        Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) = Equiv.Perm.permMatrix ℝ σ⁻¹ := by
      change (P : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ)ᵀ = Equiv.Perm.permMatrix ℝ σ⁻¹
      exact Matrix.transpose_permMatrix σ
    have hmul : (H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) =
        (σ⁻¹).permMatrix ℝ * (H : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) := by
      dsimp [H']; change (P⁻¹ : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ).1 * H.1 = _
      rw [hPinv]
    rw [hmul]
    exact congrFun (Matrix.permMatrix_mulVec (R := ℝ) σ⁻¹
      (v := (H : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ).col b)) a
  let e_split : Fin ((n + l - 1) + 1) ≃ Fin (n + l) :=
    finCongr (by omega : (n + l - 1) + 1 = n + l)
  have he0 : e_split 0 = (0 : Fin (n + l)) := Fin.ext rfl
  have hes : ∀ q : Fin (n + l - 1), e_split q.succ = ⟨q.val + 1, by omega⟩ :=
    fun q ↦ Fin.ext (by simp [e_split])
  let K : Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ := V⁻¹ * P⁻¹ * H
  let A := truncBlock hk1 (R * fromBlocksTail (n + l) K)
  let B0 : Matrix (Fin n) (Fin (k + 1)) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * A
  have hUUt := (Matrix.mem_orthogonalGroup_iff _ _).mp U.2
  have hBA : B0ᵀ * B0 = Aᵀ * A := by
    calc B0ᵀ * B0
        = Aᵀ * ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * A := by
          dsimp [B0]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
            Matrix.mul_assoc Aᵀ]
      _ = Aᵀ * A := by rw [hUUt, Matrix.mul_one]
  let e_n : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  let B : Matrix (Fin ((n - 1) + 1)) (Fin (k + 1)) ℝ := B0.submatrix e_n id
  have hBB : Bᵀ * B = B0ᵀ * B0 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, B]
    exact Equiv.sum_comp e_n (fun i ↦ B0 i a * B0 i b)
  have hA0 : ∀ i : Fin n, A i 0 = x₀ i := fun i ↦ by
    simp only [A, truncBlock_apply, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, x₀]
    rw [show Fin.castAdd l (Fin.castLE hk1 (0 : Fin (k + 1))) = (0 : Fin (n + l)) from
        Fin.ext rfl, ← Equiv.sum_comp e_split, Fin.sum_univ_succ]
    simp only [he0, hes, fromBlocksTail_apply_zero_zero, fromBlocksTail_apply_succ_zero,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  have hA_succ : ∀ (i : Fin n) (j : Fin k),
      A i j.succ = (M * (K : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ))
        i ⟨j.val, by omega⟩ := fun i j ↦ by
    simp only [A, truncBlock_apply, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    let j' : Fin (n + l - 1) := ⟨j.val, by omega⟩
    rw [show Fin.castAdd l (Fin.castLE hk1 j.succ) = ⟨j'.val + 1, by omega⟩ from
        Fin.ext (by simp [j']), ← Equiv.sum_comp e_split, Fin.sum_univ_succ, he0,
      fromBlocksTail_apply_zero_succ (n + l) K j', mul_zero, zero_add]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [hes q, fromBlocksTail_apply_succ_succ (n + l) K q j']; rfl
  have hB0_0 : ∀ i : Fin n, B0 i 0 = r₀ * (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i := fun i ↦ by
    have hmul : B0 i 0 = ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x₀) i := by
      dsimp [B0, Matrix.mulVec, dotProduct]; simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hA0 p]; rfl
    rw [hmul, hUt_mulVec]; rfl
  have hB0_succ : ∀ (i : Fin n) (j : Fin k),
      B0 i j.succ = (Function.update (1 : Fin n → ℝ) ⟨0, hn⟩ s₀ i) *
        (H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) ⟨i.val, by omega⟩
          ⟨j.val, by omega⟩ := fun i j ↦ by
    have h1 : B0 i j.succ = ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M *
        (K : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ)) i ⟨j.val, by omega⟩ := by
      dsimp [B0]; rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hA_succ p j]; rfl
    have h2 : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * M *
        (K : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) =
        Matrix.diagonal (Function.update (1 : Fin n → ℝ) ⟨0, hn⟩ s₀) *
          ((H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ).submatrix
            (Fin.castLE (by omega : n ≤ n + l - 1)) id) := by
      rw [hUM_eq, Matrix.mul_assoc]; congr 1; ext a c
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      have hVK : (V : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) *
          (K : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) =
          (H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) := by
        rw [← Matrix.UnitaryGroup.mul_val]; simp [K, H', mul_assoc]
      rw [← hVK, Matrix.mul_apply]
    rw [h1, h2, Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]
    rw [show Fin.castLE (by omega : n ≤ n + l - 1) i = (⟨i.val, by omega⟩ : Fin (n + l - 1)) from
      Fin.ext rfl]
  let b_vec : Fin k → ℝ := fun j ↦
    (H' : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ) ⟨0, by omega⟩ ⟨j.val, by omega⟩
  let T := truncBlock (by omega : k ≤ n - 1)
    (congrEquiv (by omega : n + l - 1 = (n - 1) + l) H)
  have he_n0 : e_n 0 = ⟨0, hn⟩ := Fin.ext rfl
  have he_ns : ∀ i : Fin (n - 1), e_n i.succ ≠ ⟨0, hn⟩ := fun i h ↦ by
    have := congrArg Fin.val h; simp [e_n] at this
  have hdet := det_transpose_mul_of_block hr₀_pos.ne' b_vec T B
    (by dsimp [B]; rw [he_n0, hB0_0]; simp)
    (fun i ↦ by dsimp [B]; rw [hB0_0]; simp [Pi.single_eq_of_ne (he_ns i)])
    (fun j ↦ by dsimp [B]; rw [he_n0, hB0_succ, Function.update_self])
    (fun i j ↦ by
      have hsub_i : (⟨(e_n i.succ).val, by omega⟩ : Fin (n + l - 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext rfl
      have hB_ij : B i.succ j.succ =
          (H : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ)
            ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
        dsimp [B]
        rw [hB0_succ, Function.update_of_ne (he_ns i), Pi.one_apply, one_mul, hsub_i,
          hH'_entry, shiftTop_symm_succ]
      rw [hB_ij]
      have hT_ij : T i j =
          (H : Matrix (Fin (n + l - 1)) (Fin (n + l - 1)) ℝ)
            (Fin.cast (by omega : (n - 1) + l = n + l - 1) (Fin.castAdd l i))
            (Fin.cast (by omega : (n - 1) + l = n + l - 1)
              (Fin.castAdd l (Fin.castLE (by omega : k ≤ n - 1) j))) := rfl
      rw [hT_ij]; rfl)
  rwa [hBB, hBA, hr₀_sq] at hdet

private lemma measurable_det_truncBlock {n k l : ℕ} (hk : k ≤ n) :
    Measurable (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
      ((truncBlock hk R)ᵀ * truncBlock hk R).det) :=
  (((continuous_truncBlock hk).matrix_transpose.matrix_mul
    (continuous_truncBlock hk)).matrix_det).measurable

private lemma isProbabilityMeasure_beta_half_sub {m k l : ℕ} (hk : k ≤ m) (hl : 1 ≤ l)
    (j : Fin k) :
    IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (((m - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)) :=
  ProbabilityTheory.isProbabilityMeasureBeta
    (div_pos (Nat.cast_pos.mpr (by omega)) two_pos)
    (div_pos (Nat.cast_pos.mpr (by omega)) two_pos)

/-- **Truncated orthogonal Gram determinant theorem**: for all `n k l : ℕ` with `hk : k ≤ n` and
`hl : 1 ≤ l`, if `A_k R := truncBlock hk R` is the top-left `n × k` submatrix of
`R ~ haarProbMeasure (n + l)`, then `(A_k R)ᵀ * A_k R` has determinant distributed as the product
of `k` independent Beta random variables with parameters `((n - j) / 2, l / 2)` for
`j = 0, ..., k - 1`. -/
theorem map_det_truncBlock_haarProbMeasure (n k l : ℕ) (hk : k ≤ n) (hl : 1 ≤ l) :
    (haarProbMeasure (n + l)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
          ((truncBlock hk R)ᵀ * truncBlock hk R).det) =
      (Measure.pi fun j : Fin k ↦
          ProbabilityTheory.betaMeasure (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)).map
        (fun y : Fin k → ℝ ↦ ∏ j : Fin k, y j) := by
  induction k generalizing n with
  | zero =>
    have hprob0 : ∀ j : Fin 0, IsProbabilityMeasure (ProbabilityTheory.betaMeasure
        (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)) := fun j ↦ Fin.elim0 j
    have hdet0 : (fun R : Matrix.orthogonalGroup (Fin (n + l)) ℝ ↦
        ((truncBlock hk R)ᵀ * truncBlock hk R).det) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ Matrix.det_isEmpty
    have hprod0 : (fun y : Fin 0 → ℝ ↦ ∏ j : Fin 0, y j) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ Finset.prod_empty
    rw [hdet0, hprod0, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ k ih =>
    have hk_pred : k ≤ n - 1 := by omega
    have hn : 1 ≤ n := by omega
    have hd : NeZero (n + l) := ⟨by omega⟩
    let detGram : Matrix.orthogonalGroup (Fin (n + l)) ℝ → ℝ :=
      fun Q ↦ ((truncBlock hk Q)ᵀ * truncBlock hk Q).det
    let detGram_pred : Matrix.orthogonalGroup (Fin ((n - 1) + l)) ℝ → ℝ :=
      fun Q' ↦ ((truncBlock hk_pred Q')ᵀ * truncBlock hk_pred Q').det
    let r₂ : Matrix.orthogonalGroup (Fin (n + l)) ℝ → ℝ :=
      fun R ↦ ∑ i : Fin n, ((R : Matrix (Fin (n + l)) (Fin (n + l)) ℝ)
        (Fin.castAdd l i) ⟨0, by omega⟩) ^ 2
    have hdetGram_meas : Measurable detGram := measurable_det_truncBlock hk
    have hdetGram_pred_meas : Measurable detGram_pred := measurable_det_truncBlock hk_pred
    let Φ : Matrix.orthogonalGroup (Fin (n + l)) ℝ ×
        Matrix.orthogonalGroup (Fin (n + l - 1)) ℝ →
        Matrix.orthogonalGroup (Fin (n + l)) ℝ := fun p ↦ p.1 * fromBlocksTail (n + l) p.2
    have hΦ : Measurable Φ :=
      measurable_fst.mul ((measurable_fromBlocksTail (n + l)).comp measurable_snd)
    let ν_k : Measure ℝ :=
      (Measure.pi fun j : Fin k ↦
          ProbabilityTheory.betaMeasure (((n - 1 - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)).map
        (fun y : Fin k → ℝ ↦ ∏ j : Fin k, y j)
    have h_ih : (haarProbMeasure ((n - 1) + l)).map detGram_pred = ν_k := ih (n - 1) hk_pred
    have hprod_meas : ∀ j : Fin k,
        IsProbabilityMeasure (ProbabilityTheory.betaMeasure
          (((n - 1 - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)) :=
      isProbabilityMeasure_beta_half_sub hk_pred hl
    let μ_full : Fin (k + 1) → Measure ℝ := fun i ↦
      ProbabilityTheory.betaMeasure (((n - i.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)
    have hfull_prob : ∀ i : Fin (k + 1), IsProbabilityMeasure (μ_full i) :=
      isProbabilityMeasure_beta_half_sub hk hl
    ext s hs
    -- Step 1: Rewrite via the coset-free factorization `(R, H) ↦ R * diag(1, H)`.
    have hL1 : ((haarProbMeasure (n + l)).map detGram) s =
        (((haarProbMeasure (n + l)).prod (haarProbMeasure (n + l - 1))).map
          (detGram ∘ Φ)) s := by
      have hfact := congrArg (Measure.map detGram) (map_mul_fromBlocksTail_haarProbMeasure (n + l))
      rw [Measure.map_map hdetGram_meas hΦ] at hfact
      exact congrArg (fun m ↦ m s) hfact.symm
    -- Step 2: Disintegrate the product measure over `R ~ haarProbMeasure (n + l)`.
    have hL2 : (((haarProbMeasure (n + l)).prod (haarProbMeasure (n + l - 1))).map
        (detGram ∘ Φ)) s =
        ∫⁻ R, ((haarProbMeasure (n + l - 1)).map
          (fun H ↦ detGram (R * fromBlocksTail (n + l) H))) s ∂haarProbMeasure (n + l) := by
      rw [Measure.map_apply (hdetGram_meas.comp hΦ) hs,
        Measure.prod_apply (hdetGram_meas.comp hΦ hs)]
      refine lintegral_congr fun R ↦ ?_
      have hH_meas : Measurable (fun H ↦ detGram (R * fromBlocksTail (n + l) H)) :=
        hdetGram_meas.comp (measurable_const_mul R |>.comp (measurable_fromBlocksTail (n + l)))
      rw [Measure.map_apply hH_meas hs]; rfl
    -- Step 3: For a.e. `R`, translate `H` by `g_R` and factor `detGram` as `r₂ R * detGram_pred`.
    have hL3 : ∀ᵐ R ∂haarProbMeasure (n + l),
        ((haarProbMeasure (n + l - 1)).map
          (fun H ↦ detGram (R * fromBlocksTail (n + l) H))) s =
          ν_k ((r₂ R * ·) ⁻¹' s) := by
      filter_upwards [ae_sum_sq_col_zero_mem_Ioo hn hl] with R hR
      obtain ⟨g, hg⟩ := exists_det_truncBlock_mul_fromBlocksTail_eq hk hl R hR
      have hcongr_mp : (haarProbMeasure (n + l - 1)).map
          (congrEquiv (by omega : n + l - 1 = (n - 1) + l)) =
          haarProbMeasure ((n - 1) + l) := map_congrEquiv_haarProbMeasure _
      have hmap_H : (haarProbMeasure (n + l - 1)).map
          (fun H ↦ detGram (R * fromBlocksTail (n + l) H)) = ν_k.map (r₂ R * ·) := by
        calc (haarProbMeasure (n + l - 1)).map (fun H ↦ detGram (R * fromBlocksTail (n + l) H))
            = ((haarProbMeasure (n + l - 1)).map (g * ·)).map
                (fun H ↦ detGram (R * fromBlocksTail (n + l) H)) := by
                rw [map_mul_left_eq_self (haarProbMeasure (n + l - 1)) g]
          _ = (haarProbMeasure (n + l - 1)).map
                (fun H ↦ detGram (R * fromBlocksTail (n + l) (g * H))) := by
                have hmeas1 : Measurable (fun H ↦ detGram (R * fromBlocksTail (n + l) H)) :=
                  hdetGram_meas.comp
                    ((measurable_const_mul R).comp (measurable_fromBlocksTail (n + l)))
                rw [Measure.map_map hmeas1 (measurable_const_mul g)]; rfl
          _ = (haarProbMeasure (n + l - 1)).map (fun H ↦ r₂ R * detGram_pred
                (congrEquiv (by omega : n + l - 1 = (n - 1) + l) H)) := by
                congr 1; funext H; exact hg H
          _ = (((haarProbMeasure (n + l - 1)).map
                (congrEquiv (by omega : n + l - 1 = (n - 1) + l))).map detGram_pred).map
                (r₂ R * ·) := by
                have hm1 : Measurable (fun x : ℝ ↦ r₂ R * x) := measurable_const_mul (r₂ R)
                have hm2 : Measurable (detGram_pred ∘
                    ⇑(congrEquiv (by omega : n + l - 1 = (n - 1) + l))) :=
                  hdetGram_pred_meas.comp (measurable_congrEquiv _)
                change (haarProbMeasure (n + l - 1)).map
                    ((fun x : ℝ ↦ r₂ R * x) ∘ (detGram_pred ∘
                      ⇑(congrEquiv (by omega : n + l - 1 = (n - 1) + l)))) = _
                rw [← Measure.map_map hm1 hm2,
                  ← Measure.map_map hdetGram_pred_meas (measurable_congrEquiv _)]
          _ = ν_k.map (r₂ R * ·) := by rw [hcongr_mp, h_ih]
      rw [hmap_H, Measure.map_apply (measurable_const_mul (r₂ R)) hs]
    -- Step 4: Identify the outer integral with the product law of `Beta(n/2, l/2)` and `ν_k`.
    have hL4 : ∫⁻ R, ((haarProbMeasure (n + l - 1)).map
        (fun H ↦ detGram (R * fromBlocksTail (n + l) H))) s ∂haarProbMeasure (n + l) =
        ((μ_full 0).prod ν_k).map (fun p : ℝ × ℝ ↦ p.1 * p.2) s := by
      rw [lintegral_congr_ae hL3]
      have hset : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := measurable_mul hs
      have hmeas_int : Measurable (fun r : ℝ ↦ ν_k ((r * ·) ⁻¹' s)) := by
        simpa [Function.comp_def, Set.preimage] using measurable_measure_prodMk_left hset
      have hmap_r₂ : (haarProbMeasure (n + l)).map r₂ = μ_full 0 := by
        simpa [μ_full, r₂] using map_sum_sq_col_zero_haarProbMeasure hn hl
      calc ∫⁻ R, ν_k ((r₂ R * ·) ⁻¹' s) ∂haarProbMeasure (n + l)
          = ∫⁻ r, ν_k ((r * ·) ⁻¹' s) ∂((haarProbMeasure (n + l)).map r₂) :=
              (lintegral_map hmeas_int (by fun_prop)).symm
        _ = ∫⁻ r, ν_k ((r * ·) ⁻¹' s) ∂(μ_full 0) := by rw [hmap_r₂]
        _ = ((μ_full 0).prod ν_k) ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := by
              rw [Measure.prod_apply hset]; rfl
        _ = ((μ_full 0).prod ν_k).map (fun p : ℝ × ℝ ↦ p.1 * p.2) s := by
              rw [Measure.map_apply measurable_mul hs]
    -- Step 5: Recombine `μ_full 0` with the `k`-fold tail product `ν_k` via `piFinSuccAbove`.
    have hR : ((μ_full 0).prod ν_k).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        (Measure.pi μ_full).map (fun y : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), y i) := by
      have htail_eq : (fun j : Fin k ↦ μ_full j.succ) =
          (fun j : Fin k ↦ ProbabilityTheory.betaMeasure
            (((n - 1 - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)) := by
        funext j
        have hsub : n - j.succ.val = n - 1 - j.val := by
          change n - (j.val + 1) = n - 1 - j.val; omega
        dsimp only [μ_full]; rw [hsub]
      have hmp_prod : MeasurePreserving (Prod.map id (fun y : Fin k → ℝ ↦ ∏ j : Fin k, y j))
          ((μ_full 0).prod (Measure.pi fun j : Fin k ↦ μ_full j.succ)) ((μ_full 0).prod ν_k) :=
        (MeasurePreserving.id (μ_full 0)).prod ⟨by fun_prop, by simp [ν_k, htail_eq]⟩
      have hmp_pi : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
          ((μ_full 0).prod (Measure.pi fun j : Fin k ↦ μ_full j.succ)) (Measure.pi μ_full) :=
        (MeasureTheory.measurePreserving_piFinSuccAbove μ_full 0).symm
      calc ((μ_full 0).prod ν_k).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
          = (((μ_full 0).prod (Measure.pi fun j : Fin k ↦ μ_full j.succ)).map
              (Prod.map id (fun y : Fin k → ℝ ↦ ∏ j : Fin k, y j))).map
              (fun p : ℝ × ℝ ↦ p.1 * p.2) := by rw [hmp_prod.map_eq]
        _ = ((μ_full 0).prod (Measure.pi fun j : Fin k ↦ μ_full j.succ)).map
              (fun p : ℝ × (Fin k → ℝ) ↦ p.1 * ∏ j : Fin k, p.2 j) := by
                rw [Measure.map_map measurable_mul hmp_prod.measurable]; rfl
        _ = ((μ_full 0).prod (Measure.pi fun j : Fin k ↦ μ_full j.succ)).map
              ((fun y : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), y i) ∘
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm) := by
                congr 1; funext p
                simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
                  Fin.insertNthEquiv, Equiv.coe_fn_mk]
                rw [Fin.prod_univ_succ]; simp
        _ = (Measure.pi μ_full).map (fun y : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), y i) := by
                rw [← Measure.map_map (by fun_prop) hmp_pi.measurable, hmp_pi.map_eq]
    rw [hL1, hL2, hL4, hR]

private lemma ae_pi_beta_mem_Ioo {n k l : ℕ} (hk : k ≤ n) (hl : 1 ≤ l) :
    ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun j : Fin k ↦
        ProbabilityTheory.betaMeasure (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)),
      ∀ j : Fin k, y j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [MeasureTheory.ae_all_iff]; intro j
  have hprob : ∀ i : Fin k, IsProbabilityMeasure (ProbabilityTheory.betaMeasure
      (((n - i.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)) :=
    isProbabilityMeasure_beta_half_sub hk hl
  have hnull : (Measure.pi fun j : Fin k ↦
      ProbabilityTheory.betaMeasure (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2))
      (Function.eval j ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Ioo.compl, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    exact ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _)
  exact ae_iff.mpr hnull

/-- Nonnegativity of `((truncBlock hk R)ᵀ * truncBlock hk R).det` for every `R ∈ O(n + l)`. -/
theorem det_truncBlock_nonneg {n k l : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + l)) ℝ) :
    0 ≤ ((truncBlock hk R)ᵀ * truncBlock hk R).det := by
  simpa using Matrix.det_mul_transpose_nonneg (truncBlock hk R)ᵀ

/-- Almost surely under `haarProbMeasure (n + l)` (`hk : k ≤ n`, `hl : 1 ≤ l`), the truncated
Gram determinant is strictly positive. -/
theorem ae_det_truncBlock_pos {n k l : ℕ} (hk : k ≤ n) (hl : 1 ≤ l) :
    ∀ᵐ R ∂haarProbMeasure (n + l), 0 < ((truncBlock hk R)ᵀ * truncBlock hk R).det := by
  let f : Matrix.orthogonalGroup (Fin (n + l)) ℝ → ℝ :=
    fun R ↦ ((truncBlock hk R)ᵀ * truncBlock hk R).det
  have hprod_pos : ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun j : Fin k ↦
      ProbabilityTheory.betaMeasure (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)),
      0 < ∏ j : Fin k, y j := by
    filter_upwards [ae_pi_beta_mem_Ioo hk hl] with y hy
    exact Finset.prod_pos fun j _ ↦ (hy j).1
  have hnull_R : (haarProbMeasure (n + l)) (f ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_det_truncBlock hk) measurableSet_Ioi.compl,
      map_det_truncBlock_haarProbMeasure n k l hk hl,
      Measure.map_apply (by fun_prop) measurableSet_Ioi.compl]
    exact ae_iff.mp hprod_pos
  exact ae_iff.mpr hnull_R

/-- Almost surely under `haarProbMeasure (n + l)` (`1 ≤ k`, `hk : k ≤ n`, `hl : 1 ≤ l`), the
truncated Gram determinant is strictly less than `1`. -/
theorem ae_det_truncBlock_lt_one {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hl : 1 ≤ l) :
    ∀ᵐ R ∂haarProbMeasure (n + l), ((truncBlock hk R)ᵀ * truncBlock hk R).det < 1 := by
  let f : Matrix.orthogonalGroup (Fin (n + l)) ℝ → ℝ :=
    fun R ↦ ((truncBlock hk R)ᵀ * truncBlock hk R).det
  have hprod_lt : ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun j : Fin k ↦
      ProbabilityTheory.betaMeasure (((n - j.val : ℕ) : ℝ) / 2) ((l : ℝ) / 2)),
      (∏ j : Fin k, y j) < 1 := by
    filter_upwards [ae_pi_beta_mem_Ioo hk hl] with y hy
    simpa only [Finset.prod_const_one] using
      Finset.prod_lt_prod_of_nonempty₀ (f := y) (g := fun _ ↦ (1 : ℝ))
        (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2) ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  have hnull_R : (haarProbMeasure (n + l)) (f ⁻¹' (Set.Iio (1 : ℝ))ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_det_truncBlock hk) measurableSet_Iio.compl,
      map_det_truncBlock_haarProbMeasure n k l hk hl,
      Measure.map_apply (by fun_prop) measurableSet_Iio.compl]
    exact ae_iff.mp hprod_lt
  exact ae_iff.mpr hnull_R

/-- Almost surely under `haarProbMeasure (n + l)` (`1 ≤ k`, `hk : k ≤ n`, `hl : 1 ≤ l`), the
truncated Gram determinant lies strictly in `(0, 1)`. -/
theorem ae_det_truncBlock_mem_Ioo {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hl : 1 ≤ l) :
    ∀ᵐ R ∂haarProbMeasure (n + l),
      ((truncBlock hk R)ᵀ * truncBlock hk R).det ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_det_truncBlock_pos hk hl, ae_det_truncBlock_lt_one hk1 hk hl] with R h0 h1
  exact ⟨h0, h1⟩

/-- In the square case `k = n` (`hl : 1 ≤ l`), `topLeftSubblock n l R` is almost surely
invertible (`det ≠ 0`) under `haarProbMeasure (n + l)`. -/
theorem ae_det_topLeftSubblock_ne_zero {n l : ℕ} (hl : 1 ≤ l) :
    ∀ᵐ R ∂haarProbMeasure (n + l), (topLeftSubblock n l R).det ≠ 0 := by
  filter_upwards [ae_det_truncBlock_pos (le_refl n) hl] with R hpos
  have hsq : ((truncBlock (l := l) le_rfl R)ᵀ * truncBlock (l := l) le_rfl R).det =
      (topLeftSubblock n l R).det ^ 2 := by
    have heq : truncBlock (l := l) le_rfl R = topLeftSubblock n l R := rfl
    rw [heq, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hsq] at hpos
  exact fun h0 ↦ by simp [h0] at hpos

/-- At the `l = 0` boundary (`hk : k ≤ n`), `(truncBlock hk R)ᵀ * truncBlock hk R = 1`
identically for every `R ∈ O(n + 0)`. -/
theorem truncBlock_transpose_mul_eq_one_of_zero {n k : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + 0)) ℝ) :
    (truncBlock (l := 0) hk R)ᵀ * truncBlock (l := 0) hk R = 1 := by
  have hRtR := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2
  ext i j
  have hij := congrFun (congrFun hRtR (Fin.castAdd 0 (Fin.castLE hk i)))
    (Fin.castAdd 0 (Fin.castLE hk j))
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij

@[simp]
theorem det_truncBlock_eq_one_of_zero {n k : ℕ} (hk : k ≤ n)
    (R : Matrix.orthogonalGroup (Fin (n + 0)) ℝ) :
    ((truncBlock (l := 0) hk R)ᵀ * truncBlock (l := 0) hk R).det = 1 := by
  rw [truncBlock_transpose_mul_eq_one_of_zero hk R, Matrix.det_one]

/-- At the `l = 0` boundary (`hk : k ≤ n`), the pushforward of `haarProbMeasure (n + 0)` along
`det ((truncBlock hk R)ᵀ * truncBlock hk R)` is `Measure.dirac 1`. -/
theorem map_det_truncBlock_haarProbMeasure_zero {n k : ℕ} (hk : k ≤ n) :
    (haarProbMeasure (n + 0)).map
        (fun R : Matrix.orthogonalGroup (Fin (n + 0)) ℝ ↦
          ((truncBlock (l := 0) hk R)ᵀ * truncBlock (l := 0) hk R).det) =
      Measure.dirac 1 := by
  have hconst : (fun R : Matrix.orthogonalGroup (Fin (n + 0)) ℝ ↦
      ((truncBlock (l := 0) hk R)ᵀ * truncBlock (l := 0) hk R).det) = fun _ ↦ (1 : ℝ) :=
    funext (det_truncBlock_eq_one_of_zero hk)
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Positive witness `(n = 2, k = 1, l = 1)`: the top-left `1 × 1` Gram determinant of
`R ~ haarProbMeasure (2 + 1)` has exact law `ProbabilityTheory.betaMeasure 1 (1 / 2)`. -/
theorem map_det_truncBlock_two_one_one :
    (haarProbMeasure (2 + 1)).map
        (fun R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ ↦
          ((truncBlock (n := 2) (k := 1) (l := 1) (by omega) R)ᵀ *
            truncBlock (n := 2) (k := 1) (l := 1) (by omega) R).det) =
      ProbabilityTheory.betaMeasure 1 (1 / 2) := by
  rw [map_det_truncBlock_haarProbMeasure 2 1 1 (by omega) (by omega)]
  have hfun : (fun j : Fin 1 ↦
      ProbabilityTheory.betaMeasure (((2 - j.val : ℕ) : ℝ) / 2) (((1 : ℕ) : ℝ) / 2)) =
      fun _ ↦ ProbabilityTheory.betaMeasure 1 (1 / 2) := by
    funext j; fin_cases j; norm_num
  rw [hfun]
  have hmp := MeasureTheory.measurePreserving_funUnique
    (ProbabilityTheory.betaMeasure 1 (1 / 2)) (Fin 1)
  have hprod : (fun y : Fin 1 → ℝ ↦ ∏ j : Fin 1, y j) =
      ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext y; simp [MeasurableEquiv.funUnique]
  rw [hprod]; exact hmp.map_eq

/-- Positive expectation witness `(n = 2, k = 1, l = 1)`: the Haar expectation of the
`(2, 1)` truncated Gram determinant on `O(3)` equals `2 / 3`. -/
theorem integral_det_truncBlock_two_one_one :
    ∫ R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ,
        ((truncBlock (n := 2) (k := 1) (l := 1) (by omega) R)ᵀ *
          truncBlock (n := 2) (k := 1) (l := 1) (by omega) R).det
      ∂haarProbMeasure (2 + 1) = (2 : ℝ) / 3 := by
  have hint :
      ∫ R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ,
          ((truncBlock (n := 2) (k := 1) (l := 1) (by omega) R)ᵀ *
            truncBlock (n := 2) (k := 1) (l := 1) (by omega) R).det
        ∂haarProbMeasure (2 + 1) =
        ∫ x : ℝ, x ∂((haarProbMeasure (2 + 1)).map
          (fun R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ ↦
            ((truncBlock (n := 2) (k := 1) (l := 1) (by omega) R)ᵀ *
              truncBlock (n := 2) (k := 1) (l := 1) (by omega) R).det)) :=
    (integral_map (measurable_det_truncBlock (by omega)).aemeasurable
      aestronglyMeasurable_id).symm
  rw [hint, map_det_truncBlock_two_one_one,
    TauCeti.Probability.integral_id_betaMeasure one_pos (by norm_num)]
  norm_num

/-- Positive witness `(n = 2, k = 2, l = 1)`: `(topLeftSubblock 2 1 R).det ^ 2` under
`haarProbMeasure (2 + 1)` has the law of `p.1 * p.2` for independent
`betaMeasure 1 (1 / 2)` and `betaMeasure (1 / 2) (1 / 2)` variables. -/
theorem map_det_topLeftSubblock_sq_two_one :
    (haarProbMeasure (2 + 1)).map
        (fun R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ ↦ (topLeftSubblock 2 1 R).det ^ 2) =
      ((ProbabilityTheory.betaMeasure 1 (1 / 2)).prod
          (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2))).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hsq : (fun R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ ↦ (topLeftSubblock 2 1 R).det ^ 2) =
      fun R ↦ ((truncBlock (n := 2) (k := 2) (l := 1) le_rfl R)ᵀ *
        truncBlock (n := 2) (k := 2) (l := 1) le_rfl R).det := by
    funext R
    have heq : truncBlock (n := 2) (k := 2) (l := 1) le_rfl R = topLeftSubblock 2 1 R := rfl
    rw [heq, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hsq, map_det_truncBlock_haarProbMeasure 2 2 1 le_rfl (by omega)]
  let μ2 : Fin 2 → Measure ℝ := fun j ↦
    ProbabilityTheory.betaMeasure (((2 - j.val : ℕ) : ℝ) / 2) (((1 : ℕ) : ℝ) / 2)
  have hμ2_0 : μ2 0 = ProbabilityTheory.betaMeasure 1 (1 / 2) := by dsimp [μ2]; norm_num
  have hμ2_1 : μ2 1 = ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) := by dsimp [μ2]; norm_num
  have hprob : ∀ j : Fin 2, IsProbabilityMeasure (μ2 j) :=
    isProbabilityMeasure_beta_half_sub le_rfl (by omega)
  have hmp := MeasureTheory.measurePreserving_piFinTwo μ2
  have hprod : (fun y : Fin 2 → ℝ ↦ ∏ j : Fin 2, y j) =
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ ⇑(MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) := by
    funext y; simp [Fin.prod_univ_two, MeasurableEquiv.piFinTwo]
  change (Measure.pi μ2).map (fun y : Fin 2 → ℝ ↦ ∏ j : Fin 2, y j) = _
  rw [hprod, ← Measure.map_map measurable_mul (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).measurable,
    hmp.map_eq, hμ2_0, hμ2_1]

/-- Positive expectation witness `(n = 2, k = 2, l = 1)`: the Haar expectation of
`(topLeftSubblock 2 1 R).det ^ 2` on `O(3)` equals `1 / 3`. -/
theorem integral_det_topLeftSubblock_sq_two_one :
    ∫ R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ, (topLeftSubblock 2 1 R).det ^ 2
      ∂haarProbMeasure (2 + 1) = (1 : ℝ) / 3 := by
  have hprob1 : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos (by norm_num)
  have hprob2 : IsProbabilityMeasure (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  calc
    ∫ R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ, (topLeftSubblock 2 1 R).det ^ 2
        ∂haarProbMeasure (2 + 1)
        = ∫ x : ℝ, x ∂((haarProbMeasure (2 + 1)).map
            (fun R : Matrix.orthogonalGroup (Fin (2 + 1)) ℝ ↦
              (topLeftSubblock 2 1 R).det ^ 2)) := by
            refine (integral_map ?_ (by rw [map_det_topLeftSubblock_sq_two_one]
                                        exact aestronglyMeasurable_id)).symm
            exact (((continuous_topLeftSubblock 2 1).matrix_det).pow 2).aemeasurable
    _ = ∫ x : ℝ, x ∂(((ProbabilityTheory.betaMeasure 1 (1 / 2)).prod
          (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2))).map
          (fun p : ℝ × ℝ ↦ p.1 * p.2)) := by rw [map_det_topLeftSubblock_sq_two_one]
    _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂((ProbabilityTheory.betaMeasure 1 (1 / 2)).prod
          (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2))) :=
          integral_map measurable_mul.aemeasurable aestronglyMeasurable_id
    _ = (∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 1 (1 / 2)) *
          (∫ y : ℝ, y ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) :=
          integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
    _ = (1 : ℝ) / 3 := by
          rw [TauCeti.Probability.integral_id_betaMeasure one_pos (by norm_num),
            TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
          norm_num

/-- Boundary witness `(n = 2, l = 0)`: for any `k ≤ 2` and any `R ∈ O(2 + 0)`, the truncated
Gram determinant is identically `1`. -/
theorem det_truncBlock_two_zero {k : ℕ} (hk : k ≤ 2)
    (R : Matrix.orthogonalGroup (Fin (2 + 0)) ℝ) :
    ((truncBlock (l := 0) hk R)ᵀ * truncBlock (l := 0) hk R).det = 1 :=
  det_truncBlock_eq_one_of_zero hk R

end Matrix.OrthogonalGroup
