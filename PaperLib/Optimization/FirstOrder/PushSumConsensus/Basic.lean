/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Switching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Transition Products, Push-Sum Matrices, and Dobrushin Contraction

Foundational matrix and ergodic-coefficient theory for push-sum consensus over time-varying
directed graphs on `Fin m`:

1. **Backward transition matrix products (`PaperLib.Matrix.rightProd`)**: right-to-left products
   `rightProd A t s = A (t - 1) * ⋯ * A s` (`1` for `t ≤ s`), associativity
   `PaperLib.Matrix.rightProd_mul_rightProd`, and closure in `Matrix.colStochastic ℝ (Fin m)`.
2. **Out-degree push-sum mixing matrices (`PaperLib.Digraph.pushSumMatrix`)**: closed
   out-neighborhoods `PaperLib.Digraph.closedOutFinset`, column-stochastic normalization
   `PaperLib.Digraph.pushSumMatrix`, and uniform positive entry lower bounds `(m : ℝ)⁻¹` on
   diagonal and arc positions.
3. **Transition product lower bounds over uniformly jointly strongly connected sequences**: block
   reachability expansion via `Digraph.IsStronglyConnected.exists_adj_mem_notMem`, yielding
   `PaperLib.Matrix.inv_pow_le_rightProd` (`(m : ℝ)⁻¹ ^ (m * B) ≤ rightProd A t s i j` for
   `s + m * B ≤ t`) and uniform positive bounds on push-sum weights
   `PaperLib.Optimization.pushSumWeight`.
4. **Row-stochastic rescaling and Dobrushin contraction**: the rescaled transition matrices
   `PaperLib.Optimization.pushSumRowProd`, Dobrushin oscillation contraction
   `PaperLib.Optimization.abs_mulVec_sub_mulVec_le`, minorization over `[t, t + m * B)`, and
   geometric convergence of `rightProd A t s i j / pushSumWeight A t i` to `(m : ℝ)⁻¹` at rate
   `((1 - δ) ^ ((m * B : ℝ)⁻¹)) ^ (t - s)` with prefactor `2 / δ` (and `8 / δ`).

## Main declarations

- `PaperLib.Matrix.rightProd`, `PaperLib.Matrix.rightProd_self`,
  `PaperLib.Matrix.rightProd_succ`, `PaperLib.Matrix.rightProd_mul_rightProd`,
  `PaperLib.Matrix.rightProd_mem_colStochastic`, `PaperLib.Matrix.nonneg_rightProd`,
  `PaperLib.Matrix.sum_col_rightProd`, `PaperLib.Matrix.vecMul_one_rightProd`
- `PaperLib.Digraph.closedOutFinset`, `PaperLib.Digraph.pushSumMatrix`,
  `PaperLib.Digraph.pushSumMatrix_mem_colStochastic`,
  `PaperLib.Digraph.inv_card_le_pushSumMatrix_of_adj`,
  `PaperLib.Digraph.inv_card_le_pushSumMatrix_diag`
- `PaperLib.Matrix.inv_pow_le_rightProd`, `PaperLib.Optimization.pushSumWeight`,
  `PaperLib.Optimization.delta_le_pushSumWeight`, `PaperLib.Optimization.pushSumWeight_le_card`,
  `PaperLib.Optimization.sum_pushSumWeight`
- `PaperLib.Optimization.pushSumRowProd`,
  `PaperLib.Optimization.pushSumRowProd_mem_rowStochastic`,
  `PaperLib.Optimization.pushSumRowProd_mul_pushSumRowProd`,
  `PaperLib.Optimization.delta_le_sum_iInf_pushSumRowProd`,
  `PaperLib.Optimization.abs_mulVec_sub_mulVec_le`,
  `PaperLib.Optimization.abs_rightProd_div_pushSumWeight_sub_inv_le`,
  `PaperLib.Optimization.abs_rightProd_div_pushSumWeight_sub_inv_le_eight`

## References

- S. Sethuraman and S. R. S. Varadhan, *A Martingale Proof of Dobrushin's Theorem for
  Non-Homogeneous Markov Chains*, Electronic Journal of Probability 10 (2005), 1221–1235,
  DOI `10.1214/ejp.v10-283`.
- X. Chen, L. Huang, K. Ding, S. Dey, and L. Shi, *Privacy-Preserving Push-Sum Average Consensus
  via State Decomposition*, IEEE Transactions on Automatic Control (2023),
  DOI `10.1109/tac.2023.3256479`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981,
  DOI `10.1007/0-387-32792-4`.
- R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, DOI `10.1007/978-3-662-70107-2`.
- A. Nedić and A. Olshevsky, *Distributed Optimization Over Time-Varying Directed Graphs*,
  IEEE Transactions on Automatic Control 60 (2015), no. 3, 601–615; *Achieving Geometric
  Convergence for Distributed Optimization Over Time-Varying Graphs*, SIAM Journal on
  Optimization 27 (2017), no. 4, 2597–2633.
-/

public section

open BigOperators Finset

namespace PaperLib

/-! ### 1. Backward transition matrix products -/

namespace Matrix

variable {m : ℕ}

/-- Backward (right-to-left) transition matrix product `A (t - 1) * ⋯ * A s` over `[s, t)`,
defined via `Nat.rec` on `t - s` and returning `1` when `t ≤ s`. -/
@[expose] def rightProd (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t s : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  @Nat.rec (fun _ ↦ Matrix (Fin m) (Fin m) ℝ) 1 (fun k acc ↦ A (s + k) * acc) (t - s)

/-- Definitional unfolding of `PaperLib.Matrix.rightProd`. -/
lemma rightProd_def (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t s : ℕ) :
    rightProd A t s =
      @Nat.rec (fun _ ↦ Matrix (Fin m) (Fin m) ℝ) 1
        (fun k acc ↦ A (s + k) * acc) (t - s) :=
  rfl

/-- Over an empty or reversed interval `t ≤ s`, `PaperLib.Matrix.rightProd A t s` equals `1`. -/
theorem rightProd_of_le (A : ℕ → Matrix (Fin m) (Fin m) ℝ) {t s : ℕ} (h : t ≤ s) :
    rightProd A t s = 1 := by
  rw [rightProd_def, Nat.sub_eq_zero_of_le h]
  rfl

/-- At equal endpoints `t = s`, `PaperLib.Matrix.rightProd A s s` equals `1`. -/
@[simp, grind =] theorem rightProd_self (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (s : ℕ) :
    rightProd A s s = 1 :=
  rightProd_of_le A le_rfl

/-- Left-step recurrence `rightProd A (t + 1) s = A t * rightProd A t s` for `s ≤ t`. -/
theorem rightProd_succ (A : ℕ → Matrix (Fin m) (Fin m) ℝ) {t s : ℕ} (h : s ≤ t) :
    rightProd A (t + 1) s = A t * rightProd A t s := by
  rw [rightProd_def, Nat.sub_add_comm h]
  change A (s + (t - s)) * rightProd A t s = A t * rightProd A t s
  rw [Nat.add_sub_of_le h]

/-- Step recurrence in offset form `rightProd A (s + k + 1) s = A (s + k) * rightProd A (s + k) s`.
-/
theorem rightProd_add_succ (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (s k : ℕ) :
    rightProd A (s + k + 1) s = A (s + k) * rightProd A (s + k) s :=
  rightProd_succ A (Nat.le_add_right s k)

/-- Multiplicativity `rightProd A t r * rightProd A r s = rightProd A t s` for `s ≤ r ≤ t`. -/
theorem rightProd_mul_rightProd (A : ℕ → Matrix (Fin m) (Fin m) ℝ) {t r s : ℕ}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    rightProd A t r * rightProd A r s = rightProd A t s := by
  induction hrt with
  | refl => rw [rightProd_self, Matrix.one_mul]
  | @step t' hrt' ih =>
    rw [rightProd_succ A hrt', Matrix.mul_assoc, ih, ← rightProd_succ A (hsr.trans hrt')]

/-- Right-step recurrence `rightProd A (t + 1) s = rightProd A (t + 1) (s + 1) * A s` for `s ≤ t`.
-/
theorem rightProd_succ_right (A : ℕ → Matrix (Fin m) (Fin m) ℝ) {t s : ℕ} (h : s ≤ t) :
    rightProd A (t + 1) s = rightProd A (t + 1) (s + 1) * A s := by
  have hmul := rightProd_mul_rightProd A (Nat.le_succ s) (Nat.add_le_add_right h 1)
  have h1 : rightProd A (s + 1) s = A s := by
    rw [rightProd_succ A le_rfl, rightProd_self, Matrix.mul_one]
  rw [h1] at hmul
  exact hmul.symm

/-- Every backward transition product of column-stochastic matrices is column-stochastic. -/
theorem rightProd_mem_colStochastic {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t s : ℕ) :
    rightProd A t s ∈ Matrix.colStochastic ℝ (Fin m) := by
  rcases le_total s t with hst | hts
  · induction hst with
    | refl => rw [rightProd_self]; exact Submonoid.one_mem _
    | @step t' hst' ih =>
      rw [rightProd_succ A hst']
      exact Submonoid.mul_mem _ (hA t') ih
  · rw [rightProd_of_le A hts]
    exact Submonoid.one_mem _

/-- Every entry of `rightProd A t s` is nonnegative when every `A k` is column-stochastic. -/
theorem nonneg_rightProd {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t s : ℕ) (i j : Fin m) :
    0 ≤ rightProd A t s i j :=
  Matrix.nonneg_of_mem_colStochastic (rightProd_mem_colStochastic hA t s)

/-- Each column of `rightProd A t s` sums to `1` when every `A k` is column-stochastic. -/
@[simp] theorem sum_col_rightProd {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t s : ℕ) (j : Fin m) :
    ∑ i, rightProd A t s i j = 1 :=
  Matrix.sum_col_of_mem_colStochastic (rightProd_mem_colStochastic hA t s) j

/-- Left multiplication of `rightProd A t s` by the all-ones vector equals `1`. -/
@[simp] theorem vecMul_one_rightProd {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t s : ℕ) :
    Matrix.vecMul (1 : Fin m → ℝ) (rightProd A t s) = 1 :=
  Matrix.one_vecMul_of_mem_colStochastic (rightProd_mem_colStochastic hA t s)

end Matrix

/-! ### 2. Out-degree push-sum mixing matrices -/

namespace Digraph

variable {m : ℕ}

/-- The closed out-neighborhood `{i | i = j ∨ D.Adj j i}` of vertex `j` in `D : Digraph (Fin m)`.
-/
noncomputable def closedOutFinset (D : Digraph (Fin m)) (j : Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun i ↦ i = j ∨ D.Adj j i)

/-- Membership characterization for `PaperLib.Digraph.closedOutFinset`. -/
@[simp, grind =] theorem mem_closedOutFinset_iff (D : Digraph (Fin m)) (j i : Fin m) :
    i ∈ closedOutFinset D j ↔ i = j ∨ D.Adj j i := by
  classical
  change i ∈ Finset.univ.filter (fun i ↦ i = j ∨ D.Adj j i) ↔ _
  simp

/-- Every vertex belongs to its own closed out-neighborhood. -/
theorem self_mem_closedOutFinset (D : Digraph (Fin m)) (j : Fin m) :
    j ∈ closedOutFinset D j :=
  (mem_closedOutFinset_iff D j j).mpr (.inl rfl)

/-- The closed out-neighborhood of every vertex has strictly positive cardinality. -/
theorem card_closedOutFinset_pos (D : Digraph (Fin m)) (j : Fin m) :
    0 < (closedOutFinset D j).card :=
  Finset.card_pos.mpr ⟨j, self_mem_closedOutFinset D j⟩

/-- The closed out-neighborhood of every vertex has cardinality at most `m`. -/
theorem card_closedOutFinset_le (D : Digraph (Fin m)) (j : Fin m) :
    (closedOutFinset D j).card ≤ m := by
  classical
  change (Finset.univ.filter (fun i ↦ i = j ∨ D.Adj j i)).card ≤ m
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- The column-stochastic push-sum mixing matrix of `D : Digraph (Fin m)`, assigning equal weight
`((closedOutFinset D j).card : ℝ)⁻¹` to `j` and each of its out-neighbors. -/
noncomputable def pushSumMatrix (D : Digraph (Fin m)) : Matrix (Fin m) (Fin m) ℝ := by
  classical
  exact fun i j ↦ if i = j ∨ D.Adj j i then ((closedOutFinset D j).card : ℝ)⁻¹ else 0

/-- Value of `PaperLib.Digraph.pushSumMatrix D i j` when `i = j` or `(j, i)` is an arc of `D`. -/
theorem pushSumMatrix_apply_of_adj (D : Digraph (Fin m)) {i j : Fin m} (h : i = j ∨ D.Adj j i) :
    pushSumMatrix D i j = ((closedOutFinset D j).card : ℝ)⁻¹ := by
  classical
  change (if i = j ∨ D.Adj j i then ((closedOutFinset D j).card : ℝ)⁻¹ else 0) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Value of `PaperLib.Digraph.pushSumMatrix D i j` when `i ≠ j` and `(j, i)` is not an arc of
`D`. -/
theorem pushSumMatrix_apply_of_notMem (D : Digraph (Fin m)) {i j : Fin m}
    (h : ¬ (i = j ∨ D.Adj j i)) :
    pushSumMatrix D i j = 0 := by
  classical
  change (if i = j ∨ D.Adj j i then ((closedOutFinset D j).card : ℝ)⁻¹ else 0) = 0
  exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim

/-- Conditional-expression evaluation of `PaperLib.Digraph.pushSumMatrix` when `D.Adj` is
decidable. -/
@[simp] theorem pushSumMatrix_apply (D : Digraph (Fin m)) [DecidableRel D.Adj] (i j : Fin m) :
    pushSumMatrix D i j =
      if i = j ∨ D.Adj j i then ((closedOutFinset D j).card : ℝ)⁻¹ else 0 := by
  by_cases h : i = j ∨ D.Adj j i
  · simp [pushSumMatrix_apply_of_adj D h, h]
  · simp [pushSumMatrix_apply_of_notMem D h, h]

/-- Every entry of `PaperLib.Digraph.pushSumMatrix D` is nonnegative. -/
theorem pushSumMatrix_nonneg (D : Digraph (Fin m)) (i j : Fin m) :
    0 ≤ pushSumMatrix D i j := by
  by_cases h : i = j ∨ D.Adj j i
  · rw [pushSumMatrix_apply_of_adj D h]
    positivity
  · rw [pushSumMatrix_apply_of_notMem D h]

/-- Each column of `PaperLib.Digraph.pushSumMatrix D` sums to `1`. -/
@[simp] theorem sum_col_pushSumMatrix (D : Digraph (Fin m)) (j : Fin m) :
    ∑ i, pushSumMatrix D i j = 1 := by
  classical
  have hsum : ∑ i : Fin m, pushSumMatrix D i j =
      ∑ _i ∈ closedOutFinset D j, ((closedOutFinset D j).card : ℝ)⁻¹ := by
    change ∑ i : Fin m, pushSumMatrix D i j =
      ∑ _i ∈ Finset.univ.filter (fun i ↦ i = j ∨ D.Adj j i), ((closedOutFinset D j).card : ℝ)⁻¹
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · exact pushSumMatrix_apply_of_adj D h
    · exact pushSumMatrix_apply_of_notMem D h
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (closedOutFinset D j).card :=
    Nat.cast_pos.mpr (card_closedOutFinset_pos D j)
  exact mul_inv_cancel₀ hpos.ne'

/-- For every digraph `D : Digraph (Fin m)`, `PaperLib.Digraph.pushSumMatrix D` is
column-stochastic. -/
theorem pushSumMatrix_mem_colStochastic (D : Digraph (Fin m)) :
    pushSumMatrix D ∈ Matrix.colStochastic ℝ (Fin m) :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨pushSumMatrix_nonneg D, sum_col_pushSumMatrix D⟩

/-- Every active entry (`i = j` or `D.Adj j i`) of `PaperLib.Digraph.pushSumMatrix D` is at least
`(m : ℝ)⁻¹`. -/
theorem inv_card_le_pushSumMatrix_of_adj (D : Digraph (Fin m)) {i j : Fin m}
    (h : i = j ∨ D.Adj j i) :
    (m : ℝ)⁻¹ ≤ pushSumMatrix D i j := by
  rw [pushSumMatrix_apply_of_adj D h]
  have hpos : (0 : ℝ) < (closedOutFinset D j).card :=
    Nat.cast_pos.mpr (card_closedOutFinset_pos D j)
  have hle : ((closedOutFinset D j).card : ℝ) ≤ m :=
    Nat.cast_le.mpr (card_closedOutFinset_le D j)
  exact inv_anti₀ hpos hle

/-- Every diagonal entry of `PaperLib.Digraph.pushSumMatrix D` is at least `(m : ℝ)⁻¹`. -/
theorem inv_card_le_pushSumMatrix_diag (D : Digraph (Fin m)) (i : Fin m) :
    (m : ℝ)⁻¹ ≤ pushSumMatrix D i i :=
  inv_card_le_pushSumMatrix_of_adj D (.inl rfl)

end Digraph

/-! ### 3. Transition product lower bounds under uniform joint strong connectivity -/

namespace Matrix

private lemma diag_inv_pow_le_rightProd {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ k i, (m : ℝ)⁻¹ ≤ A k i i) {r t : ℕ} (hrt : r ≤ t) (i : Fin m) :
    (m : ℝ)⁻¹ ^ (t - r) ≤ rightProd A t r i i := by
  induction hrt with
  | refl => simp
  | @step t' hrt' ih =>
    change (m : ℝ)⁻¹ ^ (t' + 1 - r) ≤ rightProd A (t' + 1) r i i
    rw [Nat.sub_add_comm hrt', pow_succ', rightProd_succ A hrt', Matrix.mul_apply]
    have hsingle : A t' i i * rightProd A t' r i i ≤
        ∑ k, A t' i k * rightProd A t' r k i :=
      Finset.single_le_sum (f := fun k ↦ A t' i k * rightProd A t' r k i)
        (fun k _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (hA t'))
          (nonneg_rightProd hA t' r k i))
        (Finset.mem_univ i)
    refine le_trans ?_ hsingle
    exact mul_le_mul (hdiag t' i) ih (pow_nonneg (by positivity) _)
      (Matrix.nonneg_of_mem_colStochastic (hA t'))

private lemma adj_inv_pow_le_rightProd_succ {m : ℕ} {G : ℕ → Digraph (Fin m)}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m))
    (hadj : ∀ k a b, (G k).Adj a b → (m : ℝ)⁻¹ ≤ A k b a)
    {r t : ℕ} (hrt : r ≤ t) {u v j₀ : Fin m}
    (hu : (m : ℝ)⁻¹ ^ (t - r) ≤ rightProd A t r u j₀) (huv : (G t).Adj u v) :
    (m : ℝ)⁻¹ ^ (t + 1 - r) ≤ rightProd A (t + 1) r v j₀ := by
  rw [rightProd_succ A hrt, Matrix.mul_apply, Nat.sub_add_comm hrt, pow_succ']
  have hsingle : A t v u * rightProd A t r u j₀ ≤
      ∑ k, A t v k * rightProd A t r k j₀ :=
    Finset.single_le_sum (f := fun k ↦ A t v k * rightProd A t r k j₀)
      (fun k _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (hA t))
        (nonneg_rightProd hA t r k j₀))
      (Finset.mem_univ u)
  refine le_trans ?_ hsingle
  exact mul_le_mul (hadj t u v huv) hu (pow_nonneg (by positivity) _)
    (Matrix.nonneg_of_mem_colStochastic (hA t))

private lemma reachSet_mono {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ k i, (m : ℝ)⁻¹ ≤ A k i i) (r : ℕ) (j₀ : Fin m)
    {t₁ t₂ : ℕ} (hr1 : r ≤ t₁) (h12 : t₁ ≤ t₂) :
    Finset.univ.filter (fun i ↦ (m : ℝ)⁻¹ ^ (t₁ - r) ≤ rightProd A t₁ r i j₀) ⊆
      Finset.univ.filter (fun i ↦ (m : ℝ)⁻¹ ^ (t₂ - r) ≤ rightProd A t₂ r i j₀) := by
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  rw [← rightProd_mul_rightProd A hr1 h12, Matrix.mul_apply]
  have hsingle : rightProd A t₂ t₁ i i * rightProd A t₁ r i j₀ ≤
      ∑ k, rightProd A t₂ t₁ i k * rightProd A t₁ r k j₀ :=
    Finset.single_le_sum (f := fun k ↦ rightProd A t₂ t₁ i k * rightProd A t₁ r k j₀)
      (fun k _ ↦ mul_nonneg (nonneg_rightProd hA t₂ t₁ i k) (nonneg_rightProd hA t₁ r k j₀))
      (Finset.mem_univ i)
  have hpow : (m : ℝ)⁻¹ ^ (t₂ - r) = (m : ℝ)⁻¹ ^ (t₂ - t₁) * (m : ℝ)⁻¹ ^ (t₁ - r) := by
    rw [← pow_add, Nat.sub_add_sub_cancel h12 hr1]
  rw [hpow]
  refine le_trans ?_ hsingle
  exact mul_le_mul (diag_inv_pow_le_rightProd hA hdiag h12 i) hi.2
    (pow_nonneg (by positivity) _) (nonneg_rightProd hA t₂ t₁ i i)

private lemma inv_pow_le_rightProd_add_mul {m B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    (r : ℕ) (i j₀ : Fin m) :
    (m : ℝ)⁻¹ ^ (m * B) ≤ rightProd A (r + m * B) r i j₀ := by
  let S : ℕ → Finset (Fin m) := fun t ↦
    Finset.univ.filter (fun x ↦ (m : ℝ)⁻¹ ^ (t - r) ≤ rightProd A t r x j₀)
  have hS_mono : ∀ {t₁ t₂}, r ≤ t₁ → t₁ ≤ t₂ → S t₁ ⊆ S t₂ :=
    fun hr1 h12 ↦ reachSet_mono hA hdiag r j₀ hr1 h12
  have hj0 : j₀ ∈ S r := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j₀, by simp⟩
  have hblock : ∀ k : ℕ, r ≤ k * B →
      min m ((S (k * B)).card + 1) ≤ (S ((k + 1) * B)).card := by
    intro k hrk
    have hk_le : k * B ≤ (k + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ k)
    by_cases huniv : S (k * B) = Finset.univ
    · have hcard : (S ((k + 1) * B)).card = m := by
        have hsub : Finset.univ ⊆ S ((k + 1) * B) := huniv ▸ hS_mono hrk hk_le
        rw [Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x), Finset.card_fin]
      rw [hcard]
      exact min_le_left m _
    · have hne : (S (k * B) : Set (Fin m)).Nonempty :=
        ⟨j₀, hS_mono le_rfl hrk hj0⟩
      have hnu : (S (k * B) : Set (Fin m)) ≠ Set.univ := by
        intro heq
        apply huniv
        ext x
        simpa [Finset.mem_coe] using Set.eq_univ_iff_forall.mp heq x
      obtain ⟨u, hu, v, hv, hadj_int⟩ := (hG k).exists_adj_mem_notMem hne hnu
      obtain ⟨t₀, ht₀_ge, ht₀_lt, hGt₀⟩ := (Digraph.jointInterval_adj G _ _ u v).mp hadj_int
      have hrt₀ : r ≤ t₀ := hrk.trans ht₀_ge
      have hu_t₀ : (m : ℝ)⁻¹ ^ (t₀ - r) ≤ rightProd A t₀ r u j₀ := by
        have hmem := hS_mono hrk ht₀_ge (Finset.mem_coe.mp hu)
        exact (Finset.mem_filter.mp hmem).2
      have hv_succ : v ∈ S (t₀ + 1) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ v, adj_inv_pow_le_rightProd_succ hA hadj hrt₀ hu_t₀ hGt₀⟩
      have hv_end : v ∈ S ((k + 1) * B) :=
        hS_mono (Nat.le_succ_of_le hrt₀) ht₀_lt hv_succ
      have hv_not : v ∉ S (k * B) := by simpa [Finset.mem_coe] using hv
      have hssub : S (k * B) ⊂ S ((k + 1) * B) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono hrk hk_le, fun heq ↦ hv_not (heq ▸ hv_end)⟩
      exact le_trans (min_le_right m _) (Finset.card_lt_card hssub)
  have hsteps : ∀ k₀ n : ℕ, r ≤ k₀ * B →
      min m ((S (k₀ * B)).card + n) ≤ (S ((k₀ + n) * B)).card := by
    intro k₀ n hrk₀
    induction n with
    | zero => simp
    | @succ n ih =>
      have hk_ge : r ≤ (k₀ + n) * B :=
        hrk₀.trans (Nat.mul_le_mul_right B (Nat.le_add_right k₀ n))
      have hstep := hblock (k₀ + n) hk_ge
      rw [show (k₀ + (n + 1)) * B = (k₀ + n + 1) * B by ring]
      omega
  let k₀ : ℕ := (r + B - 1) / B
  have hB_pos : 0 < B := hB
  have hr_le_k₀ : r ≤ k₀ * B := by
    have hdiv := Nat.div_add_mod (r + B - 1) B
    have hmod : (r + B - 1) % B < B := Nat.mod_lt (r + B - 1) hB_pos
    have hmul : k₀ * B = B * ((r + B - 1) / B) := Nat.mul_comm k₀ B
    omega
  have hm_pos : 0 < m := NeZero.pos m
  have hend_le : (k₀ + (m - 1)) * B ≤ r + m * B := by
    have hdiv_le : k₀ * B ≤ r + B - 1 := Nat.div_mul_le_self (r + B - 1) B
    have hmB_eq : (m - 1) * B + B = m * B := by
      calc
        (m - 1) * B + B = (m - 1 + 1) * B := by rw [add_mul, one_mul]
        _ = m * B := by rw [Nat.sub_add_cancel hm_pos]
    rw [add_mul]
    omega
  have hcard_k₀ : 1 ≤ (S (k₀ * B)).card :=
    Finset.card_pos.mpr ⟨j₀, hS_mono le_rfl hr_le_k₀ hj0⟩
  have hcard_end : m ≤ (S ((k₀ + (m - 1)) * B)).card := by
    have hst := hsteps k₀ (m - 1) hr_le_k₀
    omega
  have hr_end : r ≤ (k₀ + (m - 1)) * B :=
    hr_le_k₀.trans (Nat.mul_le_mul_right B (Nat.le_add_right k₀ (m - 1)))
  have hcard_top : m ≤ (S (r + m * B)).card :=
    hcard_end.trans (Finset.card_le_card (hS_mono hr_end hend_le))
  have hcard_eq : (S (r + m * B)).card = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact le_antisymm ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)) hcard_top
  have huniv_top : S (r + m * B) = Finset.univ :=
    Finset.eq_univ_of_card (S (r + m * B)) hcard_eq
  have hi_mem : i ∈ S (r + m * B) := huniv_top ▸ Finset.mem_univ i
  rw [Finset.mem_filter, Nat.add_sub_cancel_left] at hi_mem
  exact hi_mem.2

/-- **Uniform positive lower bound on backward transition products**: for a `B`-strongly-connected
switching digraph sequence `G : ℕ → Digraph (Fin m)` (`[NeZero m]`, `1 ≤ B`) and column-stochastic
matrices `A t` with diagonal and arc entries at least `(m : ℝ)⁻¹`, every entry of
`rightProd A t s` is at least `(m : ℝ)⁻¹ ^ (m * B)` whenever `s + m * B ≤ t`. -/
theorem inv_pow_le_rightProd {m B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    {s t : ℕ} (hst : s + m * B ≤ t) (i j : Fin m) :
    (m : ℝ)⁻¹ ^ (m * B) ≤ rightProd A t s i j := by
  let r : ℕ := t - m * B
  have hsr : s ≤ r := by omega
  have hrt : r ≤ t := Nat.sub_le t (m * B)
  have hr_add : r + m * B = t := Nat.sub_add_cancel (by omega)
  rw [← rightProd_mul_rightProd A hsr hrt, Matrix.mul_apply]
  have hsum_lb : ∑ k : Fin m, (m : ℝ)⁻¹ ^ (m * B) * rightProd A r s k j ≤
      ∑ k : Fin m, rightProd A t r i k * rightProd A r s k j := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (nonneg_rightProd hA r s k j)
    rw [← hr_add]
    exact inv_pow_le_rightProd_add_mul hB hG hA hdiag hadj r i k
  rw [← Finset.mul_sum, sum_col_rightProd hA r s j, mul_one] at hsum_lb
  exact hsum_lb

end Matrix

/-! ### 4. Push-sum weights, row-stochastic rescaling, and Dobrushin contraction -/

namespace Optimization

variable {m : ℕ}

/-- Push-sum weight vector `pushSumWeight A t = rightProd A t 0 *ᵥ 1` at time `t`. -/
@[expose] def pushSumWeight (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t : ℕ) : Fin m → ℝ :=
  Matrix.mulVec (Matrix.rightProd A t 0) 1

/-- Definitional unfolding of `PaperLib.Optimization.pushSumWeight`. -/
lemma pushSumWeight_def (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t : ℕ) :
    pushSumWeight A t = Matrix.mulVec (Matrix.rightProd A t 0) 1 :=
  rfl

/-- Entrywise evaluation `pushSumWeight A t i = ∑ j, rightProd A t 0 i j`. -/
@[simp, grind =] theorem pushSumWeight_apply (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t : ℕ)
    (i : Fin m) :
    pushSumWeight A t i = ∑ j, Matrix.rightProd A t 0 i j := by
  rw [pushSumWeight_def]
  simp [Matrix.mulVec, dotProduct]

/-- At `t = 0`, all push-sum weights equal `1`. -/
@[simp] theorem pushSumWeight_zero (A : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    pushSumWeight A 0 = 1 := by
  rw [pushSumWeight_def]
  simp

/-- Every push-sum weight is nonnegative when each `A k` is column-stochastic. -/
theorem pushSumWeight_nonneg {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t : ℕ) (i : Fin m) :
    0 ≤ pushSumWeight A t i := by
  rw [pushSumWeight_def]
  exact Matrix.nonneg_mulVec_of_mem_colStochastic (Matrix.rightProd_mem_colStochastic hA t 0)
    (fun _ ↦ zero_le_one) i

/-- The push-sum weights across all `m` vertices sum to `m` at every time `t`. -/
theorem sum_pushSumWeight {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t : ℕ) :
    ∑ i, pushSumWeight A t i = m := by
  rw [pushSumWeight_def, Matrix.sum_mulVec_of_mem_colStochastic
    (Matrix.rightProd_mem_colStochastic hA t 0)]
  simp

/-- Every push-sum weight is bounded above by `m` when each `A k` is column-stochastic. -/
theorem pushSumWeight_le_card {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) (t : ℕ) (i : Fin m) :
    pushSumWeight A t i ≤ m := by
  calc
    pushSumWeight A t i ≤ ∑ k, pushSumWeight A t k :=
      Finset.single_le_sum (f := fun k ↦ pushSumWeight A t k)
        (fun k _ ↦ pushSumWeight_nonneg hA t k) (Finset.mem_univ i)
    _ = m := sum_pushSumWeight hA t

/-- Uniform positive lower bound `(m : ℝ)⁻¹ ^ (m * B) ≤ pushSumWeight A t i` for all `t : ℕ`. -/
theorem delta_le_pushSumWeight {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    (t : ℕ) (i : Fin m) :
    (m : ℝ)⁻¹ ^ (m * B) ≤ pushSumWeight A t i := by
  have hle_sum : Matrix.rightProd A t 0 i i ≤ pushSumWeight A t i := by
    rw [pushSumWeight_apply]
    exact Finset.single_le_sum (f := fun j ↦ Matrix.rightProd A t 0 i j)
      (fun j _ ↦ Matrix.nonneg_rightProd hA t 0 i j) (Finset.mem_univ i)
  have hdiag_t : ∀ u : ℕ, (m : ℝ)⁻¹ ^ u ≤ Matrix.rightProd A u 0 i i := by
    intro u
    induction u with
    | zero => simp
    | @succ u' ih =>
      rw [Matrix.rightProd_succ A (Nat.zero_le u'), Matrix.mul_apply, pow_succ']
      have hsingle : A u' i i * Matrix.rightProd A u' 0 i i ≤
          ∑ k, A u' i k * Matrix.rightProd A u' 0 k i :=
        Finset.single_le_sum (f := fun k ↦ A u' i k * Matrix.rightProd A u' 0 k i)
          (fun k _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic (hA u'))
            (Matrix.nonneg_rightProd hA u' 0 k i))
          (Finset.mem_univ i)
      refine le_trans ?_ hsingle
      exact mul_le_mul (hdiag u' i) ih (pow_nonneg (by positivity) _)
        (Matrix.nonneg_of_mem_colStochastic (hA u'))
  rcases le_or_gt (m * B) t with hge | hlt
  · exact (Matrix.inv_pow_le_rightProd hB hG hA hdiag hadj (by simpa using hge) i i).trans
      hle_sum
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
    have hinv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have hpow_mono : (m : ℝ)⁻¹ ^ (m * B) ≤ (m : ℝ)⁻¹ ^ t :=
      pow_le_pow_of_le_one (by positivity) hinv_le hlt.le
    exact hpow_mono.trans ((hdiag_t t).trans hle_sum)

/-- Strict positivity of `pushSumWeight A t i` for all `t : ℕ`. -/
theorem pushSumWeight_pos {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    (t : ℕ) (i : Fin m) :
    0 < pushSumWeight A t i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact lt_of_lt_of_le (by positivity) (delta_le_pushSumWeight hB hG hA hdiag hadj t i)

/-- Row-stochastic rescaled transition matrix `pushSumRowProd A t s i j` over `[s, t)`. -/
@[expose] noncomputable def pushSumRowProd (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t s : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ Matrix.rightProd A t s i j * pushSumWeight A s j / pushSumWeight A t i

/-- Definitional unfolding of `PaperLib.Optimization.pushSumRowProd`. -/
lemma pushSumRowProd_def (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (t s : ℕ) :
    pushSumRowProd A t s =
      fun i j ↦ Matrix.rightProd A t s i j * pushSumWeight A s j / pushSumWeight A t i :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.pushSumRowProd`. -/
@[simp, grind =] theorem pushSumRowProd_apply (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (t s : ℕ) (i j : Fin m) :
    pushSumRowProd A t s i j =
      Matrix.rightProd A t s i j * pushSumWeight A s j / pushSumWeight A t i :=
  rfl

/-- When `pushSumWeight A s i ≠ 0` for all `i`, `pushSumRowProd A s s = 1`. -/
theorem pushSumRowProd_self {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {s : ℕ}
    (hw : ∀ i, pushSumWeight A s i ≠ 0) :
    pushSumRowProd A s s = 1 := by
  ext i j
  rw [pushSumRowProd_apply, Matrix.rightProd_self, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rw [one_mul, div_self (hw i)]
  · simp

/-- For `s ≤ t`, `pushSumRowProd A t s` is row-stochastic whenever `pushSumWeight A t` is
everywhere strictly positive. -/
theorem pushSumRowProd_mem_rowStochastic {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, A k ∈ Matrix.colStochastic ℝ (Fin m)) {t s : ℕ} (hst : s ≤ t)
    (hw : ∀ i, 0 < pushSumWeight A t i) :
    pushSumRowProd A t s ∈ Matrix.rowStochastic ℝ (Fin m) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact div_nonneg
      (mul_nonneg (Matrix.nonneg_rightProd hA t s i j) (pushSumWeight_nonneg hA s j))
      (hw i).le
  · simp_rw [pushSumRowProd_apply, ← Finset.sum_div]
    have hmul : ∑ j, Matrix.rightProd A t s i j * pushSumWeight A s j = pushSumWeight A t i := by
      change Matrix.mulVec (Matrix.rightProd A t s) (pushSumWeight A s) i = pushSumWeight A t i
      rw [pushSumWeight_def, Matrix.mulVec_mulVec,
        Matrix.rightProd_mul_rightProd A (Nat.zero_le s) hst, ← pushSumWeight_def]
    rw [hmul, div_self (hw i).ne']

/-- Multiplicativity `pushSumRowProd A t r * pushSumRowProd A r s = pushSumRowProd A t s` for
`s ≤ r ≤ t` whenever `pushSumWeight A r` is everywhere nonzero. -/
theorem pushSumRowProd_mul_pushSumRowProd {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {t r s : ℕ}
    (hsr : s ≤ r) (hrt : r ≤ t) (hw : ∀ k, pushSumWeight A r k ≠ 0) :
    pushSumRowProd A t r * pushSumRowProd A r s = pushSumRowProd A t s := by
  ext i j
  rw [Matrix.mul_apply, pushSumRowProd_apply]
  have hterm : ∀ k : Fin m,
      pushSumRowProd A t r i k * pushSumRowProd A r s k j =
        (Matrix.rightProd A t r i k * Matrix.rightProd A r s k j) *
          pushSumWeight A s j / pushSumWeight A t i := fun k ↦ by
    simp only [pushSumRowProd_apply]
    calc
      (Matrix.rightProd A t r i k * pushSumWeight A r k / pushSumWeight A t i) *
          (Matrix.rightProd A r s k j * pushSumWeight A s j / pushSumWeight A r k)
        = (Matrix.rightProd A t r i k * Matrix.rightProd A r s k j *
            pushSumWeight A s j / pushSumWeight A t i) *
            (pushSumWeight A r k / pushSumWeight A r k) := by ring
      _ = (Matrix.rightProd A t r i k * Matrix.rightProd A r s k j) *
            pushSumWeight A s j / pushSumWeight A t i := by
          rw [div_self (hw k), mul_one]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← Matrix.mul_apply,
    Matrix.rightProd_mul_rightProd A hsr hrt]

/-- Dobrushin minorization over `[t, t + m * B)`: the sum of column infima of
`pushSumRowProd A (t + m * B) t` is at least `δ = (m : ℝ)⁻¹ ^ (m * B)`. -/
theorem delta_le_sum_iInf_pushSumRowProd {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    (t : ℕ) :
    (m : ℝ)⁻¹ ^ (m * B) ≤
      ∑ k : Fin m, ⨅ i : Fin m, pushSumRowProd A (t + m * B) t i k := by
  let δ : ℝ := (m : ℝ)⁻¹ ^ (m * B)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hminor : ∀ k : Fin m,
      δ * pushSumWeight A t k / m ≤ ⨅ i : Fin m, pushSumRowProd A (t + m * B) t i k := by
    intro k
    refine le_ciInf fun i ↦ ?_
    rw [pushSumRowProd_apply]
    have hnum : δ * pushSumWeight A t k ≤
        Matrix.rightProd A (t + m * B) t i k * pushSumWeight A t k :=
      mul_le_mul_of_nonneg_right
        (Matrix.inv_pow_le_rightProd hB hG hA hdiag hadj le_rfl i k)
        (pushSumWeight_nonneg hA t k)
    have hw_pos : 0 < pushSumWeight A (t + m * B) i :=
      pushSumWeight_pos hB hG hA hdiag hadj (t + m * B) i
    have hw_le : pushSumWeight A (t + m * B) i ≤ m :=
      pushSumWeight_le_card hA (t + m * B) i
    have hinv : (m : ℝ)⁻¹ ≤ (pushSumWeight A (t + m * B) i)⁻¹ := inv_anti₀ hw_pos hw_le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum hinv (by positivity)
      (mul_nonneg (Matrix.nonneg_rightProd hA (t + m * B) t i k) (pushSumWeight_nonneg hA t k))
  have hsum_eq : ∑ k : Fin m, δ * pushSumWeight A t k / m = δ := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_pushSumWeight hA t,
      mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]
  exact hsum_eq.symm.trans_le (Finset.sum_le_sum fun k _ ↦ hminor k)

/-- **Dobrushin's contraction inequality**: for any row-stochastic matrix
`M : Matrix (Fin m) (Fin m) ℝ` and any minorizing vector `η : Fin m → ℝ` (`∀ i k, η k ≤ M i k`),
multiplying `v` by `M` contracts pairwise differences by `(1 - ∑ k, η k)`. -/
theorem abs_mulVec_sub_mulVec_le [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin m)) {η : Fin m → ℝ}
    (hη : ∀ i k, η k ≤ M i k) (v : Fin m → ℝ) (i i' : Fin m) :
    |(Matrix.mulVec M v) i - (Matrix.mulVec M v) i'| ≤
      (1 - ∑ k, η k) * (⨆ a, ⨆ b, |v a - v b|) := by
  let p : Fin m → Fin m → ℝ := fun r k ↦ M r k - η k
  let S : ℝ := 1 - ∑ k, η k
  let osc : ℝ := ⨆ a, ⨆ b, |v a - v b|
  have hp_nn : ∀ r k, 0 ≤ p r k := fun r k ↦ sub_nonneg.mpr (hη r k)
  have hp_sum : ∀ r, ∑ k, p r k = S := fun r ↦ by
    simp [p, S, Finset.sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hM r]
  have hS_nn : 0 ≤ S := hp_sum 0 ▸ Finset.sum_nonneg fun k _ ↦ hp_nn 0 k
  have hosc_bound : ∀ a b : Fin m, |v a - v b| ≤ osc := fun a b ↦
    le_ciSup_of_le (Finite.bddAbove_range (fun x ↦ ⨆ y, |v x - v y|)) a
      (le_ciSup (Finite.bddAbove_range (fun y ↦ |v a - v y|)) b)
  have hosc_nn : 0 ≤ osc := by simpa using hosc_bound 0 0
  have hdiff : (Matrix.mulVec M v) i - (Matrix.mulVec M v) i' =
      (∑ a, p i a * v a) - (∑ b, p i' b * v b) := by
    simp only [Matrix.mulVec, dotProduct, p, sub_mul, Finset.sum_sub_distrib]
    ring
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hpi : ∀ a ∈ (Finset.univ : Finset (Fin m)), p i a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hp_nn i a).mp ((hp_sum i).trans hS0.symm)
    have hpi' : ∀ b ∈ (Finset.univ : Finset (Fin m)), p i' b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hp_nn i' b).mp ((hp_sum i').trans hS0.symm)
    have hsum1 : ∑ a, p i a * v a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hpi a ha, zero_mul]
    have hsum2 : ∑ b, p i' b * v b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [hpi' b hb, zero_mul]
    rw [hdiff, hsum1, hsum2, sub_zero, abs_zero]
    exact mul_nonneg hS_nn hosc_nn
  · have hmul_diff : S * ((Matrix.mulVec M v) i - (Matrix.mulVec M v) i') =
        ∑ a, ∑ b, p i a * p i' b * (v a - v b) := by
      rw [hdiff]
      have h1 : S * ∑ a, p i a * v a = ∑ a, ∑ b, p i a * p i' b * v a := by
        rw [← hp_sum i', Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have h2 : S * ∑ b, p i' b * v b = ∑ a, ∑ b, p i a * p i' b * v b := by
        rw [← hp_sum i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have habs : S * |(Matrix.mulVec M v) i - (Matrix.mulVec M v) i'| ≤ S * (S * osc) := by
      nth_rw 1 [← abs_of_pos hS_pos]
      rw [← abs_mul, hmul_diff]
      calc
        |∑ a, ∑ b, p i a * p i' b * (v a - v b)|
          ≤ ∑ a, |∑ b, p i a * p i' b * (v a - v b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |p i a * p i' b * (v a - v b)| :=
            Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, ∑ b, p i a * p i' b * |v a - v b| := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp_nn i a) (hp_nn i' b))]
        _ ≤ ∑ a, ∑ b, p i a * p i' b * osc :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_left (hosc_bound a b) (mul_nonneg (hp_nn i a) (hp_nn i' b))
        _ = ∑ a, p i a * ((∑ b, p i' b) * osc) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ = ∑ a : Fin m, p i a * (S * osc) := by
            simp only [hp_sum i']
        _ = S * (S * osc) := by
            rw [← Finset.sum_mul, hp_sum i]
    exact le_of_mul_le_mul_left habs hS_pos

/-- Dobrushin's contraction inequality using column infima `η k = ⨅ r, M r k`. -/
theorem abs_mulVec_sub_mulVec_le_iInf [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin m)) (v : Fin m → ℝ) (i i' : Fin m) :
    |(Matrix.mulVec M v) i - (Matrix.mulVec M v) i'| ≤
      (1 - ∑ k, ⨅ r, M r k) * (⨆ a, ⨆ b, |v a - v b|) :=
  abs_mulVec_sub_mulVec_le hM (fun r _ ↦ ciInf_le (Finite.bddBelow_range _) r) v i i'

/-- Positivity of `δ = (m : ℝ)⁻¹ ^ (m * B)` and contraction factor bounds
`0 ≤ (1 - δ) ^ ((m * B : ℝ)⁻¹) < 1` for `[NeZero m]` and `1 ≤ B`. -/
theorem delta_pos_and_contractionRate_mem_Ico (m B : ℕ) [NeZero m] (hB : 1 ≤ B) :
    0 < (m : ℝ)⁻¹ ^ (m * B) ∧
      (1 - (m : ℝ)⁻¹ ^ (m * B)) ^ ((m * B : ℝ)⁻¹) ∈ Set.Ico (0 : ℝ) 1 := by
  let δ : ℝ := (m : ℝ)⁻¹ ^ (m * B)
  have hm_pos : 0 < m := NeZero.pos m
  have _hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have _hmB_pos : 0 < m * B := Nat.mul_pos hm_pos hB
  have hδ_pos : 0 < δ := by positivity
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  have hδ_le_one : δ ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hm1)
  have hsub_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le_one
  have hlam_nn : 0 ≤ (1 - δ) ^ ((m * B : ℝ)⁻¹) := Real.rpow_nonneg hsub_nn _
  have hlam_lt : (1 - δ) ^ ((m * B : ℝ)⁻¹) < 1 := by
    have hexp_pos : (0 : ℝ) < (m * B : ℝ)⁻¹ := by positivity
    rcases eq_or_lt_of_le hsub_nn with hzero | hpos
    · rw [← hzero, Real.zero_rpow hexp_pos.ne']
      exact zero_lt_one
    · exact Real.rpow_lt_one hpos.le (sub_lt_self 1 hδ_pos) hexp_pos
  exact ⟨hδ_pos, hlam_nn, hlam_lt⟩

/-- **Geometric convergence of rescaled transition products (`2 / δ` prefactor)**:
under `B`-strong connectivity of `G` (`[NeZero m]`, `1 ≤ B`) and column-stochastic matrices `A t`
with diagonal and arc entries at least `(m : ℝ)⁻¹`, with `δ = (m : ℝ)⁻¹ ^ (m * B)` and
`lam = (1 - δ) ^ ((m * B : ℝ)⁻¹)`, for all `s ≤ t` and all `i j : Fin m`,
`|rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤ (2 / δ) * lam ^ (t - s)`. -/
theorem abs_rightProd_div_pushSumWeight_sub_inv_le {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    {s t : ℕ} (hst : s ≤ t) (i j : Fin m) :
    |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
      (2 / ((m : ℝ)⁻¹ ^ (m * B))) *
        ((1 - (m : ℝ)⁻¹ ^ (m * B)) ^ ((m * B : ℝ)⁻¹)) ^ (t - s) := by
  let δ : ℝ := (m : ℝ)⁻¹ ^ (m * B)
  let lam : ℝ := (1 - δ) ^ ((m * B : ℝ)⁻¹)
  obtain ⟨hδ_pos, hlam_nn, hlam_lt⟩ := delta_pos_and_contractionRate_mem_Ico m B hB
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos m)) with hm1 | hm2
  · have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hprod1 : Matrix.rightProd A t s i j = 1 := by
      have hcol := Matrix.sum_col_rightProd hA t s j
      rw [Fintype.sum_subsingleton _ i] at hcol
      exact hcol
    have hw1 : pushSumWeight A t i = 1 := by
      have hw := sum_pushSumWeight hA t
      rw [Fintype.sum_subsingleton _ i] at hw
      simpa [← hm1] using hw
    have hlhs : |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| = 0 := by
      rw [hprod1, hw1, ← hm1]
      norm_num
    rw [hlhs]
    positivity
  · have hm_pos : 0 < m := NeZero.pos m
    have hmB_pos : 0 < m * B := Nat.mul_pos hm_pos hB
    have hδ_half : δ ≤ 1 / 2 := by
      have hm_mul_δ : (m : ℝ) * δ ≤ 1 := by
        have hmB_eq : m * B = (m * B - 1) + 1 := (Nat.sub_add_cancel hmB_pos).symm
        dsimp [δ]
        rw [hmB_eq, pow_succ']
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm_pos))
      have hm2_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have h2δ : 2 * δ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right hm2_real hδ_pos.le
      linarith
    have h1sub_pos : 0 < 1 - δ := by linarith
    have hinv_le_two : (1 - δ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1sub_pos (by norm_num)]
      linarith
    let v : ℕ → Fin m → ℝ := fun r x ↦ pushSumRowProd A r s x j
    let osc : ℕ → ℝ := fun r ↦ ⨆ a, ⨆ b, |v r a - v r b|
    have hw_pos : ∀ r x, 0 < pushSumWeight A r x :=
      pushSumWeight_pos hB hG hA hdiag hadj
    have hv_step : ∀ {r₁ r₂ : ℕ}, s ≤ r₁ → r₁ ≤ r₂ →
        v r₂ = Matrix.mulVec (pushSumRowProd A r₂ r₁) (v r₁) := by
      intro r₁ r₂ hsr hr12
      ext x
      have hmul := pushSumRowProd_mul_pushSumRowProd hsr hr12 (fun k ↦ (hw_pos r₁ k).ne')
      have hentry := congrArg (fun (M : Matrix (Fin m) (Fin m) ℝ) ↦ M x j) hmul
      dsimp only [v]
      rw [← hentry, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hosc_mono : ∀ {r₁ r₂ : ℕ}, s ≤ r₁ → r₁ ≤ r₂ → osc r₂ ≤ osc r₁ := by
      intro r₁ r₂ hsr hr12
      dsimp only [osc]
      rw [hv_step hsr hr12]
      refine ciSup_le fun a ↦ ciSup_le fun b ↦ ?_
      have hrow := pushSumRowProd_mem_rowStochastic hA hr12 (hw_pos r₂)
      have hdob := abs_mulVec_sub_mulVec_le hrow
        (η := fun _ ↦ (0 : ℝ))
        (fun x k ↦ Matrix.nonneg_of_mem_rowStochastic hrow) (v r₁) a b
      simpa using hdob
    have hosc_block : ∀ r : ℕ, s ≤ r → osc (r + m * B) ≤ (1 - δ) * osc r := by
      intro r hsr
      have hr_le : r ≤ r + m * B := Nat.le_add_right r (m * B)
      dsimp only [osc]
      rw [hv_step hsr hr_le]
      have hrow := pushSumRowProd_mem_rowStochastic hA hr_le (hw_pos (r + m * B))
      have hdob : ∀ a b, |(Matrix.mulVec (pushSumRowProd A (r + m * B) r) (v r)) a -
          (Matrix.mulVec (pushSumRowProd A (r + m * B) r) (v r)) b| ≤
          (1 - ∑ k, ⨅ x, pushSumRowProd A (r + m * B) r x k) * osc r :=
        fun a b ↦ abs_mulVec_sub_mulVec_le_iInf hrow (v r) a b
      have hinf := delta_le_sum_iInf_pushSumRowProd hB hG hA hdiag hadj r
      have hosc_nn : 0 ≤ osc r := by
        simpa using (le_ciSup_of_le (Finite.bddAbove_range (fun x ↦ ⨆ y, |v r x - v r y|)) 0
          (le_ciSup (Finite.bddAbove_range (fun y ↦ |v r 0 - v r y|)) (0 : Fin m)) :
          |v r 0 - v r 0| ≤ osc r)
      refine ciSup_le fun a ↦ ciSup_le fun b ↦ (hdob a b).trans ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hinf 1) hosc_nn
    have hosc_s : osc s ≤ 1 := by
      refine ciSup_le fun a ↦ ciSup_le fun b ↦ ?_
      have hself := pushSumRowProd_self (fun k ↦ (hw_pos s k).ne')
      have hvs : ∀ x : Fin m, v s x = if x = j then 1 else 0 := fun x ↦ by
        dsimp only [v]
        rw [hself, Matrix.one_apply]
      rw [hvs a, hvs b]
      split_ifs <;> norm_num
    have hosc_pow : ∀ q : ℕ, osc (s + q * (m * B)) ≤ (1 - δ) ^ q := by
      intro q
      induction q with
      | zero => simpa using hosc_s
      | @succ q ih =>
        rw [show s + (q + 1) * (m * B) = (s + q * (m * B)) + m * B by ring, pow_succ']
        have hstep := hosc_block (s + q * (m * B)) (Nat.le_add_right s _)
        exact hstep.trans (mul_le_mul_of_nonneg_left ih h1sub_pos.le)
    have hosc_t : osc t ≤ 2 * lam ^ (t - s) := by
      let q : ℕ := (t - s) / (m * B)
      have hsq_le : s + q * (m * B) ≤ t := by
        have hdiv_le : ((t - s) / (m * B)) * (m * B) ≤ t - s := Nat.div_mul_le_self (t - s) (m * B)
        dsimp [q]
        omega
      have hosc_q : osc t ≤ (1 - δ) ^ q :=
        (hosc_mono (Nat.le_add_right s _) hsq_le).trans (hosc_pow q)
      have hlam_pow : lam ^ (m * B) = 1 - δ := by
        dsimp [lam]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1sub_pos.le]
        have hmB_ne : (m : ℝ) * (B : ℝ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (Nat.cast_ne_zero.mpr (by omega))
        rw [Nat.cast_mul, inv_mul_cancel₀ hmB_ne, Real.rpow_one]
      have hts_lt : t - s < (q + 1) * (m * B) := by
        have hdiv := Nat.div_add_mod (t - s) (m * B)
        have hmod := Nat.mod_lt (t - s) hmB_pos
        have hmul : ((t - s) / (m * B)) * (m * B) = (m * B) * ((t - s) / (m * B)) :=
          Nat.mul_comm _ _
        dsimp [q]
        rw [add_mul, one_mul]
        omega
      have hpow_cmp : (1 - δ) * (1 - δ) ^ q ≤ lam ^ (t - s) := by
        calc
          (1 - δ) * (1 - δ) ^ q = (1 - δ) ^ (q + 1) := by ring
          _ = (lam ^ (m * B)) ^ (q + 1) := by rw [hlam_pow]
          _ = lam ^ ((q + 1) * (m * B)) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ lam ^ (t - s) := pow_le_pow_of_le_one hlam_nn hlam_lt.le hts_lt.le
      have hq_le : (1 - δ) ^ q ≤ (1 - δ)⁻¹ * lam ^ (t - s) := by
        calc
          (1 - δ) ^ q = (1 - δ)⁻¹ * ((1 - δ) * (1 - δ) ^ q) := by
            rw [← mul_assoc, inv_mul_cancel₀ h1sub_pos.ne', one_mul]
          _ ≤ (1 - δ)⁻¹ * lam ^ (t - s) :=
            mul_le_mul_of_nonneg_left hpow_cmp (inv_nonneg.mpr h1sub_pos.le)
      exact hosc_q.trans (hq_le.trans (mul_le_mul_of_nonneg_right hinv_le_two
        (pow_nonneg hlam_nn _)))
    have hosc_bound_t : ∀ a b : Fin m, |v t a - v t b| ≤ osc t := fun a b ↦
      le_ciSup_of_le (Finite.bddAbove_range (fun x ↦ ⨆ y, |v t x - v t y|)) a
        (le_ciSup (Finite.bddAbove_range (fun y ↦ |v t a - v t y|)) b)
    have hsum_wv : ∑ i', pushSumWeight A t i' * v t i' = pushSumWeight A s j := by
      have hterm : ∀ i' : Fin m,
          pushSumWeight A t i' * v t i' = Matrix.rightProd A t s i' j * pushSumWeight A s j :=
        fun i' ↦ by
          simp only [v, pushSumRowProd_apply]
          exact mul_div_cancel₀ _ (hw_pos t i').ne'
      simp_rw [hterm, ← Finset.sum_mul, Matrix.sum_col_rightProd hA t s j, one_mul]
    have hm_diff : (m : ℝ) * v t i - pushSumWeight A s j =
        ∑ i', pushSumWeight A t i' * (v t i - v t i') := by
      have hm_eq : (m : ℝ) * v t i = ∑ i', pushSumWeight A t i' * v t i := by
        rw [← Finset.sum_mul, sum_pushSumWeight hA t]
      rw [hm_eq, ← hsum_wv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hv_avg_le : |v t i - pushSumWeight A s j / m| ≤ osc t := by
      have h1 : (m : ℝ) * |v t i - pushSumWeight A s j / m| ≤ (m : ℝ) * osc t := by
        have h_in : (m : ℝ) * (v t i - pushSumWeight A s j / m) =
            (m : ℝ) * v t i - pushSumWeight A s j := by
          field_simp [hm_real_pos.ne']
        have h_eq : (m : ℝ) * |v t i - pushSumWeight A s j / m| =
            |(m : ℝ) * v t i - pushSumWeight A s j| := by
          nth_rw 1 [← abs_of_pos hm_real_pos]
          rw [← abs_mul, h_in]
        rw [h_eq, hm_diff]
        calc
          |∑ i', pushSumWeight A t i' * (v t i - v t i')|
            ≤ ∑ i', |pushSumWeight A t i' * (v t i - v t i')| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i', pushSumWeight A t i' * |v t i - v t i'| := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [abs_mul, abs_of_pos (hw_pos t i')]
          _ ≤ ∑ i', pushSumWeight A t i' * osc t :=
              Finset.sum_le_sum fun i' _ ↦
                mul_le_mul_of_nonneg_left (hosc_bound_t i i') (hw_pos t i').le
          _ = (m : ℝ) * osc t := by
              rw [← Finset.sum_mul, sum_pushSumWeight hA t]
      exact le_of_mul_le_mul_left h1 hm_real_pos
    have hfactor : v t i - pushSumWeight A s j / m =
        pushSumWeight A s j *
          (Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹) := by
      simp only [v, pushSumRowProd_apply]
      ring
    have hw_sj : δ ≤ pushSumWeight A s j :=
      delta_le_pushSumWeight hB hG hA hdiag hadj s j
    have hδ_mul : δ * |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
        2 * lam ^ (t - s) := by
      calc
        δ * |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹|
          ≤ pushSumWeight A s j *
              |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| :=
            mul_le_mul_of_nonneg_right hw_sj (abs_nonneg _)
        _ = |v t i - pushSumWeight A s j / m| := by
            rw [hfactor, abs_mul, abs_of_pos (hw_pos s j)]
        _ ≤ osc t := hv_avg_le
        _ ≤ 2 * lam ^ (t - s) := hosc_t
    rw [div_mul_eq_mul_div, le_div_iff₀' hδ_pos]
    exact hδ_mul

/-- **Geometric convergence of rescaled transition products (`8 / δ` prefactor)**:
under `B`-strong connectivity of `G` (`[NeZero m]`, `1 ≤ B`) and column-stochastic matrices `A t`
with diagonal and arc entries at least `(m : ℝ)⁻¹`, with `δ = (m : ℝ)⁻¹ ^ (m * B)` and
`lam = (1 - δ) ^ ((m * B : ℝ)⁻¹)`, for all `s ≤ t` and all `i j : Fin m`,
`|rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤ (8 / δ) * lam ^ (t - s)`. -/
theorem abs_rightProd_div_pushSumWeight_sub_inv_le_eight {B : ℕ} [NeZero m] (hB : 1 ≤ B)
    {G : ℕ → Digraph (Fin m)}
    (hG : ∀ k : ℕ, (Digraph.jointInterval G (k * B) ((k + 1) * B)).IsStronglyConnected)
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t, A t ∈ Matrix.colStochastic ℝ (Fin m))
    (hdiag : ∀ t i, (m : ℝ)⁻¹ ≤ A t i i)
    (hadj : ∀ t j i, (G t).Adj j i → (m : ℝ)⁻¹ ≤ A t i j)
    {s t : ℕ} (hst : s ≤ t) (i j : Fin m) :
    |Matrix.rightProd A t s i j / pushSumWeight A t i - (m : ℝ)⁻¹| ≤
      (8 / ((m : ℝ)⁻¹ ^ (m * B))) *
        ((1 - (m : ℝ)⁻¹ ^ (m * B)) ^ ((m * B : ℝ)⁻¹)) ^ (t - s) := by
  have h2 := abs_rightProd_div_pushSumWeight_sub_inv_le hB hG hA hdiag hadj hst i j
  obtain ⟨hδ_pos, hlam_nn, _⟩ := delta_pos_and_contractionRate_mem_Ico m B hB
  refine h2.trans ?_
  have hdiv : 2 / ((m : ℝ)⁻¹ ^ (m * B)) ≤ 8 / ((m : ℝ)⁻¹ ^ (m * B)) :=
    div_le_div_of_nonneg_right (by norm_num) hδ_pos.le
  exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hlam_nn _)

end Optimization

end PaperLib
