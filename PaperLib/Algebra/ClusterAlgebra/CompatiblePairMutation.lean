/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ClusterAlgebra.CompatiblePair

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Berenstein-Zelevinsky Mutation and Permutation Action on Compatible Pairs

This module formalizes Berenstein-Zelevinsky mutation and permutation equivariance for compatible
matrix pairs `QuantumCluster.CompatibleMatrixPair` over arbitrary (possibly infinite) index sets
`(K, Kex)`:

1. **Berenstein-Zelevinsky mutation `(Λ, B) ↦ (Eᵀ Λ E, E B F)`**:
   Transition matrices `QuantumCluster.bzMutateE` and `QuantumCluster.bzMutateF`, mutated pair
   `QuantumCluster.CompatibleMatrixPair.bzMutate` with
   `QuantumCluster.bzMutateB_eq_matrixMutation`, involutivity
   `QuantumCluster.CompatibleMatrixPair.bzMutate_bzMutate`, and word iteration
   `QuantumCluster.CompatibleMatrixPair.mutateWord`.
2. **Permutation action**:
   `QuantumCluster.CompatibleMatrixPair.permAct` for pairs `(π, π_ex)` commuting with `row`,
   and identity action `QuantumCluster.CompatibleMatrixPair.permAct_refl`.
3. **Non-degenerate finite and infinite witnesses**:
   Rank-2 (`B_2`) compatible pair `QuantumCluster.b2CompatiblePair`, mutation verification,
   negative incompatibility witness `QuantumCluster.not_compatible_b2_neg_Λ`, and infinite
   `ℕ`-indexed symplectic witness `QuantumCluster.infSymplecticCompatiblePair`.

## Main declarations

* `QuantumCluster.bzMutateE`, `QuantumCluster.bzMutateF`, `QuantumCluster.bzMutateLambda`,
  `QuantumCluster.bzMutateB`, `QuantumCluster.bzMutateB_eq_matrixMutation`,
  `QuantumCluster.CompatibleMatrixPair.bzMutate`,
  `QuantumCluster.CompatibleMatrixPair.bzMutate_bzMutate`,
  `QuantumCluster.CompatibleMatrixPair.mutateWord`
* `QuantumCluster.CompatibleMatrixPair.permAct`,
  `QuantumCluster.CompatibleMatrixPair.permAct_refl`
* `QuantumCluster.b2CompatiblePair`, `QuantumCluster.not_compatible_b2_neg_Λ`,
  `QuantumCluster.infSymplecticCompatiblePair`,
  `QuantumCluster.infSymplecticCompatiblePair_non_trivial`
-/

public section

namespace QuantumCluster

/-! ### 1. Berenstein-Zelevinsky Mutation of Compatible Pairs -/

section Mutation

variable {K Kex : Type*}

/-- Left transition matrix `E : K → K → ℤ` for Berenstein-Zelevinsky mutation in direction
`k : Kex` (`k' = P.row k`). -/
def bzMutateE [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) (i j : K) : ℤ :=
  if j ≠ P.row k then (if i = j then 1 else 0)
  else if i = P.row k then -1 else (-P.B i k)⁺

/-- Unapplied definitional unfolding of `bzMutateE`. -/
theorem bzMutateE_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) (i j : K) :
    bzMutateE P k i j =
      if j ≠ P.row k then (if i = j then 1 else 0)
      else if i = P.row k then -1 else (-P.B i k)⁺ := by
  with_unfolding_all rfl

/-- Evaluation of `bzMutateE` on columns `j ≠ P.row k`. -/
@[simp, grind =]
theorem bzMutateE_apply_of_ne [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex)
    {i j : K} (hj : j ≠ P.row k) :
    bzMutateE P k i j = if i = j then 1 else 0 := by
  simp [bzMutateE_def, hj]

/-- Diagonal entry of `bzMutateE` at `(P.row k, P.row k)`. -/
@[simp, grind =]
theorem bzMutateE_apply_row_self [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    bzMutateE P k (P.row k) (P.row k) = -1 := by
  simp [bzMutateE_def]

/-- Off-diagonal entries in column `P.row k` of `bzMutateE`. -/
theorem bzMutateE_apply_col_of_ne [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex)
    {i : K} (hi : i ≠ P.row k) :
    bzMutateE P k i (P.row k) = (-P.B i k)⁺ := by
  simp [bzMutateE_def, hi]

/-- Right transition matrix `F : Kex → Kex → ℤ` for Berenstein-Zelevinsky mutation in direction
`k : Kex`. -/
def bzMutateF [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k i j : Kex) : ℤ :=
  if i ≠ k then (if i = j then 1 else 0)
  else if j = k then -1 else (P.B (P.row k) j)⁺

/-- Unapplied definitional unfolding of `bzMutateF`. -/
theorem bzMutateF_def [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k i j : Kex) :
    bzMutateF P k i j =
      if i ≠ k then (if i = j then 1 else 0)
      else if j = k then -1 else (P.B (P.row k) j)⁺ := by
  with_unfolding_all rfl

/-- Evaluation of `bzMutateF` on rows `i ≠ k`. -/
@[simp, grind =]
theorem bzMutateF_apply_of_ne [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k : Kex)
    {i j : Kex} (hi : i ≠ k) :
    bzMutateF P k i j = if i = j then 1 else 0 := by
  simp [bzMutateF_def, hi]

/-- Diagonal entry of `bzMutateF` at `(k, k)`. -/
@[simp, grind =]
theorem bzMutateF_apply_self [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k : Kex) :
    bzMutateF P k k k = -1 := by
  simp [bzMutateF_def]

/-- Off-diagonal entries in row `k` of `bzMutateF`. -/
theorem bzMutateF_apply_row_of_ne [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k : Kex)
    {j : Kex} (hj : j ≠ k) :
    bzMutateF P k k j = (P.B (P.row k) j)⁺ := by
  simp [bzMutateF_def, hj]

/-- Mutated alternating index matrix `Λ' = E^T Λ E` in direction `k : Kex`. -/
noncomputable def bzMutateLambda [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (i j : K) : ℤ :=
  let S := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
  ∑ r ∈ S, ∑ s ∈ S, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j

/-- Definitional unfolding of `bzMutateLambda`. -/
theorem bzMutateLambda_def [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex) (i j : K) :
    bzMutateLambda P k i j =
      let S := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
      ∑ r ∈ S, ∑ s ∈ S, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j := by
  with_unfolding_all rfl

private theorem bzMutateE_eq_zero_of_notMem [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (i r : K) {S : Finset K}
    (hS : insert i (insert (P.row k) (P.col_support_finite k).toFinset) ⊆ S) (hr : r ∉ S) :
    bzMutateE P k r i = 0 := by
  by_cases hi : i = P.row k
  · by_cases hrk : r = P.row k
    · exact absurd (hS (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hrk ▸ hr)
    · rw [hi, bzMutateE_apply_col_of_ne P k hrk, posPart_eq_zero]
      have hb0 : P.B r k = 0 := by
        by_contra hne
        exact hr (hS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((P.col_support_finite k).mem_toFinset.mpr hne))))
      simp [hb0]
  · rw [bzMutateE_apply_of_ne P k hi]
    have hri : r ≠ i := fun heq ↦ hr (hS (heq ▸ Finset.mem_insert_self _ _))
    simp [hri]

private theorem bzMutateLambda_eq_sum_of_subset [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (i j : K) {S : Finset K}
    (hS : insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset)) ⊆ S) :
    bzMutateLambda P k i j =
      ∑ r ∈ S, ∑ s ∈ S, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j := by
  let S₀ := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
  have hSi : insert i (insert (P.row k) (P.col_support_finite k).toFinset) ⊆ S₀ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hSj : insert j (insert (P.row k) (P.col_support_finite k).toFinset) ⊆ S₀ := fun x hx ↦
    Finset.mem_insert_of_mem hx
  rw [bzMutateLambda_def]
  change S₀ ⊆ S at hS
  exact
    calc (∑ r ∈ S₀, ∑ s ∈ S₀, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j)
        = ∑ r ∈ S₀, ∑ s ∈ S, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_subset hS fun s _ hs ↦ by
              rw [bzMutateE_eq_zero_of_notMem P k j s hSj hs, mul_zero]
      _ = ∑ r ∈ S, ∑ s ∈ S, bzMutateE P k r i * P.Λ r s * bzMutateE P k s j :=
            Finset.sum_subset hS fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by
              rw [bzMutateE_eq_zero_of_notMem P k i r hSi hr, zero_mul, zero_mul]

/-- `bzMutateLambda` is an alternating index matrix. -/
theorem isAlternatingIndexMatrix_bzMutateLambda [DecidableEq K]
    (P : CompatibleMatrixPair K Kex) (k : Kex) :
    IsAlternatingIndexMatrix (bzMutateLambda P k) := by
  rw [isAlternatingIndexMatrix_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h2 : bzMutateLambda P k i i + bzMutateLambda P k i i = 0 := by
      rw [bzMutateLambda_def]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hswap := P.Λ_alt.add_swap r s
      calc bzMutateE P k r i * P.Λ r s * bzMutateE P k s i +
            bzMutateE P k s i * P.Λ s r * bzMutateE P k r i
          = bzMutateE P k r i * bzMutateE P k s i * (P.Λ r s + P.Λ s r) := by ring
        _ = 0 := by rw [hswap, mul_zero]
    omega
  · let S := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
    have hSji : insert j (insert i (insert (P.row k) (P.col_support_finite k).toFinset)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    rw [bzMutateLambda_def, bzMutateLambda_eq_sum_of_subset P k j i hSji]
    conv_rhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [P.Λ_alt.neg_swap r s]; ring

/-- Explicit closed-form evaluation of `bzMutateLambda`. -/
theorem bzMutateLambda_apply [DecidableEq K] (P : CompatibleMatrixPair K Kex) (k : Kex)
    (i j : K) :
    bzMutateLambda P k i j =
      if i = P.row k then
        if j = P.row k then 0
        else -P.Λ (P.row k) j +
          (P.col_support_finite k).toFinset.sum fun r ↦ (-P.B r k)⁺ * P.Λ r j
      else if j = P.row k then
        -P.Λ i (P.row k) +
          (P.col_support_finite k).toFinset.sum fun s ↦ (-P.B s k)⁺ * P.Λ i s
      else
        P.Λ i j := by
  let S := insert i (insert j (insert (P.row k) (P.col_support_finite k).toFinset))
  split_ifs with hi hj hj2
  · subst hi hj
    exact (isAlternatingIndexMatrix_bzMutateLambda P k).diag_zero (P.row k)
  · subst hi
    rw [bzMutateLambda_def]
    have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hkS : P.row k ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hinner : ∀ r ∈ S, (∑ s ∈ S, bzMutateE P k r (P.row k) * P.Λ r s * bzMutateE P k s j) =
        bzMutateE P k r (P.row k) * P.Λ r j := fun r _ ↦ by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro s _ hs
        rw [bzMutateE_apply_of_ne P k hj, ite_eq_right_iff.mpr fun h ↦ absurd h hs, mul_zero]
      · intro hnot; exact absurd hjS hnot
    calc (∑ r ∈ S, ∑ s ∈ S, bzMutateE P k r (P.row k) * P.Λ r s * bzMutateE P k s j)
        = ∑ r ∈ S, bzMutateE P k r (P.row k) * P.Λ r j := Finset.sum_congr rfl hinner
      _ = -P.Λ (P.row k) j +
            ∑ r ∈ S.erase (P.row k), bzMutateE P k r (P.row k) * P.Λ r j := by
          rw [← Finset.add_sum_erase S _ hkS]
          simp only [bzMutateE_apply_row_self, neg_one_mul]
      _ = -P.Λ (P.row k) j +
            (P.col_support_finite k).toFinset.sum fun r ↦ (-P.B r k)⁺ * P.Λ r j := by
          congr 1
          have hsub : (P.col_support_finite k).toFinset ⊆ S.erase (P.row k) := fun r hr ↦
            Finset.mem_erase.mpr
              ⟨fun heq ↦ ((P.col_support_finite k).mem_toFinset.mp hr) (heq ▸ P.diag_zero k),
               Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))⟩
          have h1 : (∑ r ∈ (P.col_support_finite k).toFinset,
              bzMutateE P k r (P.row k) * P.Λ r j) =
              ∑ r ∈ S.erase (P.row k), bzMutateE P k r (P.row k) * P.Λ r j := by
            refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
            have hrk : r ≠ P.row k := (Finset.mem_erase.mp hr).1
            rw [bzMutateE_apply_col_of_ne P k hrk]
            have hb0 : P.B r k = 0 := by
              by_contra hne; exact hnot ((P.col_support_finite k).mem_toFinset.mpr hne)
            simp [hb0]
          rw [← h1]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≠ P.row k := fun heq ↦
            ((P.col_support_finite k).mem_toFinset.mp hr) (heq ▸ P.diag_zero k)
          rw [bzMutateE_apply_col_of_ne P k hrk]
  · subst hj2
    rw [bzMutateLambda_def]
    have hiS : i ∈ S := Finset.mem_insert_self _ _
    have hkS : P.row k ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Finset.sum_eq_single i]
    · simp only [bzMutateE_apply_of_ne P k hi, ↓reduceIte, one_mul]
      rw [← Finset.add_sum_erase S _ hkS]
      simp only [bzMutateE_apply_row_self, mul_neg_one]
      congr 1
      have hsub : (P.col_support_finite k).toFinset ⊆ S.erase (P.row k) := fun s hs ↦
        Finset.mem_erase.mpr
          ⟨fun heq ↦ ((P.col_support_finite k).mem_toFinset.mp hs) (heq ▸ P.diag_zero k),
           Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))⟩
      have h1 : (∑ s ∈ (P.col_support_finite k).toFinset,
          P.Λ i s * bzMutateE P k s (P.row k)) =
          ∑ s ∈ S.erase (P.row k), P.Λ i s * bzMutateE P k s (P.row k) := by
        refine Finset.sum_subset hsub fun s hs hnot ↦ ?_
        have hsk : s ≠ P.row k := (Finset.mem_erase.mp hs).1
        rw [bzMutateE_apply_col_of_ne P k hsk]
        have hb0 : P.B s k = 0 := by
          by_contra hne; exact hnot ((P.col_support_finite k).mem_toFinset.mpr hne)
        simp [hb0]
      rw [← h1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s ≠ P.row k := fun heq ↦
        ((P.col_support_finite k).mem_toFinset.mp hs) (heq ▸ P.diag_zero k)
      rw [bzMutateE_apply_col_of_ne P k hsk, mul_comm]
    · intro r _ hr; simp [hi, hr]
    · intro hnot; exact absurd hiS hnot
  · rw [bzMutateLambda_def]
    have hiS : i ∈ S := Finset.mem_insert_self _ _
    have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hi, hj2]
      · intro s _ hs
        rw [bzMutateE_apply_of_ne P k hj2, ite_eq_right_iff.mpr fun h ↦ absurd h hs, mul_zero]
      · intro hnot; exact absurd hjS hnot
    · intro r _ hr; simp [hi, hr]
    · intro hnot; exact absurd hiS hnot

/-- Mutated exchange matrix `B' = E B F` in direction `k : Kex`. -/
def bzMutateB [DecidableEq K] [DecidableEq Kex] (P : CompatibleMatrixPair K Kex) (k : Kex)
    (i : K) (j : Kex) : ℤ :=
  ∑ r ∈ ({i, P.row k} : Finset K), ∑ s ∈ ({j, k} : Finset Kex),
    bzMutateE P k i r * P.B r s * bzMutateF P k s j

/-- Definitional unfolding of `bzMutateB`. -/
theorem bzMutateB_def [DecidableEq K] [DecidableEq Kex] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (i : K) (j : Kex) :
    bzMutateB P k i j =
      ∑ r ∈ ({i, P.row k} : Finset K), ∑ s ∈ ({j, k} : Finset Kex),
        bzMutateE P k i r * P.B r s * bzMutateF P k s j := by
  with_unfolding_all rfl

/-- `bzMutateB` coincides entrywise with `TauCeti.matrixMutation`. -/
theorem bzMutateB_eq_matrixMutation [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (i : K) (j : Kex) :
    bzMutateB P k i j = TauCeti.matrixMutation P.row (Matrix.of P.B) k i j := by
  rw [bzMutateB_def, TauCeti.matrixMutation_apply]
  by_cases hi : i = P.row k
  · subst hi
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
    by_cases hj : j = k
    · subst hj; simp [P.diag_zero]
    · rw [Finset.sum_pair hj]; simp [hj, P.diag_zero]
  · rw [Finset.sum_pair hi]
    by_cases hj : j = k
    · subst hj
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
      simp [hi, P.diag_zero]
    · simp only [Finset.sum_pair hj, hi, hj, or_self, ↓reduceIte, bzMutateE_apply_of_ne P k hi,
        bzMutateE_apply_col_of_ne P k hi, bzMutateF_apply_of_ne P k hj,
        bzMutateF_apply_row_of_ne P k hj, P.diag_zero, Matrix.of_apply, posPart_neg]
      have hx := posPart_sub_negPart (P.B i k)
      have hy := posPart_sub_negPart (P.B (P.row k) j)
      linear_combination
        (P.B (P.row k) j)⁺ * hx.symm + (P.B i k)⁻ * hy.symm

/-- Every column of `bzMutateB P k` has finite support. -/
theorem bzMutateB_col_support_finite [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (j : Kex) :
    {i : K | bzMutateB P k i j ≠ 0}.Finite := by
  refine ((P.col_support_finite j).union (P.col_support_finite k)).subset fun i hi ↦ ?_
  change bzMutateB P k i j ≠ 0 at hi
  rw [bzMutateB_eq_matrixMutation, TauCeti.matrixMutation_apply, Matrix.of_apply] at hi
  by_cases h1 : P.B i j = 0
  · by_cases h2 : P.B i k = 0
    · exfalso; apply hi; split_ifs <;> simp [h1, h2]
    · exact Or.inr h2
  · exact Or.inl h1

private theorem bzMutateE_transpose_mul_lambda [DecidableEq K] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (r j : K) {S : Finset K}
    (hS : insert r (insert j (insert (P.row k) (P.col_support_finite k).toFinset)) ⊆ S) :
    (∑ m ∈ S, bzMutateE P k m r * bzMutateLambda P k m j) =
      ∑ v ∈ S, P.Λ r v * bzMutateE P k v j := by
  have hkS : P.row k ∈ S :=
    hS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hjS : j ∈ S := hS (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hrS : r ∈ S := hS (Finset.mem_insert_self _ _)
  have hrhs : (∑ v ∈ S, P.Λ r v * bzMutateE P k v j) =
      if j = P.row k then
        -P.Λ r (P.row k) +
          (P.col_support_finite k).toFinset.sum fun v ↦ (-P.B v k)⁺ * P.Λ r v
      else P.Λ r j := by
    by_cases hj : j = P.row k
    · subst hj
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, ← Finset.add_sum_erase S _ hkS]
      simp only [bzMutateE_apply_row_self, mul_neg_one]
      congr 1
      have hsub : (P.col_support_finite k).toFinset ⊆ S.erase (P.row k) := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
        · exact ((P.col_support_finite k).mem_toFinset.mp hv) (heq ▸ P.diag_zero k)
        · exact hS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem hv)))
      have h1 : (∑ v ∈ (P.col_support_finite k).toFinset, P.Λ r v * bzMutateE P k v (P.row k)) =
          ∑ v ∈ S.erase (P.row k), P.Λ r v * bzMutateE P k v (P.row k) := by
        refine Finset.sum_subset hsub fun v hv hnot ↦ ?_
        have hvk : v ≠ P.row k := (Finset.mem_erase.mp hv).1
        rw [bzMutateE_apply_col_of_ne P k hvk]
        have hb0 : P.B v k = 0 := by
          by_contra hne; exact hnot ((P.col_support_finite k).mem_toFinset.mpr hne)
        simp [hb0]
      rw [← h1]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvk : v ≠ P.row k := fun heq ↦
        ((P.col_support_finite k).mem_toFinset.mp hv) (heq ▸ P.diag_zero k)
      rw [bzMutateE_apply_col_of_ne P k hvk, mul_comm]
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hj, Finset.sum_eq_single j]
      · simp [hj]
      · intro v _ hv
        rw [bzMutateE_apply_of_ne P k hj, ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_zero]
      · intro hnot; exact absurd hjS hnot
  rw [hrhs]
  by_cases hr : r = P.row k
  · subst hr
    rw [← Finset.add_sum_erase S _ hkS]
    simp only [bzMutateE_apply_row_self, neg_one_mul]
    have hsub : (P.col_support_finite k).toFinset ⊆ S.erase (P.row k) := by
      intro m hm
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
      · exact ((P.col_support_finite k).mem_toFinset.mp hm) (heq ▸ P.diag_zero k)
      · exact hS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem hm)))
    have hsum_m : (∑ m ∈ S.erase (P.row k),
        bzMutateE P k m (P.row k) * bzMutateLambda P k m j) =
        (P.col_support_finite k).toFinset.sum
          fun m ↦ (-P.B m k)⁺ * bzMutateLambda P k m j := by
      have h1 : (∑ m ∈ (P.col_support_finite k).toFinset,
          bzMutateE P k m (P.row k) * bzMutateLambda P k m j) =
          ∑ m ∈ S.erase (P.row k), bzMutateE P k m (P.row k) * bzMutateLambda P k m j := by
        refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
        have hmk : m ≠ P.row k := (Finset.mem_erase.mp hm).1
        rw [bzMutateE_apply_col_of_ne P k hmk]
        have hb0 : P.B m k = 0 := by
          by_contra hne; exact hnot ((P.col_support_finite k).mem_toFinset.mpr hne)
        simp [hb0]
      rw [← h1]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≠ P.row k := fun heq ↦
        ((P.col_support_finite k).mem_toFinset.mp hm) (heq ▸ P.diag_zero k)
      rw [bzMutateE_apply_col_of_ne P k hmk]
    rw [hsum_m]
    by_cases hj : j = P.row k
    · subst hj
      let Sk := (P.col_support_finite k).toFinset
      have hterm : ∀ m ∈ Sk, (-P.B m k)⁺ * bzMutateLambda P k m (P.row k) =
          (-P.B m k)⁺ * (-P.Λ m (P.row k)) +
            ∑ s ∈ Sk, (-P.B m k)⁺ * (-P.B s k)⁺ * P.Λ m s := by
        intro m hm
        have hmk : m ≠ P.row k := fun heq ↦
          ((P.col_support_finite k).mem_toFinset.mp hm) (heq ▸ P.diag_zero k)
        rw [bzMutateLambda_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hmk,
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hdbl : (∑ m ∈ Sk, ∑ s ∈ Sk, (-P.B m k)⁺ * (-P.B s k)⁺ * P.Λ m s) = 0 := by
        have h2 : (∑ m ∈ Sk, ∑ s ∈ Sk, (-P.B m k)⁺ * (-P.B s k)⁺ * P.Λ m s) +
            (∑ m ∈ Sk, ∑ s ∈ Sk, (-P.B m k)⁺ * (-P.B s k)⁺ * P.Λ m s) = 0 := by
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hswap := P.Λ_alt.add_swap m s
          calc (-P.B m k)⁺ * (-P.B s k)⁺ * P.Λ m s + (-P.B s k)⁺ * (-P.B m k)⁺ * P.Λ s m
              = (-P.B m k)⁺ * (-P.B s k)⁺ * (P.Λ m s + P.Λ s m) := by ring
            _ = 0 := by rw [hswap, mul_zero]
        omega
      rw [hdbl, add_zero]
      simp only [↓reduceIte, bzMutateLambda_apply, P.Λ_alt.diag_zero, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [P.Λ_alt.neg_swap m (P.row k)]; ring
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hj, bzMutateLambda_apply,
        ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hj]
      have hterm : ∀ m ∈ (P.col_support_finite k).toFinset,
          (-P.B m k)⁺ * bzMutateLambda P k m j = (-P.B m k)⁺ * P.Λ m j := by
        intro m hm
        have hmk : m ≠ P.row k := fun heq ↦
          ((P.col_support_finite k).mem_toFinset.mp hm) (heq ▸ P.diag_zero k)
        rw [bzMutateLambda_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hmk,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq hj]
      rw [Finset.sum_congr rfl hterm]
      ring
  · rw [Finset.sum_eq_single r]
    · simp only [bzMutateE_apply_of_ne P k hr, ↓reduceIte, one_mul, bzMutateLambda_apply,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hr]
    · intro m _ hm; simp [hr, hm]
    · intro hnot; exact absurd hrS hnot

private theorem bzMutateF_E_compat_sum [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k i : Kex) (j : K) :
    ∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i * (P.d s : ℤ) * bzMutateE P k (P.row s) j =
      if j = P.row i then (P.d i : ℤ) else 0 := by
  by_cases hi : i = k
  · subst hi
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
    by_cases hj : j = P.row i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · rw [Finset.sum_pair hi]
    have hrow_ne : P.row i ≠ P.row k := fun h ↦ hi (P.row.injective h)
    by_cases hj : j = P.row k
    · subst hj
      simp only [bzMutateF_apply_of_ne P k hi, ↓reduceIte, one_mul,
        bzMutateE_apply_col_of_ne P k hrow_ne, bzMutateF_apply_row_of_ne P k hi,
        bzMutateE_apply_row_self]
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hrow_ne]
      have hskew := P.skew_symm i k
      have hdi : (0 : ℤ) < (P.d i : ℤ) := Int.natCast_pos.mpr (P.d_pos i)
      have hdk : (0 : ℤ) < (P.d k : ℤ) := Int.natCast_pos.mpr (P.d_pos k)
      rcases le_total (P.B (P.row i) k) 0 with hle | hge
      · have hge' : 0 ≤ P.B (P.row k) i := by nlinarith
        rw [posPart_eq_self.mpr (by omega), posPart_eq_self.mpr hge']
        linarith
      · have hle' : P.B (P.row k) i ≤ 0 := by nlinarith
        rw [posPart_eq_zero.mpr (by omega), posPart_eq_zero.mpr hle']
        ring
    · simp only [bzMutateF_apply_of_ne P k hi, ↓reduceIte, one_mul,
        bzMutateE_apply_of_ne P k hj, bzMutateF_apply_row_of_ne P k hi,
        Ne.symm hj, ↓reduceIte, mul_zero, add_zero]
      by_cases hji : j = P.row i
      · subst hji; simp
      · simp [hji, Ne.symm hji]

/-- Mutated pair `(bzMutateLambda P k, bzMutateB P k)` preserves Berenstein-Zelevinsky
compatibility with the same multipliers `d`. -/
theorem bzMutate_compat [DecidableEq K] [DecidableEq Kex] (P : CompatibleMatrixPair K Kex)
    (k : Kex) (i : Kex) (j : K) :
    (bzMutateB_col_support_finite P k i).toFinset.sum
        (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j) =
      if j = P.row i then (P.d i : ℤ) else 0 := by
  let S : Finset K := (bzMutateB_col_support_finite P k i).toFinset ∪
    (insert j (insert (P.row k) (insert (P.row i)
      ((P.col_support_finite k).toFinset ∪ (P.col_support_finite i).toFinset))))
  have hS_eq : (bzMutateB_col_support_finite P k i).toFinset.sum
      (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j) =
      S.sum (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j) := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_
    have h0 : bzMutateB P k m i = 0 := by
      by_contra hne
      exact hm ((bzMutateB_col_support_finite P k i).mem_toFinset.mpr hne)
    rw [h0, zero_mul]
  rw [hS_eq]
  have hB_exp : ∀ m ∈ S, bzMutateB P k m i =
      ∑ r ∈ S, ∑ s ∈ ({i, k} : Finset Kex),
        bzMutateE P k m r * P.B r s * bzMutateF P k s i := fun m hm ↦ by
    rw [bzMutateB_def]
    have hpair_sub : ({m, P.row k} : Finset K) ⊆ S := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hm
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [← Finset.sum_subset hpair_sub fun r _ hr ↦ ?_]
    rw [Finset.sum_eq_zero]
    intro s _
    have hmr : m ≠ r := fun h ↦ hr (Finset.mem_insert_self m {P.row k} |> fun hm0 ↦ h ▸ hm0)
    have hrk : r ≠ P.row k :=
      fun h ↦ hr (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    rw [bzMutateE_apply_of_ne P k hrk]
    simp [hmr]
  have hred1 : S.sum (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j) =
      ∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i *
        (∑ r ∈ S, P.B r s * (∑ m ∈ S, bzMutateE P k m r * bzMutateLambda P k m j)) := by
    calc S.sum (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j)
        = ∑ m ∈ S, (∑ r ∈ S, ∑ s ∈ ({i, k} : Finset Kex),
            bzMutateE P k m r * P.B r s * bzMutateF P k s i) * bzMutateLambda P k m j :=
          Finset.sum_congr rfl fun m hm ↦ by rw [hB_exp m hm]
      _ = ∑ m ∈ S, ∑ r ∈ S, ∑ s ∈ ({i, k} : Finset Kex),
            bzMutateF P k s i * (P.B r s * (bzMutateE P k m r * bzMutateLambda P k m j)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i *
            (∑ r ∈ S, P.B r s * (∑ m ∈ S, bzMutateE P k m r * bzMutateLambda P k m j)) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.mul_sum]
  have hred : S.sum (fun m ↦ bzMutateB P k m i * bzMutateLambda P k m j) =
      ∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i *
        (∑ v ∈ S, (∑ r ∈ S, P.B r s * P.Λ r v) * bzMutateE P k v j) := by
    rw [hred1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    have hsub_r : ∀ r ∈ S,
        insert r (insert j (insert (P.row k) (P.col_support_finite k).toFinset)) ⊆ S :=
      fun r hr x hx ↦ by
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hr
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))))
    have htrans : (∑ r ∈ S, P.B r s * (∑ m ∈ S, bzMutateE P k m r * bzMutateLambda P k m j)) =
        ∑ r ∈ S, ∑ v ∈ S, (P.B r s * P.Λ r v) * bzMutateE P k v j := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [bzMutateE_transpose_mul_lambda P k r j (hsub_r r hr), Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [htrans, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hred]
  have hcompat_s : ∀ s ∈ ({i, k} : Finset Kex),
      (∑ v ∈ S, (∑ r ∈ S, P.B r s * P.Λ r v) * bzMutateE P k v j) =
        (P.d s : ℤ) * bzMutateE P k (P.row s) j := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hs_sub : (P.col_support_finite s).toFinset ⊆ S := fun r hr ↦ by
      refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ?_)))
      rcases hs with rfl | rfl
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ hr
    have hrow_mem : P.row s ∈ S := by
      refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
      rcases hs with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
    rw [Finset.sum_eq_single (P.row s)]
    · rw [P.compat_of_subset_dec s (P.row s) hs_sub, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    · intro v _ hv
      rw [P.compat_of_subset_dec s v hs_sub,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hv, zero_mul]
    · intro hnot; exact absurd hrow_mem hnot
  have hfin_s : (∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i *
      (∑ v ∈ S, (∑ r ∈ S, P.B r s * P.Λ r v) * bzMutateE P k v j)) =
      ∑ s ∈ ({i, k} : Finset Kex), bzMutateF P k s i * (P.d s : ℤ) * bzMutateE P k (P.row s) j :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hcompat_s s hs]; ring
  rw [hfin_s, bzMutateF_E_compat_sum]

/-- Berenstein-Zelevinsky mutation of `P : CompatibleMatrixPair K Kex` in direction `k : Kex`. -/
noncomputable def CompatibleMatrixPair.bzMutate [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : CompatibleMatrixPair K Kex where
  row := P.row
  Λ := bzMutateLambda P k
  Λ_alt := isAlternatingIndexMatrix_bzMutateLambda P k
  B := bzMutateB P k
  col_support_finite := bzMutateB_col_support_finite P k
  d := P.d
  d_pos := P.d_pos
  compat i j := by
    convert bzMutate_compat P k i j

/-- Mutable embedding is preserved by `bzMutate`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.bzMutate_row [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : (P.bzMutate k).row = P.row := by
  with_unfolding_all rfl

/-- Alternating matrix of `P.bzMutate k`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.bzMutate_Λ [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : (P.bzMutate k).Λ = bzMutateLambda P k := by
  with_unfolding_all rfl

/-- Exchange matrix of `P.bzMutate k`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.bzMutate_B [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : (P.bzMutate k).B = bzMutateB P k := by
  with_unfolding_all rfl

/-- Multipliers `d` are preserved by `bzMutate`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.bzMutate_d [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : (P.bzMutate k).d = P.d := by
  with_unfolding_all rfl

private theorem bzMutateLambda_bzMutateLambda [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (i j : K) :
    bzMutateLambda (P.bzMutate k) k i j = P.Λ i j := by
  have hcase_row : ∀ u : K, u ≠ P.row k →
      bzMutateLambda (P.bzMutate k) k (P.row k) u = P.Λ (P.row k) u := by
    intro u hu
    rw [bzMutateLambda_apply, CompatibleMatrixPair.bzMutate_row,
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hu,
      CompatibleMatrixPair.bzMutate_Λ, bzMutateLambda_apply,
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hu]
    let S₁ := ((P.bzMutate k).col_support_finite k).toFinset
    let S₂ := (P.col_support_finite k).toFinset
    let S := S₁ ∪ S₂
    have hB_col : ∀ r : K, (P.bzMutate k).B r k = -P.B r k := fun r ↦ by
      rw [CompatibleMatrixPair.bzMutate_B, bzMutateB_eq_matrixMutation,
        TauCeti.matrixMutation_apply_col, Matrix.of_apply]
    have hsum1 : (∑ r ∈ S₁, (-((P.bzMutate k).B r k))⁺ * bzMutateLambda P k r u) =
        ∑ r ∈ S, (P.B r k)⁺ * P.Λ r u := by
      rw [Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hB_col r, neg_neg]
        by_cases hrk : r = P.row k
        · subst hrk; simp [P.diag_zero]
        · rw [bzMutateLambda_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hrk,
            ite_eq_right_iff.mpr fun heq ↦ absurd heq hu]
      · intro r _ hr
        have hb0 : (P.bzMutate k).B r k = 0 := by
          by_contra hne
          exact hr (((P.bzMutate k).col_support_finite k).mem_toFinset.mpr hne)
        simp [hb0]
    have hsum2 : (∑ r ∈ S₂, (-P.B r k)⁺ * P.Λ r u) = ∑ r ∈ S, (-P.B r k)⁺ * P.Λ r u := by
      refine Finset.sum_subset Finset.subset_union_right fun r _ hr ↦ ?_
      have hb0 : P.B r k = 0 := by
        by_contra hne; exact hr ((P.col_support_finite k).mem_toFinset.mpr hne)
      simp [hb0]
    rw [hsum1, hsum2]
    have hcompat : (∑ r ∈ S, P.B r k * P.Λ r u) = 0 := by
      rw [P.compat_of_subset_dec k u Finset.subset_union_right,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hu]
    calc -(-P.Λ (P.row k) u + ∑ r ∈ S, (-P.B r k)⁺ * P.Λ r u) + ∑ r ∈ S, (P.B r k)⁺ * P.Λ r u
        = P.Λ (P.row k) u + (∑ r ∈ S, (P.B r k)⁺ * P.Λ r u - ∑ r ∈ S, (-P.B r k)⁺ * P.Λ r u) := by
            rw [neg_add, neg_neg, add_assoc, add_comm (-_), ← sub_eq_add_neg]
      _ = P.Λ (P.row k) u + ∑ r ∈ S, ((P.B r k)⁺ - (-P.B r k)⁺) * P.Λ r u := by
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = P.Λ (P.row k) u + ∑ r ∈ S, P.B r k * P.Λ r u := by
            congr 1
            exact Finset.sum_congr rfl fun r _ ↦ by rw [posPart_neg, posPart_sub_negPart]
      _ = P.Λ (P.row k) u := by rw [hcompat, add_zero]
  by_cases hi : i = P.row k
  · subst hi
    by_cases hj : j = P.row k
    · subst hj
      rw [(isAlternatingIndexMatrix_bzMutateLambda _ k).diag_zero, P.Λ_alt.diag_zero]
    · exact hcase_row j hj
  · by_cases hj : j = P.row k
    · subst hj
      rw [(isAlternatingIndexMatrix_bzMutateLambda _ k).neg_swap i (P.row k), hcase_row i hi,
        P.Λ_alt.neg_swap (P.row k) i, neg_neg]
    · rw [bzMutateLambda_apply, CompatibleMatrixPair.bzMutate_row,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hi,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hj,
        CompatibleMatrixPair.bzMutate_Λ, bzMutateLambda_apply,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hi,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hj]

/-- Berenstein-Zelevinsky mutation in direction `k : Kex` is an involution. -/
@[simp, grind =]
theorem CompatibleMatrixPair.bzMutate_bzMutate [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) : (P.bzMutate k).bzMutate k = P := by
  ext i j
  · rfl
  · exact bzMutateLambda_bzMutateLambda P k i j
  · rw [CompatibleMatrixPair.bzMutate_B, bzMutateB_eq_matrixMutation,
      CompatibleMatrixPair.bzMutate_row, CompatibleMatrixPair.bzMutate_B]
    have hmat : Matrix.of (bzMutateB P k) = TauCeti.matrixMutation P.row (Matrix.of P.B) k := by
      ext r s; exact bzMutateB_eq_matrixMutation P k r s
    rw [hmat, TauCeti.matrixMutation_matrixMutation, Matrix.of_apply]
  · rfl

/-- Iterated Berenstein-Zelevinsky mutation along a sequence `w : List Kex`. -/
noncomputable def CompatibleMatrixPair.mutateWord [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (w : List Kex) : CompatibleMatrixPair K Kex :=
  w.foldl CompatibleMatrixPair.bzMutate P

/-- Unapplied definitional unfolding of `CompatibleMatrixPair.mutateWord`. -/
theorem CompatibleMatrixPair.mutateWord_def [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (w : List Kex) :
    P.mutateWord w = w.foldl CompatibleMatrixPair.bzMutate P := by
  with_unfolding_all rfl

@[simp, grind =]
theorem CompatibleMatrixPair.mutateWord_nil [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) : P.mutateWord [] = P := by
  rw [mutateWord_def]
  rfl

@[simp, grind =]
theorem CompatibleMatrixPair.mutateWord_cons [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (k : Kex) (w : List Kex) :
    P.mutateWord (k :: w) = (P.bzMutate k).mutateWord w := by
  rw [mutateWord_def, mutateWord_def]
  rfl

theorem CompatibleMatrixPair.mutateWord_append [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (w₁ w₂ : List Kex) :
    P.mutateWord (w₁ ++ w₂) = (P.mutateWord w₁).mutateWord w₂ := by
  rw [mutateWord_def, mutateWord_def, mutateWord_def, List.foldl_append]

theorem CompatibleMatrixPair.mutateWord_concat [DecidableEq K] [DecidableEq Kex]
    (P : CompatibleMatrixPair K Kex) (w : List Kex) (k : Kex) :
    P.mutateWord (w ++ [k]) = (P.mutateWord w).bzMutate k := by
  rw [mutateWord_def, mutateWord_def, List.foldl_concat]

end Mutation

/-! ### 2. Permutation Action on Compatible Pairs -/

section PermutationAction

variable {K Kex : Type*}

/-- Reindexing action of a compatible pair of permutations `(π, π_ex)` on `P`. -/
def CompatibleMatrixPair.permAct (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) :
    CompatibleMatrixPair K Kex where
  row := P.row
  Λ i j := P.Λ (π.symm i) (π.symm j)
  Λ_alt := isAlternatingIndexMatrix_iff.mpr
    ⟨fun i ↦ P.Λ_alt.diag_zero (π.symm i), fun i j ↦ P.Λ_alt.neg_swap (π.symm i) (π.symm j)⟩
  B i j := P.B (π.symm i) (π_ex.symm j)
  col_support_finite j := ((P.col_support_finite (π_ex.symm j)).image π).subset fun i hi ↦
    ⟨π.symm i, hi, π.apply_symm_apply i⟩
  d j := P.d (π_ex.symm j)
  d_pos j := P.d_pos (π_ex.symm j)
  compat i j := by
    classical
    let hfin_i : {r : K | P.B (π.symm r) (π_ex.symm i) ≠ 0}.Finite :=
      ((P.col_support_finite (π_ex.symm i)).image π).subset fun r hr ↦
        ⟨π.symm r, hr, π.apply_symm_apply r⟩
    have hbij : (hfin_i.toFinset.image π.symm).sum
        (fun r ↦ P.B r (π_ex.symm i) * P.Λ r (π.symm j)) =
        hfin_i.toFinset.sum
          (fun k ↦ P.B (π.symm k) (π_ex.symm i) * P.Λ (π.symm k) (π.symm j)) :=
      Finset.sum_image fun a _ b _ hab ↦ π.symm.injective hab
    rw [← hbij]
    have hsub : (P.col_support_finite (π_ex.symm i)).toFinset ⊆ hfin_i.toFinset.image π.symm := by
      intro r hr
      refine Finset.mem_image.mpr ⟨π r, ?_, π.symm_apply_apply r⟩
      rw [hfin_i.mem_toFinset]
      change P.B (π.symm (π r)) (π_ex.symm i) ≠ 0
      rw [π.symm_apply_apply]
      exact (P.col_support_finite (π_ex.symm i)).mem_toFinset.mp hr
    rw [P.compat_of_subset (π_ex.symm i) (π.symm j) hsub]
    have hiff : π.symm j = P.row (π_ex.symm i) ↔ j = P.row i := by
      rw [Equiv.symm_apply_eq, hrow (π_ex.symm i), π_ex.apply_symm_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl

/-- Mutable embedding is preserved by `permAct`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.permAct_row (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) :
    (P.permAct π π_ex hrow).row = P.row := by
  with_unfolding_all rfl

/-- Alternating matrix of `P.permAct π π_ex hrow`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.permAct_Λ (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (i j : K) :
    (P.permAct π π_ex hrow).Λ i j = P.Λ (π.symm i) (π.symm j) := by
  with_unfolding_all rfl

/-- Exchange matrix of `P.permAct π π_ex hrow`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.permAct_B (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (i : K) (j : Kex) :
    (P.permAct π π_ex hrow).B i j = P.B (π.symm i) (π_ex.symm j) := by
  with_unfolding_all rfl

/-- Symmetrizer multipliers of `P.permAct π π_ex hrow`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.permAct_d (P : CompatibleMatrixPair K Kex) (π : Equiv.Perm K)
    (π_ex : Equiv.Perm Kex) (hrow : ∀ j : Kex, π (P.row j) = P.row (π_ex j)) (j : Kex) :
    (P.permAct π π_ex hrow).d j = P.d (π_ex.symm j) := by
  with_unfolding_all rfl

/-- Identity permutations act trivially on `P`. -/
@[simp, grind =]
theorem CompatibleMatrixPair.permAct_refl (P : CompatibleMatrixPair K Kex)
    (hrow : ∀ j : Kex, Equiv.refl K (P.row j) = P.row (Equiv.refl Kex j)) :
    P.permAct (Equiv.refl K) (Equiv.refl Kex) hrow = P := by
  ext i j <;> with_unfolding_all rfl

end PermutationAction

/-! ### 3. Non-Degenerate Rank-2 and Infinite Witnesses -/

section Witnesses

private def b2B (i j : Fin 2) : ℤ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0

private def b2Λ (i j : Fin 2) : ℤ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

private def b2d (i : Fin 2) : ℕ :=
  if i = 0 then 2 else 1

/-- Non-degenerate rank-2 (`B_2`) compatible pair with exchange matrix `!![0, 1; -2, 0]`,
symmetrizer weights `![2, 1]`, and alternating form `!![0, 1; -1, 0]`. -/
def b2CompatiblePair : CompatibleMatrixPair (Fin 2) (Fin 2) where
  row := Function.Embedding.refl (Fin 2)
  Λ := b2Λ
  Λ_alt := isAlternatingIndexMatrix_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  B := b2B
  col_support_finite _ := Set.toFinite _
  d := b2d
  d_pos i := by fin_cases i <;> decide
  compat i j := by
    have hfin : (Set.toFinite {k : Fin 2 | b2B k i ≠ 0}).toFinset =
        Finset.univ.filter (fun k : Fin 2 ↦ b2B k i ≠ 0) := by ext k; simp
    rw [hfin]
    fin_cases i <;> fin_cases j <;> simp [b2B, b2Λ, b2d]

@[simp] theorem b2CompatiblePair_row :
    b2CompatiblePair.row = Function.Embedding.refl (Fin 2) := by
  with_unfolding_all rfl

@[simp] theorem b2CompatiblePair_B_apply (i j : Fin 2) :
    b2CompatiblePair.B i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0 := by
  with_unfolding_all rfl

@[simp] theorem b2CompatiblePair_Λ_apply (i j : Fin 2) :
    b2CompatiblePair.Λ i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  with_unfolding_all rfl

/-- Mutating `b2CompatiblePair` at vertex `0` negates the exchange matrix to `!![0, -1; 2, 0]`. -/
theorem b2CompatiblePair_mutate_zero_B (i j : Fin 2) :
    (b2CompatiblePair.bzMutate 0).B i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 2 else 0 := by
  rw [CompatibleMatrixPair.bzMutate_B, bzMutateB_eq_matrixMutation, TauCeti.matrixMutation_apply]
  simp only [b2CompatiblePair_row, Fin.isValue, Function.Embedding.refl_apply, Matrix.of_apply,
    b2CompatiblePair_B_apply, Int.reduceNeg, zero_ne_one, and_false, ↓reduceIte, and_true,
    true_and, false_and]
  fin_cases i <;> fin_cases j <;> decide

/-- Mutating `b2CompatiblePair` at vertex `0` negates the alternating matrix to
`!![0, -1; 1, 0]`. -/
theorem b2CompatiblePair_mutate_zero_Λ (i j : Fin 2) :
    (b2CompatiblePair.bzMutate 0).Λ i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  have hfin : (b2CompatiblePair.col_support_finite 0).toFinset = {1} := by
    ext k
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, b2CompatiblePair_B_apply]
    fin_cases k <;> decide
  rw [CompatibleMatrixPair.bzMutate_Λ, bzMutateLambda_apply, hfin]
  simp only [b2CompatiblePair_row, Fin.isValue, Function.Embedding.refl_apply,
    b2CompatiblePair_Λ_apply, true_and, zero_ne_one, false_and, ↓reduceIte,
    b2CompatiblePair_B_apply, and_false, and_true, Int.reduceNeg, posPart_neg, mul_ite, mul_one,
    mul_neg, mul_zero, Finset.sum_singleton, one_ne_zero, Left.neg_nonpos_iff, Nat.ofNat_nonneg,
    negPart_of_nonpos, neg_neg]
  fin_cases i <;> fin_cases j <;> decide

/-- Negative sharpness witness: reversing the sign of `Λ` to `!![0, -1; 1, 0]` violates the
Berenstein-Zelevinsky compatibility condition with `B = !![0, 1; -2, 0]` and `d = ![2, 1]`. -/
theorem not_compatible_b2_neg_Λ :
    ¬∃ P : CompatibleMatrixPair (Fin 2) (Fin 2),
      P.row = Function.Embedding.refl (Fin 2) ∧
        P.B = (fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0) ∧
        P.d = (fun i : Fin 2 ↦ if i = 0 then 2 else 1) ∧
        P.Λ 0 1 = -1 := by
  rintro ⟨P, hrow, hB, hd, hΛ01⟩
  have hcomp := P.compat_of_subset_dec 0 0 (Finset.subset_univ _)
  rw [Fin.sum_univ_two, hB, hd, hrow, Function.Embedding.refl_apply,
    ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hcomp
  have hΛ10 : P.Λ 1 0 = 1 := by have hs := P.Λ_alt.neg_swap 1 0; omega
  simp [hΛ10] at hcomp

private def infSympEntry (i j : ℕ) : ℤ :=
  if i % 2 = 0 ∧ j = i + 1 then 1 else if i % 2 = 1 ∧ i = j + 1 then -1 else 0

private theorem infSympEntry_self (i : ℕ) : infSympEntry i i = 0 := by
  dsimp only [infSympEntry]; split_ifs <;> omega

private theorem infSympEntry_neg_swap (i j : ℕ) : infSympEntry i j = -infSympEntry j i := by
  dsimp only [infSympEntry]; split_ifs <;> omega

private theorem infSympEntry_col_support_subset (j : ℕ) :
    {i : ℕ | infSympEntry i j ≠ 0} ⊆ ({j - 1, j + 1} : Finset ℕ) := by
  intro i hi
  change infSympEntry i j ≠ 0 at hi
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  dsimp only [infSympEntry] at hi
  split_ifs at hi with h1 h2 <;> omega

/-- Non-degenerate infinite-rank compatible pair on `(ℕ, ℕ)` formed by an infinite direct sum of
rank-2 symplectic blocks `[[0, 1], [-1, 0]]` with unit multipliers `d = 1`. -/
def infSymplecticCompatiblePair : CompatibleMatrixPair ℕ ℕ where
  row := Function.Embedding.refl ℕ
  Λ := infSympEntry
  Λ_alt := isAlternatingIndexMatrix_iff.mpr ⟨infSympEntry_self, infSympEntry_neg_swap⟩
  B := infSympEntry
  col_support_finite j :=
    (Finset.finite_toSet {j - 1, j + 1}).subset (infSympEntry_col_support_subset j)
  d _ := 1
  d_pos _ := Nat.one_pos
  compat i j := by
    let hfin_i : {k : ℕ | infSympEntry k i ≠ 0}.Finite :=
      (Finset.finite_toSet {i - 1, i + 1}).subset (infSympEntry_col_support_subset i)
    let S : Finset ℕ := {i - 1, i + 1}
    have hsub : hfin_i.toFinset ⊆ S := fun k hk ↦
      infSympEntry_col_support_subset i (hfin_i.mem_toFinset.mp hk)
    have heq : hfin_i.toFinset.sum (fun k ↦ infSympEntry k i * infSympEntry k j) =
        S.sum (fun k ↦ infSympEntry k i * infSympEntry k j) := by
      refine Finset.sum_subset hsub fun k _ hnot ↦ ?_
      have h0 : infSympEntry k i = 0 := by
        by_contra hne; exact hnot (hfin_i.mem_toFinset.mpr hne)
      rw [h0, zero_mul]
    rw [heq, Function.Embedding.refl_apply]
    by_cases hne : i - 1 = i + 1
    · omega
    · dsimp only [S]
      rw [Finset.sum_pair hne]
      dsimp only [infSympEntry]
      split_ifs <;> omega

/-- Definitional unfolding of `infSymplecticCompatiblePair` into its data components. -/
theorem infSymplecticCompatiblePair_def :
    infSymplecticCompatiblePair.row = Function.Embedding.refl ℕ ∧
      infSymplecticCompatiblePair.Λ = (fun i j : ℕ ↦
        if i % 2 = 0 ∧ j = i + 1 then 1 else if i % 2 = 1 ∧ i = j + 1 then -1 else 0) ∧
      infSymplecticCompatiblePair.B = (fun i j : ℕ ↦
        if i % 2 = 0 ∧ j = i + 1 then 1 else if i % 2 = 1 ∧ i = j + 1 then -1 else 0) ∧
      infSymplecticCompatiblePair.d = fun _ ↦ 1 := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

/-- Mutable embedding of `infSymplecticCompatiblePair`. -/
@[simp] theorem infSymplecticCompatiblePair_row :
    infSymplecticCompatiblePair.row = Function.Embedding.refl ℕ := by
  with_unfolding_all rfl

/-- Exchange matrix entries of `infSymplecticCompatiblePair`. -/
@[simp] theorem infSymplecticCompatiblePair_B (i j : ℕ) :
    infSymplecticCompatiblePair.B i j =
      if i % 2 = 0 ∧ j = i + 1 then 1 else if i % 2 = 1 ∧ i = j + 1 then -1 else 0 := by
  with_unfolding_all rfl

/-- Alternating matrix entries of `infSymplecticCompatiblePair`. -/
@[simp] theorem infSymplecticCompatiblePair_Λ (i j : ℕ) :
    infSymplecticCompatiblePair.Λ i j =
      if i % 2 = 0 ∧ j = i + 1 then 1 else if i % 2 = 1 ∧ i = j + 1 then -1 else 0 := by
  with_unfolding_all rfl

/-- Diagonal multipliers of `infSymplecticCompatiblePair`. -/
@[simp] theorem infSymplecticCompatiblePair_d (i : ℕ) :
    infSymplecticCompatiblePair.d i = 1 := by
  with_unfolding_all rfl

/-- Non-triviality witness on `infSymplecticCompatiblePair`: `B 0 1 = 1` and `Λ 0 1 = 1`. -/
theorem infSymplecticCompatiblePair_non_trivial :
    infSymplecticCompatiblePair.B 0 1 = 1 ∧ infSymplecticCompatiblePair.Λ 0 1 = 1 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

end Witnesses

end QuantumCluster
