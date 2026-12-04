/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.RowOperator
public import PaperLib.Combinatorics.SymmetricFunction.BoundedString
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Data.Fintype.Perm

/-!
# Infinite-Volume Row Operators and Multi-Row Partition Functions for Vertex Models

This module extends the finite-volume transfer-matrix framework of
`PaperLib.Algebra.QuantumGroup.VertexModel.RowOperator` to the infinite half-line via finitely
supported bounded strings `Combinatorics.BoundedString n`. For a conserving `(n + 1)`-state vertex
model `VertexModel.VertexWeights (n + 1) K`, we establish tail vanishing and infinite-volume
stabilization at both extremal right boundaries (`0` and `Fin.last n`), construct the linear
infinite-volume row operator `infRowOpRightZero` and its dual companion `infRowDualOpRightTop` on
`Combinatorics.BoundedString n →₀ K`, prove commutativity (including for rescaled dual operators),
and develop multi-row operators, multi-row partition functions, exact finite-column truncation, and
primary-alphabet permutation symmetry for both the standard and dual families.

## Main declarations

* `VertexModel.VertexWeights.infRowElem`,
  `VertexModel.VertexWeights.rowWeight_eq_zero_of_rightZero_tail`,
  `VertexModel.VertexWeights.rowWeight_eq_zero_of_rightTop_tail`,
  `VertexModel.VertexWeights.infRowElem_eq_zero_of_rightZero_gt`,
  `VertexModel.VertexWeights.infRowElem_eq_zero_of_rightTop_gt`,
  `VertexModel.VertexWeights.rowWeight_eq_infRowElem_of_rightZero`,
  `VertexModel.VertexWeights.rowWeight_eq_infRowElem_of_rightTop`,
  `VertexModel.VertexWeights.infRowElem_eq_zero_of_weight_ne`: infinite-volume row matrix elements,
  tail vanishing, stabilization at extremal right boundaries `0` and `Fin.last n`, and total weight
  conservation.
* `VertexModel.VertexWeights.infRowOpRightZero`,
  `VertexModel.VertexWeights.infRowDualOpRightTop`,
  `VertexModel.VertexWeights.infRowOpRightZero_comm`,
  `VertexModel.VertexWeights.infRowDualOpRightTop_comm`,
  `VertexModel.VertexWeights.infRowDualOpRightTop_scale_comm`: infinite-volume row operators and
  dual row operators on `Combinatorics.BoundedString n →₀ K`, their matrix coefficients, vacuum
  preservation, finite-volume composition formulas, and commutativity.
* `VertexModel.VertexWeights.multiRowOp`, `VertexModel.VertexWeights.multiRowPartitionFn`,
  `VertexModel.VertexWeights.multiRowPartitionFn_eq_finite`,
  `VertexModel.VertexWeights.multiRowOp_perm`,
  `VertexModel.VertexWeights.multiRowPartitionFn_perm`: right-zero multi-row compositions,
  partition functions, finite-column truncation, and permutation symmetry.
* `VertexModel.VertexWeights.multiRowDualOp`, `VertexModel.VertexWeights.multiRowDualPartitionFn`,
  `VertexModel.VertexWeights.multiRowDualPartitionFn_eq_finite`,
  `VertexModel.VertexWeights.multiRowDualOp_perm_of_comm`,
  `VertexModel.VertexWeights.multiRowDualPartitionFn_perm_of_comm`,
  `VertexModel.VertexWeights.multiRowDualOp_perm`,
  `VertexModel.VertexWeights.multiRowDualPartitionFn_perm`,
  `VertexModel.VertexWeights.multiRowDualOp_scale_perm`,
  `VertexModel.VertexWeights.multiRowDualPartitionFn_scale_perm`: dual right-top multi-row
  operators, dual partition functions, reversed finite-column truncation, and permutation symmetry
  (including rescaled models).
-/

public section

open scoped BigOperators Matrix

namespace VertexModel

namespace VertexWeights

/-! ### 1. Infinite-volume stabilization and linear operators on bounded strings -/

section InfiniteRow

variable {n : ℕ} {K : Type*}

/-- Canonical infinite-volume row matrix element between bounded strings `T` (bottom) and `S`
(top), defined by evaluating the finite-volume row weight at the minimal common truncation width
`max T.supportBound S.supportBound`. -/
def infRowElem [Semiring K] (w : VertexWeights (n + 1) K) (a b : Fin (n + 1)) (x : K)
    (z : ℕ → K) (T S : Combinatorics.BoundedString n) : K :=
  w.rowWeight (max T.supportBound S.supportBound) a b x (fun k ↦ z k) (T.toFin _) (S.toFin _)

/-- Definitional unfolding of `VertexWeights.infRowElem`. -/
theorem infRowElem_def [Semiring K] (w : VertexWeights (n + 1) K) (a b : Fin (n + 1)) (x : K)
    (z : ℕ → K) (T S : Combinatorics.BoundedString n) :
    w.infRowElem a b x z T S =
      w.rowWeight (max T.supportBound S.supportBound) a b x (fun k ↦ z k)
        (T.toFin _) (S.toFin _) := by
  rfl

/-- Finite-volume tail vanishing for right boundary `0`: in a conserving `(n + 1)`-state model, if
the top configuration `i` vanishes from column `M` onward while the bottom configuration `j` has a
nonzero entry at some column `k ≥ M`, then `rowWeight L a 0 x z j i = 0`. -/
theorem rowWeight_eq_zero_of_rightZero_tail [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {L M : ℕ} (a : Fin (n + 1)) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin (n + 1))
    (hi : ∀ k : Fin L, M ≤ (k : ℕ) → i k = 0)
    (hj : ∃ k : Fin L, M ≤ (k : ℕ) ∧ j k ≠ 0) :
    w.rowWeight L a 0 x z j i = 0 := by
  induction L with
  | zero =>
    rcases hj with ⟨k, _, _⟩
    exact Fin.elim0 k
  | succ L ih =>
    rcases hj with ⟨k, hkM, hjk⟩
    have hML : M ≤ L := by omega
    rw [rowWeight_snoc]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hiL : i (Fin.last L) = 0 := hi (Fin.last L) (by simpa [Fin.val_last] using hML)
    by_cases hjL : j (Fin.last L) = 0
    · by_cases hc0 : c = 0
      · subst hc0
        have hk_lt : (k : ℕ) < L := by
          by_contra hge
          have hkeq : k = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
          exact hjk (hkeq ▸ hjL)
        have hzero :=
          ih (z ∘ Fin.castSucc) (j ∘ Fin.castSucc) (i ∘ Fin.castSucc)
            (fun r hr ↦ hi r.castSucc hr)
            ⟨⟨k, hk_lt⟩, hkM, by
              have hcast : (⟨k, hk_lt⟩ : Fin L).castSucc = k := Fin.ext rfl
              simpa [Function.comp, hcast] using hjk⟩
        rw [hzero, zero_mul]
      · have hne :
            (j (Fin.last L) : ℕ) + (c : ℕ) ≠ (i (Fin.last L) : ℕ) + ((0 : Fin (n + 1)) : ℕ) := by
          rw [hjL, hiL]
          have hcval : (c : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
          simp only [Fin.val_zero]
          omega
        rw [hc.eq_zero_of_ne hne, mul_zero]
    · have hne :
          (j (Fin.last L) : ℕ) + (c : ℕ) ≠ (i (Fin.last L) : ℕ) + ((0 : Fin (n + 1)) : ℕ) := by
        rw [hiL]
        have hjval : (j (Fin.last L) : ℕ) ≠ 0 := fun h ↦ hjL (Fin.ext h)
        simp only [Fin.val_zero]
        omega
      rw [hc.eq_zero_of_ne hne, mul_zero]

/-- Finite-volume tail vanishing for right boundary `Fin.last n`: in a conserving `(n + 1)`-state
model, if the bottom configuration `j` vanishes from column `M` onward while the top configuration
`i` has a nonzero entry at some column `k ≥ M`, then `rowWeight L a (Fin.last n) x z j i = 0`. -/
theorem rowWeight_eq_zero_of_rightTop_tail [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {L M : ℕ} (a : Fin (n + 1)) (x : K) (z : Fin L → K)
    (j i : Fin L → Fin (n + 1))
    (hj : ∀ k : Fin L, M ≤ (k : ℕ) → j k = 0)
    (hi : ∃ k : Fin L, M ≤ (k : ℕ) ∧ i k ≠ 0) :
    w.rowWeight L a (Fin.last n) x z j i = 0 := by
  induction L with
  | zero =>
    rcases hi with ⟨k, _, _⟩
    exact Fin.elim0 k
  | succ L ih =>
    rcases hi with ⟨k, hkM, hik⟩
    have hML : M ≤ L := by omega
    rw [rowWeight_snoc]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hjL : j (Fin.last L) = 0 := hj (Fin.last L) (by simpa [Fin.val_last] using hML)
    by_cases hiL : i (Fin.last L) = 0
    · by_cases hclast : c = Fin.last n
      · subst hclast
        have hk_lt : (k : ℕ) < L := by
          by_contra hge
          have hkeq : k = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
          exact hik (hkeq ▸ hiL)
        have hzero :=
          ih (z ∘ Fin.castSucc) (j ∘ Fin.castSucc) (i ∘ Fin.castSucc)
            (fun r hr ↦ hj r.castSucc hr)
            ⟨⟨k, hk_lt⟩, hkM, by
              have hcast : (⟨k, hk_lt⟩ : Fin L).castSucc = k := Fin.ext rfl
              simpa [Function.comp, hcast] using hik⟩
        rw [hzero, zero_mul]
      · have hne :
            (j (Fin.last L) : ℕ) + (c : ℕ) ≠
              (i (Fin.last L) : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ) := by
          rw [hjL, hiL]
          have hcval : (c : ℕ) ≠ n := fun h ↦ hclast (Fin.ext h)
          simp only [Fin.val_zero, Fin.val_last]
          omega
        rw [hc.eq_zero_of_ne hne, mul_zero]
    · have hne :
          (j (Fin.last L) : ℕ) + (c : ℕ) ≠
            (i (Fin.last L) : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ) := by
        rw [hjL]
        have hival : (i (Fin.last L) : ℕ) ≠ 0 := fun h ↦ hiL (Fin.ext h)
        have hcle : (c : ℕ) ≤ n := Fin.is_le c
        simp only [Fin.val_zero, Fin.val_last]
        omega
      rw [hc.eq_zero_of_ne hne, mul_zero]

/-- Support-bound vanishing at right boundary `0`: in a conserving model, `infRowElem a 0 x z T S`
vanishes whenever `S.supportBound < T.supportBound`. -/
theorem infRowElem_eq_zero_of_rightZero_gt [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (n + 1)) (x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString n} (hgt : S.supportBound < T.supportBound) :
    w.infRowElem a 0 x z T S = 0 := by
  rw [infRowElem_def]
  have hleMax : T.supportBound ≤ max T.supportBound S.supportBound := le_max_left _ _
  have hTne : T (T.supportBound - 1) ≠ 0 := by
    intro h0
    have hle : T.supportBound ≤ T.supportBound - 1 := by
      rw [Combinatorics.BoundedString.supportBound_le_iff]
      intro i hi
      by_cases heq : i = T.supportBound - 1
      · exact heq ▸ h0
      · exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (by omega)
    omega
  refine rowWeight_eq_zero_of_rightZero_tail hc (M := S.supportBound) a x _ _ _ ?_ ?_
  · intro k hk
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le hk
  · refine ⟨⟨T.supportBound - 1, by omega⟩, by dsimp; omega, ?_⟩
    intro h0
    have hval : T (T.supportBound - 1) = 0 := by
      have h := congrArg Fin.val h0
      rw [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero] at h
      exact h
    exact hTne hval

/-- Support-bound vanishing at right boundary `Fin.last n`: in a conserving model,
`infRowElem a (Fin.last n) x z T S` vanishes whenever `T.supportBound < S.supportBound`. -/
theorem infRowElem_eq_zero_of_rightTop_gt [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (n + 1)) (x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString n} (hgt : T.supportBound < S.supportBound) :
    w.infRowElem a (Fin.last n) x z T S = 0 := by
  rw [infRowElem_def]
  have hleMax : S.supportBound ≤ max T.supportBound S.supportBound := le_max_right _ _
  have hSne : S (S.supportBound - 1) ≠ 0 := by
    intro h0
    have hle : S.supportBound ≤ S.supportBound - 1 := by
      rw [Combinatorics.BoundedString.supportBound_le_iff]
      intro i hi
      by_cases heq : i = S.supportBound - 1
      · exact heq ▸ h0
      · exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le (by omega)
    omega
  refine rowWeight_eq_zero_of_rightTop_tail hc (M := T.supportBound) a x _ _ _ ?_ ?_
  · intro k hk
    ext
    simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero]
    exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le hk
  · refine ⟨⟨S.supportBound - 1, by omega⟩, by dsimp; omega, ?_⟩
    intro h0
    have hval : S (S.supportBound - 1) = 0 := by
      have h := congrArg Fin.val h0
      rw [Combinatorics.BoundedString.toFin_apply_val, Fin.val_zero] at h
      exact h
    exact hSne hval

/-- Infinite-volume stabilization for right boundary `0`: if `w` is conserving and normalizes the
all-`0` vertex at every column `(x, z k)`, then the finite-volume row weight stabilizes to
`infRowElem a 0 x z T S` for all column widths `L ≥ max T.supportBound S.supportBound`. -/
theorem rowWeight_eq_infRowElem_of_rightZero [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a : Fin (n + 1)} {x : K} {z : ℕ → K}
    (h0 : ∀ k : ℕ, w.weight x (z k) 0 0 0 0 = 1)
    {T S : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    w.rowWeight L a 0 x (fun k ↦ z k) (T.toFin L) (S.toFin L) =
      w.infRowElem a 0 x z T S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero =>
    exact (infRowElem_def w a 0 x z T S).symm
  | succ m ih =>
    set M := max T.supportBound S.supportBound + m
    have hle : max T.supportBound S.supportBound ≤ M := Nat.le_add_right _ _
    have hTL : T.toFin (M + 1) (Fin.last M) = 0 := by
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
        (le_trans (le_max_left _ _) hle)
    have hSL : S.toFin (M + 1) (Fin.last M) = 0 := by
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
        (le_trans (le_max_right _ _) hle)
    rw [show max T.supportBound S.supportBound + (m + 1) = M + 1 from rfl,
      rowWeight_snoc, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hTL, hSL]
      simp only [Fin.val_last]
      rw [h0 M, mul_one]
      have hTcast : T.toFin (M + 1) ∘ Fin.castSucc = T.toFin M := by
        funext k
        exact Fin.ext (by
          simp only [Function.comp_apply, Combinatorics.BoundedString.toFin_apply_val,
            Fin.val_castSucc])
      have hScast : S.toFin (M + 1) ∘ Fin.castSucc = S.toFin M := by
        funext k
        exact Fin.ext (by
          simp only [Function.comp_apply, Combinatorics.BoundedString.toFin_apply_val,
            Fin.val_castSucc])
      have hzcast : (fun k : Fin (M + 1) ↦ z k) ∘ Fin.castSucc = fun k : Fin M ↦ z k := by
        funext k
        rfl
      rw [hTcast, hScast, hzcast]
      exact ih hle
    · intro c _ hc0
      rw [hTL, hSL]
      have hne :
          ((0 : Fin (n + 1)) : ℕ) + (c : ℕ) ≠
            ((0 : Fin (n + 1)) : ℕ) + ((0 : Fin (n + 1)) : ℕ) := by
        have hcval : (c : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
        simp only [Fin.val_zero]
        omega
      rw [hc.eq_zero_of_ne hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h

/-- Infinite-volume stabilization for right boundary `Fin.last n`: if `w` is conserving and
normalizes the empty-vertical maximal-horizontal vertex `(0, Fin.last n; 0, Fin.last n)` at every
column `(x, z k)`, then the finite-volume row weight stabilizes to
`infRowElem a (Fin.last n) x z T S` for all `L ≥ max T.supportBound S.supportBound`. -/
theorem rowWeight_eq_infRowElem_of_rightTop [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a : Fin (n + 1)} {x : K} {z : ℕ → K}
    (htop : ∀ k : ℕ, w.weight x (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    {T S : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    w.rowWeight L a (Fin.last n) x (fun k ↦ z k) (T.toFin L) (S.toFin L) =
      w.infRowElem a (Fin.last n) x z T S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero =>
    exact (infRowElem_def w a (Fin.last n) x z T S).symm
  | succ m ih =>
    set M := max T.supportBound S.supportBound + m
    have hle : max T.supportBound S.supportBound ≤ M := Nat.le_add_right _ _
    have hTL : T.toFin (M + 1) (Fin.last M) = 0 := by
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
        (le_trans (le_max_left _ _) hle)
    have hSL : S.toFin (M + 1) (Fin.last M) = 0 := by
      ext
      simp only [Combinatorics.BoundedString.toFin_apply_val, Fin.val_last, Fin.val_zero]
      exact Combinatorics.BoundedString.apply_eq_zero_of_supportBound_le
        (le_trans (le_max_right _ _) hle)
    rw [show max T.supportBound S.supportBound + (m + 1) = M + 1 from rfl,
      rowWeight_snoc, Finset.sum_eq_single (Fin.last n)]
    · rw [hTL, hSL]
      simp only [Fin.val_last]
      rw [htop M, mul_one]
      have hTcast : T.toFin (M + 1) ∘ Fin.castSucc = T.toFin M := by
        funext k
        exact Fin.ext (by
          simp only [Function.comp_apply, Combinatorics.BoundedString.toFin_apply_val,
            Fin.val_castSucc])
      have hScast : S.toFin (M + 1) ∘ Fin.castSucc = S.toFin M := by
        funext k
        exact Fin.ext (by
          simp only [Function.comp_apply, Combinatorics.BoundedString.toFin_apply_val,
            Fin.val_castSucc])
      have hzcast : (fun k : Fin (M + 1) ↦ z k) ∘ Fin.castSucc = fun k : Fin M ↦ z k := by
        funext k
        rfl
      rw [hTcast, hScast, hzcast]
      exact ih hle
    · intro c _ hclast
      rw [hTL, hSL]
      have hne :
          ((0 : Fin (n + 1)) : ℕ) + (c : ℕ) ≠
            ((0 : Fin (n + 1)) : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ) := by
        have hcval : (c : ℕ) ≠ n := fun h ↦ hclast (Fin.ext h)
        simp only [Fin.val_zero, Fin.val_last]
        omega
      rw [hc.eq_zero_of_ne hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (Fin.last n)) h

/-- Infinite-volume total weight conservation: in a conserving model, `infRowElem a b x z T S`
vanishes unless `T.weight + a = S.weight + b`. -/
theorem infRowElem_eq_zero_of_weight_ne [Semiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a b : Fin (n + 1)) (x : K) (z : ℕ → K)
    {T S : Combinatorics.BoundedString n}
    (hne : T.weight + (a : ℕ) ≠ S.weight + (b : ℕ)) :
    w.infRowElem a b x z T S = 0 := by
  rw [infRowElem_def]
  apply rowWeight_eq_zero_of_ne hc
  have hTw :
      (∑ k : Fin (max T.supportBound S.supportBound), (T.toFin _ k : ℕ)) = T.weight := by
    rw [Combinatorics.BoundedString.weight_eq_sum_range (le_max_left _ _),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Combinatorics.BoundedString.toFin_apply_val _ T k
  have hSw :
      (∑ k : Fin (max T.supportBound S.supportBound), (S.toFin _ k : ℕ)) = S.weight := by
    rw [Combinatorics.BoundedString.weight_eq_sum_range (le_max_right _ _),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Combinatorics.BoundedString.toFin_apply_val _ S k
  rw [hTw, hSw]
  exact hne

/-- Infinite-volume row operator with right horizontal boundary `0`, acting linearly on the free
module `Combinatorics.BoundedString n →₀ K` by mapping each basis ket `|S⟩` to
`∑_{T : supportBound T ≤ supportBound S} infRowElem a 0 x z T S • |T⟩`. -/
noncomputable def infRowOpRightZero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) :
    Module.End K (Combinatorics.BoundedString n →₀ K) :=
  Finsupp.linearCombination K fun S ↦
    ∑ T : { T : Combinatorics.BoundedString n // T.supportBound ≤ S.supportBound },
      Finsupp.single T.1 (w.infRowElem a 0 x z T.1 S)

/-- Definitional unfolding of `VertexWeights.infRowOpRightZero`. -/
theorem infRowOpRightZero_def [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) :
    w.infRowOpRightZero a x z =
      Finsupp.linearCombination K fun S ↦
        ∑ T : { T : Combinatorics.BoundedString n // T.supportBound ≤ S.supportBound },
          Finsupp.single T.1 (w.infRowElem a 0 x z T.1 S) := by
  rfl

/-- Action of `infRowOpRightZero` on a single basis element `Finsupp.single S 1`. -/
theorem infRowOpRightZero_single [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) (S : Combinatorics.BoundedString n) :
    w.infRowOpRightZero a x z (Finsupp.single S 1) =
      ∑ T : { T : Combinatorics.BoundedString n // T.supportBound ≤ S.supportBound },
        Finsupp.single T.1 (w.infRowElem a 0 x z T.1 S) := by
  rw [infRowOpRightZero_def, Finsupp.linearCombination_single, one_smul]

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem infRowElem_zero_zero [Semiring K] (w : VertexWeights (n + 1) K)
    (a b : Fin (n + 1)) (x : K) (z : ℕ → K) :
    w.infRowElem a b x z 0 0 = if a = b then 1 else 0 := by
  rw [infRowElem_def]
  have heq : max (0 : Combinatorics.BoundedString n).supportBound
      (0 : Combinatorics.BoundedString n).supportBound = 0 := by
    simp [Combinatorics.BoundedString.supportBound_zero]
  generalize max (0 : Combinatorics.BoundedString n).supportBound
      (0 : Combinatorics.BoundedString n).supportBound = M at heq ⊢
  subst heq
  exact rowWeight_zero w a b x _ _ _

/-- Matrix coefficient of `infRowOpRightZero` in the basis of bounded strings, under
conservation. -/
theorem infRowOpRightZero_apply_single [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (n + 1)) (x : K) (z : ℕ → K)
    (S T : Combinatorics.BoundedString n) :
    (w.infRowOpRightZero a x z (Finsupp.single S 1)) T = w.infRowElem a 0 x z T S := by
  rw [infRowOpRightZero_single, finsupp_finset_sum_apply]
  by_cases hle : T.supportBound ≤ S.supportBound
  · rw [Finset.sum_eq_single ⟨T, hle⟩]
    · simp
    · intro U _ hU
      have hne : U.1 ≠ T := fun h ↦ hU (Subtype.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hgt : S.supportBound < T.supportBound := Nat.lt_of_not_ge hle
    rw [infRowElem_eq_zero_of_rightZero_gt hc a x z hgt]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    have hne : U.1 ≠ T := fun h ↦ hle (h ▸ U.2)
    simp [hne]

/-- The empty string `0` is a fixed point of `infRowOpRightZero 0 x z`. -/
theorem infRowOpRightZero_single_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (x : K) (z : ℕ → K) :
    w.infRowOpRightZero 0 x z (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [infRowOpRightZero_single]
  have hmem : (0 : Combinatorics.BoundedString n).supportBound ≤
      (0 : Combinatorics.BoundedString n).supportBound := le_refl _
  rw [Finset.sum_eq_single (⟨0, hmem⟩ :
      { T : Combinatorics.BoundedString n //
        T.supportBound ≤ (0 : Combinatorics.BoundedString n).supportBound })]
  · rw [infRowElem_zero_zero]
    simp
  · intro U _ hU
    have hU0 : U.1 = 0 := by
      have hle : U.1.supportBound ≤ 0 := by
        simpa [Combinatorics.BoundedString.supportBound_zero] using U.2
      exact Combinatorics.BoundedString.supportBound_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    exact absurd (Subtype.ext hU0) hU
  · intro h
    exact absurd (Finset.mem_univ (⟨0, hmem⟩ :
      { T : Combinatorics.BoundedString n //
        T.supportBound ≤ (0 : Combinatorics.BoundedString n).supportBound })) h

private theorem sum_bounded_le_eq_sum_bounded_le [AddCommMonoid K] {M L : ℕ} (hML : M ≤ L)
    (f : Combinatorics.BoundedString n → K)
    (hf : ∀ U : Combinatorics.BoundedString n, M < U.supportBound → f U = 0) :
    (∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ M }, f U.1) =
      ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ L }, f U.1 := by
  refine Finset.sum_bij_ne_zero (fun U _ _ ↦ ⟨U.1, le_trans U.2 hML⟩) ?_ ?_ ?_ ?_
  · intro U _ _
    exact Finset.mem_univ _
  · intro U₁ _ _ U₂ _ _ h
    exact Subtype.ext (congrArg
      (Subtype.val : { U : Combinatorics.BoundedString n // U.supportBound ≤ L } → _) h)
  · intro V _ hV
    have hle : V.1.supportBound ≤ M := by
      by_contra hgt
      exact hV (hf V.1 (Nat.lt_of_not_ge hgt))
    exact ⟨⟨V.1, hle⟩, Finset.mem_univ _, hV, rfl⟩
  · intro _ _ _
    rfl

private theorem finsupp_eq_sum_bounded [Semiring K] {M : ℕ}
    (g : Combinatorics.BoundedString n →₀ K)
    (hg : ∀ U : Combinatorics.BoundedString n, M < U.supportBound → g U = 0) :
    g = ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ M },
      g U.1 • Finsupp.single U.1 (1 : K) := by
  ext V
  rw [finsupp_finset_sum_apply]
  by_cases hle : V.supportBound ≤ M
  · rw [Finset.sum_eq_single ⟨V, hle⟩]
    · simp
    · intro U _ hU
      have hne : U.1 ≠ V := fun h ↦ hU (Subtype.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hg V (Nat.lt_of_not_ge hle)]
    symm
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    have hne : U.1 ≠ V := fun h ↦ hle (h ▸ U.2)
    simp [hne]

/-- Composition of two `infRowOpRightZero` operators agrees on basis matrix elements with the
finite-volume matrix product at any truncation width `L ≥ max T.supportBound S.supportBound`. -/
theorem infRowOpRightZero_comp_apply_single [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a b : Fin (n + 1)} {x y : K} {z : ℕ → K}
    (h0x : ∀ k : ℕ, w.weight x (z k) 0 0 0 0 = 1)
    (h0y : ∀ k : ℕ, w.weight y (z k) 0 0 0 0 = 1)
    {T S : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    ((w.infRowOpRightZero a x z ∘ₗ w.infRowOpRightZero b y z) (Finsupp.single S 1)) T =
      (w.rowOp L a 0 x (fun k ↦ z k) * w.rowOp L b 0 y (fun k ↦ z k)) (T.toFin L) (S.toFin L) := by
  have hS : S.supportBound ≤ L := le_trans (le_max_right _ _) hL
  have hT : T.supportBound ≤ L := le_trans (le_max_left _ _) hL
  rw [LinearMap.comp_apply, infRowOpRightZero_single, map_sum, finsupp_finset_sum_apply]
  have hterm :
      ∀ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ S.supportBound },
        (w.infRowOpRightZero a x z (Finsupp.single U.1 (w.infRowElem b 0 y z U.1 S))) T =
          w.infRowElem a 0 x z T U.1 * w.infRowElem b 0 y z U.1 S := by
    intro U
    rw [← mul_one (w.infRowElem b 0 y z U.1 S), ← Finsupp.smul_single',
      map_smul, Finsupp.smul_apply, smul_eq_mul, infRowOpRightZero_apply_single hc, mul_comm,
      mul_one]
  simp_rw [hterm]
  rw [sum_bounded_le_eq_sum_bounded_le hS (fun U ↦ w.infRowElem a 0 x z T U *
      w.infRowElem b 0 y z U S) (fun U hU ↦ by
        rw [infRowElem_eq_zero_of_rightZero_gt hc b y z hU, mul_zero])]
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded n L) _ _ fun U ↦ ?_
  simp only [Combinatorics.BoundedString.equivFinBounded_apply, rowOp_apply]
  rw [rowWeight_eq_infRowElem_of_rightZero hc h0x (max_le hT U.2),
    rowWeight_eq_infRowElem_of_rightZero hc h0y (max_le U.2 hS)]

/-- Commutativity of infinite-volume right-zero row operators: if `w` is conserving, normalizes the
all-`0` vertex at `(x, z k)` and `(y, z k)`, satisfies the quantum Yang--Baxter equation at
`(x, y, z k)` for all `k`, and has frozen boundary states `a` and `0` at `(x, y)`, then
`infRowOpRightZero a x z` and `infRowOpRightZero a y z` commute. -/
theorem infRowOpRightZero_comm [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a : Fin (n + 1)} {x y : K} {z : ℕ → K}
    (h0x : ∀ k : ℕ, w.weight x (z k) 0 0 0 0 = 1)
    (h0y : ∀ k : ℕ, w.weight y (z k) 0 0 0 0 = 1)
    (hybe : ∀ k : ℕ, w.SatisfiesYBEAt x y (z k))
    (ha : w.HasFrozenAt a x y) (h0 : w.HasFrozenAt 0 x y) :
    w.infRowOpRightZero a x z ∘ₗ w.infRowOpRightZero a y z =
      w.infRowOpRightZero a y z ∘ₗ w.infRowOpRightZero a x z := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  ext T
  let L : ℕ := max T.supportBound S.supportBound
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    infRowOpRightZero_comp_apply_single hc h0x h0y (le_refl L),
    infRowOpRightZero_comp_apply_single hc h0y h0x (le_refl L),
    rowOp_comm_of_frozen (fun k : Fin L ↦ hybe k) ha h0]

/-- Dual infinite-volume row operator with maximal right boundary `Fin.last n`, acting linearly on
`Combinatorics.BoundedString n →₀ K` by mapping each basis bra `⟨T|` to
`∑_{S : supportBound S ≤ supportBound T} infRowElem a (Fin.last n) x z T S • ⟨S|`. -/
noncomputable def infRowDualOpRightTop [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) :
    Module.End K (Combinatorics.BoundedString n →₀ K) :=
  Finsupp.linearCombination K fun T ↦
    ∑ S : { S : Combinatorics.BoundedString n // S.supportBound ≤ T.supportBound },
      Finsupp.single S.1 (w.infRowElem a (Fin.last n) x z T S.1)

/-- Definitional unfolding of `VertexWeights.infRowDualOpRightTop`. -/
theorem infRowDualOpRightTop_def [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) :
    w.infRowDualOpRightTop a x z =
      Finsupp.linearCombination K fun T ↦
        ∑ S : { S : Combinatorics.BoundedString n // S.supportBound ≤ T.supportBound },
          Finsupp.single S.1 (w.infRowElem a (Fin.last n) x z T S.1) := by
  rfl

/-- Action of `infRowDualOpRightTop` on a single basis element `Finsupp.single T 1`. -/
theorem infRowDualOpRightTop_single [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin (n + 1)) (x : K) (z : ℕ → K) (T : Combinatorics.BoundedString n) :
    w.infRowDualOpRightTop a x z (Finsupp.single T 1) =
      ∑ S : { S : Combinatorics.BoundedString n // S.supportBound ≤ T.supportBound },
        Finsupp.single S.1 (w.infRowElem a (Fin.last n) x z T S.1) := by
  rw [infRowDualOpRightTop_def, Finsupp.linearCombination_single, one_smul]

/-- Matrix coefficient of `infRowDualOpRightTop` in the basis of bounded strings, under
conservation. -/
theorem infRowDualOpRightTop_apply_single [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (n + 1)) (x : K) (z : ℕ → K)
    (T S : Combinatorics.BoundedString n) :
    (w.infRowDualOpRightTop a x z (Finsupp.single T 1)) S =
      w.infRowElem a (Fin.last n) x z T S := by
  rw [infRowDualOpRightTop_single, finsupp_finset_sum_apply]
  by_cases hle : S.supportBound ≤ T.supportBound
  · rw [Finset.sum_eq_single ⟨S, hle⟩]
    · simp
    · intro U _ hU
      have hne : U.1 ≠ S := fun h ↦ hU (Subtype.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hgt : T.supportBound < S.supportBound := Nat.lt_of_not_ge hle
    rw [infRowElem_eq_zero_of_rightTop_gt hc a x z hgt]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    have hne : U.1 ≠ S := fun h ↦ hle (h ▸ U.2)
    simp [hne]

/-- The empty string `0` is a fixed point of `infRowDualOpRightTop (Fin.last n) x z`. -/
theorem infRowDualOpRightTop_single_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (x : K) (z : ℕ → K) :
    w.infRowDualOpRightTop (Fin.last n) x z (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [infRowDualOpRightTop_single]
  have hmem : (0 : Combinatorics.BoundedString n).supportBound ≤
      (0 : Combinatorics.BoundedString n).supportBound := le_refl _
  rw [Finset.sum_eq_single (⟨0, hmem⟩ :
      { S : Combinatorics.BoundedString n //
        S.supportBound ≤ (0 : Combinatorics.BoundedString n).supportBound })]
  · rw [infRowElem_zero_zero]
    simp
  · intro U _ hU
    have hU0 : U.1 = 0 := by
      have hle : U.1.supportBound ≤ 0 := by
        simpa [Combinatorics.BoundedString.supportBound_zero] using U.2
      exact Combinatorics.BoundedString.supportBound_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    exact absurd (Subtype.ext hU0) hU
  · intro h
    exact absurd (Finset.mem_univ (⟨0, hmem⟩ :
      { S : Combinatorics.BoundedString n //
        S.supportBound ≤ (0 : Combinatorics.BoundedString n).supportBound })) h

/-- Composition of two `infRowDualOpRightTop` operators agrees on basis matrix elements with the
reversed finite-volume matrix product at any truncation width
`L ≥ max T.supportBound S.supportBound`. -/
theorem infRowDualOpRightTop_comp_apply_single [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a b : Fin (n + 1)} {x y : K} {z : ℕ → K}
    (htopx : ∀ k : ℕ, w.weight x (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (htopy : ∀ k : ℕ, w.weight y (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    {T S : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max T.supportBound S.supportBound ≤ L) :
    ((w.infRowDualOpRightTop a x z ∘ₗ w.infRowDualOpRightTop b y z) (Finsupp.single T 1)) S =
      (w.rowOp L b (Fin.last n) y (fun k ↦ z k) * w.rowOp L a (Fin.last n) x (fun k ↦ z k))
        (T.toFin L) (S.toFin L) := by
  have hT : T.supportBound ≤ L := le_trans (le_max_left _ _) hL
  have hS : S.supportBound ≤ L := le_trans (le_max_right _ _) hL
  rw [LinearMap.comp_apply, infRowDualOpRightTop_single, map_sum, finsupp_finset_sum_apply]
  have hterm :
      ∀ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ T.supportBound },
        (w.infRowDualOpRightTop a x z
          (Finsupp.single U.1 (w.infRowElem b (Fin.last n) y z T U.1))) S =
          w.infRowElem b (Fin.last n) y z T U.1 * w.infRowElem a (Fin.last n) x z U.1 S := by
    intro U
    rw [← mul_one (w.infRowElem b (Fin.last n) y z T U.1), ← Finsupp.smul_single',
      map_smul, Finsupp.smul_apply, smul_eq_mul, infRowDualOpRightTop_apply_single hc, mul_one]
  simp_rw [hterm]
  rw [sum_bounded_le_eq_sum_bounded_le hT (fun U ↦ w.infRowElem b (Fin.last n) y z T U *
      w.infRowElem a (Fin.last n) x z U S) (fun U hU ↦ by
        rw [infRowElem_eq_zero_of_rightTop_gt hc b y z hU, zero_mul])]
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded n L) _ _ fun U ↦ ?_
  simp only [Combinatorics.BoundedString.equivFinBounded_apply, rowOp_apply]
  rw [rowWeight_eq_infRowElem_of_rightTop hc htopy (max_le hT U.2),
    rowWeight_eq_infRowElem_of_rightTop hc htopx (max_le U.2 hS)]

/-- Commutativity of dual infinite-volume right-top row operators: if `w` is conserving,
normalizes `(0, Fin.last n; 0, Fin.last n)` at `(x, z k)` and `(y, z k)`, satisfies the quantum
Yang--Baxter equation at `(x, y, z k)` for all `k`, and has frozen boundary states `a` and
`Fin.last n` at `(x, y)`, then `infRowDualOpRightTop a x z` and `infRowDualOpRightTop a y z`
commute. -/
theorem infRowDualOpRightTop_comm [CommSemiring K] {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) {a : Fin (n + 1)} {x y : K} {z : ℕ → K}
    (htopx : ∀ k : ℕ, w.weight x (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (htopy : ∀ k : ℕ, w.weight y (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ k : ℕ, w.SatisfiesYBEAt x y (z k))
    (ha : w.HasFrozenAt a x y) (htop : w.HasFrozenAt (Fin.last n) x y) :
    w.infRowDualOpRightTop a x z ∘ₗ w.infRowDualOpRightTop a y z =
      w.infRowDualOpRightTop a y z ∘ₗ w.infRowDualOpRightTop a x z := by
  refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
  ext S
  let L : ℕ := max T.supportBound S.supportBound
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    infRowDualOpRightTop_comp_apply_single hc htopx htopy (le_refl L),
    infRowDualOpRightTop_comp_apply_single hc htopy htopx (le_refl L),
    ← rowOp_comm_of_frozen (fun k : Fin L ↦ hybe k) ha htop]

/-- Commutativity of rescaled dual infinite-volume right-top row operators: if `w` is conserving,
satisfies the quantum Yang--Baxter equation at `(x, y, z k)` for all `k`, has frozen boundary
states `a` and `Fin.last n` at `(x, y)`, and the rescaled model `w.scale f` normalizes
`(0, Fin.last n; 0, Fin.last n)` at `(x, z k)` and `(y, z k)` for all `k`, then
`(w.scale f).infRowDualOpRightTop a x z` and `(w.scale f).infRowDualOpRightTop a y z` commute. -/
theorem infRowDualOpRightTop_scale_comm [CommSemiring K] (f : K → K → K)
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving) {a : Fin (n + 1)} {x y : K}
    {z : ℕ → K}
    (htopx : ∀ k : ℕ, (w.scale f).weight x (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (htopy : ∀ k : ℕ, (w.scale f).weight y (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ k : ℕ, w.SatisfiesYBEAt x y (z k))
    (ha : w.HasFrozenAt a x y) (htop : w.HasFrozenAt (Fin.last n) x y) :
    (w.scale f).infRowDualOpRightTop a x z ∘ₗ (w.scale f).infRowDualOpRightTop a y z =
      (w.scale f).infRowDualOpRightTop a y z ∘ₗ (w.scale f).infRowDualOpRightTop a x z := by
  refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
  ext S
  let L : ℕ := max T.supportBound S.supportBound
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    infRowDualOpRightTop_comp_apply_single (hc.scale f) htopx htopy (le_refl L),
    infRowDualOpRightTop_comp_apply_single (hc.scale f) htopy htopx (le_refl L),
    ← rowOp_scale_comm_of_frozen f (fun k : Fin L ↦ hybe k) ha htop]

end InfiniteRow

/-! ### 2. Multi-row operators, partition functions, truncation, and permutation symmetry -/

section MultiRow

variable {n : ℕ} {K : Type*}

/-- Infinite-volume multi-row operator on `Combinatorics.BoundedString n →₀ K`, obtained by
composing `N` right-zero row operators `infRowOpRightZero (a r) (x r) z`. -/
noncomputable def multiRowOp [CommSemiring K] (w : VertexWeights (n + 1) K) :
    ∀ {N : ℕ}, (Fin N → Fin (n + 1)) → (Fin N → K) → (ℕ → K) →
      Module.End K (Combinatorics.BoundedString n →₀ K)
  | 0, _, _, _ => LinearMap.id
  | _ + 1, a, x, z =>
    w.infRowOpRightZero (a 0) (x 0) z ∘ₗ w.multiRowOp (a ∘ Fin.succ) (x ∘ Fin.succ) z

/-- A zero-row infinite-volume multi-row operator is the identity map. -/
@[simp]
theorem multiRowOp_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K) :
    w.multiRowOp a x z = LinearMap.id := by
  rfl

/-- Head factorization of `multiRowOp` splitting off row `0`. -/
@[simp]
theorem multiRowOp_succ [CommSemiring K] (w : VertexWeights (n + 1) K) {N : ℕ}
    (a : Fin (N + 1) → Fin (n + 1)) (x : Fin (N + 1) → K) (z : ℕ → K) :
    w.multiRowOp a x z =
      w.infRowOpRightZero (a 0) (x 0) z ∘ₗ w.multiRowOp (a ∘ Fin.succ) (x ∘ Fin.succ) z := by
  rfl

/-- Multi-row partition function with left boundary states `a : Fin N → Fin (n + 1)`, horizontal
parameters `x : Fin N → K`, column parameters `z : ℕ → K`, bottom configuration `bot`, and top
configuration `top` (with right horizontal boundary `0` on every row). -/
noncomputable def multiRowPartitionFn [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) : K :=
  (w.multiRowOp a x z (Finsupp.single top 1)) bot

/-- Definitional unfolding of `VertexWeights.multiRowPartitionFn`. -/
theorem multiRowPartitionFn_def [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowPartitionFn a x z bot top =
      (w.multiRowOp a x z (Finsupp.single top 1)) bot := by
  rfl

/-- A zero-row partition function is the Kronecker delta `if bot = top then 1 else 0`. -/
@[simp]
theorem multiRowPartitionFn_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowPartitionFn a x z bot top = if bot = top then 1 else 0 := by
  simp only [multiRowPartitionFn_def, multiRowOp_zero, LinearMap.id_apply, Finsupp.single_apply,
    eq_comm]

/-- Support-bound monotonicity of `multiRowPartitionFn`: the partition function vanishes whenever
`top.supportBound < bot.supportBound`. -/
theorem multiRowPartitionFn_eq_zero_of_gt [CommSemiring K] {N : ℕ}
    (w : VertexWeights (n + 1) K) (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    {bot top : Combinatorics.BoundedString n} (hgt : top.supportBound < bot.supportBound) :
    w.multiRowPartitionFn a x z bot top = 0 := by
  induction N generalizing bot with
  | zero =>
    rw [multiRowPartitionFn_zero]
    have hne : bot ≠ top := fun h ↦ by
      rw [h] at hgt
      exact lt_irrefl _ hgt
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  | succ N ih =>
    rw [multiRowPartitionFn_def, multiRowOp_succ, LinearMap.comp_apply]
    have hdecomp :
        w.multiRowOp (a ∘ Fin.succ) (x ∘ Fin.succ) z (Finsupp.single top 1) =
          ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ top.supportBound },
            w.multiRowPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z U.1 top •
              Finsupp.single U.1 (1 : K) :=
      finsupp_eq_sum_bounded _ fun U hU ↦ ih (a ∘ Fin.succ) (x ∘ Fin.succ) hU
    rw [hdecomp, map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, infRowOpRightZero_single,
      finsupp_finset_sum_apply]
    have hsum0 :
        (∑ V : { V : Combinatorics.BoundedString n // V.supportBound ≤ U.1.supportBound },
          (Finsupp.single V.1 (w.infRowElem (a 0) 0 (x 0) z V.1 U.1)) bot) = 0 := by
      refine Finset.sum_eq_zero fun V _ ↦ ?_
      have hne : V.1 ≠ bot := fun h ↦ by
        have hle : V.1.supportBound ≤ top.supportBound := le_trans V.2 U.2
        rw [h] at hle
        omega
      simp [hne]
    rw [hsum0, mul_zero]

/-- Recursive expansion of `multiRowPartitionFn` splitting off row `0`, under conservation. -/
theorem multiRowPartitionFn_succ [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (N + 1) → Fin (n + 1)) (x : Fin (N + 1) → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowPartitionFn a x z bot top =
      ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ top.supportBound },
        w.infRowElem (a 0) 0 (x 0) z bot U.1 *
          w.multiRowPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z U.1 top := by
  rw [multiRowPartitionFn_def, multiRowOp_succ, LinearMap.comp_apply]
  have hdecomp :
      w.multiRowOp (a ∘ Fin.succ) (x ∘ Fin.succ) z (Finsupp.single top 1) =
        ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ top.supportBound },
          w.multiRowPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z U.1 top •
            Finsupp.single U.1 (1 : K) :=
    finsupp_eq_sum_bounded _ fun U hU ↦
      multiRowPartitionFn_eq_zero_of_gt w (a ∘ Fin.succ) (x ∘ Fin.succ) z hU
  rw [hdecomp, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, infRowOpRightZero_apply_single hc, mul_comm]

/-- Finite-column truncation theorem: under conservation and all-`0` vertex normalization on every
row, the infinite-volume multi-row partition function equals the `(bot.toFin L, top.toFin L)` entry
of the finite-volume matrix product `multiRowFinOp` at any width
`L ≥ max bot.supportBound top.supportBound`. -/
theorem multiRowPartitionFn_eq_finite [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (h0 : ∀ (r : Fin N) (k : ℕ), w.weight (x r) (z k) 0 0 0 0 = 1)
    {bot top : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max bot.supportBound top.supportBound ≤ L) :
    w.multiRowPartitionFn a x z bot top =
      w.multiRowFinOp L 0 a x (fun k ↦ z k) (bot.toFin L) (top.toFin L) := by
  induction N generalizing bot with
  | zero =>
    rw [multiRowPartitionFn_zero, multiRowFinOp_zero, Matrix.one_apply]
    have hiff : bot = top ↔ bot.toFin L = top.toFin L := by
      constructor
      · intro h
        rw [h]
      · intro h
        have hbot : bot.supportBound ≤ L := le_trans (le_max_left _ _) hL
        have htop : top.supportBound ≤ L := le_trans (le_max_right _ _) hL
        rw [← Combinatorics.BoundedString.ofFin_toFin hbot,
          ← Combinatorics.BoundedString.ofFin_toFin htop, h]
    by_cases h : bot = top
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mp h)).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mpr hp)).elim)]
  | succ N ih =>
    have hbot : bot.supportBound ≤ L := le_trans (le_max_left _ _) hL
    have htop : top.supportBound ≤ L := le_trans (le_max_right _ _) hL
    rw [multiRowPartitionFn_succ hc, multiRowFinOp_succ, Matrix.mul_apply]
    rw [sum_bounded_le_eq_sum_bounded_le htop
      (fun U ↦ w.infRowElem (a 0) 0 (x 0) z bot U *
        w.multiRowPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z U top)
      (fun U hU ↦ by
        rw [multiRowPartitionFn_eq_zero_of_gt w (a ∘ Fin.succ) (x ∘ Fin.succ) z hU, mul_zero])]
    refine Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded n L) _ _ fun U ↦ ?_
    simp only [Combinatorics.BoundedString.equivFinBounded_apply, rowOp_apply]
    rw [rowWeight_eq_infRowElem_of_rightZero hc (h0 0) (max_le hbot U.2),
      ih (a ∘ Fin.succ) (x ∘ Fin.succ) (fun r k ↦ h0 r.succ k) (max_le U.2 htop)]

/-- Dual infinite-volume multi-row operator on `Combinatorics.BoundedString n →₀ K`, obtained by
composing `N` right-top dual row operators `infRowDualOpRightTop (a r) (x r) z`. -/
noncomputable def multiRowDualOp [CommSemiring K] (w : VertexWeights (n + 1) K) :
    ∀ {N : ℕ}, (Fin N → Fin (n + 1)) → (Fin N → K) → (ℕ → K) →
      Module.End K (Combinatorics.BoundedString n →₀ K)
  | 0, _, _, _ => LinearMap.id
  | _ + 1, a, x, z =>
    w.infRowDualOpRightTop (a 0) (x 0) z ∘ₗ
      w.multiRowDualOp (a ∘ Fin.succ) (x ∘ Fin.succ) z

/-- A zero-row dual infinite-volume multi-row operator is the identity map. -/
@[simp]
theorem multiRowDualOp_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K) :
    w.multiRowDualOp a x z = LinearMap.id := by
  rfl

/-- Head factorization of `multiRowDualOp` splitting off row `0`. -/
@[simp]
theorem multiRowDualOp_succ [CommSemiring K] (w : VertexWeights (n + 1) K) {N : ℕ}
    (a : Fin (N + 1) → Fin (n + 1)) (x : Fin (N + 1) → K) (z : ℕ → K) :
    w.multiRowDualOp a x z =
      w.infRowDualOpRightTop (a 0) (x 0) z ∘ₗ
        w.multiRowDualOp (a ∘ Fin.succ) (x ∘ Fin.succ) z := by
  rfl

/-- Dual multi-row partition function with left boundary states `a : Fin N → Fin (n + 1)`,
horizontal parameters `x : Fin N → K`, column parameters `z : ℕ → K`, bottom configuration `bot`,
and top configuration `top` (with right horizontal boundary `Fin.last n` on every row). -/
noncomputable def multiRowDualPartitionFn [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) : K :=
  (w.multiRowDualOp a x z (Finsupp.single bot 1)) top

/-- Definitional unfolding of `VertexWeights.multiRowDualPartitionFn`. -/
theorem multiRowDualPartitionFn_def [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowDualPartitionFn a x z bot top =
      (w.multiRowDualOp a x z (Finsupp.single bot 1)) top := by
  rfl

/-- A zero-row dual partition function is the Kronecker delta `if bot = top then 1 else 0`. -/
@[simp]
theorem multiRowDualPartitionFn_zero [CommSemiring K] (w : VertexWeights (n + 1) K)
    (a : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowDualPartitionFn a x z bot top = if bot = top then 1 else 0 := by
  simp only [multiRowDualPartitionFn_def, multiRowDualOp_zero, LinearMap.id_apply,
    Finsupp.single_apply]

/-- Support-bound monotonicity of `multiRowDualPartitionFn`: the dual partition function vanishes
whenever `bot.supportBound < top.supportBound`. -/
theorem multiRowDualPartitionFn_eq_zero_of_gt [CommSemiring K] {N : ℕ}
    (w : VertexWeights (n + 1) K) (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    {bot top : Combinatorics.BoundedString n} (hgt : bot.supportBound < top.supportBound) :
    w.multiRowDualPartitionFn a x z bot top = 0 := by
  induction N generalizing top with
  | zero =>
    rw [multiRowDualPartitionFn_zero]
    have hne : bot ≠ top := fun h ↦ by
      rw [h] at hgt
      exact lt_irrefl _ hgt
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  | succ N ih =>
    rw [multiRowDualPartitionFn_def, multiRowDualOp_succ, LinearMap.comp_apply]
    have hdecomp :
        w.multiRowDualOp (a ∘ Fin.succ) (x ∘ Fin.succ) z (Finsupp.single bot 1) =
          ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ bot.supportBound },
            w.multiRowDualPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z bot U.1 •
              Finsupp.single U.1 (1 : K) :=
      finsupp_eq_sum_bounded _ fun U hU ↦ ih (a ∘ Fin.succ) (x ∘ Fin.succ) hU
    rw [hdecomp, map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, infRowDualOpRightTop_single,
      finsupp_finset_sum_apply]
    have hsum0 :
        (∑ V : { V : Combinatorics.BoundedString n // V.supportBound ≤ U.1.supportBound },
          (Finsupp.single V.1 (w.infRowElem (a 0) (Fin.last n) (x 0) z U.1 V.1)) top) = 0 := by
      refine Finset.sum_eq_zero fun V _ ↦ ?_
      have hne : V.1 ≠ top := fun h ↦ by
        have hle : V.1.supportBound ≤ bot.supportBound := le_trans V.2 U.2
        rw [h] at hle
        omega
      simp [hne]
    rw [hsum0, mul_zero]

/-- Recursive expansion of `multiRowDualPartitionFn` splitting off row `0`, under conservation. -/
theorem multiRowDualPartitionFn_succ [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin (N + 1) → Fin (n + 1)) (x : Fin (N + 1) → K) (z : ℕ → K)
    (bot top : Combinatorics.BoundedString n) :
    w.multiRowDualPartitionFn a x z bot top =
      ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ bot.supportBound },
        w.multiRowDualPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z bot U.1 *
          w.infRowElem (a 0) (Fin.last n) (x 0) z U.1 top := by
  rw [multiRowDualPartitionFn_def, multiRowDualOp_succ, LinearMap.comp_apply]
  have hdecomp :
      w.multiRowDualOp (a ∘ Fin.succ) (x ∘ Fin.succ) z (Finsupp.single bot 1) =
        ∑ U : { U : Combinatorics.BoundedString n // U.supportBound ≤ bot.supportBound },
          w.multiRowDualPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z bot U.1 •
            Finsupp.single U.1 (1 : K) :=
    finsupp_eq_sum_bounded _ fun U hU ↦
      multiRowDualPartitionFn_eq_zero_of_gt w (a ∘ Fin.succ) (x ∘ Fin.succ) z hU
  rw [hdecomp, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, infRowDualOpRightTop_apply_single hc]

private theorem list_ofFn_comp_rev {α : Type*} {N : ℕ} (f : Fin N → α) :
    List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hiN : i < N := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

private theorem multiRowFinOp_rev_eq_reverse_prod [Semiring K] {d N : ℕ}
    (w : VertexWeights d K) (L : ℕ) (b : Fin d)
    (a : Fin N → Fin d) (x : Fin N → K) (z : Fin L → K) :
    w.multiRowFinOp L b (a ∘ Fin.rev) (x ∘ Fin.rev) z =
      (List.ofFn fun r : Fin N ↦ w.rowOp L (a r) b (x r) z).reverse.prod := by
  rw [multiRowFinOp_eq_list_prod]
  exact congrArg List.prod (list_ofFn_comp_rev fun r : Fin N ↦ w.rowOp L (a r) b (x r) z)

/-- Dual finite-column truncation theorem: under conservation and `(0, Fin.last n; 0, Fin.last n)`
normalization on every row, the infinite-volume dual multi-row partition function equals the
`(bot.toFin L, top.toFin L)` entry of the reversed finite-volume product
`multiRowFinOp L (Fin.last n) (a ∘ Fin.rev) (x ∘ Fin.rev) (fun k ↦ z k)` at any width
`L ≥ max bot.supportBound top.supportBound`. -/
theorem multiRowDualPartitionFn_eq_finite [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (htop : ∀ (r : Fin N) (k : ℕ),
      w.weight (x r) (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    {bot top : Combinatorics.BoundedString n} {L : ℕ}
    (hL : max bot.supportBound top.supportBound ≤ L) :
    w.multiRowDualPartitionFn a x z bot top =
      w.multiRowFinOp L (Fin.last n) (a ∘ Fin.rev) (x ∘ Fin.rev) (fun k ↦ z k)
        (bot.toFin L) (top.toFin L) := by
  rw [multiRowFinOp_rev_eq_reverse_prod]
  induction N generalizing top with
  | zero =>
    simp only [multiRowDualPartitionFn_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil,
      Matrix.one_apply]
    have hiff : bot = top ↔ bot.toFin L = top.toFin L := by
      constructor
      · intro h
        rw [h]
      · intro h
        have hbot : bot.supportBound ≤ L := le_trans (le_max_left _ _) hL
        have htopL : top.supportBound ≤ L := le_trans (le_max_right _ _) hL
        rw [← Combinatorics.BoundedString.ofFin_toFin hbot,
          ← Combinatorics.BoundedString.ofFin_toFin htopL, h]
    by_cases h : bot = top
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mp h)).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mpr hp)).elim)]
  | succ N ih =>
    have hbot : bot.supportBound ≤ L := le_trans (le_max_left _ _) hL
    have htopL : top.supportBound ≤ L := le_trans (le_max_right _ _) hL
    rw [multiRowDualPartitionFn_succ hc, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton, Matrix.mul_apply]
    rw [sum_bounded_le_eq_sum_bounded_le hbot
      (fun U ↦ w.multiRowDualPartitionFn (a ∘ Fin.succ) (x ∘ Fin.succ) z bot U *
        w.infRowElem (a 0) (Fin.last n) (x 0) z U top)
      (fun U hU ↦ by
        rw [multiRowDualPartitionFn_eq_zero_of_gt w (a ∘ Fin.succ) (x ∘ Fin.succ) z hU, zero_mul])]
    refine Fintype.sum_equiv (Combinatorics.BoundedString.equivFinBounded n L) _ _ fun U ↦ ?_
    simp only [Combinatorics.BoundedString.equivFinBounded_apply, rowOp_apply]
    rw [ih (a ∘ Fin.succ) (x ∘ Fin.succ) (fun r k ↦ htop r.succ k) (max_le hbot U.2),
      rowWeight_eq_infRowElem_of_rightTop hc (htop 0) (max_le U.2 htopL)]
    rfl

private def finProd {M : Type*} [Monoid M] : ∀ {N : ℕ}, (Fin N → M) → M
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (f ∘ Fin.succ)

private theorem finProd_succAbove {M : Type*} [Monoid M] :
    ∀ {N : ℕ} (f : Fin (N + 1) → M),
      (∀ i j : Fin (N + 1), f i * f j = f j * f i) →
      ∀ k : Fin (N + 1), finProd f = f k * finProd (f ∘ k.succAbove)
  | 0, f, _, k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    simp [finProd]
  | N + 1, f, hcomm, k => by
    refine Fin.cases ?_ ?_ k
    · simp [finProd]
    · intro k'
      change f 0 * finProd (f ∘ Fin.succ) =
        f k'.succ * (f ((k'.succ).succAbove 0) * finProd ((f ∘ (k'.succ).succAbove) ∘ Fin.succ))
      rw [finProd_succAbove (f ∘ Fin.succ) (fun i j ↦ hcomm i.succ j.succ) k']
      have h0 : (k'.succ).succAbove 0 = 0 := Fin.succ_succAbove_zero k'
      have hs : (f ∘ (k'.succ).succAbove) ∘ Fin.succ = (f ∘ Fin.succ) ∘ k'.succAbove := by
        funext r
        exact congrArg f (Fin.succ_succAbove_succ k' r)
      dsimp only [Function.comp_apply]
      rw [h0, hs, ← mul_assoc, hcomm 0 k'.succ, mul_assoc]

private theorem finProd_swap_zero {M : Type*} [Monoid M] {N : ℕ} (f : Fin (N + 1) → M)
    (hcomm : ∀ i j : Fin (N + 1), f i * f j = f j * f i) (k : Fin N) :
    finProd (f ∘ Equiv.swap 0 k.succ) = finProd f := by
  rcases N with _ | N
  · exact Fin.elim0 k
  · change f (Equiv.swap 0 k.succ 0) * finProd ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) =
      f 0 * finProd (f ∘ Fin.succ)
    rw [Equiv.swap_apply_left]
    have hcomm_swap :
        ∀ r s : Fin (N + 1),
          ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) r * ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) s =
            ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) s * ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) r :=
      fun r s ↦ hcomm _ _
    rw [finProd_succAbove ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) hcomm_swap k,
      finProd_succAbove (f ∘ Fin.succ) (fun r s ↦ hcomm r.succ s.succ) k]
    have hfk : ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) k = f 0 := by
      simp [Function.comp]
    have htail :
        ((f ∘ Equiv.swap 0 k.succ) ∘ Fin.succ) ∘ k.succAbove = (f ∘ Fin.succ) ∘ k.succAbove := by
      funext r
      simp only [Function.comp_apply]
      have hne0 : (k.succAbove r).succ ≠ 0 := Fin.succ_ne_zero _
      have hnek : (k.succAbove r).succ ≠ k.succ := fun h ↦
        Fin.succAbove_ne k r (Fin.succ_injective _ h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hnek]
    dsimp only [Function.comp_apply] at hfk ⊢
    rw [hfk, htail, ← mul_assoc, hcomm k.succ 0, mul_assoc]

private theorem finProd_swap {M : Type*} [Monoid M] :
    ∀ {N : ℕ} (f : Fin N → M),
      (∀ i j : Fin N, f i * f j = f j * f i) →
      ∀ i j : Fin N, finProd (f ∘ Equiv.swap i j) = finProd f
  | 0, _, _, i, _ => Fin.elim0 i
  | N + 1, f, hcomm, i, j => by
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp
      · exact fun k ↦ finProd_swap_zero f hcomm k
    · intro i'
      refine Fin.cases ?_ ?_ j
      · rw [Equiv.swap_comm]
        exact finProd_swap_zero f hcomm i'
      · intro j'
        change f (Equiv.swap i'.succ j'.succ 0) *
            finProd ((f ∘ Equiv.swap i'.succ j'.succ) ∘ Fin.succ) =
          f 0 * finProd (f ∘ Fin.succ)
        have h0 : Equiv.swap i'.succ j'.succ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i').symm (Fin.succ_ne_zero j').symm
        have hs :
            (f ∘ Equiv.swap i'.succ j'.succ) ∘ Fin.succ =
              (f ∘ Fin.succ) ∘ Equiv.swap i' j' := by
          funext r
          simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj]
          split_ifs <;> rfl
        rw [h0, hs, finProd_swap (f ∘ Fin.succ) (fun r s ↦ hcomm r.succ s.succ) i' j']

private theorem finProd_perm {M : Type*} [Monoid M] {N : ℕ} (f : Fin N → M)
    (hcomm : ∀ i j : Fin N, f i * f j = f j * f i) (π : Equiv.Perm (Fin N)) :
    finProd (f ∘ π) = finProd f := by
  induction π using Equiv.Perm.swap_induction_on generalizing f with
  | one =>
    rfl
  | swap_mul σ a b _ ih =>
    have hcomp : f ∘ (Equiv.swap a b * σ) = (f ∘ Equiv.swap a b) ∘ σ := rfl
    rw [hcomp, ih (f ∘ Equiv.swap a b) (fun i j ↦ hcomm _ _), finProd_swap f hcomm a b]

private theorem multiRowOp_eq_finProd [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K) :
    w.multiRowOp a x z = finProd (fun r : Fin N ↦ w.infRowOpRightZero (a r) (x r) z) := by
  induction N with
  | zero =>
    rfl
  | succ N ih =>
    rw [multiRowOp_succ, ih]
    rfl

private theorem multiRowDualOp_eq_finProd [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K) :
    w.multiRowDualOp a x z = finProd (fun r : Fin N ↦ w.infRowDualOpRightTop (a r) (x r) z) := by
  induction N with
  | zero =>
    rfl
  | succ N ih =>
    rw [multiRowDualOp_succ, ih]
    rfl

/-- Permutation invariance of `multiRowOp` when all rows share the same left boundary state `a₀`
and the single-row operators `infRowOpRightZero a₀ (x i) z` pairwise commute. -/
theorem multiRowOp_perm [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a₀ : Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (hcomm : ∀ i j : Fin N,
      w.infRowOpRightZero a₀ (x i) z ∘ₗ w.infRowOpRightZero a₀ (x j) z =
        w.infRowOpRightZero a₀ (x j) z ∘ₗ w.infRowOpRightZero a₀ (x i) z)
    (π : Equiv.Perm (Fin N)) :
    w.multiRowOp (fun _ ↦ a₀) (x ∘ π) z = w.multiRowOp (fun _ ↦ a₀) x z := by
  rw [multiRowOp_eq_finProd, multiRowOp_eq_finProd]
  exact finProd_perm (fun r : Fin N ↦ w.infRowOpRightZero a₀ (x r) z) hcomm π

/-- Primary-alphabet symmetry of multi-row partition functions: when all rows share the same left
boundary state `a₀` and the single-row operators `infRowOpRightZero a₀ (x i) z` pairwise commute,
`multiRowPartitionFn` is symmetric under every permutation `π : Equiv.Perm (Fin N)` of the
horizontal spectral parameters `x`. -/
theorem multiRowPartitionFn_perm [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a₀ : Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (hcomm : ∀ i j : Fin N,
      w.infRowOpRightZero a₀ (x i) z ∘ₗ w.infRowOpRightZero a₀ (x j) z =
        w.infRowOpRightZero a₀ (x j) z ∘ₗ w.infRowOpRightZero a₀ (x i) z)
    (π : Equiv.Perm (Fin N)) (bot top : Combinatorics.BoundedString n) :
    w.multiRowPartitionFn (fun _ ↦ a₀) (x ∘ π) z bot top =
      w.multiRowPartitionFn (fun _ ↦ a₀) x z bot top := by
  rw [multiRowPartitionFn_def, multiRowPartitionFn_def, multiRowOp_perm w a₀ x z hcomm π]

/-- Permutation invariance of `multiRowDualOp` under pairwise commutativity of the constituent
single-row dual operators `infRowDualOpRightTop (a r) (x r) z`. -/
theorem multiRowDualOp_perm_of_comm [CommSemiring K] {N : ℕ} (w : VertexWeights (n + 1) K)
    (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (hcomm : ∀ i j : Fin N,
      w.infRowDualOpRightTop (a i) (x i) z ∘ₗ w.infRowDualOpRightTop (a j) (x j) z =
        w.infRowDualOpRightTop (a j) (x j) z ∘ₗ w.infRowDualOpRightTop (a i) (x i) z)
    (π : Equiv.Perm (Fin N)) :
    w.multiRowDualOp (a ∘ π) (x ∘ π) z = w.multiRowDualOp a x z := by
  rw [multiRowDualOp_eq_finProd, multiRowDualOp_eq_finProd]
  exact finProd_perm (fun r : Fin N ↦ w.infRowDualOpRightTop (a r) (x r) z) hcomm π

/-- Permutation invariance of `multiRowDualPartitionFn` under pairwise commutativity of the
constituent single-row dual operators. -/
theorem multiRowDualPartitionFn_perm_of_comm [CommSemiring K] {N : ℕ}
    (w : VertexWeights (n + 1) K) (a : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (hcomm : ∀ i j : Fin N,
      w.infRowDualOpRightTop (a i) (x i) z ∘ₗ w.infRowDualOpRightTop (a j) (x j) z =
        w.infRowDualOpRightTop (a j) (x j) z ∘ₗ w.infRowDualOpRightTop (a i) (x i) z)
    (π : Equiv.Perm (Fin N)) (bot top : Combinatorics.BoundedString n) :
    w.multiRowDualPartitionFn (a ∘ π) (x ∘ π) z bot top =
      w.multiRowDualPartitionFn a x z bot top := by
  rw [multiRowDualPartitionFn_def, multiRowDualPartitionFn_def,
    multiRowDualOp_perm_of_comm w a x z hcomm π]

/-- Permutation invariance of `multiRowDualOp` with constant left boundary `a₀` from conservation,
right-top normalization, the quantum Yang--Baxter equation, and frozen boundary states `a₀` and
`Fin.last n`. -/
theorem multiRowDualOp_perm [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a₀ : Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (htopx : ∀ (r : Fin N) (k : ℕ),
      w.weight (x r) (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ (i j : Fin N) (k : ℕ), w.SatisfiesYBEAt (x i) (x j) (z k))
    (ha : ∀ i j : Fin N, w.HasFrozenAt a₀ (x i) (x j))
    (htop : ∀ i j : Fin N, w.HasFrozenAt (Fin.last n) (x i) (x j))
    (π : Equiv.Perm (Fin N)) :
    w.multiRowDualOp (fun _ ↦ a₀) (x ∘ π) z = w.multiRowDualOp (fun _ ↦ a₀) x z :=
  multiRowDualOp_perm_of_comm w (fun _ ↦ a₀) x z
    (fun i j ↦ infRowDualOpRightTop_comm hc (htopx i) (htopx j) (hybe i j) (ha i j) (htop i j)) π

/-- Primary-alphabet symmetry of `multiRowDualPartitionFn` with constant left boundary `a₀`. -/
theorem multiRowDualPartitionFn_perm [CommSemiring K] {N : ℕ} {w : VertexWeights (n + 1) K}
    (hc : w.IsConserving) (a₀ : Fin (n + 1)) (x : Fin N → K) (z : ℕ → K)
    (htopx : ∀ (r : Fin N) (k : ℕ),
      w.weight (x r) (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ (i j : Fin N) (k : ℕ), w.SatisfiesYBEAt (x i) (x j) (z k))
    (ha : ∀ i j : Fin N, w.HasFrozenAt a₀ (x i) (x j))
    (htop : ∀ i j : Fin N, w.HasFrozenAt (Fin.last n) (x i) (x j))
    (π : Equiv.Perm (Fin N)) (bot top : Combinatorics.BoundedString n) :
    w.multiRowDualPartitionFn (fun _ ↦ a₀) (x ∘ π) z bot top =
      w.multiRowDualPartitionFn (fun _ ↦ a₀) x z bot top := by
  rw [multiRowDualPartitionFn_def, multiRowDualPartitionFn_def,
    multiRowDualOp_perm hc a₀ x z htopx hybe ha htop π]

/-- Permutation invariance of `multiRowDualOp` for a rescaled model `w.scale f` with constant left
boundary `a₀`. -/
theorem multiRowDualOp_scale_perm [CommSemiring K] (f : K → K → K) {N : ℕ}
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving) (a₀ : Fin (n + 1)) (x : Fin N → K)
    (z : ℕ → K)
    (htopx : ∀ (r : Fin N) (k : ℕ),
      (w.scale f).weight (x r) (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ (i j : Fin N) (k : ℕ), w.SatisfiesYBEAt (x i) (x j) (z k))
    (ha : ∀ i j : Fin N, w.HasFrozenAt a₀ (x i) (x j))
    (htop : ∀ i j : Fin N, w.HasFrozenAt (Fin.last n) (x i) (x j))
    (π : Equiv.Perm (Fin N)) :
    (w.scale f).multiRowDualOp (fun _ ↦ a₀) (x ∘ π) z =
      (w.scale f).multiRowDualOp (fun _ ↦ a₀) x z :=
  multiRowDualOp_perm_of_comm (w.scale f) (fun _ ↦ a₀) x z
    (fun i j ↦ infRowDualOpRightTop_scale_comm f hc (htopx i) (htopx j)
      (hybe i j) (ha i j) (htop i j)) π

/-- Primary-alphabet symmetry of `multiRowDualPartitionFn` for a rescaled model `w.scale f` with
constant left boundary `a₀`. -/
theorem multiRowDualPartitionFn_scale_perm [CommSemiring K] (f : K → K → K) {N : ℕ}
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving) (a₀ : Fin (n + 1)) (x : Fin N → K)
    (z : ℕ → K)
    (htopx : ∀ (r : Fin N) (k : ℕ),
      (w.scale f).weight (x r) (z k) 0 (Fin.last n) 0 (Fin.last n) = 1)
    (hybe : ∀ (i j : Fin N) (k : ℕ), w.SatisfiesYBEAt (x i) (x j) (z k))
    (ha : ∀ i j : Fin N, w.HasFrozenAt a₀ (x i) (x j))
    (htop : ∀ i j : Fin N, w.HasFrozenAt (Fin.last n) (x i) (x j))
    (π : Equiv.Perm (Fin N)) (bot top : Combinatorics.BoundedString n) :
    (w.scale f).multiRowDualPartitionFn (fun _ ↦ a₀) (x ∘ π) z bot top =
      (w.scale f).multiRowDualPartitionFn (fun _ ↦ a₀) x z bot top := by
  rw [multiRowDualPartitionFn_def, multiRowDualPartitionFn_def,
    multiRowDualOp_scale_perm f hc a₀ x z htopx hybe ha htop π]

end MultiRow

end VertexWeights

end VertexModel
