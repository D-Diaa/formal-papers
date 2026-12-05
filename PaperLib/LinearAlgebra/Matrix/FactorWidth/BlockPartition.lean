/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Ordered Positive Block Partitions, Selector Matrices, and Contiguous Refinement

This module develops ordered positive block partitions `α = (α₁, …, αₚ)` of an integer `n ≥ 0`,
cumulative offsets, contiguous block intervals, coordinate bijections, single-block and pair-block
selector matrices, and the finite partial order of contiguous block refinement:

1. **Block partitions and coordinate bijections**: `PaperLib.Matrix.BlockPartition`, decidable
   equality and `Fintype` instances, constructors `PaperLib.Matrix.BlockPartition.ofFn` and
   `PaperLib.Matrix.BlockPartition.ofFnEq`, cumulative offsets
   `PaperLib.Matrix.BlockPartition.offset`, block intervals
   `PaperLib.Matrix.BlockPartition.blockInterval`, and `PaperLib.Matrix.BlockPartition.coordEquiv`.
2. **Block selector matrices and trace adjointness**:
   `PaperLib.Matrix.BlockPartition.singleSelector`, `PaperLib.Matrix.BlockPartition.pairSelector`,
   row-orthonormality, cross-orthogonality, partition of unity, pair-selector row-orthonormality,
   and Frobenius trace adjointness.
3. **Contiguous block refinement poset and extremal partitions**:
   `PaperLib.Matrix.BlockPartition.Refines`, uniqueness of merging maps, interval inclusion,
   selector absorption, `PartialOrder` and `OrderBot` instances
   (`⊥ = PaperLib.Matrix.BlockPartition.unit n`), `PaperLib.Matrix.BlockPartition.twoBlock`,
   and antitonicity of block and block-pair counts.

## Main declarations

- `PaperLib.Matrix.BlockPartition`, `PaperLib.Matrix.BlockPartition.ofFn`,
  `PaperLib.Matrix.BlockPartition.ofFnEq`, `PaperLib.Matrix.BlockPartition.offset`,
  `PaperLib.Matrix.BlockPartition.blockInterval`, `PaperLib.Matrix.BlockPartition.coordEquiv`.
- `PaperLib.Matrix.BlockPartition.singleSelector`, `PaperLib.Matrix.BlockPartition.pairSelector`,
  `PaperLib.Matrix.BlockPartition.singleSelector_mul_transpose_self`,
  `PaperLib.Matrix.BlockPartition.singleSelector_mul_transpose_of_ne`,
  `PaperLib.Matrix.BlockPartition.sum_transpose_singleSelector_mul_self`,
  `PaperLib.Matrix.BlockPartition.pairSelector_mul_transpose_self`,
  `PaperLib.Matrix.BlockPartition.transpose_pairSelector_mul_self`,
  `PaperLib.Matrix.BlockPartition.trace_mul_transpose_pairSelector_mul`.
- `PaperLib.Matrix.BlockPartition.Refines`,
  `PaperLib.Matrix.BlockPartition.Refines.eq_of_mergingMap`,
  `PaperLib.Matrix.BlockPartition.blockInterval_subset_of_mergingMap`,
  `PaperLib.Matrix.BlockPartition.singleSelector_mul_transpose_pairSelector_mul_of_mem`,
  `PaperLib.Matrix.BlockPartition.unit`, `PaperLib.Matrix.BlockPartition.twoBlock`,
  `PaperLib.Matrix.BlockPartition.numBlocks_anti_of_le`,
  `PaperLib.Matrix.BlockPartition.choose_two_numBlocks_anti_of_le`,
  `PaperLib.Matrix.BlockPartition.numBlocks_lt_of_lt`,
  `PaperLib.Matrix.BlockPartition.choose_two_numBlocks_lt_of_lt`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN `978-0-521-54823-6`, DOI `10.1017/cbo9781139020411`.
- Y. Zheng, A. Sootla, and A. Papachristodoulou, *Block Factor-Width-Two Matrices and Their
  Applications to Semidefinite and Sum-of-Squares Optimization*, IEEE Trans. Automat. Control
  **67** (2022), no. 9, 4449–4464, DOI `10.1109/tac.2022.3151187`.
- Y. Zheng, G. Fantuzzi, and A. Papachristodoulou, *Chordal and factor-width decompositions
  for scalable semidefinite and polynomial optimization*, Annual Reviews in Control **52**
  (2021), 243–279, DOI `10.1016/j.arcontrol.2021.09.001`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-- An ordered positive block partition `α = (α₁, …, αₚ)` of an integer `n ≥ 0` into `numBlocks`
positive block sizes summing to `n`. -/
@[ext]
structure BlockPartition (n : ℕ) where
  /-- The number `p` of blocks in the partition. -/
  numBlocks : ℕ
  /-- The positive size `αᵢ` of the `i`-th block (`i : Fin numBlocks`). -/
  blockSize : Fin numBlocks → ℕ
  /-- Every block has strictly positive size `0 < αᵢ`. -/
  blockSize_pos : ∀ i, 0 < blockSize i
  /-- The block sizes sum to `n`. -/
  sum_blockSize : (∑ i, blockSize i) = n

attribute [simp] BlockPartition.sum_blockSize

namespace BlockPartition

section Basic

variable {n : ℕ}

/-- Two ordered positive block partitions of `n` are equal whenever they have the same number of
blocks and agree entrywise along `Fin.cast`. -/
theorem ext_cast {α β : BlockPartition n} (hp : α.numBlocks = β.numBlocks)
    (hsz : ∀ i : Fin α.numBlocks, α.blockSize i = β.blockSize (i.cast hp)) : α = β := by
  cases α with | mk p sz hpos hsum => cases β with | mk q sz' hpos' hsum' =>
    dsimp at hp hsz; subst hp; congr; funext i; exact hsz i

/-- Decidable equality on `BlockPartition n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BlockPartition n) := fun α β ↦
  if hp : α.numBlocks = β.numBlocks then
    if hsz : ∀ i : Fin α.numBlocks, α.blockSize i = β.blockSize (i.cast hp) then
      isTrue (ext_cast hp hsz)
    else isFalse fun h ↦ hsz (by subst h; intro i; rfl)
  else isFalse fun h ↦ hp (congrArg numBlocks h)

/-- Every block size of `α : BlockPartition n` is at least `1`. -/
theorem one_le_blockSize (α : BlockPartition n) (i : Fin α.numBlocks) : 1 ≤ α.blockSize i :=
  α.blockSize_pos i

/-- Every block size of `α : BlockPartition n` is nonzero. -/
theorem blockSize_ne_zero (α : BlockPartition n) (i : Fin α.numBlocks) : α.blockSize i ≠ 0 :=
  (α.blockSize_pos i).ne'

/-- Every block size of `α : BlockPartition n` is bounded above by `n`. -/
theorem blockSize_le (α : BlockPartition n) (i : Fin α.numBlocks) : α.blockSize i ≤ n :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq α.sum_blockSize

/-- The number of blocks of any `α : BlockPartition n` is at most `n`. -/
theorem numBlocks_le (α : BlockPartition n) : α.numBlocks ≤ n :=
  (by simp : α.numBlocks = ∑ _i : Fin α.numBlocks, 1).trans_le <|
    (Finset.sum_le_sum fun i _ ↦ α.one_le_blockSize i).trans_eq α.sum_blockSize

/-- Any lower bound `k ≤ α.numBlocks` implies `k ≤ n`. -/
theorem le_of_numBlocks_le {k : ℕ} {α : BlockPartition n} (hk : k ≤ α.numBlocks) : k ≤ n :=
  hk.trans α.numBlocks_le

/-- A partition of `n` has `0` blocks if and only if `n = 0`. -/
@[simp, grind =] theorem numBlocks_eq_zero_iff (α : BlockPartition n) :
    α.numBlocks = 0 ↔ n = 0 := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hEmpty : IsEmpty (Fin α.numBlocks) := hp ▸ Fin.isEmpty
    exact α.sum_blockSize.symm.trans (Finset.sum_of_isEmpty _)
  · rintro rfl; exact Nat.eq_zero_of_le_zero α.numBlocks_le

/-- A partition of `n` has at least one block if and only if `0 < n`. -/
@[simp, grind =] theorem numBlocks_pos_iff (α : BlockPartition n) : 0 < α.numBlocks ↔ 0 < n := by
  simp [Nat.pos_iff_ne_zero]

/-- Finiteness of the set `BlockPartition n` of ordered positive block partitions of `n`. -/
instance instFintype (n : ℕ) : Fintype (BlockPartition n) :=
  Fintype.ofEquiv
    (Σ p : Fin (n + 1),
      { sz : Fin p.1 → Fin (n + 1) // (∀ i, 0 < (sz i).1) ∧ (∑ i, (sz i).1) = n })
    { toFun := fun ⟨p, ⟨sz, hpos, hsum⟩⟩ ↦ ⟨p.1, fun i ↦ (sz i).1, hpos, hsum⟩
      invFun := fun α ↦
        ⟨⟨α.numBlocks, Nat.lt_succ_of_le α.numBlocks_le⟩,
          ⟨fun i ↦ ⟨α.blockSize i, Nat.lt_succ_of_le (α.blockSize_le i)⟩,
            α.blockSize_pos, α.sum_blockSize⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Constructs an ordered positive block partition of `∑ i, sz i` from a tuple `sz : Fin p → ℕ`
of positive block sizes. -/
@[expose, instance_reducible]
def ofFn {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i) : BlockPartition (∑ i, sz i) :=
  ⟨p, sz, hpos, rfl⟩

@[simp, grind =] theorem numBlocks_ofFn {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i) :
    (ofFn sz hpos).numBlocks = p := rfl

@[simp, grind =] theorem blockSize_ofFn {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i)
    (i : Fin p) : (ofFn sz hpos).blockSize i = sz i := rfl

/-- Constructs an ordered positive block partition of `n` from a tuple `sz : Fin p → ℕ` of
positive block sizes together with `(∑ i, sz i) = n`. -/
@[expose, instance_reducible]
def ofFnEq {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i) (hsum : (∑ i, sz i) = n) :
    BlockPartition n := ⟨p, sz, hpos, hsum⟩

@[simp, grind =] theorem numBlocks_ofFnEq {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i)
    (hsum : (∑ i, sz i) = n) : (ofFnEq sz hpos hsum).numBlocks = p := rfl

@[simp, grind =] theorem blockSize_ofFnEq {p : ℕ} (sz : Fin p → ℕ) (hpos : ∀ i, 0 < sz i)
    (hsum : (∑ i, sz i) = n) (i : Fin p) : (ofFnEq sz hpos hsum).blockSize i = sz i := rfl
end Basic

/-! ### Cumulative offsets, block intervals, and canonical coordinate bijection -/

section OffsetsAndIntervals
variable {n : ℕ}

/-- The `k`-th cumulative offset `sₖ^α = ∑_{i < k} αᵢ` of `α : BlockPartition n` for
`k : Fin (α.numBlocks + 1)`. -/
@[expose] def offset (α : BlockPartition n) (k : Fin (α.numBlocks + 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin α.numBlocks ↦ i.1 < k.1), α.blockSize i

theorem offset_def (α : BlockPartition n) (k : Fin (α.numBlocks + 1)) :
    α.offset k = ∑ i ∈ Finset.univ.filter (fun i : Fin α.numBlocks ↦ i.1 < k.1), α.blockSize i :=
  rfl

@[simp, grind =] theorem offset_zero (α : BlockPartition n) : α.offset 0 = 0 := by simp [offset]

@[simp, grind =] theorem offset_last (α : BlockPartition n) :
    α.offset (Fin.last α.numBlocks) = n := by
  have h : Finset.univ.filter (fun i : Fin α.numBlocks ↦ i.1 < (Fin.last α.numBlocks).1) =
      Finset.univ := by ext i; simp [Fin.val_last]
  rw [offset, h, α.sum_blockSize]

/-- Stepping from `i.castSucc` to `i.succ` adds `α.blockSize i` to the cumulative offset. -/
theorem offset_castSucc_add_blockSize (α : BlockPartition n) (i : Fin α.numBlocks) :
    α.offset i.castSucc + α.blockSize i = α.offset i.succ := by
  have hfilter : Finset.univ.filter (fun j : Fin α.numBlocks ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin α.numBlocks ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff]; omega
  have hi : i ∉ Finset.univ.filter (fun j : Fin α.numBlocks ↦ j.1 < i.castSucc.1) := by
    simp [Fin.val_castSucc]
  rw [offset_def α i.succ, hfilter, Finset.sum_insert hi, add_comm, ← offset_def]

/-- The cumulative offsets of an ordered positive block partition are strictly increasing:
`0 = s₀^α < s₁^α < ⋯ < sₚ^α = n`. -/
theorem strictMono_offset (α : BlockPartition n) : StrictMono α.offset :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rw [← α.offset_castSucc_add_blockSize i]; exact Nat.lt_add_of_pos_right (α.blockSize_pos i)

/-- Every cumulative offset of `α : BlockPartition n` is at most `n`. -/
theorem offset_le_n (α : BlockPartition n) (k : Fin (α.numBlocks + 1)) : α.offset k ≤ n :=
  (α.strictMono_offset.monotone (Fin.le_last k)).trans_eq α.offset_last

/-- The `i`-th contiguous block interval `{q : Fin n | sᵢ^α ≤ q < s_{i+1}^α}` of `α`. -/
@[expose] def blockInterval (α : BlockPartition n) (i : Fin α.numBlocks) : Finset (Fin n) :=
  Finset.univ.filter fun q : Fin n ↦ α.offset i.castSucc ≤ q.1 ∧ q.1 < α.offset i.succ

theorem blockInterval_def (α : BlockPartition n) (i : Fin α.numBlocks) :
    α.blockInterval i =
      Finset.univ.filter fun q : Fin n ↦ α.offset i.castSucc ≤ q.1 ∧ q.1 < α.offset i.succ := rfl

@[simp, grind =] theorem mem_blockInterval_iff (α : BlockPartition n) (i : Fin α.numBlocks)
    (q : Fin n) : q ∈ α.blockInterval i ↔ α.offset i.castSucc ≤ q.1 ∧ q.1 < α.offset i.succ := by
  simp [blockInterval]

/-- Distinct blocks of `α` have disjoint coordinate intervals. -/
theorem disjoint_blockInterval (α : BlockPartition n) {i j : Fin α.numBlocks} (hij : i ≠ j) :
    Disjoint (α.blockInterval i) (α.blockInterval j) := by
  rw [Finset.disjoint_left]; intro q hqi hqj
  rw [mem_blockInterval_iff] at hqi hqj
  rcases hij.lt_or_gt with hlt | hgt
  · have hstep : α.offset i.succ ≤ α.offset j.castSucc :=
      α.strictMono_offset.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
    omega
  · have hstep : α.offset j.succ ≤ α.offset i.castSucc :=
      α.strictMono_offset.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
    omega

/-- The unique block index `i : Fin α.numBlocks` whose block interval contains `q : Fin n`. -/
@[expose] def blockOf (α : BlockPartition n) (q : Fin n) : Fin α.numBlocks :=
  (Finset.univ.filter fun i : Fin α.numBlocks ↦ q.1 < α.offset i.succ).min' <| by
    have hp : 0 < α.numBlocks := α.numBlocks_pos_iff.mpr (Nat.zero_lt_of_lt q.isLt)
    refine ⟨⟨α.numBlocks - 1, Nat.sub_lt hp Nat.zero_lt_one⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : (⟨α.numBlocks - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ : Fin α.numBlocks).succ =
        Fin.last α.numBlocks := by ext; simp only [Fin.val_succ, Fin.val_last]; omega
    rw [hlast, α.offset_last]; exact q.isLt

/-- Every coordinate `q : Fin n` lies in the block interval of `α.blockOf q`. -/
theorem blockOf_mem_blockInterval (α : BlockPartition n) (q : Fin n) :
    q ∈ α.blockInterval (α.blockOf q) := by
  set S := Finset.univ.filter fun i : Fin α.numBlocks ↦ q.1 < α.offset i.succ
  have hS : S.Nonempty := ⟨α.blockOf q, Finset.min'_mem S _⟩
  rw [mem_blockInterval_iff]
  refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  by_cases hzero : (α.blockOf q).1 = 0
  · have hcast : (α.blockOf q).castSucc = 0 := by ext; simpa using hzero
    rw [hcast, α.offset_zero]; exact Nat.zero_le _
  · let prev : Fin α.numBlocks := ⟨(α.blockOf q).1 - 1, by omega⟩
    have hprev_lt : prev < α.blockOf q := by rw [Fin.lt_def]; dsimp [prev]; omega
    have hnot : prev ∉ S := fun hp ↦ (Finset.min'_le S prev hp).not_gt hprev_lt
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hsucc : prev.succ = (α.blockOf q).castSucc := by ext; dsimp [prev]; omega
    rwa [hsucc] at hnot

/-- The canonical strictly order-preserving coordinate bijection
`ι_α : (Σ i : Fin α.numBlocks, Fin (α.blockSize i)) ≃ Fin n` given by
`(ι_α ⟨i, u⟩).1 = α.offset i.castSucc + u.1`. -/
@[expose] def coordEquiv (α : BlockPartition n) :
    (Σ i : Fin α.numBlocks, Fin (α.blockSize i)) ≃ Fin n where
  toFun x := ⟨α.offset x.1.castSucc + x.2.1,
    (Nat.add_lt_add_left x.2.isLt _).trans_le
      (α.offset_castSucc_add_blockSize x.1 ▸ α.offset_le_n x.1.succ)⟩
  invFun q := ⟨α.blockOf q, ⟨q.1 - α.offset (α.blockOf q).castSucc, by
    have hmem := (α.mem_blockInterval_iff (α.blockOf q) q).mp (α.blockOf_mem_blockInterval q)
    have hstep := α.offset_castSucc_add_blockSize (α.blockOf q); omega⟩⟩
  left_inv := by
    rintro ⟨i, u⟩
    set q : Fin n := ⟨α.offset i.castSucc + u.1,
      (Nat.add_lt_add_left u.isLt _).trans_le
        (α.offset_castSucc_add_blockSize i ▸ α.offset_le_n i.succ)⟩
    have hqi : q ∈ α.blockInterval i := by
      rw [mem_blockInterval_iff, ← α.offset_castSucc_add_blockSize i]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩
    have hi : α.blockOf q = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (α.disjoint_blockInterval hne)
        (α.blockOf_mem_blockInterval q) hqi
    exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg α.blockSize hi)).mpr
      (by dsimp only; rw [hi]; exact Nat.add_sub_cancel_left (α.offset i.castSucc) u.1))
  right_inv q := by
    have hmem := (α.mem_blockInterval_iff (α.blockOf q) q).mp (α.blockOf_mem_blockInterval q)
    ext; dsimp; omega

@[simp, grind =] theorem val_coordEquiv_apply (α : BlockPartition n) (i : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) : (α.coordEquiv ⟨i, u⟩).1 = α.offset i.castSucc + u.1 := rfl

/-- `coordEquiv` is strictly monotone with respect to the lexicographic order on
`Σ i : Fin α.numBlocks, Fin (α.blockSize i)`. -/
theorem strictMono_coordEquiv (α : BlockPartition n)
    {x y : Σ i : Fin α.numBlocks, Fin (α.blockSize i)}
    (h : Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) x y) : α.coordEquiv x < α.coordEquiv y := by
  rcases h with @⟨i, j, u, v, hij⟩ | @⟨i, u, v, huv⟩
  · rw [Fin.lt_def, val_coordEquiv_apply, val_coordEquiv_apply]
    have h1 : α.offset i.castSucc + u.1 < α.offset i.succ := by
      rw [← α.offset_castSucc_add_blockSize i]; exact Nat.add_lt_add_left u.isLt _
    have h2 : α.offset i.succ ≤ α.offset j.castSucc :=
      α.strictMono_offset.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hij))
    omega
  · rw [Fin.lt_def, val_coordEquiv_apply, val_coordEquiv_apply]; exact Nat.add_lt_add_left huv _

/-- `coordEquiv` reflects and preserves strict lexicographic order. -/
@[simp] theorem coordEquiv_lt_iff_lex (α : BlockPartition n)
    {x y : Σ i : Fin α.numBlocks, Fin (α.blockSize i)} :
    α.coordEquiv x < α.coordEquiv y ↔ Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) x y := by
  refine ⟨fun h ↦ ?_, α.strictMono_coordEquiv⟩
  rcases trichotomous_of (Sigma.Lex (· < ·) (fun _ ↦ (· < ·))) x y with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (α.strictMono_coordEquiv hgt)) (lt_irrefl _)

/-- Every image `α.coordEquiv ⟨i, u⟩` belongs to the `i`-th block interval `α.blockInterval i`. -/
theorem coordEquiv_mem_blockInterval (α : BlockPartition n) (i : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) : α.coordEquiv ⟨i, u⟩ ∈ α.blockInterval i := by
  rw [mem_blockInterval_iff, val_coordEquiv_apply, ← α.offset_castSucc_add_blockSize i]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩

/-- `α.coordEquiv ⟨i, u⟩` belongs to `α.blockInterval j` if and only if `i = j`. -/
theorem coordEquiv_mem_blockInterval_iff (α : BlockPartition n) (i j : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) : α.coordEquiv ⟨i, u⟩ ∈ α.blockInterval j ↔ i = j := by
  refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ α.coordEquiv_mem_blockInterval i u⟩
  by_contra hij
  exact Finset.disjoint_left.mp (α.disjoint_blockInterval hij)
    (α.coordEquiv_mem_blockInterval i u) hj

/-- A coordinate `q : Fin n` belongs to `α.blockInterval i` iff `q = α.coordEquiv ⟨i, u⟩` for some
`u : Fin (α.blockSize i)`. -/
theorem mem_blockInterval_iff_exists_coordEquiv (α : BlockPartition n) (i : Fin α.numBlocks)
    (q : Fin n) :
    q ∈ α.blockInterval i ↔ ∃ u : Fin (α.blockSize i), α.coordEquiv ⟨i, u⟩ = q := by
  refine ⟨fun hq ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ α.coordEquiv_mem_blockInterval i u⟩
  obtain ⟨⟨j, u⟩, rfl⟩ := α.coordEquiv.surjective q
  exact ⟨(α.coordEquiv_mem_blockInterval_iff j i u).mp hq ▸ u, by
    cases (α.coordEquiv_mem_blockInterval_iff j i u).mp hq; rfl⟩

/-- The first projection of `α.coordEquiv.symm q` equals `i` iff `q ∈ α.blockInterval i`. -/
theorem fst_coordEquiv_symm_eq_iff (α : BlockPartition n) (q : Fin n) (i : Fin α.numBlocks) :
    (α.coordEquiv.symm q).1 = i ↔ q ∈ α.blockInterval i := by
  obtain ⟨⟨j, u⟩, rfl⟩ := α.coordEquiv.surjective q
  rw [Equiv.symm_apply_apply, α.coordEquiv_mem_blockInterval_iff]

/-- The cardinality of the `i`-th block interval equals `α.blockSize i`. -/
@[simp, grind =] theorem card_blockInterval (α : BlockPartition n) (i : Fin α.numBlocks) :
    (α.blockInterval i).card = α.blockSize i := by
  have heq : α.blockInterval i = Finset.univ.map
      ⟨fun u : Fin (α.blockSize i) ↦ α.coordEquiv ⟨i, u⟩, fun u v huv ↦ by
        simpa using α.coordEquiv.injective huv⟩ := by
    ext q; rw [Finset.mem_map, α.mem_blockInterval_iff_exists_coordEquiv]
    simp only [Finset.mem_univ, true_and]; rfl
  rw [heq, Finset.card_map, Finset.card_fin]

/-- The block intervals of `α` partition `Fin n`. -/
@[simp] theorem biUnion_blockInterval (α : BlockPartition n) :
    Finset.univ.biUnion α.blockInterval = Finset.univ := by
  ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨α.blockOf q, α.blockOf_mem_blockInterval q⟩

end OffsetsAndIntervals

/-! ### Single-block and pair-block selector matrices and trace-adjoint identities -/

section Selectors

variable {n : ℕ}

/-- The single-block selector matrix `Eᵢ^α ∈ ℝ^{αᵢ × n}` with `(u, q)`-entry equal to `1` when
`α.coordEquiv ⟨i, u⟩ = q` and `0` otherwise. -/
@[expose] def singleSelector (α : BlockPartition n) (i : Fin α.numBlocks) :
    Matrix (Fin (α.blockSize i)) (Fin n) ℝ :=
  Matrix.of fun u q ↦ if α.coordEquiv ⟨i, u⟩ = q then 1 else 0

theorem singleSelector_def (α : BlockPartition n) (i : Fin α.numBlocks) :
    α.singleSelector i = Matrix.of fun u q ↦ if α.coordEquiv ⟨i, u⟩ = q then 1 else 0 := rfl

@[simp, grind =] theorem singleSelector_apply (α : BlockPartition n) (i : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) (q : Fin n) :
    α.singleSelector i u q = if α.coordEquiv ⟨i, u⟩ = q then 1 else 0 := rfl

/-- The pair-block selector matrix `E_{ij}^α ∈ ℝ^{(αᵢ + αⱼ) × n}` formed by vertically stacking
`α.singleSelector i` above `α.singleSelector j` via `finSumFinEquiv`. -/
@[expose] def pairSelector (α : BlockPartition n) (i j : Fin α.numBlocks) :
    Matrix (Fin (α.blockSize i + α.blockSize j)) (Fin n) ℝ :=
  Matrix.of fun r q ↦ match finSumFinEquiv.symm r with
    | Sum.inl u => α.singleSelector i u q
    | Sum.inr v => α.singleSelector j v q

theorem pairSelector_def (α : BlockPartition n) (i j : Fin α.numBlocks) :
    α.pairSelector i j = Matrix.of fun r q ↦ match finSumFinEquiv.symm r with
      | Sum.inl u => α.singleSelector i u q
      | Sum.inr v => α.singleSelector j v q := rfl

@[simp, grind =] theorem pairSelector_castAdd (α : BlockPartition n) (i j : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) (q : Fin n) :
    α.pairSelector i j (Fin.castAdd (α.blockSize j) u) q = α.singleSelector i u q := by
  rw [← finSumFinEquiv_apply_left, pairSelector, Matrix.of_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem pairSelector_natAdd (α : BlockPartition n) (i j : Fin α.numBlocks)
    (v : Fin (α.blockSize j)) (q : Fin n) :
    α.pairSelector i j (Fin.natAdd (α.blockSize i) v) q = α.singleSelector j v q := by
  rw [← finSumFinEquiv_apply_right, pairSelector, Matrix.of_apply, Equiv.symm_apply_apply]

@[grind =] theorem pairSelector_finSumFinEquiv_inl (α : BlockPartition n) (i j : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) (q : Fin n) :
    α.pairSelector i j (finSumFinEquiv (Sum.inl u)) q = α.singleSelector i u q := by
  rw [pairSelector, Matrix.of_apply, Equiv.symm_apply_apply]

@[grind =] theorem pairSelector_finSumFinEquiv_inr (α : BlockPartition n) (i j : Fin α.numBlocks)
    (v : Fin (α.blockSize j)) (q : Fin n) :
    α.pairSelector i j (finSumFinEquiv (Sum.inr v)) q = α.singleSelector j v q := by
  rw [pairSelector, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma singleSelector_mul_transpose_apply (α : BlockPartition n) (i j : Fin α.numBlocks)
    (u : Fin (α.blockSize i)) (v : Fin (α.blockSize j)) :
    (α.singleSelector i * (α.singleSelector j)ᵀ) u v =
      if (⟨i, u⟩ : Σ k, Fin (α.blockSize k)) = ⟨j, v⟩ then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hsum : (∑ q : Fin n, α.singleSelector i u q * (α.singleSelector j)ᵀ q v) =
      ∑ q : Fin n, if q = α.coordEquiv ⟨i, u⟩ then
        (if α.coordEquiv ⟨j, v⟩ = q then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.transpose_apply, singleSelector_apply]
    rcases eq_or_ne (α.coordEquiv ⟨i, u⟩) q with rfl | hne
    · simp
    · simp [hne, hne.symm]
  rw [hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, α.coordEquiv.injective.eq_iff, eq_comm]

/-- Row-orthonormality of single-block selectors: `Eᵢ^α (Eᵢ^α)ᵀ = I_{αᵢ}`. -/
@[simp, grind =]
theorem singleSelector_mul_transpose_self (α : BlockPartition n) (i : Fin α.numBlocks) :
    α.singleSelector i * (α.singleSelector i)ᵀ = 1 := by
  ext u v; simp [singleSelector_mul_transpose_apply, Matrix.one_apply]

/-- Cross-orthogonality of distinct single-block selectors: `Eᵢ^α (Eⱼ^α)ᵀ = 0` for `i ≠ j`. -/
theorem singleSelector_mul_transpose_of_ne {α : BlockPartition n} {i j : Fin α.numBlocks}
    (hij : i ≠ j) : α.singleSelector i * (α.singleSelector j)ᵀ = 0 := by
  ext u v; simp [singleSelector_mul_transpose_apply, hij]

/-- Entrywise formula for the diagonal block projection `Pᵢ^α = (Eᵢ^α)ᵀ Eᵢ^α`:
`((Eᵢ^α)ᵀ Eᵢ^α)_{r, c} = 1` if `r = c` and `r ∈ α.blockInterval i`, and `0` otherwise. -/
theorem transpose_singleSelector_mul_self_apply (α : BlockPartition n) (i : Fin α.numBlocks)
    (r c : Fin n) : ((α.singleSelector i)ᵀ * α.singleSelector i) r c =
      if r = c ∧ r ∈ α.blockInterval i then 1 else 0 := by
  rw [Matrix.mul_apply]
  rcases eq_or_ne r c with rfl | hrc
  · by_cases hr : r ∈ α.blockInterval i
    · obtain ⟨u₀, rfl⟩ := (α.mem_blockInterval_iff_exists_coordEquiv i r).mp hr
      have hsum : (∑ u : Fin (α.blockSize i), (α.singleSelector i)ᵀ (α.coordEquiv ⟨i, u₀⟩) u *
            α.singleSelector i u (α.coordEquiv ⟨i, u₀⟩)) =
          ∑ u : Fin (α.blockSize i), if u = u₀ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Matrix.transpose_apply, singleSelector_apply]
        rcases eq_or_ne u u₀ with rfl | hu
        · simp
        · have hne : α.coordEquiv ⟨i, u⟩ ≠ α.coordEquiv ⟨i, u₀⟩ := fun h ↦
            hu (by simpa using α.coordEquiv.injective h)
          simp [hu, hne]
      rw [hsum]; simp [hr]
    · simp only [true_and, hr, ite_false]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : α.coordEquiv ⟨i, u⟩ ≠ r := fun h ↦ hr (h ▸ α.coordEquiv_mem_blockInterval i u)
      simp [Matrix.transpose_apply, singleSelector_apply, hne]
  · simp only [hrc, false_and, ite_false]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp only [Matrix.transpose_apply, singleSelector_apply]
    rcases eq_or_ne (α.coordEquiv ⟨i, u⟩) r with rfl | hur <;> simp [*]

/-- Partition of unity for single-block coordinate projections: `∑ i, (Eᵢ^α)ᵀ Eᵢ^α = Iₙ`. -/
@[simp] theorem sum_transpose_singleSelector_mul_self (α : BlockPartition n) :
    (∑ i : Fin α.numBlocks, (α.singleSelector i)ᵀ * α.singleSelector i) = 1 := by
  ext r c
  rw [Matrix.sum_apply, Matrix.one_apply,
    Finset.sum_congr rfl fun i _ ↦ α.transpose_singleSelector_mul_self_apply i r c]
  rcases eq_or_ne r c with rfl | hrc
  · rw [show (∑ i : Fin α.numBlocks, if r = r ∧ r ∈ α.blockInterval i then (1 : ℝ) else 0) =
        ∑ i : Fin α.numBlocks, if i = (α.coordEquiv.symm r).1 then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun i _ ↦ by simp [← α.fst_coordEquiv_symm_eq_iff, eq_comm]]
    simp
  · simp [hrc]

private lemma pairSelector_mul_castAdd (α : BlockPartition n) (i j : Fin α.numBlocks)
    {m : Type*} (M : Matrix (Fin n) m ℝ) (u : Fin (α.blockSize i)) (c : m) :
    (α.pairSelector i j * M) (Fin.castAdd (α.blockSize j) u) c = (α.singleSelector i * M) u c := by
  simp only [Matrix.mul_apply, pairSelector_castAdd]

private lemma pairSelector_mul_natAdd (α : BlockPartition n) (i j : Fin α.numBlocks)
    {m : Type*} (M : Matrix (Fin n) m ℝ) (v : Fin (α.blockSize j)) (c : m) :
    (α.pairSelector i j * M) (Fin.natAdd (α.blockSize i) v) c = (α.singleSelector j * M) v c := by
  simp only [Matrix.mul_apply, pairSelector_natAdd]

/-- Row-orthonormality of pair-block selectors for distinct blocks `i ≠ j`:
`E_{ij}^α (E_{ij}^α)ᵀ = I_{αᵢ + αⱼ}`. -/
theorem pairSelector_mul_transpose_self {α : BlockPartition n} {i j : Fin α.numBlocks}
    (hij : i ≠ j) : α.pairSelector i j * (α.pairSelector i j)ᵀ = 1 := by
  ext r s
  obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r; obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective s
  have h1 : (1 : Matrix (Fin (α.blockSize i + α.blockSize j))
      (Fin (α.blockSize i + α.blockSize j)) ℝ) (finSumFinEquiv r') (finSumFinEquiv s') =
        if r' = s' then 1 else 0 := by
    rw [Matrix.one_apply]; simp only [finSumFinEquiv.injective.eq_iff]
  rw [h1]
  rcases r' with u | v <;> rcases s' with u' | v'
  · simp [Matrix.mul_apply, Matrix.transpose_apply]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, hij]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, hij.symm]
  · simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Decomposition of `(E_{ij}^α)ᵀ E_{ij}^α` into `(Eᵢ^α)ᵀ Eᵢ^α + (Eⱼ^α)ᵀ Eⱼ^α`. -/
theorem transpose_pairSelector_mul_self (α : BlockPartition n) (i j : Fin α.numBlocks) :
    (α.pairSelector i j)ᵀ * α.pairSelector i j =
      (α.singleSelector i)ᵀ * α.singleSelector i +
        (α.singleSelector j)ᵀ * α.singleSelector j := by
  ext r c
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.transpose_apply,
    pairSelector_castAdd, pairSelector_natAdd]

/-- Frobenius trace adjointness for pair-block selectors:
`tr(C ((E_{ij}^α)ᵀ X E_{ij}^α)) = tr((E_{ij}^α C (E_{ij}^α)ᵀ) X)`. -/
theorem trace_mul_transpose_pairSelector_mul (α : BlockPartition n) (i j : Fin α.numBlocks)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (α.blockSize i + α.blockSize j))
      (Fin (α.blockSize i + α.blockSize j)) ℝ) :
    (C * ((α.pairSelector i j)ᵀ * X * α.pairSelector i j)).trace =
      ((α.pairSelector i j * C * (α.pairSelector i j)ᵀ) * X).trace := by
  rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (α.pairSelector i j)]

/-- Left-associated Frobenius trace adjointness for pair-block selectors:
`tr(C (E_{ij}^α)ᵀ X E_{ij}^α) = tr((E_{ij}^α C (E_{ij}^α)ᵀ) X)`. -/
theorem trace_mul_transpose_pairSelector_mul_assoc (α : BlockPartition n) (i j : Fin α.numBlocks)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (α.blockSize i + α.blockSize j))
      (Fin (α.blockSize i + α.blockSize j)) ℝ) :
    (C * (α.pairSelector i j)ᵀ * X * α.pairSelector i j).trace =
      ((α.pairSelector i j * C * (α.pairSelector i j)ᵀ) * X).trace := by
  simpa only [Matrix.mul_assoc] using α.trace_mul_transpose_pairSelector_mul i j C X

end Selectors

/-! ### Contiguous block refinement, unit and two-block partitions, and antitonicity -/

section Refinement

variable {n : ℕ}

/-- `α.Refines β` (`α ⊑ β`) means that `β` is obtained from `α` by merging contiguous non-empty
groups of blocks via a monotone surjective map `π : Fin α.numBlocks → Fin β.numBlocks` satisfying
`∑_{π(i) = k} αᵢ = βₖ` for every `k`. -/
@[expose] def Refines (α β : BlockPartition n) : Prop :=
  ∃ π : Fin α.numBlocks → Fin β.numBlocks,
    Monotone π ∧ Function.Surjective π ∧
      ∀ k : Fin β.numBlocks, (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k

theorem refines_def (α β : BlockPartition n) :
    α.Refines β ↔ ∃ π : Fin α.numBlocks → Fin β.numBlocks,
      Monotone π ∧ Function.Surjective π ∧
        ∀ k : Fin β.numBlocks,
          (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k := Iff.rfl

/-- Any map `π : Fin α.numBlocks → Fin β.numBlocks` whose fiber block-size sums equal
`β.blockSize` is automatically surjective because every block of `β` has positive size. -/
theorem surjective_of_sum_blockSize_eq {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks}
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k) :
    Function.Surjective π := by
  intro k
  have hne : (Finset.univ.filter (π · = k)).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
    have hpos := β.blockSize_pos k
    rw [← hsum k, hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Convenience constructor for `Refines` from monotonicity and fiber block-size sums. -/
theorem Refines.of_monotone_of_sum_eq {α β : BlockPartition n}
    (π : Fin α.numBlocks → Fin β.numBlocks) (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k) : α.Refines β :=
  ⟨π, hmono, surjective_of_sum_blockSize_eq hsum, hsum⟩

private lemma card_filter_lt_eq {p m : ℕ} (hm : m ≤ p) :
    (Finset.univ.filter (fun i : Fin p ↦ i.1 < m)).card = m := by
  have heq : Finset.univ.filter (fun i : Fin p ↦ i.1 < m) =
      Finset.univ.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma filter_lt_card_prefix_eq {p q : ℕ} {π : Fin p → Fin q} (hmono : Monotone π)
    (m : ℕ) :
    Finset.univ.filter (fun i : Fin p ↦
      i.1 < (Finset.univ.filter (fun j : Fin p ↦ (π j).1 < m)).card) =
        Finset.univ.filter (fun j : Fin p ↦ (π j).1 < m) := by
  set D := Finset.univ.filter (fun j : Fin p ↦ (π j).1 < m)
  have hcard_le : D.card ≤ p := by simpa using Finset.card_le_univ D
  have hsub : D ⊆ Finset.univ.filter (fun i : Fin p ↦ i.1 < D.card) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let S := Finset.univ.filter (fun i : Fin p ↦ i.1 < j.1 + 1)
    have hS_sub : S ⊆ D := by
      intro i hi
      have hlt : i.1 < j.1 + 1 := (Finset.mem_filter.mp hi).2
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (Fin.le_def.mp (hmono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt)))).trans_lt hj
    have hle := Finset.card_le_card hS_sub
    have hS_card : S.card = j.1 + 1 := card_filter_lt_eq j.isLt
    omega
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_lt_eq hcard_le])).symm

private lemma pairwiseDisjoint_fiber {p q : ℕ} (π : Fin p → Fin q) (S : Finset (Fin q)) :
    (S : Set (Fin q)).PairwiseDisjoint (fun r ↦ Finset.univ.filter (π · = r)) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  exact hne (hi₁.symm.trans hi₂)

private lemma offset_card_prefix_eq {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks} (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k)
    (k : Fin (β.numBlocks + 1)) :
    let D := Finset.univ.filter (fun i : Fin α.numBlocks ↦ (π i).1 < k.1)
    α.offset ⟨D.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ D)⟩ = β.offset k := by
  intro D
  let prefixBlocks := Finset.univ.filter (fun r : Fin β.numBlocks ↦ r.1 < k.1)
  have hbiUnion : Finset.univ.filter (fun i : Fin α.numBlocks ↦ (π i).1 < k.1) =
      prefixBlocks.biUnion (fun r ↦ Finset.univ.filter (π · = r)) := by
    ext i; simp [prefixBlocks]
  dsimp only [offset, D]
  rw [filter_lt_card_prefix_eq hmono k.1, hbiUnion,
    Finset.sum_biUnion (pairwiseDisjoint_fiber π prefixBlocks),
    Finset.sum_congr rfl fun r _ ↦ hsum r, ← offset_def]

/-- The monotone block-merging map witnessing `α.Refines β` is unique. -/
theorem Refines.eq_of_mergingMap {α β : BlockPartition n}
    {π₁ π₂ : Fin α.numBlocks → Fin β.numBlocks} (hmono₁ : Monotone π₁)
    (hsum₁ : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π₁ · = k), α.blockSize i) = β.blockSize k)
    (hmono₂ : Monotone π₂)
    (hsum₂ : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π₂ · = k), α.blockSize i) = β.blockSize k) : π₁ = π₂ := by
  have hprefix : ∀ r : Fin β.numBlocks, Finset.univ.filter (fun i ↦ π₁ i < r) =
      Finset.univ.filter (fun i ↦ π₂ i < r) := fun r ↦ by
    have hoff := (offset_card_prefix_eq hmono₁ hsum₁ r.castSucc).trans
      (offset_card_prefix_eq hmono₂ hsum₂ r.castSucc).symm
    have hcard : (Finset.univ.filter (fun i ↦ (π₁ i).1 < r.castSucc.1)).card =
        (Finset.univ.filter (fun i ↦ (π₂ i).1 < r.castSucc.1)).card := by
      simpa [Fin.ext_iff] using α.strictMono_offset.injective hoff
    have heq : Finset.univ.filter (fun i ↦ (π₁ i).1 < r.castSucc.1) =
        Finset.univ.filter (fun i ↦ (π₂ i).1 < r.castSucc.1) := by
      rw [← filter_lt_card_prefix_eq hmono₁ r.castSucc.1,
        ← filter_lt_card_prefix_eq hmono₂ r.castSucc.1, hcard]
    exact heq
  funext i
  have hi₁ : i ∉ Finset.univ.filter (fun j ↦ π₁ j < π₁ i) := by simp
  have hi₂ : i ∉ Finset.univ.filter (fun j ↦ π₂ j < π₂ i) := by simp
  rw [hprefix (π₁ i)] at hi₁; rw [← hprefix (π₂ i)] at hi₂
  exact le_antisymm (by simpa [not_lt] using hi₁) (by simpa [not_lt] using hi₂)

/-- Under a monotone merging map `π` from `α` to `β`, every fine block interval
`α.blockInterval i` is contained in the merged coarse block interval `β.blockInterval (π i)`. -/
theorem blockInterval_subset_of_mergingMap {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks} (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k)
    {i : Fin α.numBlocks} : α.blockInterval i ⊆ β.blockInterval (π i) := by
  have hi₁ : (Finset.univ.filter (fun j ↦ (π j).1 < (π i).castSucc.1)).card ≤ i.1 := by
    have hnot : i ∉ Finset.univ.filter (fun j ↦ (π j).1 < (π i).castSucc.1) := by
      simp [Fin.val_castSucc]
    rw [← filter_lt_card_prefix_eq hmono (π i).castSucc.1] at hnot; simpa [not_lt] using hnot
  have hi₂ : i.1 + 1 ≤ (Finset.univ.filter (fun j ↦ (π j).1 < (π i).succ.1)).card := by
    have hmem : i ∈ Finset.univ.filter (fun j ↦ (π j).1 < (π i).succ.1) := by simp [Fin.val_succ]
    rw [← filter_lt_card_prefix_eq hmono (π i).succ.1] at hmem
    exact Nat.succ_le_of_lt (by simpa using hmem)
  have hlow : β.offset (π i).castSucc ≤ α.offset i.castSucc := by
    rw [← offset_card_prefix_eq hmono hsum (π i).castSucc]
    exact α.strictMono_offset.monotone (Fin.le_def.mpr hi₁)
  have hhigh : α.offset i.succ ≤ β.offset (π i).succ := by
    rw [← offset_card_prefix_eq hmono hsum (π i).succ]
    exact α.strictMono_offset.monotone (Fin.le_def.mpr hi₂)
  intro q hq; rw [mem_blockInterval_iff] at hq ⊢; exact ⟨hlow.trans hq.1, hq.2.trans_le hhigh⟩

private lemma singleSelector_mul_coarse_proj {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks} (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k)
    (r : Fin α.numBlocks) (m : Fin β.numBlocks) :
    α.singleSelector r * ((β.singleSelector m)ᵀ * β.singleSelector m) =
      if π r = m then α.singleSelector r else 0 := by
  ext u c; rw [Matrix.mul_apply]
  have hmem_coarse : α.coordEquiv ⟨r, u⟩ ∈ β.blockInterval (π r) :=
    blockInterval_subset_of_mergingMap hmono hsum (α.coordEquiv_mem_blockInterval r u)
  rcases eq_or_ne (π r) m with rfl | hm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), singleSelector_apply]
    have hcongr : (∑ q : Fin n, α.singleSelector r u q *
        ((β.singleSelector (π r))ᵀ * β.singleSelector (π r)) q c) =
        ∑ q : Fin n, if q = α.coordEquiv ⟨r, u⟩ then
          (if q = c ∧ q ∈ β.blockInterval (π r) then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [β.transpose_singleSelector_mul_self_apply, singleSelector_apply]
      rcases eq_or_ne (α.coordEquiv ⟨r, u⟩) q with rfl | hq
      · simp
      · simp [hq, hq.symm]
    rw [hcongr]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases eq_or_ne (α.coordEquiv ⟨r, u⟩) c with rfl | hc
    · simp only [true_and, ite_true, ite_eq_left_iff]; exact fun h ↦ absurd hmem_coarse h
    · simp only [hc, false_and, ite_false]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), Matrix.zero_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [β.transpose_singleSelector_mul_self_apply, singleSelector_apply]
    rcases eq_or_ne (α.coordEquiv ⟨r, u⟩) q with rfl | hq
    · simp [Finset.disjoint_left.mp (β.disjoint_blockInterval hm) hmem_coarse]
    · simp [hq]

/-- Selector absorption identity under contiguous refinement: when `π` witnesses `α.Refines β`,
`k ≠ l`, and `π r = k ∨ π r = l`, multiplying `α.singleSelector r` on the right by the coarse
pair projection `(β.pairSelector k l)ᵀ * β.pairSelector k l` reproduces `α.singleSelector r`. -/
theorem singleSelector_mul_transpose_pairSelector_mul_of_mem {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks} (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k)
    {r : Fin α.numBlocks} {k l : Fin β.numBlocks} (hkl : k ≠ l) (hr : π r = k ∨ π r = l) :
    α.singleSelector r * (β.pairSelector k l)ᵀ * β.pairSelector k l = α.singleSelector r := by
  rw [Matrix.mul_assoc, β.transpose_pairSelector_mul_self, Matrix.mul_add,
    singleSelector_mul_coarse_proj hmono hsum r k, singleSelector_mul_coarse_proj hmono hsum r l]
  rcases hr with hk | hl
  · simp [hk, hkl]
  · simp [hl, hkl.symm]

/-- Pair-selector absorption identity under contiguous refinement: when `π` witnesses
`α.Refines β`, `k ≠ l`, `π i ∈ {k, l}`, and `π j ∈ {k, l}`, one has
`(α.pairSelector i j * (β.pairSelector k l)ᵀ) * β.pairSelector k l = α.pairSelector i j`. -/
theorem pairSelector_mul_transpose_pairSelector_mul_of_mem {α β : BlockPartition n}
    {π : Fin α.numBlocks → Fin β.numBlocks} (hmono : Monotone π)
    (hsum : ∀ k : Fin β.numBlocks,
      (∑ i ∈ Finset.univ.filter (π · = k), α.blockSize i) = β.blockSize k)
    {i j : Fin α.numBlocks} {k l : Fin β.numBlocks} (hkl : k ≠ l)
    (hi : π i = k ∨ π i = l) (hj : π j = k ∨ π j = l) :
    α.pairSelector i j * (β.pairSelector k l)ᵀ * β.pairSelector k l = α.pairSelector i j := by
  rw [Matrix.mul_assoc]; ext r c
  obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
  rcases r' with u | v
  · rw [finSumFinEquiv_apply_left, pairSelector_mul_castAdd, pairSelector_castAdd,
      ← Matrix.mul_assoc, singleSelector_mul_transpose_pairSelector_mul_of_mem hmono hsum hkl hi]
  · rw [finSumFinEquiv_apply_right, pairSelector_mul_natAdd, pairSelector_natAdd,
      ← Matrix.mul_assoc, singleSelector_mul_transpose_pairSelector_mul_of_mem hmono hsum hkl hj]

/-- Reflexivity of contiguous block refinement. -/
protected theorem Refines.refl (α : BlockPartition n) : α.Refines α :=
  ⟨id, monotone_id, Function.surjective_id, fun k ↦ by
    have hfilter : Finset.univ.filter (fun i : Fin α.numBlocks ↦ id i = k) = {k} := by ext; simp
    rw [hfilter, Finset.sum_singleton]⟩

/-- Transitivity of contiguous block refinement via composition of block-merging maps. -/
protected theorem Refines.trans {α β γ : BlockPartition n} (h₁ : α.Refines β)
    (h₂ : β.Refines γ) : α.Refines γ := by
  obtain ⟨π₁, hmono₁, hsurj₁, hsum₁⟩ := h₁; obtain ⟨π₂, hmono₂, hsurj₂, hsum₂⟩ := h₂
  refine ⟨π₂ ∘ π₁, hmono₂.comp hmono₁, hsurj₂.comp hsurj₁, fun l ↦ ?_⟩
  have hbiUnion : Finset.univ.filter (fun i : Fin α.numBlocks ↦ (π₂ ∘ π₁) i = l) =
      (Finset.univ.filter (π₂ · = l)).biUnion (fun k ↦ Finset.univ.filter (π₁ · = k)) := by
    ext i; simp
  rw [hbiUnion, Finset.sum_biUnion (pairwiseDisjoint_fiber π₁ _),
    Finset.sum_congr rfl fun k _ ↦ hsum₁ k, hsum₂ l]

private lemma eq_id_of_monotone_surjective_fin {p : ℕ} {f : Fin p → Fin p}
    (hmono : Monotone f) (hsurj : Function.Surjective f) (i : Fin p) : f i = i := by
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  have hstrict : StrictMono f := hmono.strictMono_of_injective hinj
  have hid_le : ∀ m : ℕ, ∀ hm : m < p, m ≤ (f ⟨m, hm⟩).1 := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      exact Nat.succ_le_of_lt
        ((ih (Nat.lt_of_succ_lt hm)).trans_lt (hstrict (Fin.lt_def.mpr (Nat.lt_succ_self m))))
  have hsum_eq : (∑ j : Fin p, (f j).1) = ∑ j : Fin p, j.1 :=
    Equiv.sum_comp (Equiv.ofBijective f ⟨hinj, hsurj⟩) Fin.val
  have hval_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := Fin.val)
    (g := fun j : Fin p ↦ (f j).1) (fun j _ ↦ hid_le j.1 j.isLt)).mp hsum_eq.symm
  exact Fin.ext (hval_eq i (Finset.mem_univ i)).symm

private lemma eq_of_refines_of_numBlocks_le {α β : BlockPartition n}
    (h : α.Refines β) (hp : α.numBlocks ≤ β.numBlocks) : α = β := by
  obtain ⟨π, hmono, hsurj, hsum⟩ := h
  have hp_eq : α.numBlocks = β.numBlocks :=
    le_antisymm hp (by simpa using Fintype.card_le_of_surjective π hsurj)
  cases α with | mk p sz hpos htot => cases β with | mk q sz' hpos' htot' =>
    dsimp at hp_eq π hmono hsurj hsum; subst hp_eq
    have hπ : ∀ i : Fin p, π i = i := eq_id_of_monotone_surjective_fin hmono hsurj
    congr; funext k
    have hfilter : Finset.univ.filter (π · = k) = {k} := by ext i; simp [hπ]
    rw [← hsum k, hfilter, Finset.sum_singleton]

/-- Antisymmetry of contiguous block refinement. -/
protected theorem Refines.antisymm {α β : BlockPartition n} (h₁ : α.Refines β)
    (h₂ : β.Refines α) : α = β := by
  obtain ⟨π₂, _, hsurj₂, _⟩ := h₂
  exact eq_of_refines_of_numBlocks_le h₁ (by simpa using Fintype.card_le_of_surjective π₂ hsurj₂)

/-- Contiguous block refinement equips `BlockPartition n` with a finite partial order
(`α ≤ β` iff `α.Refines β`). -/
instance instPartialOrder (n : ℕ) : PartialOrder (BlockPartition n) where
  le := Refines
  le_refl := Refines.refl
  le_trans _ _ _ := Refines.trans
  le_antisymm _ _ := Refines.antisymm

/-- Characterization of `≤` on `BlockPartition n` as `BlockPartition.Refines`. -/
theorem le_def {α β : BlockPartition n} : (α ≤ β) ↔ α.Refines β := Iff.rfl

/-- The unit partition `1ₙ = (1, …, 1)` of `n` into `n` blocks of size `1`. -/
@[expose, instance_reducible]
def unit (n : ℕ) : BlockPartition n := ⟨n, fun _ ↦ 1, fun _ ↦ Nat.zero_lt_one, by simp⟩

@[simp, grind =] theorem numBlocks_unit (n : ℕ) : (unit n).numBlocks = n := rfl

@[simp, grind =] theorem blockSize_unit (n : ℕ) (i : Fin n) : (unit n).blockSize i = 1 := rfl

/-- Default `Inhabited` instance on `BlockPartition n` given by `BlockPartition.unit n`. -/
instance instInhabited (n : ℕ) : Inhabited (BlockPartition n) := ⟨unit n⟩

@[simp, grind =] theorem offset_unit (n : ℕ) (k : Fin (n + 1)) : (unit n).offset k = k.1 := by
  simp only [offset, numBlocks_unit, blockSize_unit, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_filter_lt_eq (Nat.le_of_lt_succ k.isLt)

theorem coordEquiv_unit_apply (n : ℕ) (i : Fin n) (u : Fin 1) :
    (unit n).coordEquiv ⟨i, u⟩ = i := by
  ext; rw [val_coordEquiv_apply, offset_unit, Fin.val_castSucc, Fin.eq_zero u]; simp

/-- Entrywise identity for single-block selectors of the unit partition `1ₙ`:
`Eᵢ^{1ₙ}` is the `i`-th standard basis row `eᵢᵀ`. -/
@[simp high, grind =] theorem singleSelector_unit_apply (n : ℕ) (i : Fin n) (u : Fin 1)
    (q : Fin n) : (unit n).singleSelector i u q = if i = q then 1 else 0 := by
  rw [singleSelector_apply, coordEquiv_unit_apply]

/-- Entrywise identity for pair-block selectors of the unit partition `1ₙ`:
`E_{ij}^{1ₙ}` has row `0` equal to `eᵢᵀ` and row `1` equal to `eⱼᵀ`. -/
theorem pairSelector_unit_apply (n : ℕ) (i j : Fin n) (r : Fin 2) (q : Fin n) :
    (unit n).pairSelector i j r q =
      if r = 0 then (if i = q then 1 else 0) else (if j = q then 1 else 0) := by
  let uPart := unit n
  obtain ⟨s, rfl⟩ :=
    (finSumFinEquiv (m := uPart.blockSize i) (n := uPart.blockSize j)).surjective r
  rcases s with u | v
  · rw [uPart.pairSelector_finSumFinEquiv_inl i j u q, singleSelector_unit_apply]
    have hr0 :
        finSumFinEquiv (m := uPart.blockSize i) (n := uPart.blockSize j) (Sum.inl u) = 0 := by
      ext; simp [Fin.eq_zero u]
    exact (ite_eq_left_of_eq_true _ _ (eq_true hr0)).symm
  · rw [uPart.pairSelector_finSumFinEquiv_inr i j v q, singleSelector_unit_apply]
    have hr1 :
        finSumFinEquiv (m := uPart.blockSize i) (n := uPart.blockSize j) (Sum.inr v) ≠ 0 := by
      intro h0; have hval := congrArg Fin.val h0
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd] at hval; change 1 + v.1 = 0 at hval; omega
    exact (ite_eq_right_of_eq_false _ _ (eq_false hr1)).symm

/-- The unit partition `1ₙ` refines every ordered positive block partition `α`. -/
theorem unit_le (α : BlockPartition n) : unit n ≤ α := by
  rw [le_def]
  refine Refines.of_monotone_of_sum_eq (fun r : Fin n ↦ (α.coordEquiv.symm r).1) ?_ ?_
  · intro r₁ r₂ hr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · have hlex : Sigma.Lex (· < ·) (fun _ ↦ (· < ·))
          (α.coordEquiv.symm r₁) (α.coordEquiv.symm r₂) := by
        rw [← α.coordEquiv_lt_iff_lex, α.coordEquiv.apply_symm_apply,
          α.coordEquiv.apply_symm_apply]; exact hlt
      rcases Sigma.lex_iff.mp hlex with hfst | ⟨heq, _⟩
      · exact hfst.le
      · exact heq.le
  · intro k
    have hcard : (Finset.univ.filter
        (fun r : Fin (unit n).numBlocks ↦ (α.coordEquiv.symm r).1 = k)).card =
          (α.blockInterval k).card := congrArg Finset.card <| by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact α.fst_coordEquiv_symm_eq_iff r k
    rw [Finset.sum_congr rfl fun r _ ↦ blockSize_unit n r, Finset.sum_const,
      smul_eq_mul, mul_one, hcard, α.card_blockInterval]

/-- `BlockPartition.unit n` is the unique minimum (`⊥`) of `(BlockPartition n, ≤)`. -/
instance instOrderBot (n : ℕ) : OrderBot (BlockPartition n) where
  bot := unit n
  bot_le := unit_le

@[simp] theorem bot_eq_unit (n : ℕ) : (⊥ : BlockPartition n) = unit n := rfl

/-- The two-block partition `γ = (γ₁, γ₂)` of `n` with `0 < γ₁`, `0 < γ₂`, and `γ₁ + γ₂ = n`. -/
@[expose, instance_reducible]
def twoBlock {n : ℕ} (γ₁ γ₂ : ℕ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n) :
    BlockPartition n where
  numBlocks := 2
  blockSize := fun i ↦ if i = 0 then γ₁ else γ₂
  blockSize_pos := fun i ↦ by by_cases hi : i = 0 <;> simp [hi, h₁, h₂]
  sum_blockSize := by simpa [Fin.sum_univ_two] using hsum

@[simp, grind =] theorem numBlocks_twoBlock {n : ℕ} (γ₁ γ₂ : ℕ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂)
    (hsum : γ₁ + γ₂ = n) : (twoBlock γ₁ γ₂ h₁ h₂ hsum).numBlocks = 2 := rfl

@[simp, grind =] theorem blockSize_twoBlock_zero {n : ℕ} (γ₁ γ₂ : ℕ) (h₁ : 0 < γ₁)
    (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n) : (twoBlock γ₁ γ₂ h₁ h₂ hsum).blockSize 0 = γ₁ := rfl

@[simp, grind =] theorem blockSize_twoBlock_one {n : ℕ} (γ₁ γ₂ : ℕ) (h₁ : 0 < γ₁)
    (h₂ : 0 < γ₂) (hsum : γ₁ + γ₂ = n) : (twoBlock γ₁ γ₂ h₁ h₂ hsum).blockSize 1 = γ₂ := rfl

private lemma ite_one_zero_eq_of_val_eq {p m : ℕ} {a : Fin p} {b : Fin p} {r : Fin m}
    (hval : a.1 = r.1) : (if a = b then (1 : ℝ) else 0) = if r.1 = b.1 then 1 else 0 := by
  by_cases hq : r.1 = b.1
  · exact (ite_eq_left_of_eq_true _ _ (eq_true (Fin.ext (hval.trans hq)))).trans
      (ite_eq_left_of_eq_true _ _ (eq_true hq)).symm
  · have hne : a ≠ b := fun h ↦ hq (hval.symm.trans (congrArg Fin.val h))
    exact (ite_eq_right_of_eq_false _ _ (eq_false hne)).trans
      (ite_eq_right_of_eq_false _ _ (eq_false hq)).symm

/-- For any two-block partition `γ = (γ₁, γ₂)` of `n`, the pair-block selector `E_{01}^γ` is the
`n × n` identity matrix (up to the index equality `γ₁ + γ₂ = n`): its `(r, q)` entry is `1` when
`r.1 = q.1` and `0` otherwise. -/
theorem pairSelector_twoBlock_apply {n : ℕ} (γ₁ γ₂ : ℕ) (h₁ : 0 < γ₁) (h₂ : 0 < γ₂)
    (hsum : γ₁ + γ₂ = n) (r : Fin (γ₁ + γ₂)) (q : Fin n) :
    (twoBlock γ₁ γ₂ h₁ h₂ hsum).pairSelector 0 1 r q = if r.1 = q.1 then 1 else 0 := by
  let γ := twoBlock γ₁ γ₂ h₁ h₂ hsum
  obtain ⟨s, hs⟩ := (finSumFinEquiv (m := γ.blockSize 0) (n := γ.blockSize 1)).surjective r
  conv_lhs => rw [← hs]
  rcases s with u | v
  · rw [γ.pairSelector_finSumFinEquiv_inl 0 1 u q, γ.singleSelector_apply]
    refine ite_one_zero_eq_of_val_eq ?_
    have hcast : (0 : Fin γ.numBlocks).castSucc = 0 := rfl
    rw [γ.val_coordEquiv_apply, hcast, γ.offset_zero, zero_add, ← congrArg Fin.val hs,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
  · rw [γ.pairSelector_finSumFinEquiv_inr 0 1 v q, γ.singleSelector_apply]
    refine ite_one_zero_eq_of_val_eq ?_
    have hoff₁ : γ.offset (1 : Fin γ.numBlocks).castSucc = γ.blockSize 0 := by
      have hsucc : (1 : Fin γ.numBlocks).castSucc = (0 : Fin γ.numBlocks).succ := rfl
      have hcast₀ : (0 : Fin γ.numBlocks).castSucc = 0 := rfl
      rw [hsucc, ← γ.offset_castSucc_add_blockSize 0, hcast₀, γ.offset_zero, zero_add]
    rw [γ.val_coordEquiv_apply, hoff₁, ← congrArg Fin.val hs, finSumFinEquiv_apply_right,
      Fin.val_natAdd]

/-- Antitonicity of block count under contiguous refinement: `α ≤ β` implies
`β.numBlocks ≤ α.numBlocks`. -/
theorem numBlocks_anti_of_le {α β : BlockPartition n} (h : α ≤ β) :
    β.numBlocks ≤ α.numBlocks := by
  obtain ⟨π, _, hsurj, _⟩ := le_def.mp h; simpa using Fintype.card_le_of_surjective π hsurj

/-- Antitonicity of unordered block-pair count `binom(numBlocks, 2)` under contiguous
refinement. -/
theorem choose_two_numBlocks_anti_of_le {α β : BlockPartition n} (h : α ≤ β) :
    β.numBlocks.choose 2 ≤ α.numBlocks.choose 2 :=
  Nat.choose_le_choose 2 (numBlocks_anti_of_le h)

/-- Strict antitonicity of block count under strict contiguous refinement: `α < β` implies
`β.numBlocks < α.numBlocks`. -/
theorem numBlocks_lt_of_lt {α β : BlockPartition n} (h : α < β) :
    β.numBlocks < α.numBlocks :=
  lt_of_le_of_ne (numBlocks_anti_of_le h.le) fun heq ↦
    h.ne (eq_of_refines_of_numBlocks_le (le_def.mp h.le) heq.symm.le)

/-- Strict antitonicity of unordered block-pair count `binom(numBlocks, 2)` under strict
contiguous refinement: `α < β` implies `β.numBlocks.choose 2 < α.numBlocks.choose 2`. -/
theorem choose_two_numBlocks_lt_of_lt {α β : BlockPartition n} (h : α < β) :
    β.numBlocks.choose 2 < α.numBlocks.choose 2 := by
  have hlt : β.numBlocks < α.numBlocks := numBlocks_lt_of_lt h
  have hq : 0 < β.numBlocks :=
    β.numBlocks_pos_iff.mpr (α.numBlocks_pos_iff.mp (Nat.zero_lt_of_lt hlt))
  have hchoose : (β.numBlocks + 1).choose 2 = β.numBlocks + β.numBlocks.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ β.numBlocks 1
  have hstep : β.numBlocks.choose 2 < (β.numBlocks + 1).choose 2 := by rw [hchoose]; omega
  exact hstep.trans_le (Nat.choose_le_choose 2 (Nat.succ_le_of_lt hlt))

end Refinement
end BlockPartition
end PaperLib.Matrix
