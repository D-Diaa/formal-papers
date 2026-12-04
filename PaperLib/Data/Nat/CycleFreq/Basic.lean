/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Cycle-Frequency Parameterization of Integer Partitions

This module develops the cycle-frequency parameterization `PaperLib.Nat.CycleFreq n` of integer
partitions of `n ∈ ℕ` and symmetric-group conjugacy classes on `Fin n`, proved under standard Lean
axioms:

1. **Cycle-frequency vectors and active cycle support**: a cycle-frequency vector
   `ν : PaperLib.Nat.CycleFreq n` assigns to each index `i : Fin n` the multiplicity `ν.freq i` of
   parts of size `i + 1` subject to `∑ i : Fin n, (i.val + 1) * ν.freq i = n`, with active
   part-length support `ν.activeCycles = {i : Fin n | 0 < ν.freq i}` and part multiset `ν.parts`.
2. **Bijection with `Nat.Partition n`**: explicit mutually inverse maps
   `PaperLib.Nat.CycleFreq.toPartition` and `PaperLib.Nat.CycleFreq.ofPartition` bundled as
   `PaperLib.Nat.CycleFreq.equivPartition : CycleFreq n ≃ Nat.Partition n`, together with canonical
   representatives (`identity` and `singleCycle`) and finiteness (`instFintypeCycleFreq`).
3. **Conjugate partition row lengths**: for the conjugate partition `ν.toPartition.conjugate`, the
   `j`-th row length equals the tail sum `∑_{i : Fin n, j ≤ i} ν.freq i`
   (`PaperLib.Nat.CycleFreq.conjugate_rowLen_eq_sum`), yielding antitone row lengths and the
   difference recovery law `ν.freq j = λ'_j - λ'_{j+1}`
   (`PaperLib.Nat.CycleFreq.freq_eq_conjugate_rowLen_sub`).
4. **Centralizer weights and conjugacy class sizes**: exact identification of `TauCeti.zPart` with
   `∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * (ν.freq i)!`
   (`PaperLib.Nat.CycleFreq.zPart_toPartition_eq_prod_activeCycles`), the symmetric-group conjugacy
   class size identity `PaperLib.Nat.CycleFreq.card_perm_partition_mul_prod`, and the
   characteristic-zero inverse-weight normalization `PaperLib.Nat.CycleFreq.sum_inv_prod`.

## Main definitions

* `PaperLib.Nat.CycleFreq`: cycle-frequency vectors of total weight `n`.
* `PaperLib.Nat.CycleFreq.activeCycles`: active part-length index set `{i : Fin n | 0 < ν.freq i}`.
* `PaperLib.Nat.CycleFreq.parts`: induced multiset of parts.
* `PaperLib.Nat.CycleFreq.toPartition`, `PaperLib.Nat.CycleFreq.ofPartition`,
  `PaperLib.Nat.CycleFreq.equivPartition`: bijection between `CycleFreq n` and `Nat.Partition n`.
* `PaperLib.Nat.CycleFreq.identity`, `PaperLib.Nat.CycleFreq.singleCycle`: canonical `(1^n)` and
  `(n^1)` representatives.
* `PaperLib.Nat.CycleFreq.ofPerm`: cycle-frequency vector of a permutation in `Equiv.Perm (Fin n)`.

## Main results

* `PaperLib.Nat.CycleFreq.count_parts`, `PaperLib.Nat.CycleFreq.mem_parts_iff`,
  `PaperLib.Nat.CycleFreq.sum_freq_eq_card_parts`, `PaperLib.Nat.CycleFreq.freq_le_div`: part
  multiplicity characterizations and bounds.
* `PaperLib.Nat.CycleFreq.card_eq`: cardinality identity
  `Fintype.card (CycleFreq n) = Fintype.card (Nat.Partition n)`.
* `PaperLib.Nat.CycleFreq.conjugate_rowLen_eq_sum`,
  `PaperLib.Nat.CycleFreq.conjugate_rowLen_antitone`,
  `PaperLib.Nat.CycleFreq.freq_eq_conjugate_rowLen_sub`: conjugate partition tail-sum,
  monotonicity, and difference recovery identities.
* `PaperLib.Nat.CycleFreq.zPart_toPartition_eq_prod_activeCycles`,
  `PaperLib.Nat.CycleFreq.prod_activeCycles_dvd_factorial`,
  `PaperLib.Nat.CycleFreq.card_perm_partition_mul_prod`,
  `PaperLib.Nat.CycleFreq.card_perm_partition_eq_factorial_div_prod`,
  `PaperLib.Nat.CycleFreq.sum_factorial_div_prod`, `PaperLib.Nat.CycleFreq.sum_inv_prod`:
  centralizer weights and symmetric-group conjugacy class size formulas.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials* (1995), Oxford University Press, Ch.
  I, §1, ISBN 978-0-19-853489-1, MR1354144.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge University
  Press, Ch. 1, §§1.3, 1.7–1.8 (Proposition 1.3.2), ISBN 978-1-107-01542-5.

## Tags

integer partition, cycle type, cycle frequency, conjugate partition, symmetric group,
conjugacy class, centralizer weight
-/

public section

namespace PaperLib.Nat

/-- A cycle-frequency vector `ν` of total weight `n`, where `ν.freq i` records the multiplicity
of parts of size `i + 1` (or `(i + 1)`-cycles) for `i : Fin n`, subject to the weight
constraint `∑ i : Fin n, (i.val + 1) * ν.freq i = n`. -/
@[ext]
structure CycleFreq (n : ℕ) where
  /-- Multiplicity `ν_{i+1}` of parts of size `i + 1` for `i : Fin n`. -/
  freq : Fin n → ℕ
  /-- Weight identity `∑_{i=0}^{n-1} (i + 1) ν_{i+1} = n`. -/
  weight_eq : ∑ i : Fin n, (i.val + 1) * freq i = n
  deriving DecidableEq

namespace CycleFreq

section Basic

variable {n : ℕ}

/-- The finset `K(ν) = {i : Fin n | 0 < ν.freq i}` of active part-size (or cycle-length) indices
in a cycle-frequency vector `ν : CycleFreq n`. -/
@[expose]
def activeCycles (ν : CycleFreq n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < ν.freq i

/-- Membership in `ν.activeCycles` holds if and only if `0 < ν.freq i`. -/
@[simp]
theorem mem_activeCycles (ν : CycleFreq n) (i : Fin n) :
    i ∈ ν.activeCycles ↔ 0 < ν.freq i := by
  simp [activeCycles]

/-- The multiset of parts induced by a cycle-frequency vector `ν`, containing `ν.freq i` copies
of `i.val + 1` for each `i : Fin n`. -/
@[expose]
def parts (ν : CycleFreq n) : Multiset ℕ :=
  ∑ i : Fin n, Multiset.replicate (ν.freq i) (i.val + 1)

/-- Multiplicity of `m` in `ν.parts`. -/
@[simp]
theorem count_parts (ν : CycleFreq n) (m : ℕ) :
    ν.parts.count m =
      if hm : 1 ≤ m ∧ m ≤ n then ν.freq ⟨m - 1, by omega⟩ else 0 := by
  simp only [parts, Multiset.count_sum', Multiset.count_replicate]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hm.1]
    · intro i _ hi
      have hne : i.val + 1 ≠ m := fun h ↦ hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro i _
    have hne : i.val + 1 ≠ m := fun h ↦ hm ⟨by omega, h ▸ i.isLt⟩
    simp [hne]

/-- Membership characterization for `ν.parts`. -/
theorem mem_parts_iff (ν : CycleFreq n) (m : ℕ) :
    m ∈ ν.parts ↔ ∃ hm : 1 ≤ m ∧ m ≤ n, 0 < ν.freq ⟨m - 1, by omega⟩ := by
  rw [← Multiset.count_pos, count_parts]
  split_ifs with hm
  · exact ⟨fun h ↦ ⟨hm, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hm]

/-- Every part in `ν.parts` is at least `1`. -/
theorem one_le_of_mem_parts {ν : CycleFreq n} {m : ℕ} (hm : m ∈ ν.parts) : 1 ≤ m :=
  ((mem_parts_iff ν m).mp hm).1.1

/-- Every part in `ν.parts` is at most `n`. -/
theorem le_of_mem_parts {ν : CycleFreq n} {m : ℕ} (hm : m ∈ ν.parts) : m ≤ n :=
  ((mem_parts_iff ν m).mp hm).1.2

/-- Total number of parts in `ν.parts` equals `∑ i : Fin n, ν.freq i`. -/
theorem sum_freq_eq_card_parts (ν : CycleFreq n) :
    ∑ i : Fin n, ν.freq i = ν.parts.card := by
  simp [parts]

/-- Restricting the weighted sum `∑ i, (i + 1) * ν.freq i` to `ν.activeCycles` preserves `n`. -/
theorem sum_activeCycles_mul_freq (ν : CycleFreq n) :
    ∑ i ∈ ν.activeCycles, (i.val + 1) * ν.freq i = n := by
  trans ∑ i : Fin n, (i.val + 1) * ν.freq i
  · refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have h0 : ν.freq i = 0 := Nat.eq_zero_of_not_pos (by simpa [mem_activeCycles] using hi)
    simp [h0]
  · exact ν.weight_eq

/-- Restricting `∑ i, ν.freq i` to `ν.activeCycles` equals `ν.parts.card`. -/
theorem sum_activeCycles_freq_eq_card_parts (ν : CycleFreq n) :
    ∑ i ∈ ν.activeCycles, ν.freq i = ν.parts.card := by
  rw [← sum_freq_eq_card_parts]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  exact Nat.eq_zero_of_not_pos (by simpa [mem_activeCycles] using hi)

/-- Upper bound `ν.freq i ≤ n / (i.val + 1)` on each cycle multiplicity. -/
theorem freq_le_div (ν : CycleFreq n) (i : Fin n) :
    ν.freq i ≤ n / (i.val + 1) := by
  refine (Nat.le_div_iff_mul_le (Nat.succ_pos i.val)).mpr ?_
  calc
    ν.freq i * (i.val + 1) = (i.val + 1) * ν.freq i := mul_comm _ _
    _ ≤ ∑ j : Fin n, (j.val + 1) * ν.freq j :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * ν.freq j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = n := ν.weight_eq

/-- Every cycle multiplicity satisfies `ν.freq i ≤ n`. -/
theorem freq_le (ν : CycleFreq n) (i : Fin n) : ν.freq i ≤ n :=
  (ν.freq_le_div i).trans (Nat.div_le_self n (i.val + 1))

/-- The active cycle set `ν.activeCycles` is empty if and only if `n = 0`. -/
theorem activeCycles_eq_empty_iff (ν : CycleFreq n) :
    ν.activeCycles = ∅ ↔ n = 0 := by
  constructor
  · intro h
    have hw := ν.sum_activeCycles_mul_freq
    rw [h, Finset.sum_empty] at hw
    exact hw.symm
  · rintro rfl
    exact Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i

/-- For `n > 0`, every cycle-frequency vector has at least one active cycle length. -/
theorem nonempty_activeCycles (hn : 0 < n) (ν : CycleFreq n) :
    ν.activeCycles.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (mt (activeCycles_eq_empty_iff ν).mp hn.ne')

end Basic

section PartitionEquiv

/-- The integer partition of `n` associated to a cycle-frequency vector `ν`. -/
@[expose]
def toPartition {n : ℕ} (ν : CycleFreq n) : Nat.Partition n where
  parts := ν.parts
  parts_pos {_} hm := one_le_of_mem_parts hm
  parts_sum := by
    simp only [parts, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    simpa [mul_comm] using ν.weight_eq

/-- The part multiset of `ν.toPartition` is `ν.parts`. -/
@[simp]
theorem toPartition_parts {n : ℕ} (ν : CycleFreq n) :
    ν.toPartition.parts = ν.parts := rfl

/-- The cycle-frequency vector of an integer partition `μ` of `n`, recording
`ν.freq i = μ.parts.count (i.val + 1)`. -/
@[expose]
def ofPartition {n : ℕ} (μ : Nat.Partition n) : CycleFreq n where
  freq i := μ.parts.count (i.val + 1)
  weight_eq := by
    have hsub : μ.parts.toFinset ⊆ Finset.image (fun i : Fin n ↦ i.val + 1) Finset.univ := by
      intro m hm
      rw [Multiset.mem_toFinset] at hm
      have hpos := μ.parts_pos hm
      have hle := Nat.Partition.le_of_mem_parts hm
      exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    calc
      ∑ i : Fin n, (i.val + 1) * μ.parts.count (i.val + 1) =
          ∑ m ∈ Finset.image (fun i : Fin n ↦ i.val + 1) Finset.univ, m * μ.parts.count m := by
        rw [Finset.sum_image]
        intro i _ j _ hij
        exact Fin.ext (Nat.succ_injective hij)
      _ = ∑ m ∈ μ.parts.toFinset, m * μ.parts.count m := by
        symm
        refine Finset.sum_subset hsub fun m _ hm ↦ ?_
        rw [Multiset.mem_toFinset] at hm
        simp [Multiset.count_eq_zero_of_notMem hm]
      _ = μ.parts.sum := by
        rw [Finset.sum_multiset_count]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
      _ = n := μ.parts_sum

/-- Coordinates of `ofPartition μ` equal part multiplicities in `μ.parts`. -/
@[simp]
theorem ofPartition_freq {n : ℕ} (μ : Nat.Partition n) (i : Fin n) :
    (ofPartition μ).freq i = μ.parts.count (i.val + 1) := rfl

/-- `ofPartition` is a left inverse to `toPartition`. -/
@[simp]
theorem ofPartition_toPartition {n : ℕ} (ν : CycleFreq n) :
    ofPartition ν.toPartition = ν := by
  ext i
  simp

/-- `ofPartition` is a right inverse to `toPartition`. -/
@[simp]
theorem toPartition_ofPartition {n : ℕ} (μ : Nat.Partition n) :
    (ofPartition μ).toPartition = μ := by
  ext m
  simp only [toPartition_parts, count_parts, ofPartition_freq]
  split_ifs with hm
  · simp [Nat.sub_add_cancel hm.1]
  · symm
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    exact hm ⟨μ.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩

/-- Canonical bijection between cycle-frequency vectors of weight `n` and partitions of `n`. -/
@[expose]
def equivPartition (n : ℕ) : CycleFreq n ≃ Nat.Partition n where
  toFun := toPartition
  invFun := ofPartition
  left_inv := ofPartition_toPartition
  right_inv := toPartition_ofPartition

/-- Evaluation of `equivPartition n` on `ν`. -/
@[simp]
theorem equivPartition_apply (n : ℕ) (ν : CycleFreq n) :
    equivPartition n ν = ν.toPartition := rfl

/-- Evaluation of `(equivPartition n).symm` on `μ`. -/
@[simp]
theorem equivPartition_symm_apply (n : ℕ) (μ : Nat.Partition n) :
    (equivPartition n).symm μ = ofPartition μ := rfl

/-- The all-fixed-points cycle-frequency vector `(1^n)` of weight `n`. -/
@[expose]
def identity (n : ℕ) : CycleFreq n where
  freq i := if i.val = 0 then n else 0
  weight_eq := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- Coordinates of `identity n`. -/
@[simp]
theorem identity_freq (n : ℕ) (i : Fin n) :
    (identity n).freq i = if i.val = 0 then n else 0 := rfl

instance instInhabitedCycleFreq (n : ℕ) : Inhabited (CycleFreq n) :=
  ⟨identity n⟩

/-- The single-cycle frequency vector `(n^1)` of positive weight `n > 0`. -/
@[expose]
def singleCycle (n : ℕ) (hn : 0 < n) : CycleFreq n where
  freq i := if i.val + 1 = n then 1 else 0
  weight_eq := by
    rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    · have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      simp [h1]
    · intro i _ hi
      have hne : i.val + 1 ≠ n := fun h ↦ hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Coordinates of `singleCycle n hn`. -/
@[simp]
theorem singleCycle_freq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (singleCycle n hn).freq i = if i.val + 1 = n then 1 else 0 := rfl

noncomputable instance instFintypeCycleFreq (n : ℕ) : Fintype (CycleFreq n) :=
  Fintype.ofEquiv (Nat.Partition n) (equivPartition n).symm

/-- Cardinality of `PaperLib.Nat.CycleFreq n` equals `Fintype.card (Nat.Partition n)`. -/
theorem card_eq (n : ℕ) : Fintype.card (CycleFreq n) = Fintype.card (Nat.Partition n) :=
  Fintype.card_congr (equivPartition n)

end PartitionEquiv

section Conjugate

private theorem card_filter_gt_sum_replicate {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ)
    (j : ℕ) :
    (Multiset.filter (fun x ↦ j < x) (∑ i ∈ s, f i)).card =
      ∑ i ∈ s, (Multiset.filter (fun x ↦ j < x) (f i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ih, Finset.sum_insert ha]

/-- **Conjugate partition row-length formula**: the `j`-th row length `λ'_j` (0-indexed) of the
conjugate partition `ν.toPartition.conjugate` equals the tail sum
`∑_{i : Fin n, j ≤ i} ν.freq i`. -/
theorem conjugate_rowLen_eq_sum {n : ℕ} (ν : CycleFreq n) (j : ℕ) :
    (YoungDiagram.ofPartition ν.toPartition.conjugate).rowLen j =
      ∑ i : Fin n with j ≤ i.val, ν.freq i := by
  rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofPartition]
  simp only [toPartition_parts, parts, card_filter_gt_sum_replicate]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hj : j ≤ i.val
  · have hfilt : Multiset.filter (fun x ↦ j < x) (Multiset.replicate (ν.freq i) (i.val + 1)) =
        Multiset.replicate (ν.freq i) (i.val + 1) := by
      rw [Multiset.filter_eq_self]
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      omega
    simp [hj, hfilt]
  · have hfilt :
        Multiset.filter (fun x ↦ j < x) (Multiset.replicate (ν.freq i) (i.val + 1)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      omega
    simp [hj, hfilt]

/-- Row lengths of the conjugate partition `ν.toPartition.conjugate` vanish for indices `j ≥ n`. -/
theorem conjugate_rowLen_eq_zero {n : ℕ} (ν : CycleFreq n) {j : ℕ} (hj : n ≤ j) :
    (YoungDiagram.ofPartition ν.toPartition.conjugate).rowLen j = 0 := by
  rw [conjugate_rowLen_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter] at hi
  omega

/-- Row lengths of the conjugate partition `ν.toPartition.conjugate` form an antitone sequence. -/
theorem conjugate_rowLen_antitone {n : ℕ} (ν : CycleFreq n) :
    Antitone (YoungDiagram.ofPartition ν.toPartition.conjugate).rowLen := by
  intro a b hab
  rw [conjugate_rowLen_eq_sum, conjugate_rowLen_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- **Difference recovery formula**: recovering `ν.freq j = λ'_j - λ'_{j+1}` from the conjugate
partition row lengths. -/
theorem freq_eq_conjugate_rowLen_sub {n : ℕ} (ν : CycleFreq n) (j : Fin n) :
    ν.freq j =
      (YoungDiagram.ofPartition ν.toPartition.conjugate).rowLen j.val -
        (YoungDiagram.ofPartition ν.toPartition.conjugate).rowLen (j.val + 1) := by
  rw [conjugate_rowLen_eq_sum, conjugate_rowLen_eq_sum]
  have hsplit : (Finset.univ.filter fun i : Fin n ↦ j.val ≤ i.val) =
      insert j (Finset.univ.filter fun i : Fin n ↦ j.val + 1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  omega

end Conjugate

section ClassSize

/-- The centralizer weight `TauCeti.zPart ν.toPartition` equals
`∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * (ν.freq i)!`. -/
theorem zPart_toPartition_eq_prod_activeCycles {n : ℕ} (ν : CycleFreq n) :
    TauCeti.zPart ν.toPartition =
      ∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * Nat.factorial (ν.freq i) := by
  have hsub : ν.toPartition.parts.toFinset ⊆
      ν.activeCycles.image (fun i : Fin n ↦ i.val + 1) := by
    intro m hm
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, toPartition_parts, count_parts] at hm
    split_ifs at hm with h
    · refine Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
      simpa [mem_activeCycles] using hm
    · simp at hm
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  · intro i _ j _ hij
    exact Fin.ext (Nat.succ_injective hij)

/-- Strict positivity of the centralizer weight `TauCeti.zPart ν.toPartition`. -/
theorem zPart_toPartition_pos {n : ℕ} (ν : CycleFreq n) :
    0 < TauCeti.zPart ν.toPartition :=
  TauCeti.zPart_pos ν.toPartition

/-- Divisibility of `n !` by `∏ i ∈ ν.activeCycles, (i + 1)^{ν_{i+1}} ν_{i+1}!`. -/
theorem prod_activeCycles_dvd_factorial {n : ℕ} (ν : CycleFreq n) :
    (∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * Nat.factorial (ν.freq i)) ∣
      Nat.factorial n := by
  rw [← zPart_toPartition_eq_prod_activeCycles]
  exact TauCeti.zPart_dvd_factorial ν.toPartition

/-- **Conjugacy class size formula**: the number of permutations in `Equiv.Perm (Fin n)` with
cycle structure `ν` times `∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * (ν.freq i)!` equals
`n !`. -/
theorem card_perm_partition_mul_prod {n : ℕ} (ν : CycleFreq n) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = ν.toPartition.parts} *
        ∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * Nat.factorial (ν.freq i) =
      Nat.factorial n := by
  rw [← zPart_toPartition_eq_prod_activeCycles]
  exact TauCeti.card_partition_parts_mul_zPart_fin n ν.toPartition

/-- Explicit division form of the conjugacy class size formula in `Equiv.Perm (Fin n)`. -/
theorem card_perm_partition_eq_factorial_div_prod {n : ℕ} (ν : CycleFreq n) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = ν.toPartition.parts} =
      Nat.factorial n /
        ∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * Nat.factorial (ν.freq i) := by
  rw [← zPart_toPartition_eq_prod_activeCycles]
  exact TauCeti.card_partition_parts_div_zPart_fin n ν.toPartition

/-- Sum of conjugacy class sizes over all cycle-frequency vectors `ν : CycleFreq n` equals `n !`. -/
theorem sum_factorial_div_prod (n : ℕ) :
    ∑ ν : CycleFreq n,
        Nat.factorial n /
          (∏ i ∈ ν.activeCycles, (i.val + 1) ^ ν.freq i * Nat.factorial (ν.freq i)) =
      Nat.factorial n := by
  simp_rw [← zPart_toPartition_eq_prod_activeCycles]
  refine (Fintype.sum_equiv (equivPartition n)
    (fun ν : CycleFreq n ↦ Nat.factorial n / TauCeti.zPart ν.toPartition)
    (fun μ : Nat.Partition n ↦ Nat.factorial n / TauCeti.zPart μ)
    (fun _ ↦ rfl)).trans ?_
  exact TauCeti.sum_factorial_div_zPart n

/-- Inverse centralizer weight normalization `∑_{ν : CycleFreq n} z_ν⁻¹ = 1` over any
semifield `K` of characteristic zero. -/
theorem sum_inv_prod (K : Type*) [Semifield K] [CharZero K] (n : ℕ) :
    ∑ ν : CycleFreq n,
        (∏ i ∈ ν.activeCycles,
          ((i.val + 1 : K) ^ ν.freq i * (Nat.factorial (ν.freq i) : K)))⁻¹ = 1 := by
  have hcast : ∀ ν : CycleFreq n,
      (∏ i ∈ ν.activeCycles,
        ((i.val + 1 : K) ^ ν.freq i * (Nat.factorial (ν.freq i) : K))) =
        (TauCeti.zPart ν.toPartition : K) := by
    intro ν
    rw [zPart_toPartition_eq_prod_activeCycles]
    push_cast
    rfl
  simp_rw [hcast]
  refine (Fintype.sum_equiv (equivPartition n)
    (fun ν : CycleFreq n ↦ (TauCeti.zPart ν.toPartition : K)⁻¹)
    (fun μ : Nat.Partition n ↦ (TauCeti.zPart μ : K)⁻¹)
    (fun _ ↦ rfl)).trans ?_
  exact TauCeti.sum_inv_zPart (K := K) n

/-- The cycle-frequency vector of a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose]
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : CycleFreq n where
  freq i := σ.partition.parts.count (i.val + 1)
  weight_eq := by
    have h := (ofPartition σ.partition).weight_eq
    rw [← Fintype.sum_equiv (finCongr (Fintype.card_fin n))
      (fun i : Fin (Fintype.card (Fin n)) ↦ (i.val + 1) * σ.partition.parts.count (i.val + 1))
      (fun i : Fin n ↦ (i.val + 1) * σ.partition.parts.count (i.val + 1))
      (fun _ ↦ rfl)]
    exact h.trans (Fintype.card_fin n)

/-- Coordinates of `ofPerm σ` equal part multiplicities in `σ.partition.parts`. -/
@[simp]
theorem ofPerm_freq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofPerm σ).freq i = σ.partition.parts.count (i.val + 1) := rfl

/-- The induced part multiset of `ofPerm σ` agrees with `σ.partition.parts`. -/
@[simp]
theorem parts_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).parts = σ.partition.parts := by
  ext m
  simp only [count_parts, ofPerm_freq]
  split_ifs with hm
  · simp [Nat.sub_add_cancel hm.1]
  · symm
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    have hpos := σ.partition.parts_pos hmem
    have hle := Nat.Partition.le_of_mem_parts hmem
    rw [Fintype.card_fin] at hle
    exact hm ⟨hpos, hle⟩

/-- The partition associated to `ofPerm σ` has the same parts as `σ.partition`. -/
theorem toPartition_ofPerm_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).toPartition.parts = σ.partition.parts := by
  simp

end ClassSize

section SeparatingWitness

-- Concrete non-degenerate separating witness at `n = 4`: comparing the two-transposition
-- cycle-frequency profile `(2^2)` (`ν₁`) against the fixed-point-plus-three-cycle profile
-- `(1^1, 3^1)` (`ν₂`), verifying their distinct active cycle sets, conjugate row lengths,
-- centralizer weights (`8` vs `3`), and conjugacy class sizes (`3` vs `8`).
example :
    let ν₁ : CycleFreq 4 := ⟨![0, 2, 0, 0], by decide⟩
    let ν₂ : CycleFreq 4 := ⟨![1, 0, 1, 0], by decide⟩
    ν₁ ≠ ν₂ ∧
    ν₁.activeCycles = {1} ∧
    ν₂.activeCycles = {0, 2} ∧
    (YoungDiagram.ofPartition ν₁.toPartition.conjugate).rowLen 0 = 2 ∧
    (YoungDiagram.ofPartition ν₁.toPartition.conjugate).rowLen 1 = 2 ∧
    (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 0 = 2 ∧
    (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 1 = 1 ∧
    (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 2 = 1 ∧
    TauCeti.zPart ν₁.toPartition = 8 ∧
    TauCeti.zPart ν₂.toPartition = 3 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ν₁.toPartition.parts} = 3 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ν₂.toPartition.parts} = 8 := by
  intro ν₁ ν₂
  have hne : ν₁ ≠ ν₂ := by
    intro h
    have h0 := congrArg (fun ν : CycleFreq 4 ↦ ν.freq 0) h
    simp [ν₁, ν₂] at h0
  have hact1 : ν₁.activeCycles = {1} := by decide
  have hact2 : ν₂.activeCycles = {0, 2} := by decide
  have hr10 : (YoungDiagram.ofPartition ν₁.toPartition.conjugate).rowLen 0 = 2 := by
    rw [conjugate_rowLen_eq_sum]
    decide
  have hr11 : (YoungDiagram.ofPartition ν₁.toPartition.conjugate).rowLen 1 = 2 := by
    rw [conjugate_rowLen_eq_sum]
    decide
  have hr20 : (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 0 = 2 := by
    rw [conjugate_rowLen_eq_sum]
    decide
  have hr21 : (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 1 = 1 := by
    rw [conjugate_rowLen_eq_sum]
    decide
  have hr22 : (YoungDiagram.ofPartition ν₂.toPartition.conjugate).rowLen 2 = 1 := by
    rw [conjugate_rowLen_eq_sum]
    decide
  have hz1 : TauCeti.zPart ν₁.toPartition = 8 := by
    rw [zPart_toPartition_eq_prod_activeCycles, hact1]
    decide
  have hz2 : TauCeti.zPart ν₂.toPartition = 3 := by
    rw [zPart_toPartition_eq_prod_activeCycles, hact2]
    decide
  have hc1 : Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ν₁.toPartition.parts} = 3 := by
    rw [card_perm_partition_eq_factorial_div_prod, ← zPart_toPartition_eq_prod_activeCycles, hz1]
    decide
  have hc2 : Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ν₂.toPartition.parts} = 8 := by
    rw [card_perm_partition_eq_factorial_div_prod, ← zPart_toPartition_eq_prod_activeCycles, hz2]
    decide
  exact ⟨hne, hact1, hact2, hr10, hr11, hr20, hr21, hr22, hz1, hz2, hc1, hc2⟩

end SeparatingWitness

end CycleFreq

end PaperLib.Nat
