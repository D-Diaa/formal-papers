module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Ring

/-!
# Ordered Weak Partitions and Word Realization Counts

This module develops ordered weak partitions of `c` into `lam` nonnegative parts, their sorting
projection from frequency vectors and canonical equivalence with `Nat.Partition c` when `c ≤ lam`,
and the exact multinomial-binomial formula counting words of length `c` over a `lam`-letter
alphabet realizing a given frequency multiset.

## Main declarations

- `Combinatorics.OrderedWeakPartition`, `Combinatorics.OrderedWeakPartition.instDecidableEq`,
  `Combinatorics.OrderedWeakPartition.instFintype`,
  `Combinatorics.OrderedWeakPartition.part_le`,
  `Combinatorics.OrderedWeakPartition.valMultiset`,
  `Combinatorics.OrderedWeakPartition.valMultiset_def`,
  `Combinatorics.OrderedWeakPartition.card_valMultiset`,
  `Combinatorics.OrderedWeakPartition.sum_valMultiset`,
  `Combinatorics.OrderedWeakPartition.eq_iff_valMultiset_eq`.
- `Combinatorics.sortVecToOrderedWeakPartition`,
  `Combinatorics.parts_sortVecToOrderedWeakPartition`,
  `Combinatorics.valMultiset_sortVecToOrderedWeakPartition`,
  `Combinatorics.sortVecToOrderedWeakPartition_eq_iff`,
  `Combinatorics.sortVecToOrderedWeakPartition_of_antitone`,
  `Combinatorics.sortVecToOrderedWeakPartition_self`.
- `Combinatorics.orderedWeakPartitionEquivPartition`,
  `Combinatorics.parts_orderedWeakPartitionEquivPartition`,
  `Combinatorics.valMultiset_orderedWeakPartitionEquivPartition_symm`,
  `Combinatorics.numPosParts_orderedWeakPartitionEquivPartition_symm`,
  `Combinatorics.card_orderedWeakPartition_eq_card_partition`.
- `Combinatorics.OrderedWeakPartition.numPosParts`,
  `Combinatorics.OrderedWeakPartition.numPosParts_def`,
  `Combinatorics.OrderedWeakPartition.numPosParts_le`,
  `Combinatorics.OrderedWeakPartition.numPosParts_le_sum`,
  `Combinatorics.OrderedWeakPartition.pos_iff_val_lt_numPosParts`,
  `Combinatorics.OrderedWeakPartition.numPosParts_eq_card_filter`,
  `Combinatorics.OrderedWeakPartition.posValuesFinset`,
  `Combinatorics.OrderedWeakPartition.posValuesFinset_def`,
  `Combinatorics.OrderedWeakPartition.mem_posValuesFinset_iff`,
  `Combinatorics.OrderedWeakPartition.zero_notMem_posValuesFinset`,
  `Combinatorics.OrderedWeakPartition.partMultiplicity`,
  `Combinatorics.OrderedWeakPartition.partMultiplicity_def`,
  `Combinatorics.OrderedWeakPartition.partMultiplicity_eq_count`,
  `Combinatorics.OrderedWeakPartition.sum_partMultiplicity_posValues`,
  `Combinatorics.OrderedWeakPartition.partMultiplicity_zero`,
  `Combinatorics.OrderedWeakPartition.posMultiplicityFactorialProd`,
  `Combinatorics.OrderedWeakPartition.posMultiplicityFactorialProd_def`,
  `Combinatorics.OrderedWeakPartition.wordCount`,
  `Combinatorics.OrderedWeakPartition.wordCount_def`,
  `Combinatorics.OrderedWeakPartition.wordCount_pos`,
  `Combinatorics.OrderedWeakPartition.wordCount_mul_factorial`,
  `Combinatorics.OrderedWeakPartition.wordCount_eq_factorial`.
- `Combinatorics.wordFreqVec`, `Combinatorics.wordFreqVec_def`,
  `Combinatorics.sum_wordFreqVec`, `Combinatorics.card_words_realizing_partition`,
  `Combinatorics.card_words_sortVec_eq_wordCount`, `Combinatorics.sum_wordCount_eq_pow`.
-/

public section

open scoped Finset Nat

namespace Combinatorics

private lemma val_univ_map_eq_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) :
    (Finset.univ : Finset (Fin n)).val.map f = ↑(List.ofFn f) := by
  rw [Fin.univ_def]
  simp [List.ofFn_eq_map]

/-! ### Ordered weak partitions and their value multiset -/

/-- An ordered weak partition of `c` into `lam` nonnegative parts: a nonincreasing tuple
`parts : Fin lam → ℕ` summing to `c`. -/
@[ext]
structure OrderedWeakPartition (lam c : ℕ) : Type where
  /-- The nonincreasing vector of nonnegative parts. -/
  parts : Fin lam → ℕ
  /-- Parts are ordered from largest to smallest. -/
  antitone : Antitone parts
  /-- Sum of all parts equals `c`. -/
  sum_eq : ∑ i : Fin lam, parts i = c

namespace OrderedWeakPartition

section Basic

variable {lam c : ℕ}

instance instDecidableEq : DecidableEq (OrderedWeakPartition lam c) :=
  fun P Q ↦ decidable_of_iff (P.parts = Q.parts) OrderedWeakPartition.ext_iff.symm

/-- Every part of an ordered weak partition of `c` is at most `c`. -/
theorem part_le (P : OrderedWeakPartition lam c) (i : Fin lam) : P.parts i ≤ c := by
  calc
    P.parts i ≤ ∑ j : Fin lam, P.parts j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = c := P.sum_eq

instance instFintype (lam c : ℕ) : Fintype (OrderedWeakPartition lam c) :=
  let e :
      OrderedWeakPartition lam c ≃
        { f : Fin lam → Fin (c + 1) // Antitone f ∧ ∑ i : Fin lam, (f i : ℕ) = c } :=
    { toFun := fun P ↦
        ⟨fun i ↦ ⟨P.parts i, Nat.lt_succ_of_le (P.part_le i)⟩,
          ⟨fun _ _ h ↦ P.antitone h, P.sum_eq⟩⟩
      invFun := fun f ↦
        { parts := fun i ↦ (f.1 i).1
          antitone := fun _ _ h ↦ f.2.1 h
          sum_eq := f.2.2 }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Fintype.ofEquiv _ e.symm

/-- The multiset of all `lam` parts (including zeros) of an ordered weak partition `P`. -/
def valMultiset (P : OrderedWeakPartition lam c) : Multiset ℕ :=
  (Finset.univ : Finset (Fin lam)).val.map P.parts

/-- Definitional unfolding of `OrderedWeakPartition.valMultiset`. -/
theorem valMultiset_def (P : OrderedWeakPartition lam c) :
    P.valMultiset = (Finset.univ : Finset (Fin lam)).val.map P.parts := by
  rfl

/-- The multiset of parts of `P : OrderedWeakPartition lam c` has cardinality `lam`. -/
@[simp]
theorem card_valMultiset (P : OrderedWeakPartition lam c) : P.valMultiset.card = lam := by
  rw [valMultiset_def, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- The multiset of parts of `P : OrderedWeakPartition lam c` sums to `c`. -/
@[simp]
theorem sum_valMultiset (P : OrderedWeakPartition lam c) : P.valMultiset.sum = c := by
  rw [valMultiset_def, ← Finset.sum_eq_multiset_sum, P.sum_eq]

/-- Two ordered weak partitions of the same parameters are equal if and only if their part
multisets coincide. -/
theorem eq_iff_valMultiset_eq {P Q : OrderedWeakPartition lam c} :
    P = Q ↔ P.valMultiset = Q.valMultiset := by
  constructor
  · rintro rfl; rfl
  · intro h
    rw [valMultiset_def, valMultiset_def, val_univ_map_eq_ofFn, val_univ_map_eq_ofFn,
      Multiset.coe_eq_coe] at h
    have hlist : List.ofFn P.parts = List.ofFn Q.parts :=
      h.eq_of_pairwise' P.antitone.sortedGE_ofFn.pairwise Q.antitone.sortedGE_ofFn.pairwise
    exact OrderedWeakPartition.ext (List.ofFn_injective hlist)

end Basic

end OrderedWeakPartition

/-! ### Sorting frequency vectors and equivalence with integer partitions -/

/-- Sort any nonnegative vector `f : Fin lam → ℕ` summing to `c` into decreasing order,
producing an `OrderedWeakPartition lam c`. -/
def sortVecToOrderedWeakPartition {lam c : ℕ} (f : Fin lam → ℕ)
    (hf : ∑ i : Fin lam, f i = c) : OrderedWeakPartition lam c where
  parts := f ∘ Tuple.sortDesc f
  antitone := Tuple.antitone_sortDesc f
  sum_eq := by
    simpa [Function.comp_apply] using
      (Fintype.sum_equiv (Tuple.sortDesc f) _ _ fun _ ↦ rfl).trans hf

/-- Definitional formula for the parts of `sortVecToOrderedWeakPartition`. -/
theorem parts_sortVecToOrderedWeakPartition {lam c : ℕ} (f : Fin lam → ℕ)
    (hf : ∑ i : Fin lam, f i = c) :
    (sortVecToOrderedWeakPartition f hf).parts = f ∘ Tuple.sortDesc f := by
  rfl

/-- Sorting a vector `f` preserves its multiset of entries. -/
@[simp]
theorem valMultiset_sortVecToOrderedWeakPartition {lam c : ℕ} (f : Fin lam → ℕ)
    (hf : ∑ i : Fin lam, f i = c) :
    (sortVecToOrderedWeakPartition f hf).valMultiset =
      (Finset.univ : Finset (Fin lam)).val.map f := by
  rw [OrderedWeakPartition.valMultiset_def, parts_sortVecToOrderedWeakPartition,
    val_univ_map_eq_ofFn, val_univ_map_eq_ofFn, Multiset.coe_eq_coe]
  exact (Tuple.sortDesc f).ofFn_comp_perm f

/-- `sortVecToOrderedWeakPartition f hf = P` iff `f` has multiset of entries `P.valMultiset`. -/
theorem sortVecToOrderedWeakPartition_eq_iff {lam c : ℕ} (f : Fin lam → ℕ)
    (hf : ∑ i : Fin lam, f i = c) (P : OrderedWeakPartition lam c) :
    sortVecToOrderedWeakPartition f hf = P ↔
      (Finset.univ : Finset (Fin lam)).val.map f = P.valMultiset := by
  rw [OrderedWeakPartition.eq_iff_valMultiset_eq, valMultiset_sortVecToOrderedWeakPartition]

/-- If `f` is already nonincreasing, sorting leaves `f` unchanged. -/
theorem sortVecToOrderedWeakPartition_of_antitone {lam c : ℕ} (f : Fin lam → ℕ)
    (hf : ∑ i : Fin lam, f i = c) (hanti : Antitone f) :
    (sortVecToOrderedWeakPartition f hf).parts = f := by
  rw [parts_sortVecToOrderedWeakPartition]
  exact Tuple.unique_antitone (σ := Tuple.sortDesc f) (τ := Equiv.refl _)
    (Tuple.antitone_sortDesc f) hanti

/-- Sorting the parts of an ordered weak partition recovers the same partition. -/
@[simp]
theorem sortVecToOrderedWeakPartition_self {lam c : ℕ} (P : OrderedWeakPartition lam c) :
    sortVecToOrderedWeakPartition P.parts P.sum_eq = P :=
  OrderedWeakPartition.ext (sortVecToOrderedWeakPartition_of_antitone P.parts P.sum_eq P.antitone)

private lemma card_parts_le_of_partition {c : ℕ} (p : Nat.Partition c) : p.parts.card ≤ c := by
  calc
    p.parts.card = p.parts.card • 1 := by simp
    _ ≤ p.parts.sum := Multiset.card_nsmul_le_sum fun _ hx ↦ p.parts_pos hx
    _ = c := p.parts_sum

private def padPartitionToWeak {lam c : ℕ} (hlam : c ≤ lam) (p : Nat.Partition c) :
    OrderedWeakPartition lam c :=
  let m : Multiset ℕ := p.parts + Multiset.replicate (lam - p.parts.card) 0
  let l : List ℕ := m.sort (fun a b : ℕ ↦ b ≤ a)
  have hm_card : m.card = lam := by
    rw [Multiset.card_add, Multiset.card_replicate]
    exact Nat.add_sub_cancel' ((card_parts_le_of_partition p).trans hlam)
  have hl_len : l.length = lam := by
    rw [Multiset.length_sort, hm_card]
  { parts := fun i ↦ l[i.1]'(by omega)
    antitone := fun i j hij ↦ by
      have hp : l.Pairwise (fun a b : ℕ ↦ b ≤ a) := Multiset.pairwise_sort m _
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hp i.1 j.1 (by omega) (by omega) hlt
    sum_eq := by
      have hcoe :
          ((List.ofFn (fun i : Fin lam ↦ l[i.1]'(by omega)) : List ℕ) : Multiset ℕ) = m := by
        have hlist : List.ofFn (fun i : Fin lam ↦ l[i.1]'(by omega)) = l := by
          apply List.ext_getElem (by simp [hl_len])
          intro k hk1 hk2
          simp
        rw [hlist, Multiset.sort_eq]
      rw [Finset.sum_eq_multiset_sum, val_univ_map_eq_ofFn, hcoe, Multiset.sum_add]
      simp [p.parts_sum] }

private lemma valMultiset_padPartitionToWeak {lam c : ℕ} (hlam : c ≤ lam) (p : Nat.Partition c) :
    (padPartitionToWeak hlam p).valMultiset =
      p.parts + Multiset.replicate (lam - p.parts.card) 0 := by
  let m : Multiset ℕ := p.parts + Multiset.replicate (lam - p.parts.card) 0
  let l : List ℕ := m.sort (fun a b : ℕ ↦ b ≤ a)
  have hm_card : m.card = lam := by
    rw [Multiset.card_add, Multiset.card_replicate]
    exact Nat.add_sub_cancel' ((card_parts_le_of_partition p).trans hlam)
  have hl_len : l.length = lam := by rw [Multiset.length_sort, hm_card]
  have hlist : List.ofFn (padPartitionToWeak hlam p).parts = l := by
    apply List.ext_getElem (by simp [hl_len])
    intro k hk1 hk2
    simp [padPartitionToWeak, m, l]
  rw [OrderedWeakPartition.valMultiset_def, val_univ_map_eq_ofFn, hlist, Multiset.sort_eq]

/-- When `c ≤ lam`, ordered weak partitions of `c` into `lam` parts are in canonical bijection
with integer partitions `Nat.Partition c`, obtained by keeping positive parts / padding with
zeros. -/
def orderedWeakPartitionEquivPartition (lam c : ℕ) (hlam : c ≤ lam) :
    OrderedWeakPartition lam c ≃ Nat.Partition c where
  toFun P :=
    { parts := P.valMultiset.filter (0 < ·)
      parts_pos := fun hi ↦ (Multiset.mem_filter.mp hi).2
      parts_sum := by
        have hz : (P.valMultiset.filter (fun x ↦ ¬ 0 < x)).sum = 0 := by
          rw [Multiset.sum_eq_zero_iff]
          intro x hx
          exact Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hx).2
        have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (0 < ·) P.valMultiset)
        rw [Multiset.sum_add, hz, add_zero, P.sum_valMultiset] at hsplit
        exact hsplit }
  invFun := padPartitionToWeak hlam
  left_inv P := by
    rw [OrderedWeakPartition.eq_iff_valMultiset_eq, valMultiset_padPartitionToWeak]
    have hzero :
        P.valMultiset.filter (fun x ↦ ¬ 0 < x) =
          Multiset.replicate (P.valMultiset.filter (fun x ↦ ¬ 0 < x)).card 0 :=
      Multiset.eq_replicate_card.mpr fun x hx ↦
        Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hx).2
    have hcards :
        (P.valMultiset.filter (0 < ·)).card +
          (P.valMultiset.filter (fun x ↦ ¬ 0 < x)).card = lam := by
      have h := congrArg Multiset.card (Multiset.filter_add_not (0 < ·) P.valMultiset)
      rw [Multiset.card_add, P.card_valMultiset] at h
      exact h
    have hdiff :
        (P.valMultiset.filter (fun x ↦ ¬ 0 < x)).card =
          lam - (P.valMultiset.filter (0 < ·)).card := by
      omega
    rw [← hdiff, ← hzero]
    exact Multiset.filter_add_not (0 < ·) P.valMultiset
  right_inv p := by
    ext x
    change ((padPartitionToWeak hlam p).valMultiset.filter (0 < ·)).count x = p.parts.count x
    rw [valMultiset_padPartitionToWeak, Multiset.filter_add]
    have hrep0 : (Multiset.replicate (lam - p.parts.card) 0).filter (0 < ·) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro y hy
      rw [(Multiset.mem_replicate.mp hy).2]
      exact Nat.lt_irrefl 0
    rw [hrep0, add_zero, Multiset.count_filter]
    split_ifs with hx
    · rfl
    · exact (Multiset.count_eq_zero_of_notMem fun hm ↦ hx (p.parts_pos hm)).symm

/-- The positive parts of `orderedWeakPartitionEquivPartition lam c hlam P` equal
`P.valMultiset.filter (0 < ·)`. -/
@[simp]
theorem parts_orderedWeakPartitionEquivPartition (lam c : ℕ) (hlam : c ≤ lam)
    (P : OrderedWeakPartition lam c) :
    (orderedWeakPartitionEquivPartition lam c hlam P).parts = P.valMultiset.filter (0 < ·) := by
  rfl

/-- The value multiset of `(orderedWeakPartitionEquivPartition lam c hlam).symm p` is `p.parts`
padded with `lam - p.parts.card` zeros. -/
@[simp]
theorem valMultiset_orderedWeakPartitionEquivPartition_symm (lam c : ℕ) (hlam : c ≤ lam)
    (p : Nat.Partition c) :
    ((orderedWeakPartitionEquivPartition lam c hlam).symm p).valMultiset =
      p.parts + Multiset.replicate (lam - p.parts.card) 0 :=
  valMultiset_padPartitionToWeak hlam p

/-- When `c ≤ lam`, the number of `OrderedWeakPartition lam c` equals the partition number
`Fintype.card (Nat.Partition c)`. -/
theorem card_orderedWeakPartition_eq_card_partition (lam c : ℕ) (hlam : c ≤ lam) :
    Fintype.card (OrderedWeakPartition lam c) = Fintype.card (Nat.Partition c) :=
  Fintype.card_congr (orderedWeakPartitionEquivPartition lam c hlam)

/-! ### Positive parts, multiplicities, and word count formula -/

namespace OrderedWeakPartition

section WordCount

variable {lam c : ℕ}

/-- The number of strictly positive parts in `P`. -/
def numPosParts (P : OrderedWeakPartition lam c) : ℕ :=
  #{i : Fin lam | 0 < P.parts i}

/-- Definitional unfolding of `OrderedWeakPartition.numPosParts`. -/
theorem numPosParts_def (P : OrderedWeakPartition lam c) :
    P.numPosParts = #{i : Fin lam | 0 < P.parts i} := by
  rfl

/-- The number of positive parts is at most `lam`. -/
theorem numPosParts_le (P : OrderedWeakPartition lam c) : P.numPosParts ≤ lam := by
  calc
    P.numPosParts = #{i : Fin lam | 0 < P.parts i} := numPosParts_def P
    _ ≤ (Finset.univ : Finset (Fin lam)).card := Finset.card_filter_le _ _
    _ = lam := Fintype.card_fin lam

/-- The number of positive parts is at most the total sum `c`. -/
theorem numPosParts_le_sum (P : OrderedWeakPartition lam c) : P.numPosParts ≤ c := by
  calc
    P.numPosParts = ∑ _i ∈ Finset.univ.filter (fun i : Fin lam ↦ 0 < P.parts i), 1 := by
      rw [numPosParts_def, Finset.card_eq_sum_ones]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin lam ↦ 0 < P.parts i), P.parts i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin lam, P.parts i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = c := P.sum_eq

/-- Because `P.parts` is nonincreasing, positive entries occupy the initial prefix
`0, 1, ..., P.numPosParts - 1`. -/
theorem pos_iff_val_lt_numPosParts (P : OrderedWeakPartition lam c) (i : Fin lam) :
    0 < P.parts i ↔ (i : ℕ) < P.numPosParts := by
  rw [numPosParts_def]
  exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone P.antitone).symm

/-- `P.numPosParts` equals the cardinality of the positive part filter of `P.valMultiset`. -/
theorem numPosParts_eq_card_filter (P : OrderedWeakPartition lam c) :
    P.numPosParts = (P.valMultiset.filter (0 < ·)).card := by
  rw [numPosParts_def, valMultiset_def, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  rfl

/-- The finite set of distinct strictly positive part values appearing in `P`. -/
def posValuesFinset (P : OrderedWeakPartition lam c) : Finset ℕ :=
  (Finset.univ.image P.parts).filter (0 < ·)

/-- Definitional unfolding of `OrderedWeakPartition.posValuesFinset`. -/
theorem posValuesFinset_def (P : OrderedWeakPartition lam c) :
    P.posValuesFinset = (Finset.univ.image P.parts).filter (0 < ·) := by
  rfl

/-- Membership characterization for `P.posValuesFinset`. -/
@[simp]
theorem mem_posValuesFinset_iff {P : OrderedWeakPartition lam c} {v : ℕ} :
    v ∈ P.posValuesFinset ↔ 0 < v ∧ ∃ i : Fin lam, P.parts i = v := by
  simp only [posValuesFinset_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_comm]

/-- Zero never lies in `P.posValuesFinset`. -/
theorem zero_notMem_posValuesFinset (P : OrderedWeakPartition lam c) :
    0 ∉ P.posValuesFinset := by
  simp

/-- The multiplicity of value `v` among the `lam` coordinates of `P.parts`. -/
def partMultiplicity (P : OrderedWeakPartition lam c) (v : ℕ) : ℕ :=
  #{i : Fin lam | P.parts i = v}

/-- Definitional unfolding of `OrderedWeakPartition.partMultiplicity`. -/
theorem partMultiplicity_def (P : OrderedWeakPartition lam c) (v : ℕ) :
    P.partMultiplicity v = #{i : Fin lam | P.parts i = v} := by
  rfl

/-- `P.partMultiplicity v` equals the multiplicity of `v` in `P.valMultiset`. -/
theorem partMultiplicity_eq_count (P : OrderedWeakPartition lam c) (v : ℕ) :
    P.partMultiplicity v = P.valMultiset.count v := by
  have hflt :
      (Finset.univ.filter fun i : Fin lam ↦ P.parts i = v) =
        Finset.univ.filter fun i : Fin lam ↦ v = P.parts i := by
    ext i
    simp [eq_comm]
  rw [partMultiplicity_def, valMultiset_def, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, hflt, ← Finset.filter_val]
  rfl

/-- The multiplicities of all distinct positive part values sum to `P.numPosParts`. -/
theorem sum_partMultiplicity_posValues (P : OrderedWeakPartition lam c) :
    ∑ v ∈ P.posValuesFinset, P.partMultiplicity v = P.numPosParts := by
  rw [numPosParts_def]
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin lam ↦ 0 < P.parts i),
      P.parts i ∈ P.posValuesFinset := by
    intro i hi
    exact mem_posValuesFinset_iff.mpr ⟨(Finset.mem_filter.mp hi).2, i, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvpos : 0 < v := (mem_posValuesFinset_iff.mp hv).1
  rw [partMultiplicity_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h.symm ▸ hvpos, h⟩, fun h ↦ h.2⟩

/-- The multiplicity of `0` in `P.parts` equals `lam - P.numPosParts`. -/
theorem partMultiplicity_zero (P : OrderedWeakPartition lam c) :
    P.partMultiplicity 0 = lam - P.numPosParts := by
  rw [partMultiplicity_def, numPosParts_def]
  have hsum : #{i : Fin lam | 0 < P.parts i} + #{i : Fin lam | ¬ 0 < P.parts i} = lam := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (fun i : Fin lam ↦ 0 < P.parts i)
        (s := Finset.univ)
  have hzero : #{i : Fin lam | P.parts i = 0} = #{i : Fin lam | ¬ 0 < P.parts i} := by
    congr 1
    ext i
    simp
  omega

/-- Product of factorials of multiplicities of strictly positive part values. -/
def posMultiplicityFactorialProd (P : OrderedWeakPartition lam c) : ℕ :=
  ∏ v ∈ P.posValuesFinset, (P.partMultiplicity v)!

/-- Definitional unfolding of `OrderedWeakPartition.posMultiplicityFactorialProd`. -/
theorem posMultiplicityFactorialProd_def (P : OrderedWeakPartition lam c) :
    P.posMultiplicityFactorialProd = ∏ v ∈ P.posValuesFinset, (P.partMultiplicity v)! := by
  rfl

private lemma posMultiplicityFactorialProd_pos (P : OrderedWeakPartition lam c) :
    0 < P.posMultiplicityFactorialProd := by
  rw [posMultiplicityFactorialProd_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Closed-form count of words of length `c` over a `lam`-letter alphabet whose letter-frequency
profile sorts to `P`. -/
def wordCount (P : OrderedWeakPartition lam c) : ℕ :=
  Nat.choose lam P.numPosParts *
    Nat.multinomial P.posValuesFinset P.partMultiplicity *
    Nat.multinomial Finset.univ P.parts

/-- Definitional unfolding of `OrderedWeakPartition.wordCount`. -/
theorem wordCount_def (P : OrderedWeakPartition lam c) :
    P.wordCount =
      Nat.choose lam P.numPosParts *
        Nat.multinomial P.posValuesFinset P.partMultiplicity *
        Nat.multinomial Finset.univ P.parts := by
  rfl

/-- Every ordered weak partition `P : OrderedWeakPartition lam c` has strictly positive word
count. -/
theorem wordCount_pos (P : OrderedWeakPartition lam c) : 0 < P.wordCount := by
  rw [wordCount_def]
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.choose_pos P.numPosParts_le) (Nat.multinomial_pos _ _))
    (Nat.multinomial_pos _ _)

private lemma choose_mul_multinomial_posValues_eq_insert (P : OrderedWeakPartition lam c) :
    Nat.choose lam P.numPosParts * Nat.multinomial P.posValuesFinset P.partMultiplicity =
      Nat.multinomial (insert 0 P.posValuesFinset) P.partMultiplicity := by
  rw [Nat.multinomial_insert (zero_notMem_posValuesFinset P),
    sum_partMultiplicity_posValues, partMultiplicity_zero,
    Nat.sub_add_cancel P.numPosParts_le, Nat.choose_symm P.numPosParts_le]

/-- Cleared factorial identity for `OrderedWeakPartition.wordCount`. -/
theorem wordCount_mul_factorial (P : OrderedWeakPartition lam c) :
    P.wordCount *
        ((lam - P.numPosParts)! * P.posMultiplicityFactorialProd *
          ∏ i : Fin lam, (P.parts i)!) =
      lam ! * c ! := by
  rw [wordCount_def, choose_mul_multinomial_posValues_eq_insert]
  have h1 :
      Nat.multinomial (insert 0 P.posValuesFinset) P.partMultiplicity *
          ((lam - P.numPosParts)! * P.posMultiplicityFactorialProd) =
        lam ! := by
    have hspec := Nat.multinomial_spec (insert 0 P.posValuesFinset) P.partMultiplicity
    have hsum : ∑ v ∈ insert 0 P.posValuesFinset, P.partMultiplicity v = lam := by
      rw [Finset.sum_insert (zero_notMem_posValuesFinset P), sum_partMultiplicity_posValues,
        partMultiplicity_zero, Nat.sub_add_cancel P.numPosParts_le]
    have hprod :
        ∏ v ∈ insert 0 P.posValuesFinset, (P.partMultiplicity v)! =
          (lam - P.numPosParts)! * P.posMultiplicityFactorialProd := by
      rw [Finset.prod_insert (zero_notMem_posValuesFinset P), partMultiplicity_zero,
        posMultiplicityFactorialProd_def]
    rw [hsum, hprod] at hspec
    rw [mul_comm]
    exact hspec
  have h2 : Nat.multinomial Finset.univ P.parts * ∏ i : Fin lam, (P.parts i)! = c ! := by
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin lam)) P.parts
    rw [P.sum_eq, mul_comm] at hspec
    exact hspec
  calc
    (Nat.multinomial (insert 0 P.posValuesFinset) P.partMultiplicity *
        Nat.multinomial Finset.univ P.parts) *
        ((lam - P.numPosParts)! * P.posMultiplicityFactorialProd *
          ∏ i : Fin lam, (P.parts i)!)
      = (Nat.multinomial (insert 0 P.posValuesFinset) P.partMultiplicity *
          ((lam - P.numPosParts)! * P.posMultiplicityFactorialProd)) *
        (Nat.multinomial Finset.univ P.parts * ∏ i : Fin lam, (P.parts i)!) := by ring
    _ = lam ! * c ! := by rw [h1, h2]

/-- Explicit factorial quotient formula for `OrderedWeakPartition.wordCount`. -/
theorem wordCount_eq_factorial (P : OrderedWeakPartition lam c) :
    P.wordCount =
      (lam ! * c !) /
        ((lam - P.numPosParts)! * P.posMultiplicityFactorialProd *
          ∏ i : Fin lam, (P.parts i)!) := by
  have hpos :
      0 < (lam - P.numPosParts)! * P.posMultiplicityFactorialProd *
        ∏ i : Fin lam, (P.parts i)! :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (posMultiplicityFactorialProd_pos P))
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (wordCount_mul_factorial P)

end WordCount

end OrderedWeakPartition

/-- The number of positive parts of `(orderedWeakPartitionEquivPartition lam c hlam).symm p`
equals `p.parts.card`. -/
@[simp]
theorem numPosParts_orderedWeakPartitionEquivPartition_symm (lam c : ℕ) (hlam : c ≤ lam)
    (p : Nat.Partition c) :
    ((orderedWeakPartitionEquivPartition lam c hlam).symm p).numPosParts = p.parts.card := by
  rw [OrderedWeakPartition.numPosParts_eq_card_filter,
    valMultiset_orderedWeakPartitionEquivPartition_symm, Multiset.filter_add]
  have hrep0 : (Multiset.replicate (lam - p.parts.card) 0).filter (0 < ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro y hy
    rw [(Multiset.mem_replicate.mp hy).2]
    exact Nat.lt_irrefl 0
  have hpos : p.parts.filter (0 < ·) = p.parts :=
    Multiset.filter_eq_self.mpr fun _ hx ↦ p.parts_pos hx
  rw [hrep0, add_zero, hpos]

/-! ### Word frequency vectors and realization counting -/

/-- The letter-frequency vector of a length-`c` word `w : Fin c → α`, mapping each letter
`a : α` to its number of occurrences in `w`. -/
def wordFreqVec {α : Type*} [DecidableEq α] {c : ℕ} (w : Fin c → α) (a : α) : ℕ :=
  #{i : Fin c | w i = a}

/-- Definitional unfolding of `wordFreqVec`. -/
theorem wordFreqVec_def {α : Type*} [DecidableEq α] {c : ℕ} (w : Fin c → α) (a : α) :
    wordFreqVec w a = #{i : Fin c | w i = a} := by
  rfl

/-- The letter frequencies of a length-`c` word sum to `c`. -/
@[simp]
theorem sum_wordFreqVec {α : Type*} [Fintype α] [DecidableEq α] {c : ℕ} (w : Fin c → α) :
    ∑ a : α, wordFreqVec w a = c := by
  have h :=
    Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin c))) (t := (Finset.univ : Finset α))
      (f := w) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans h.symm
  rfl

private lemma wordFreqVec_cons {β : Type*} [DecidableEq β] {c : ℕ}
    (a : β) (u : Fin c → β) (b : β) :
    wordFreqVec (Fin.cons a u) b = wordFreqVec u b + if a = b then 1 else 0 := by
  simp only [wordFreqVec_def, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, add_comm]

private lemma card_words_of_freq {β : Type*} [Fintype β] [DecidableEq β]
    (c : ℕ) (f : β → ℕ) (hf : ∑ b : β, f b = c) :
    #{w : Fin c → β | wordFreqVec w = f} = Nat.multinomial Finset.univ f := by
  induction c generalizing f with
  | zero =>
    have hf0 : f = 0 := by
      ext b
      have hle : f b ≤ 0 := hf ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
      exact Nat.le_zero.mp hle
    subst hf0
    have huniv : Finset.univ.filter (fun w : Fin 0 → β ↦ wordFreqVec w = 0) = Finset.univ := by
      ext w
      simp [wordFreqVec_def, funext_iff]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp [Nat.multinomial]
  | succ c ih =>
    let S : Finset (Fin (c + 1) → β) := Finset.univ.filter fun w ↦ wordFreqVec w = f
    have hsplit : S.card = ∑ a : β, #{w ∈ S | w 0 = a} :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have hprod_pos : 0 < ∏ b : β, (f b)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hprod_pos
    have hspec : (∏ b : β, (f b)!) * Nat.multinomial Finset.univ f = (c + 1)! := by
      simpa [hf] using Nat.multinomial_spec (Finset.univ : Finset β) f
    rw [hspec, hsplit, Finset.mul_sum]
    have hterm :
        ∀ a : β, (∏ b : β, (f b)!) * #{w ∈ S | w 0 = a} = f a * c ! := by
      intro a
      by_cases ha0 : f a = 0
      · have hempty : (S.filter fun w ↦ w 0 = a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw
          have hmem : (0 : Fin (c + 1)) ∈ Finset.univ.filter fun i ↦ w i = a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
          have hpos : 0 < wordFreqVec w a := Finset.card_pos.mpr ⟨0, hmem⟩
          rw [hw.1, ha0] at hpos
          exact Nat.lt_irrefl 0 hpos
        rw [hempty, Finset.card_empty, mul_zero, ha0, zero_mul]
      · have ha : 0 < f a := Nat.pos_of_ne_zero ha0
        let f' : β → ℕ := Function.update f a (f a - 1)
        let T : Finset (Fin c → β) := Finset.univ.filter fun u ↦ wordFreqVec u = f'
        have hf' : ∑ b : β, f' b = c := by
          have hsum_f := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
          have hsum_f' := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a)
          have herase :
              ∑ b ∈ Finset.univ.erase a, f' b = ∑ b ∈ Finset.univ.erase a, f b := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hb) _ f
          have hfa' : f' a = f a - 1 := Function.update_self _ _ _
          omega
        let emb : (Fin c → β) ↪ (Fin (c + 1) → β) :=
          ⟨Fin.cons (α := fun _ ↦ β) a,
            fun _ _ h ↦ Fin.cons_right_injective (α := fun _ ↦ β) a h⟩
        have himg : T.map emb = S.filter (fun w ↦ w 0 = a) := by
          ext w
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            emb, T, S]
          constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨?_, ?_⟩
            · ext b
              change wordFreqVec (Fin.cons a u) b = f b
              rw [wordFreqVec_cons, hu]
              by_cases hba : b = a
              · subst hba
                simp [f', Nat.sub_add_cancel ha]
              · simp [f', hba, Ne.symm hba]
            · exact Fin.cons_zero (α := fun _ ↦ β) a u
          · rintro ⟨hw, hw0⟩
            refine ⟨Fin.tail w, ?_, ?_⟩
            · ext b
              have hcons := congrFun hw b
              rw [← Fin.cons_self_tail w, hw0, wordFreqVec_cons] at hcons
              by_cases hba : b = a
              · subst hba
                simp only [ite_true] at hcons
                simp only [f', Function.update_self]
                omega
              · simp only [Ne.symm hba, ite_false, add_zero] at hcons
                simp [f', hba, hcons]
            · change Fin.cons a (Fin.tail w) = w
              rw [← hw0, Fin.cons_self_tail]
        have hcard_fib : #{w ∈ S | w 0 = a} = T.card := by
          rw [← himg, Finset.card_map]
        rw [hcard_fib, ih f' hf']
        have hprod_eq :
            ∏ b : β, (f b)! = f a * ∏ b : β, (f' b)! := by
          rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ (f b)!) (Finset.mem_univ a),
            ← Finset.mul_prod_erase Finset.univ (fun b ↦ (f' b)!) (Finset.mem_univ a)]
          have herase :
              ∏ b ∈ Finset.univ.erase a, (f b)! = ∏ b ∈ Finset.univ.erase a, (f' b)! := by
            refine Finset.prod_congr rfl fun b hb ↦ ?_
            dsimp only [f']
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
          have hfac : (f a)! = f a * (f' a)! := by
            have hfa' : f' a = f a - 1 := Function.update_self _ _ _
            rw [hfa', ← Nat.mul_factorial_pred ha.ne']
          rw [hfac, herase, mul_assoc]
        have hspec' : (∏ b : β, (f' b)!) * Nat.multinomial Finset.univ f' = c ! := by
          simpa [hf'] using Nat.multinomial_spec (Finset.univ : Finset β) f'
        rw [hprod_eq, mul_assoc, hspec']
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul, hf]
    exact (Nat.factorial_succ c).symm

private lemma card_vec_with_valMultiset_aux {α : Type*} [Fintype α] [DecidableEq α] {lam c : ℕ}
    (hlam : Fintype.card α = lam) (P : OrderedWeakPartition lam c) :
    #((Fintype.piFinset fun _ : α ↦ Finset.range (c + 1)).filter
        fun g : α → ℕ ↦ (Finset.univ : Finset α).val.map g = P.valMultiset) =
      Nat.choose lam P.numPosParts *
        Nat.multinomial P.posValuesFinset P.partMultiplicity := by
  let e : α ≃ Fin lam := Fintype.equivFinOfCardEq hlam
  let V := { v : ℕ // v ∈ P.valMultiset.toFinset }
  let mcount : V → ℕ := fun v ↦ P.valMultiset.count v.1
  have hmcount_sum : ∑ v : V, mcount v = lam := by
    have hsum_fin : ∑ v ∈ P.valMultiset.toFinset, P.valMultiset.count v = P.valMultiset.card :=
      Multiset.toFinset_sum_count_eq P.valMultiset
    rw [Finset.univ_eq_attach, Finset.sum_attach P.valMultiset.toFinset
      (fun v ↦ P.valMultiset.count v), hsum_fin, P.card_valMultiset]
  let LHS : Finset (α → ℕ) :=
    (Fintype.piFinset fun _ : α ↦ Finset.range (c + 1)).filter
      fun g : α → ℕ ↦ (Finset.univ : Finset α).val.map g = P.valMultiset
  let RHS : Finset (Fin lam → V) := Finset.univ.filter fun u ↦ wordFreqVec u = mcount
  have hmap_equiv :
      ∀ g : α → ℕ,
        (Finset.univ : Finset α).val.map g =
          (Finset.univ : Finset (Fin lam)).val.map (fun i ↦ g (e.symm i)) := by
    intro g
    have heq :
        (Finset.univ : Finset (Fin lam)).val.map e.symm = (Finset.univ : Finset α).val := by
      have hfin : (Finset.univ.map e.symm.toEmbedding : Finset α) = Finset.univ := by
        ext a
        simp
      have hv := congrArg Finset.val hfin
      simp only [Finset.map_val] at hv
      exact hv
    rw [← heq, Multiset.map_map]
    rfl
  have heq_card : LHS.card = RHS.card := by
    refine Finset.card_bij (fun g hg ↦ fun i ↦ ⟨g (e.symm i), ?_⟩) ?_ ?_ ?_
    · have hmem : g (e.symm i) ∈ P.valMultiset := by
        rw [← (Finset.mem_filter.mp hg).2, hmap_equiv g]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact Multiset.mem_toFinset.mpr hmem
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RHS]
      ext v
      have hcnt : ((Finset.univ : Finset (Fin lam)).val.map (fun i ↦ g (e.symm i))).count v.1 =
          P.valMultiset.count v.1 := by
        rw [← hmap_equiv g, (Finset.mem_filter.mp hg).2]
      dsimp only [mcount]
      rw [← hcnt, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      rw [wordFreqVec_def]
      have hflt :
          (Finset.univ.filter fun i : Fin lam ↦
              (⟨g (e.symm i), by
                have hmem : g (e.symm i) ∈ P.valMultiset := by
                  rw [← (Finset.mem_filter.mp hg).2, hmap_equiv g]
                  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
                exact Multiset.mem_toFinset.mpr hmem⟩ : V) = v) =
            Finset.univ.filter fun i : Fin lam ↦ v.1 = g (e.symm i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
      rw [hflt, ← Finset.filter_val]
      rfl
    · intro g₁ _ g₂ _ h
      ext a
      have h' := congrArg (fun u ↦ (u (e a)).1) h
      simpa using h'
    · intro u hu
      have hu_eq : wordFreqVec u = mcount := (Finset.mem_filter.mp hu).2
      let g : α → ℕ := fun a ↦ (u (e a)).1
      have hg_map : (Finset.univ : Finset α).val.map g = P.valMultiset := by
        rw [hmap_equiv g]
        have hcomp : (fun i : Fin lam ↦ g (e.symm i)) = fun i ↦ (u i).1 := by
          ext i; simp [g]
        rw [hcomp]
        ext v
        rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
        by_cases hv : v ∈ P.valMultiset.toFinset
        · have hveq := congrFun hu_eq ⟨v, hv⟩
          simp only [wordFreqVec_def, mcount] at hveq
          have hflt :
              (Finset.univ.filter fun i : Fin lam ↦ v = (u i).1) =
                Finset.univ.filter fun i : Fin lam ↦ u i = ⟨v, hv⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩
          have hc :
              (Multiset.filter ((fun x ↦ v = x) ∘ fun i ↦ (u i).1) Finset.univ.val).card =
                (Finset.univ.filter fun i : Fin lam ↦ v = (u i).1).card := by
            rw [← Finset.filter_val]
            rfl
          rw [hc, hflt, hveq]
        · have h0 : P.valMultiset.count v = 0 :=
            Multiset.count_eq_zero_of_notMem (fun hm ↦ hv (Multiset.mem_toFinset.mpr hm))
          rw [h0]
          have hc :
              (Multiset.filter ((fun x ↦ v = x) ∘ fun i ↦ (u i).1) Finset.univ.val).card =
                (Finset.univ.filter fun i : Fin lam ↦ v = (u i).1).card := by
            rw [← Finset.filter_val]
            rfl
          rw [hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hmem : v ∈ P.valMultiset.toFinset := by
            rw [(Finset.mem_filter.mp hi).2]
            exact (u i).2
          exact hv hmem
      have hg_mem : g ∈ LHS := by
        rw [Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
          hg_map⟩
        have ha_mem : g a ∈ P.valMultiset := by
          rw [← hg_map]
          exact Multiset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
        calc
          g a ≤ P.valMultiset.sum := Multiset.le_sum_of_mem ha_mem
          _ = c := P.sum_valMultiset
      exact ⟨g, hg_mem, by ext i; simp [g]⟩
  rw [heq_card, card_words_of_freq lam mcount hmcount_sum]
  have hmult_coe :
      Nat.multinomial Finset.univ mcount =
        Nat.multinomial P.valMultiset.toFinset P.partMultiplicity := by
    simp only [Nat.multinomial]
    have hsum_eq :
        ∑ v : V, mcount v = ∑ v ∈ P.valMultiset.toFinset, P.partMultiplicity v := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach P.valMultiset.toFinset (fun v ↦ P.valMultiset.count v)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact (P.partMultiplicity_eq_count v).symm
    have hprod_eq :
        ∏ v : V, (mcount v)! = ∏ v ∈ P.valMultiset.toFinset, (P.partMultiplicity v)! := by
      rw [Finset.univ_eq_attach,
        Finset.prod_attach P.valMultiset.toFinset (fun v ↦ (P.valMultiset.count v)!)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [P.partMultiplicity_eq_count v]
    rw [hsum_eq, hprod_eq]
  rw [hmult_coe]
  have hsub : P.valMultiset.toFinset ⊆ insert 0 P.posValuesFinset := by
    intro v hv
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hm : v ∈ P.valMultiset := Multiset.mem_toFinset.mp hv
      rw [OrderedWeakPartition.valMultiset_def, Multiset.mem_map] at hm
      obtain ⟨i, _, rfl⟩ := hm
      exact OrderedWeakPartition.mem_posValuesFinset_iff.mpr ⟨hvpos, i, rfl⟩
  have hsdiff :
      ∀ v ∈ insert 0 P.posValuesFinset \ P.valMultiset.toFinset, P.partMultiplicity v = 0 := by
    intro v hv
    obtain ⟨_, hvnot⟩ := Finset.mem_sdiff.mp hv
    rw [P.partMultiplicity_eq_count v]
    exact Multiset.count_eq_zero_of_notMem fun hm ↦ hvnot (Multiset.mem_toFinset.mpr hm)
  rw [Nat.multinomial_congr_of_sdiff hsub hsdiff fun _ _ ↦ rfl]
  exact (P.choose_mul_multinomial_posValues_eq_insert).symm

private lemma card_words_realizing_partition_aux {α : Type*} [Fintype α] [DecidableEq α]
    {lam c : ℕ} (hlam : Fintype.card α = lam) (P : OrderedWeakPartition lam c) :
    #{w : Fin c → α | (Finset.univ : Finset α).val.map (wordFreqVec w) = P.valMultiset} =
      P.wordCount := by
  let S : Finset (Fin c → α) :=
    Finset.univ.filter fun w ↦ (Finset.univ : Finset α).val.map (wordFreqVec w) = P.valMultiset
  let F : Finset (α → ℕ) :=
    (Fintype.piFinset fun _ : α ↦ Finset.range (c + 1)).filter
      fun g : α → ℕ ↦ (Finset.univ : Finset α).val.map g = P.valMultiset
  have hmaps : ∀ w ∈ S, wordFreqVec w ∈ F := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
      (Finset.mem_filter.mp hw).2⟩
    calc
      wordFreqVec w a ≤ ∑ b : α, wordFreqVec w b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      _ = c := sum_wordFreqVec w
  change S.card = P.wordCount
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib :
      ∀ g ∈ F, #{w ∈ S | wordFreqVec w = g} = Nat.multinomial Finset.univ P.parts := by
    intro g hg
    have hg_map : (Finset.univ : Finset α).val.map g = P.valMultiset := (Finset.mem_filter.mp hg).2
    have hsum_g : ∑ a : α, g a = c := by
      rw [Finset.sum_eq_multiset_sum, hg_map, P.sum_valMultiset]
    have hfilter_eq :
        (S.filter fun w ↦ wordFreqVec w = g) = Finset.univ.filter (wordFreqVec · = g) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, hg_map], h⟩⟩
    rw [hfilter_eq, card_words_of_freq c g hsum_g]
    have hprod_eq : ∏ a : α, (g a)! = ∏ i : Fin lam, (P.parts i)! := by
      have h1 : ∏ a : α, (g a)! = ((Finset.univ : Finset α).val.map (fun a ↦ (g a)!)).prod := by
        rw [Finset.prod_eq_multiset_prod]
      have h2 :
          ∏ i : Fin lam, (P.parts i)! =
            ((Finset.univ : Finset (Fin lam)).val.map (fun i ↦ (P.parts i)!)).prod := by
        rw [Finset.prod_eq_multiset_prod]
      have h3 :
          ((Finset.univ : Finset α).val.map (fun a ↦ (g a)!)) =
            P.valMultiset.map Nat.factorial := by
        rw [← hg_map, Multiset.map_map]; rfl
      have h4 :
          ((Finset.univ : Finset (Fin lam)).val.map (fun i ↦ (P.parts i)!)) =
            P.valMultiset.map Nat.factorial := by
        rw [OrderedWeakPartition.valMultiset_def, Multiset.map_map]; rfl
      rw [h1, h2, h3, h4]
    have hpos_prod : 0 < ∏ i : Fin lam, (P.parts i)! :=
      Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hpos_prod
    have hspec1 := Nat.multinomial_spec (Finset.univ : Finset α) g
    have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin lam)) P.parts
    rw [hsum_g, hprod_eq] at hspec1
    rw [P.sum_eq] at hspec2
    rw [hspec1, hspec2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    card_vec_with_valMultiset_aux hlam P, OrderedWeakPartition.wordCount_def]

/-- Exact count of length-`c` words over a finite alphabet `α` whose frequency profile realizes an
ordered weak partition `P : OrderedWeakPartition (Fintype.card α) c`. -/
theorem card_words_realizing_partition {α : Type*} [Fintype α] [DecidableEq α] {c : ℕ}
    (P : OrderedWeakPartition (Fintype.card α) c) :
    #{w : Fin c → α | (Finset.univ : Finset α).val.map (wordFreqVec w) = P.valMultiset} =
      P.wordCount :=
  card_words_realizing_partition_aux rfl P

/-- Corollary in terms of `sortVecToOrderedWeakPartition` along a fixed indexing equivalence
`e : α ≃ Fin (Fintype.card α)`. -/
theorem card_words_sortVec_eq_wordCount {α : Type*} [Fintype α] [DecidableEq α] {c : ℕ}
    (e : α ≃ Fin (Fintype.card α)) (P : OrderedWeakPartition (Fintype.card α) c) :
    #{w : Fin c → α |
        sortVecToOrderedWeakPartition (fun i ↦ wordFreqVec w (e.symm i))
          (by rw [Fintype.sum_equiv e.symm _ (wordFreqVec w) fun _ ↦ rfl, sum_wordFreqVec]) =
          P} = P.wordCount := by
  have hpred :
      ∀ w : Fin c → α,
        (sortVecToOrderedWeakPartition (fun i ↦ wordFreqVec w (e.symm i))
          (by rw [Fintype.sum_equiv e.symm _ (wordFreqVec w) fun _ ↦ rfl, sum_wordFreqVec]) =
            P) ↔
          (Finset.univ : Finset α).val.map (wordFreqVec w) = P.valMultiset := by
    intro w
    rw [sortVecToOrderedWeakPartition_eq_iff]
    have heq :
        (Finset.univ : Finset (Fin (Fintype.card α))).val.map (fun i ↦ wordFreqVec w (e.symm i)) =
          (Finset.univ : Finset α).val.map (wordFreqVec w) := by
      have hfin : (Finset.univ.map e.symm.toEmbedding : Finset α) = Finset.univ := by
        ext a; simp
      have hv := congrArg Finset.val hfin
      have hv' : (Finset.univ : Finset (Fin (Fintype.card α))).val.map e.symm =
          (Finset.univ : Finset α).val := by
        simp only [Finset.map_val] at hv
        exact hv
      rw [← hv', Multiset.map_map]
      rfl
    rw [heq]
  have hset :
      Finset.univ.filter (fun w : Fin c → α ↦
        sortVecToOrderedWeakPartition (fun i ↦ wordFreqVec w (e.symm i))
          (by rw [Fintype.sum_equiv e.symm _ (wordFreqVec w) fun _ ↦ rfl, sum_wordFreqVec]) =
            P) =
        Finset.univ.filter (fun w : Fin c → α ↦
          (Finset.univ : Finset α).val.map (wordFreqVec w) = P.valMultiset) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpred w
  rw [hset]
  exact card_words_realizing_partition P

/-- Partitioning all length-`c` words over `Fin lam` by their sorted frequency profile recovers
`∑ P : OrderedWeakPartition lam c, P.wordCount = lam ^ c`. -/
theorem sum_wordCount_eq_pow (lam c : ℕ) :
    ∑ P : OrderedWeakPartition lam c, P.wordCount = lam ^ c := by
  let proj : (Fin c → Fin lam) → OrderedWeakPartition lam c :=
    fun w ↦ sortVecToOrderedWeakPartition (wordFreqVec w) (sum_wordFreqVec w)
  have hcard :
      (Finset.univ : Finset (Fin c → Fin lam)).card =
        ∑ P : OrderedWeakPartition lam c, #{w : Fin c → Fin lam | proj w = P} :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hfilter :
      Finset.univ.filter (fun w : Fin c → Fin lam ↦ proj w = P) =
        Finset.univ.filter (fun w : Fin c → Fin lam ↦
          (Finset.univ : Finset (Fin lam)).val.map (wordFreqVec w) = P.valMultiset) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
    exact sortVecToOrderedWeakPartition_eq_iff (wordFreqVec w) (sum_wordFreqVec w) P
  rw [hfilter]
  exact (card_words_realizing_partition_aux (Fintype.card_fin lam) P).symm

end Combinatorics
