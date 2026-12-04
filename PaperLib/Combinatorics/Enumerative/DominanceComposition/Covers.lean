module

public import PaperLib.Combinatorics.Enumerative.DominanceComposition.Basic

/-!
# Covering Relations and Irreducibility Criteria in the Dominance Lattice

This module classifies covering relations in the dominance lattice `BoundedComposition n p`
($\mathbb{F}_n^p$) and characterizes meet- and join-irreducible elements via explicit cover counts:

1. **Upper and lower cover moves**: Moves `shiftAdjacentAt` ($\star$) and `mergeLastOne`
   ($\star\star$), together with their inverse lower-cover moves `unshiftAdjacentAt` and
   `splitLastOne`, and exact prefix-sum update identities.
2. **Exact covering classification**: `covBy_iff` proving that $x \lessdot z$ in
   `BoundedComposition n p` iff $z$ arises from $x$ by `shiftAdjacentAt` or `mergeLastOne`.
3. **Cover counts and irreducibility**: Explicit formulas `upperCoverCount` and
   `lowerCoverCount`, exact enumerations `card_covBy_right` and `card_covBy_left`, and the
   irreducibility criteria `infIrred_iff_upperCoverCount_eq_one` and
   `supIrred_iff_lowerCoverCount_eq_one`, together with decidable `InfIrred`/`SupIrred` instances
   and the `(5, 3)` lattice witness.

## Main declarations

- `Combinatorics.BoundedComposition.shiftAdjacentAt`,
  `Combinatorics.BoundedComposition.mergeLastOne`,
  `Combinatorics.BoundedComposition.unshiftAdjacentAt`,
  `Combinatorics.BoundedComposition.splitLastOne`: upper and lower cover moves in
  `BoundedComposition n p`.
- `Combinatorics.BoundedComposition.covBy_iff`: complete classification of covering relations.
- `Combinatorics.BoundedComposition.upperCoverCount`,
  `Combinatorics.BoundedComposition.lowerCoverCount`,
  `Combinatorics.BoundedComposition.card_covBy_right`,
  `Combinatorics.BoundedComposition.card_covBy_left`: exact upper and lower cover counts.
- `Combinatorics.BoundedComposition.infIrred_iff_upperCoverCount_eq_one`,
  `Combinatorics.BoundedComposition.supIrred_iff_lowerCoverCount_eq_one`,
  `Combinatorics.BoundedComposition.card_infIrred_boundedComposition_eq_card_supIrred`,
  `Combinatorics.BoundedComposition.boundedComposition_five_three_witness`: irreducibility
  characterizations, equinumerosity specialization, and `(5, 3)` witness.
-/

open scoped Finset

namespace Combinatorics

namespace BoundedComposition

@[expose] public section

private theorem lt_length_of_sizeUpTo_lt {n : ℕ} (c : Composition n) {i : ℕ}
    (hi : c.sizeUpTo i < n) : i < c.length := by
  by_contra h
  have := c.sizeUpTo_ofLength_le i (Nat.le_of_not_gt h)
  omega

private theorem sizeUpTo_strictMono_lt_length {n : ℕ} (c : Composition n) {i j : ℕ}
    (hij : i < j) (hil : i < c.length) : c.sizeUpTo i < c.sizeUpTo j :=
  lt_of_lt_of_le (c.sizeUpTo_strict_mono hil) (c.monotone_sizeUpTo hij)

private theorem sum_take_set_add (l : List ℕ) (i v k : ℕ) (hi : i < l.length) :
    ((l.set i v).take k).sum + (if i < k then l[i] else 0) =
      (l.take k).sum + (if i < k then v else 0) := by
  induction l generalizing i k with
  | nil => simp at hi
  | cons a t ih =>
    rcases i with _ | i <;> rcases k with _ | k
    · simp
    · simp only [List.set_cons_zero, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_zero, Nat.zero_lt_succ, ↓reduceIte]
      omega
    · simp
    · simp only [List.set_cons_succ, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ, Nat.succ_lt_succ_iff]
      have := ih i k (by simpa using hi)
      split_ifs at * <;> omega

private theorem getElem_le_sum_take (l : List ℕ) (j k : ℕ) (hj : j < k) (hl : j < l.length) :
    l[j] ≤ (l.take k).sum := by
  induction l generalizing j k with
  | nil => simp at hl
  | cons a t ih =>
    rcases k with _ | k
    · omega
    · rcases j with _ | j
      · simp
      · simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
        exact le_trans (ih j k (by omega) (by simpa using hl)) (Nat.le_add_left _ _)

private theorem sum_take_pred_add_last (l : List ℕ) (hlen : 0 < l.length) :
    (l.take (l.length - 1)).sum + l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) = l.sum := by
  have hm : l.length - 1 < l.length := Nat.sub_lt hlen Nat.zero_lt_one
  have hs := congrArg List.sum (l.take_append_drop (l.length - 1))
  have hdrop : l.drop (l.length - 1) = [l[l.length - 1]'hm] := by
    rw [List.drop_eq_getElem_cons hm, List.drop_of_length_le (by omega)]
  rw [hdrop, List.sum_append, List.sum_singleton] at hs
  exact hs

private theorem sum_take_shift_set (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length)
    (hb : 1 ≤ l[j + 1]) (k : ℕ) :
    (((l.set j (l[j] + 1)).set (j + 1) (l[j + 1] - 1)).take k).sum =
      if k = j + 1 then (l.take k).sum + 1 else (l.take k).sum := by
  have hl1_len : j + 1 < (l.set j (l[j] + 1)).length := by simpa using hj
  have hl1_eq : (l.set j (l[j] + 1))[j + 1]'hl1_len = l[j + 1] :=
    List.getElem_set_ne (by omega) hl1_len
  have h2 := sum_take_set_add (l.set j (l[j] + 1)) (j + 1) (l[j + 1] - 1) k hl1_len
  have h1 := sum_take_set_add l j (l[j] + 1) k (Nat.lt_of_succ_lt hj)
  rw [hl1_eq] at h2
  rcases lt_trichotomy k (j + 1) with hlt | rfl | hgt <;>
    split_ifs at h1 h2 ⊢ <;> omega

private theorem sum_take_unshift_set (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length)
    (ha : 1 ≤ l[j]'(Nat.lt_of_succ_lt hj)) (k : ℕ) :
    (((l.set j (l[j] - 1)).set (j + 1) (l[j + 1] + 1)).take k).sum =
      if k = j + 1 then (l.take k).sum - 1 else (l.take k).sum := by
  have hl1_len : j + 1 < (l.set j (l[j] - 1)).length := by simpa using hj
  have hl1_eq : (l.set j (l[j] - 1))[j + 1]'hl1_len = l[j + 1] :=
    List.getElem_set_ne (by omega) hl1_len
  have h2 := sum_take_set_add (l.set j (l[j] - 1)) (j + 1) (l[j + 1] + 1) k hl1_len
  have h1 := sum_take_set_add l j (l[j] - 1) k (Nat.lt_of_succ_lt hj)
  have hle : k = j + 1 → l[j] ≤ (l.take k).sum := fun hk ↦
    hk ▸ getElem_le_sum_take l j (j + 1) (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hj)
  rw [hl1_eq] at h2
  rcases lt_trichotomy k (j + 1) with hlt | rfl | hgt <;>
    split_ifs at h1 h2 ⊢ <;> omega

private theorem sum_take_merge_last (l : List ℕ) (hlen : 2 ≤ l.length)
    (h1 : l[l.length - 1] = 1) (k : ℕ) :
    (((l.take (l.length - 1)).set (l.length - 2) (l[l.length - 2] + 1)).take k).sum =
      if k = l.length - 1 then (l.take k).sum + 1 else (l.take k).sum := by
  have hm : (l.take (l.length - 1)).length = l.length - 1 := by simp
  have hi : l.length - 2 < (l.take (l.length - 1)).length := by omega
  have hl1_eq : (l.take (l.length - 1))[l.length - 2]'hi = l[l.length - 2] := List.getElem_take
  have h2 := sum_take_set_add (l.take (l.length - 1)) (l.length - 2) (l[l.length - 2] + 1) k hi
  rw [hl1_eq] at h2
  by_cases hkm : k ≤ l.length - 1
  · have htake : (l.take (l.length - 1)).take k = l.take k := by
      rw [List.take_take, Nat.min_eq_left hkm]
    rw [htake] at h2
    split_ifs at h2 ⊢ <;> omega
  · have htk1 : (l.take (l.length - 1)).take k = l.take (l.length - 1) :=
      List.take_of_length_le (by omega)
    have htk2 : l.take k = l := List.take_of_length_le (by omega)
    have hsum_all := sum_take_pred_add_last l (by omega)
    rw [htk1] at h2
    rw [htk2]
    split_ifs at h2 ⊢ <;> omega

private theorem sum_take_split_last (l : List ℕ) (hlen : 0 < l.length)
    (h1 : 1 ≤ l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) (k : ℕ) :
    ((l.take (l.length - 1) ++
        [l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1]).take k).sum =
      if k = l.length then (l.take k).sum - 1 else (l.take k).sum := by
  have hm : (l.take (l.length - 1)).length = l.length - 1 := by simp
  have hsum_all := sum_take_pred_add_last l hlen
  by_cases hkl : k ≤ l.length - 1
  · rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hkl]
    split_ifs <;> omega
  · by_cases hkeq : k = l.length
    · subst hkeq
      have hone : l.length - (l.length - 1) = 1 := by omega
      rw [List.take_append, hm, List.take_of_length_le (by rw [List.length_take]; omega),
        hone, List.take_succ_cons, List.take_zero, List.sum_append, List.sum_singleton,
        List.take_of_length_le le_rfl]
      simp only [↓reduceIte]
      omega
    · have htk_app : (l.take (l.length - 1) ++
          [l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1]).take k =
          l.take (l.length - 1) ++
            [l[l.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1] :=
        List.take_of_length_le (by simp [hm]; omega)
      have htk_l : l.take k = l := List.take_of_length_le (by omega)
      rw [htk_app, htk_l, List.sum_append, List.sum_cons, List.sum_singleton]
      split_ifs; omega

private theorem getElem_set_set {l : List ℕ} {j v1 v2 t : ℕ}
    (ht : t < ((l.set j v1).set (j + 1) v2).length) :
    ((l.set j v1).set (j + 1) v2)[t] =
      if t = j + 1 then v2 else if t = j then v1 else
        l[t]'(Nat.lt_of_lt_of_eq ht (by simp)) := by
  by_cases h1 : t = j + 1
  · subst h1; simp
  · rw [List.getElem_set_ne (Ne.symm h1)]
    by_cases h0 : t = j
    · subst h0; simp
    · simp [h1, h0, List.getElem_set_ne (Ne.symm h0)]

private theorem update_sub_add_cancel {α : Type*} [DecidableEq α] (f : α → ℕ) (idx : α)
    (hpos : 0 < f idx) :
    Function.update (Function.update f idx (f idx - 1)) idx
      ((Function.update f idx (f idx - 1)) idx + 1) = f := by
  ext k; by_cases hk : k = idx <;> simp [hk]; omega

private theorem update_add_sub_cancel {α : Type*} [DecidableEq α] (f : α → ℕ) (idx : α) :
    Function.update (Function.update f idx (f idx + 1)) idx
      ((Function.update f idx (f idx + 1)) idx - 1) = f := by
  ext k; by_cases hk : k = idx <;> simp [hk]

/-- Cover move of type ($\star$): increment part `j` and decrement part `j + 1` in `c`, when
`c[j] < p` and `1 < c[j + 1]`. -/
def shiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < c.toComposition.blocks[j + 1]'hj) : BoundedComposition n p :=
  ofList n p
    ((c.toComposition.blocks.set j (c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) + 1)).set
      (j + 1) (c.toComposition.blocks[j + 1]'hj - 1))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [getElem_set_set ht]
      split_ifs
      · omega
      · omega
      · exact c.toComposition.blocks_pos
          (List.getElem_mem (Nat.lt_of_lt_of_eq ht (by simp))))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [getElem_set_set ht]
      split_ifs
      · exact le_trans (Nat.sub_le _ _) (c.blocks_le (List.getElem_mem hj))
      · exact ha
      · exact c.blocks_le (List.getElem_mem (Nat.lt_of_lt_of_eq ht (by simp))))
    (by
      have hsum := sum_take_shift_set c.toComposition.blocks j hj hb.le
        c.toComposition.blocks.length
      have hne : c.toComposition.blocks.length ≠ j + 1 := by
        change c.toComposition.length ≠ j + 1; omega
      rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl,
        c.toComposition.blocks_sum] at hsum
      split_ifs at hsum
      · contradiction
      · exact hsum)

/-- Block list of `shiftAdjacentAt`. -/
@[simp, grind =]
theorem blocks_shiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < c.toComposition.blocks[j + 1]'hj) :
    (c.shiftAdjacentAt j hj ha hb).toComposition.blocks =
      (c.toComposition.blocks.set j
          (c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) + 1)).set (j + 1)
        (c.toComposition.blocks[j + 1]'hj - 1) :=
  rfl

/-- `shiftAdjacentAt` preserves composition length. -/
@[simp, grind =]
theorem length_shiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < c.toComposition.blocks[j + 1]'hj) :
    (c.shiftAdjacentAt j hj ha hb).toComposition.length = c.toComposition.length := by
  simp [Composition.length]

/-- `prefixSum` of `shiftAdjacentAt` equals
`Function.update c.prefixSum ⟨j + 1, _⟩ (c.prefixSum _ + 1)`. -/
theorem prefixSum_shiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < c.toComposition.blocks[j + 1]'hj) :
    (c.shiftAdjacentAt j hj ha hb).prefixSum =
      Function.update c.prefixSum ⟨j + 1, by have := c.toComposition.length_le; omega⟩
        (c.prefixSum ⟨j + 1, by have := c.toComposition.length_le; omega⟩ + 1) := by
  ext ⟨k, hk⟩
  by_cases hkj : k = j + 1
  · subst hkj
    have heq : (⟨j + 1, hk⟩ : Fin (n + 1)) =
        ⟨j + 1, by have := c.toComposition.length_le; omega⟩ := rfl
    rw [heq, Function.update_self]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_shiftAdjacentAt]
    rw [sum_take_shift_set c.toComposition.blocks j hj hb.le (j + 1)]
    simp
  · have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠
        ⟨j + 1, by have := c.toComposition.length_le; omega⟩ := fun h ↦
      hkj (Fin.mk.inj h)
    rw [Function.update_of_ne hne]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_shiftAdjacentAt]
    rw [sum_take_shift_set c.toComposition.blocks j hj hb.le k]
    split_ifs; rfl

/-- Cover move of type ($\star\star$): merge trailing `(i, 1)` into `i + 1` when `length ≥ 2` and
`i < p`. -/
def mergeLastOne {n p : ℕ} (c : BoundedComposition n p) (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    BoundedComposition n p :=
  ofList n p
    ((c.toComposition.blocks.take (c.toComposition.length - 1)).set
      (c.toComposition.length - 2)
      (c.toComposition.blocks[c.toComposition.length - 2]'(by
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) + 1))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      have ht0 : t < (c.toComposition.blocks.take (c.toComposition.length - 1)).length := by
        simpa using ht
      by_cases h0 : t = c.toComposition.length - 2
      · subst h0; rw [List.getElem_set_self]; omega
      · rw [List.getElem_set_ne (Ne.symm h0), List.getElem_take]
        exact c.toComposition.blocks_pos
          (List.getElem_mem (by rw [List.length_take] at ht0; omega)))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      have ht0 : t < (c.toComposition.blocks.take (c.toComposition.length - 1)).length := by
        simpa using ht
      by_cases h0 : t = c.toComposition.length - 2
      · subst h0; rw [List.getElem_set_self]; exact hlast_pred
      · rw [List.getElem_set_ne (Ne.symm h0), List.getElem_take]
        exact c.blocks_le (List.getElem_mem (by rw [List.length_take] at ht0; omega)))
    (by
      have hsum := sum_take_merge_last c.toComposition.blocks hlen hlast
        c.toComposition.blocks.length
      have hne : c.toComposition.blocks.length ≠ c.toComposition.blocks.length - 1 := by
        change c.toComposition.length ≠ c.toComposition.length - 1; omega
      rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl,
        c.toComposition.blocks_sum] at hsum
      split_ifs at hsum
      · contradiction
      · exact hsum)

/-- Block list of `mergeLastOne`. -/
@[simp, grind =]
theorem blocks_mergeLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    (c.mergeLastOne hlen hlast_pred hlast).toComposition.blocks =
      (c.toComposition.blocks.take (c.toComposition.length - 1)).set
        (c.toComposition.length - 2)
        (c.toComposition.blocks[c.toComposition.length - 2]'(by
          exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) + 1) :=
  rfl

/-- `mergeLastOne` decreases composition length by `1`. -/
@[simp, grind =]
theorem length_mergeLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    (c.mergeLastOne hlen hlast_pred hlast).toComposition.length = c.toComposition.length - 1 := by
  simp only [Composition.length, blocks_mergeLastOne, List.length_set, List.length_take]
  omega

private theorem last_mergeLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    (c.mergeLastOne hlen hlast_pred hlast).toComposition.blocks[
        (c.mergeLastOne hlen hlast_pred hlast).toComposition.length - 1]'(by
      rw [c.length_mergeLastOne hlen hlast_pred hlast]
      change _ < (c.mergeLastOne hlen hlast_pred hlast).toComposition.length
      rw [c.length_mergeLastOne hlen hlast_pred hlast]; omega) =
      c.toComposition.blocks[c.toComposition.length - 2]'(by
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) + 1 := by
  have hlc := c.length_mergeLastOne hlen hlast_pred hlast
  have hidx : (c.mergeLastOne hlen hlast_pred hlast).toComposition.length - 1 =
      c.toComposition.length - 2 := by omega
  have ht_len : c.toComposition.length - 2 < c.toComposition.blocks.length := by
    simp only [Composition.length] at hlen ⊢
    omega
  have ht_set : c.toComposition.length - 2 <
      ((c.toComposition.blocks.take (c.toComposition.length - 1)).set
        (c.toComposition.length - 2)
        (c.toComposition.blocks[c.toComposition.length - 2]'ht_len + 1)).length := by
    simp only [List.length_set, List.length_take, Composition.length] at hlen ⊢
    omega
  simp only [blocks_mergeLastOne]
  calc
    ((c.toComposition.blocks.take (c.toComposition.length - 1)).set
        (c.toComposition.length - 2) _)[
        (c.mergeLastOne hlen hlast_pred hlast).toComposition.length - 1]'_ =
      ((c.toComposition.blocks.take (c.toComposition.length - 1)).set
        (c.toComposition.length - 2) _)[c.toComposition.length - 2]'ht_set := by congr 1
    _ = c.toComposition.blocks[c.toComposition.length - 2]'ht_len + 1 :=
      List.getElem_set_self ht_set

/-- `prefixSum` of `mergeLastOne` equals
`Function.update c.prefixSum ⟨m - 1, _⟩ (c.prefixSum _ + 1)`. -/
theorem prefixSum_mergeLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    (c.mergeLastOne hlen hlast_pred hlast).prefixSum =
      Function.update c.prefixSum
        ⟨c.toComposition.length - 1, by have := c.toComposition.length_le; omega⟩
        (c.prefixSum ⟨c.toComposition.length - 1, by
          have := c.toComposition.length_le; omega⟩ + 1) := by
  ext ⟨k, hk⟩
  by_cases hkm : k = c.toComposition.length - 1
  · subst hkm
    have heq : (⟨c.toComposition.length - 1, hk⟩ : Fin (n + 1)) =
        ⟨c.toComposition.length - 1, by have := c.toComposition.length_le; omega⟩ := rfl
    rw [heq, Function.update_self]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_mergeLastOne]
    rw [sum_take_merge_last c.toComposition.blocks hlen hlast (c.toComposition.length - 1)]
    simp [Composition.length]
  · have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠
        ⟨c.toComposition.length - 1, by have := c.toComposition.length_le; omega⟩ := fun h ↦
      hkm (Fin.mk.inj h)
    rw [Function.update_of_ne hne]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_mergeLastOne]
    rw [sum_take_merge_last c.toComposition.blocks hlen hlast k]
    change k ≠ c.toComposition.blocks.length - 1 at hkm
    split_ifs with hcond
    · exact absurd hcond hkm
    · rfl

/-- Inverse lower-cover move of type ($\star$): decrement part `j` and increment part `j + 1` in
`c`, when `1 < c[j]` and `c[j + 1] < p`. -/
def unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) : BoundedComposition n p :=
  ofList n p
    ((c.toComposition.blocks.set j (c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) - 1)).set
      (j + 1) (c.toComposition.blocks[j + 1]'hj + 1))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [getElem_set_set ht]
      split_ifs
      · have := c.toComposition.blocks_pos (List.getElem_mem hj); omega
      · omega
      · exact c.toComposition.blocks_pos
          (List.getElem_mem (Nat.lt_of_lt_of_eq ht (by simp))))
    (fun b hmem ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
      rw [getElem_set_set ht]
      split_ifs
      · exact hb
      · exact le_trans (Nat.sub_le _ _)
          (c.blocks_le (List.getElem_mem (Nat.lt_of_succ_lt hj)))
      · exact c.blocks_le (List.getElem_mem (Nat.lt_of_lt_of_eq ht (by simp))))
    (by
      have hsum := sum_take_unshift_set c.toComposition.blocks j hj ha.le
        c.toComposition.blocks.length
      have hne : c.toComposition.blocks.length ≠ j + 1 := by
        change c.toComposition.length ≠ j + 1; omega
      rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl,
        c.toComposition.blocks_sum] at hsum
      split_ifs at hsum
      · contradiction
      · exact hsum)

/-- Block list of `unshiftAdjacentAt`. -/
@[simp, grind =]
theorem blocks_unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) :
    (c.unshiftAdjacentAt j hj ha hb).toComposition.blocks =
      (c.toComposition.blocks.set j
          (c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) - 1)).set (j + 1)
        (c.toComposition.blocks[j + 1]'hj + 1) :=
  rfl

/-- `unshiftAdjacentAt` preserves composition length. -/
@[simp, grind =]
theorem length_unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) :
    (c.unshiftAdjacentAt j hj ha hb).toComposition.length = c.toComposition.length := by
  simp [Composition.length]

/-- `prefixSum` of `unshiftAdjacentAt` equals
`Function.update c.prefixSum ⟨j + 1, _⟩ (c.prefixSum _ - 1)`. -/
theorem prefixSum_unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) :
    (c.unshiftAdjacentAt j hj ha hb).prefixSum =
      Function.update c.prefixSum ⟨j + 1, by have := c.toComposition.length_le; omega⟩
        (c.prefixSum ⟨j + 1, by have := c.toComposition.length_le; omega⟩ - 1) := by
  ext ⟨k, hk⟩
  by_cases hkj : k = j + 1
  · subst hkj
    have heq : (⟨j + 1, hk⟩ : Fin (n + 1)) =
        ⟨j + 1, by have := c.toComposition.length_le; omega⟩ := rfl
    rw [heq, Function.update_self]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_unshiftAdjacentAt]
    rw [sum_take_unshift_set c.toComposition.blocks j hj ha.le (j + 1)]
    simp
  · have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠
        ⟨j + 1, by have := c.toComposition.length_le; omega⟩ := fun h ↦
      hkj (Fin.mk.inj h)
    rw [Function.update_of_ne hne]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_unshiftAdjacentAt]
    rw [sum_take_unshift_set c.toComposition.blocks j hj ha.le k]
    split_ifs; rfl

/-- Inverse lower-cover move of type ($\star\star$): split the last part `a > 1` into
`(a - 1, 1)`. -/
def splitLastOne {n p : ℕ} (c : BoundedComposition n p) (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    BoundedComposition n p :=
  ofList n p
    (c.toComposition.blocks.take (c.toComposition.length - 1) ++
      [c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1])
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · exact c.toComposition.blocks_pos (List.mem_of_mem_take h1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> omega)
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · exact c.blocks_le (List.mem_of_mem_take h1)
      · have hlast_le :
            c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) ≤
              p :=
          c.blocks_le (List.getElem_mem (Nat.sub_lt hlen Nat.zero_lt_one))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> omega)
    (by
      have hsum := sum_take_pred_add_last c.toComposition.blocks hlen
      rw [c.toComposition.blocks_sum] at hsum
      have htake : c.toComposition.blocks.take (c.toComposition.length - 1) =
          c.toComposition.blocks.take (c.toComposition.blocks.length - 1) := rfl
      have hlast_eq :
          c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one) =
            c.toComposition.blocks[c.toComposition.blocks.length - 1]'(
              Nat.sub_lt hlen Nat.zero_lt_one) := rfl
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      change 1 <
          c.toComposition.blocks[c.toComposition.blocks.length - 1]'(
            Nat.sub_lt hlen Nat.zero_lt_one) at hlast
      rw [htake, hlast_eq]
      omega)

/-- Block list of `splitLastOne`. -/
@[simp, grind =]
theorem blocks_splitLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    (c.splitLastOne hlen hlast).toComposition.blocks =
      c.toComposition.blocks.take (c.toComposition.length - 1) ++
        [c.toComposition.blocks[c.toComposition.length - 1]'(
          Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1] :=
  rfl

/-- `splitLastOne` increases composition length by `1`. -/
@[simp, grind =]
theorem length_splitLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    (c.splitLastOne hlen hlast).toComposition.length = c.toComposition.length + 1 := by
  change (c.splitLastOne hlen hlast).toComposition.blocks.length =
    c.toComposition.blocks.length + 1
  simp only [blocks_splitLastOne, List.length_append, List.length_take, List.length_cons,
    List.length_nil]
  have hlen' : 0 < c.toComposition.blocks.length := hlen
  simp only [Composition.length]
  omega

/-- `prefixSum` of `splitLastOne` equals `Function.update c.prefixSum ⟨c.length, _⟩ (n - 1)`. -/
theorem prefixSum_splitLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    (c.splitLastOne hlen hlast).prefixSum =
      Function.update c.prefixSum
        ⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩
        (c.prefixSum ⟨c.toComposition.length,
          Nat.lt_succ_of_le c.toComposition.length_le⟩ - 1) := by
  ext ⟨k, hk⟩
  by_cases hkm : k = c.toComposition.length
  · subst hkm
    have heq : (⟨c.toComposition.length, hk⟩ : Fin (n + 1)) =
        ⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩ := rfl
    rw [heq, Function.update_self]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_splitLastOne]
    rw [sum_take_split_last c.toComposition.blocks hlen hlast.le c.toComposition.length]
    simp [Composition.length]
  · have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠
        ⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩ := fun h ↦
      hkm (Fin.mk.inj h)
    rw [Function.update_of_ne hne]
    simp only [prefixSum_apply, Composition.sizeUpTo, blocks_splitLastOne]
    rw [sum_take_split_last c.toComposition.blocks hlen hlast.le k]
    change k ≠ c.toComposition.blocks.length at hkm
    split_ifs with hcond
    · exact absurd hcond hkm
    · rfl

private theorem shiftAdjacentAt_unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p)
    (j : ℕ) (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) :
    let d := c.unshiftAdjacentAt j hj ha hb
    have hdj : j + 1 < d.toComposition.length := by
      simpa [d, length_unshiftAdjacentAt] using hj
    have hda : d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hdj) < p := by
      have hlen_c : j < c.toComposition.blocks.length := Nat.lt_of_succ_lt hj
      have ht : j < ((c.toComposition.blocks.set j (c.toComposition.blocks[j]'hlen_c - 1)).set
          (j + 1) (c.toComposition.blocks[j + 1]'hj + 1)).length := by
        simpa using hlen_c
      have hb' := getElem_set_set ht
      have heq : d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hdj) =
          c.toComposition.blocks[j]'hlen_c - 1 := by simp [d, hb']
      have := c.blocks_le (List.getElem_mem hlen_c)
      omega
    have hdb : 1 < d.toComposition.blocks[j + 1]'hdj := by
      have hlen_c : j < c.toComposition.blocks.length := Nat.lt_of_succ_lt hj
      have ht : j + 1 <
          ((c.toComposition.blocks.set j (c.toComposition.blocks[j]'hlen_c - 1)).set
            (j + 1) (c.toComposition.blocks[j + 1]'hj + 1)).length := by
        simpa using hj
      have hb' := getElem_set_set ht
      have heq : d.toComposition.blocks[j + 1]'hdj = c.toComposition.blocks[j + 1]'hj + 1 := by
        simp [d, hb']
      have := c.toComposition.blocks_pos (List.getElem_mem hj)
      omega
    d.shiftAdjacentAt j hdj hda hdb = c := by
  intro d hdj hda hdb
  refine prefixSum_injective ?_
  let idx : Fin (n + 1) := ⟨j + 1, by have := c.toComposition.length_le; omega⟩
  have hpos : 0 < c.prefixSum idx := by
    have h0 : c.prefixSum 0 < c.prefixSum idx :=
      sizeUpTo_strictMono_lt_length c.toComposition (Nat.zero_lt_succ j) (Nat.zero_lt_of_lt hj)
    omega
  rw [d.prefixSum_shiftAdjacentAt j hdj hda hdb, c.prefixSum_unshiftAdjacentAt j hj ha hb]
  exact update_sub_add_cancel c.prefixSum idx hpos

private theorem unshiftAdjacentAt_shiftAdjacentAt {n p : ℕ} (d : BoundedComposition n p)
    (j : ℕ) (hj : j + 1 < d.toComposition.length)
    (ha : d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < d.toComposition.blocks[j + 1]'hj) :
    let c := d.shiftAdjacentAt j hj ha hb
    have hcj : j + 1 < c.toComposition.length := by
      simpa [c, length_shiftAdjacentAt] using hj
    have hca : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hcj) := by
      have hlen_d : j < d.toComposition.blocks.length := Nat.lt_of_succ_lt hj
      have ht : j < ((d.toComposition.blocks.set j (d.toComposition.blocks[j]'hlen_d + 1)).set
          (j + 1) (d.toComposition.blocks[j + 1]'hj - 1)).length := by
        simpa using hlen_d
      have hb' := getElem_set_set ht
      have heq : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hcj) =
          d.toComposition.blocks[j]'hlen_d + 1 := by simp [c, hb']
      have := d.toComposition.blocks_pos (List.getElem_mem hlen_d)
      omega
    have hcb : c.toComposition.blocks[j + 1]'hcj < p := by
      have hlen_d : j < d.toComposition.blocks.length := Nat.lt_of_succ_lt hj
      have ht : j + 1 <
          ((d.toComposition.blocks.set j (d.toComposition.blocks[j]'hlen_d + 1)).set
            (j + 1) (d.toComposition.blocks[j + 1]'hj - 1)).length := by
        simpa using hj
      have hb' := getElem_set_set ht
      have heq : c.toComposition.blocks[j + 1]'hcj = d.toComposition.blocks[j + 1]'hj - 1 := by
        simp [c, hb']
      have := d.blocks_le (List.getElem_mem hj)
      omega
    c.unshiftAdjacentAt j hcj hca hcb = d := by
  intro c hcj hca hcb
  refine prefixSum_injective ?_
  rw [c.prefixSum_unshiftAdjacentAt j hcj hca hcb, d.prefixSum_shiftAdjacentAt j hj ha hb]
  exact update_add_sub_cancel d.prefixSum ⟨j + 1, by have := d.toComposition.length_le; omega⟩

private theorem mergeLastOne_splitLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    let d := c.splitLastOne hlen hlast
    have hd_len : 2 ≤ d.toComposition.length := by rw [length_splitLastOne]; omega
    have hd_pred : d.toComposition.blocks[d.toComposition.length - 2]'(by
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_two) < p := by
      have hlen_d : d.toComposition.length = c.toComposition.length + 1 :=
        c.length_splitLastOne hlen hlast
      have htake_len : (c.toComposition.blocks.take (c.toComposition.length - 1)).length =
          c.toComposition.length - 1 := by simp [Composition.length]
      have ht_lt : d.toComposition.length - 2 <
          (c.toComposition.blocks.take (c.toComposition.length - 1) ++
            [c.toComposition.blocks[c.toComposition.length - 1]'(
              Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1]).length := by
        rw [← c.blocks_splitLastOne hlen hlast]
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_two
      have heq : d.toComposition.blocks[d.toComposition.length - 2]'(
            Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_two) =
          (c.toComposition.blocks.take (c.toComposition.length - 1) ++
            [c.toComposition.blocks[c.toComposition.length - 1]'(
              Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1])[d.toComposition.length - 2]'ht_lt := by
        simp [d]
      rw [heq, List.getElem_append_right (by omega)]
      have hz : d.toComposition.length - 2 -
          (c.toComposition.blocks.take (c.toComposition.length - 1)).length = 0 := by omega
      simp only [hz, List.getElem_cons_zero]
      have hle : c.toComposition.blocks[c.toComposition.length - 1]'(
          Nat.sub_lt hlen Nat.zero_lt_one) ≤ p :=
        c.blocks_le (List.getElem_mem _)
      omega
    have hd_last : d.toComposition.blocks[d.toComposition.length - 1]'(by
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_one) = 1 := by
      have hlen_d : d.toComposition.length = c.toComposition.length + 1 :=
        c.length_splitLastOne hlen hlast
      have htake_len : (c.toComposition.blocks.take (c.toComposition.length - 1)).length =
          c.toComposition.length - 1 := by simp [Composition.length]
      have ht_lt : d.toComposition.length - 1 <
          (c.toComposition.blocks.take (c.toComposition.length - 1) ++
            [c.toComposition.blocks[c.toComposition.length - 1]'(
              Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1]).length := by
        rw [← c.blocks_splitLastOne hlen hlast]
        exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_one
      have heq : d.toComposition.blocks[d.toComposition.length - 1]'(
            Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hd_len) Nat.zero_lt_one) =
          (c.toComposition.blocks.take (c.toComposition.length - 1) ++
            [c.toComposition.blocks[c.toComposition.length - 1]'(
              Nat.sub_lt hlen Nat.zero_lt_one) - 1, 1])[d.toComposition.length - 1]'ht_lt := by
        simp [d]
      rw [heq, List.getElem_append_right (by omega)]
      have ho : d.toComposition.length - 1 -
          (c.toComposition.blocks.take (c.toComposition.length - 1)).length = 1 := by omega
      simp only [ho, List.getElem_cons_succ, List.getElem_cons_zero]
    d.mergeLastOne hd_len hd_pred hd_last = c := by
  intro d hd_len hd_pred hd_last
  refine prefixSum_injective ?_
  have hlen_d : d.toComposition.length - 1 = c.toComposition.length := by
    rw [length_splitLastOne]; omega
  let idx : Fin (n + 1) := ⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩
  have hidx_eq : (⟨d.toComposition.length - 1, by have := d.toComposition.length_le; omega⟩ :
      Fin (n + 1)) = idx := Fin.ext hlen_d
  have hpos : 0 < c.prefixSum idx := by
    have h0 : c.prefixSum 0 < c.prefixSum idx :=
      sizeUpTo_strictMono_lt_length c.toComposition hlen hlen
    omega
  rw [d.prefixSum_mergeLastOne hd_len hd_pred hd_last, hidx_eq,
    c.prefixSum_splitLastOne hlen hlast]
  exact update_sub_add_cancel c.prefixSum idx hpos

private theorem splitLastOne_mergeLastOne {n p : ℕ} (d : BoundedComposition n p)
    (hlen : 2 ≤ d.toComposition.length)
    (hlast_pred : d.toComposition.blocks[d.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : d.toComposition.blocks[d.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    let c := d.mergeLastOne hlen hlast_pred hlast
    have hclen : 0 < c.toComposition.length := by rw [length_mergeLastOne]; omega
    have hclast :
        1 < c.toComposition.blocks[c.toComposition.length - 1]'(
          Nat.sub_lt hclen Nat.zero_lt_one) := by
      rw [d.last_mergeLastOne hlen hlast_pred hlast]
      have hpos :
          0 < d.toComposition.blocks[d.toComposition.length - 2]'(
            Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) :=
        d.toComposition.blocks_pos (List.getElem_mem _)
      omega
    c.splitLastOne hclen hclast = d := by
  intro c hclen hclast
  refine prefixSum_injective ?_
  have hlc : c.toComposition.length = d.toComposition.length - 1 :=
    length_mergeLastOne d hlen hlast_pred hlast
  let idx : Fin (n + 1) := ⟨d.toComposition.length - 1, by have := d.toComposition.length_le; omega⟩
  have hidx_eq : (⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩ :
      Fin (n + 1)) = idx := Fin.ext hlc
  rw [c.prefixSum_splitLastOne hclen hclast, hidx_eq,
    d.prefixSum_mergeLastOne hlen hlast_pred hlast]
  exact update_add_sub_cancel d.prefixSum idx

private theorem covBy_of_prefixSum_update {n p : ℕ} {x z : BoundedComposition n p}
    (idx : Fin (n + 1))
    (hz : z.prefixSum = Function.update x.prefixSum idx (x.prefixSum idx + 1)) :
    x ⋖ z := by
  have hxz_le : x ≤ z := fun k ↦ by
    rw [hz]; by_cases hk : k = idx <;> simp [hk]
  have hxz_lt : x < z := lt_of_le_of_ne hxz_le fun heq ↦ by
    have hidx := congrArg (fun c : BoundedComposition n p ↦ c.prefixSum idx) heq
    rw [hz, Function.update_self] at hidx
    omega
  refine ⟨hxz_lt, fun w hxw hwz ↦ ?_⟩
  have hw_eq : w.prefixSum = x.prefixSum := by
    ext k
    by_cases hk : k = idx
    · subst k
      have h1 := hxw.le idx
      have h2 := hwz.le idx
      rw [hz, Function.update_self] at h2
      have hne : w.prefixSum idx ≠ x.prefixSum idx + 1 := by
        intro heq
        apply hwz.ne
        refine prefixSum_injective (funext fun k' ↦ ?_)
        rw [hz]
        by_cases hk' : k' = idx
        · subst k'; rw [Function.update_self]; exact heq
        · simp only [Function.update_of_ne hk']
          have hlo := hxw.le k'
          have hhi := hwz.le k'
          rw [hz, Function.update_of_ne hk'] at hhi
          exact le_antisymm hhi hlo
      omega
    · have h1 := hxw.le k
      have h2 := hwz.le k
      rw [hz, Function.update_of_ne hk] at h2
      omega
  exact hxw.ne (prefixSum_injective hw_eq).symm

private theorem covBy_of_prefixSum_update_sub {n p : ℕ} {a b : BoundedComposition n p}
    (idx : Fin (n + 1)) (hpos : 0 < b.prefixSum idx)
    (ha : a.prefixSum = Function.update b.prefixSum idx (b.prefixSum idx - 1)) :
    a ⋖ b :=
  covBy_of_prefixSum_update idx <| funext fun k ↦ by
    have hk := congrFun ha k
    by_cases h : k = idx
    · subst h; simp only [hk, Function.update_self]; omega
    · simp only [hk, Function.update_of_ne h]

/-- Any composition obtained via `shiftAdjacentAt` is an upper cover of `c`. -/
theorem covBy_shiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
    (hb : 1 < c.toComposition.blocks[j + 1]'hj) :
    c ⋖ c.shiftAdjacentAt j hj ha hb :=
  covBy_of_prefixSum_update ⟨j + 1, by have := c.toComposition.length_le; omega⟩
    (prefixSum_shiftAdjacentAt c j hj ha hb)

/-- Any composition obtained via `mergeLastOne` is an upper cover of `c`. -/
theorem covBy_mergeLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 2 ≤ c.toComposition.length)
    (hlast_pred : c.toComposition.blocks[c.toComposition.length - 2]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
    (hlast : c.toComposition.blocks[c.toComposition.length - 1]'(by
      exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1) :
    c ⋖ c.mergeLastOne hlen hlast_pred hlast :=
  covBy_of_prefixSum_update
    ⟨c.toComposition.length - 1, by have := c.toComposition.length_le; omega⟩
    (prefixSum_mergeLastOne c hlen hlast_pred hlast)

/-- Any composition obtained via `unshiftAdjacentAt` is a lower cover of `c`. -/
theorem covBy_unshiftAdjacentAt {n p : ℕ} (c : BoundedComposition n p) (j : ℕ)
    (hj : j + 1 < c.toComposition.length)
    (ha : 1 < c.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj))
    (hb : c.toComposition.blocks[j + 1]'hj < p) :
    c.unshiftAdjacentAt j hj ha hb ⋖ c := by
  let idx : Fin (n + 1) := ⟨j + 1, by have := c.toComposition.length_le; omega⟩
  have hpos : 0 < c.prefixSum idx := by
    have h0 : c.prefixSum 0 < c.prefixSum idx :=
      sizeUpTo_strictMono_lt_length c.toComposition (Nat.zero_lt_succ j) (Nat.zero_lt_of_lt hj)
    omega
  exact covBy_of_prefixSum_update_sub idx hpos (c.prefixSum_unshiftAdjacentAt j hj ha hb)

/-- Any composition obtained via `splitLastOne` is a lower cover of `c`. -/
theorem covBy_splitLastOne {n p : ℕ} (c : BoundedComposition n p)
    (hlen : 0 < c.toComposition.length)
    (hlast : 1 <
      c.toComposition.blocks[c.toComposition.length - 1]'(Nat.sub_lt hlen Nat.zero_lt_one)) :
    c.splitLastOne hlen hlast ⋖ c := by
  let idx : Fin (n + 1) := ⟨c.toComposition.length, Nat.lt_succ_of_le c.toComposition.length_le⟩
  have hpos : 0 < c.prefixSum idx := by
    have h0 : c.prefixSum 0 < c.prefixSum idx :=
      sizeUpTo_strictMono_lt_length c.toComposition hlen hlen
    omega
  exact covBy_of_prefixSum_update_sub idx hpos (c.prefixSum_splitLastOne hlen hlast)

private theorem sizeUpTo_sub_ge_diff {n : ℕ} (y : Composition n) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ y.length) : y.sizeUpTo a + (b - a) ≤ y.sizeUpTo b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hy : 1 ≤ y.blocks[b] := y.blocks_pos (List.getElem_mem hb)
      rw [y.sizeUpTo_succ hb]
      have := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)
      omega

private theorem sizeUpTo_add_one_le_of_lt_eq_one {n : ℕ} {x y : Composition n} {a k : ℕ}
    (hak : a ≤ k) (hk : k < x.length) (hxa : x.sizeUpTo a < y.sizeUpTo a)
    (hone : ∀ t (ht : t < x.length), a ≤ t → t < k → x.blocks[t] = 1) :
    x.sizeUpTo k + 1 ≤ y.sizeUpTo k := by
  have hx_eq : x.sizeUpTo k = x.sizeUpTo a + (k - a) := by
    clear hxa y
    induction k with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ k ih =>
      rcases eq_or_lt_of_le hak with rfl | hlt
      · simp
      · have hkt : k < x.length := Nat.lt_of_succ_lt hk
        rw [x.sizeUpTo_succ hkt, hone k hkt (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self k)]
        have := ih (Nat.le_of_lt_succ hlt) hkt
          fun t ht ha ht' ↦ hone t ht ha (lt_trans ht' (Nat.lt_succ_self k))
        omega
  by_cases hky : k ≤ y.length
  · have := sizeUpTo_sub_ge_diff y hak hky
    omega
  · rw [y.sizeUpTo_ofLength_le k (Nat.le_of_not_le hky)]
    have hxn := sizeUpTo_strictMono_lt_length x hk hk
    rw [x.sizeUpTo_length] at hxn
    omega

private theorem exists_move_between_of_lt {n p : ℕ} {x y : BoundedComposition n p}
    (hxy : x < y) :
    ∃ z : BoundedComposition n p, x ⋖ z ∧ z ≤ y ∧
      ((∃ (j : ℕ) (hj : j + 1 < x.toComposition.length)
          (ha : x.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
          (hb : 1 < x.toComposition.blocks[j + 1]'hj),
          z = x.shiftAdjacentAt j hj ha hb) ∨
       (∃ (hlen : 2 ≤ x.toComposition.length)
          (hp : x.toComposition.blocks[x.toComposition.length - 2]'(by
            exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
          (h1 : x.toComposition.blocks[x.toComposition.length - 1]'(by
            exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1),
          z = x.mergeLastOne hlen hp h1)) := by
  let S := Finset.univ.filter fun k : Fin (n + 1) ↦ x.prefixSum k < y.prefixSum k
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hyx : y ≤ x := fun k ↦ by
      by_contra hlt
      have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩
      simp [hne] at hk
    exact hxy.ne (le_antisymm hxy.le hyx)
  let k₀ := S.min' hS
  have hk₀_lt : x.prefixSum k₀ < y.prefixSum k₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hk₀_pos : 0 < (k₀ : ℕ) := by
    by_contra h0
    have hkeq : k₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    rw [hkeq, x.prefixSum_zero, y.prefixSum_zero] at hk₀_lt
    exact Nat.lt_irrefl 0 hk₀_lt
  obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
  have hj_eq' : (k₀ : ℕ) = j + 1 := hj_eq
  have hj_lt_n : j < n := by omega
  let kj : Fin (n + 1) := ⟨j, by omega⟩
  have hkj_lt : kj < k₀ := by change j < (k₀ : ℕ); omega
  have hkj_eq : x.prefixSum kj = y.prefixSum kj := by
    refine le_antisymm (hxy.le kj) ?_
    by_contra hlt
    exact (lt_of_le_of_lt (Fin.le_def.mp (Finset.min'_le S kj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩))) hkj_lt).false
  have hk₀_lt_n : x.prefixSum k₀ < n :=
    lt_of_lt_of_le hk₀_lt (le_trans (y.monotone_prefixSum (Fin.le_last k₀)) y.prefixSum_last.le)
  have hj1_lt_m : j + 1 < x.toComposition.length := by
    rw [← hj_eq']
    exact lt_length_of_sizeUpTo_lt x.toComposition (by simpa [prefixSum_apply] using hk₀_lt_n)
  have hj_lt_m : j < x.toComposition.length := Nat.lt_of_succ_lt hj1_lt_m
  have hkj_lt_n : y.prefixSum kj < n := by
    rw [← hkj_eq]
    have hlt_kj : x.prefixSum kj < n :=
      lt_of_le_of_lt (x.monotone_prefixSum hkj_lt.le) hk₀_lt_n
    exact lt_trans (x.prefixSum_strict_of_lt hkj_lt hlt_kj) hk₀_lt_n
  have hj_lt_ly : j < y.toComposition.length :=
    lt_length_of_sizeUpTo_lt y.toComposition (by simpa [prefixSum_apply] using hkj_lt_n)
  have hj_lt_p : x.toComposition.blocks[j]'hj_lt_m < p := by
    have h1 : x.prefixSum k₀ = x.prefixSum kj + x.toComposition.blocks[j]'hj_lt_m := by
      simp only [prefixSum_apply, kj, hj_eq']
      exact x.toComposition.sizeUpTo_succ hj_lt_m
    have h2 : y.prefixSum k₀ = y.prefixSum kj + y.toComposition.blocks[j]'hj_lt_ly := by
      simp only [prefixSum_apply, kj, hj_eq']
      exact y.toComposition.sizeUpTo_succ hj_lt_ly
    have hy_le : y.toComposition.blocks[j]'hj_lt_ly ≤ p := y.blocks_le (List.getElem_mem hj_lt_ly)
    omega
  have hp_gt_one : 1 < p := by
    have := x.toComposition.blocks_pos (List.getElem_mem hj_lt_m)
    omega
  have hle_update : ∀ (idx : Fin (n + 1)) (z : BoundedComposition n p),
      z.prefixSum = Function.update x.prefixSum idx (x.prefixSum idx + 1) →
      x.prefixSum idx + 1 ≤ y.prefixSum idx → z ≤ y := by
    intro idx z hz hidx k
    rw [hz]
    by_cases hk : k = idx
    · subst k; simpa using hidx
    · simp only [Function.update_of_ne hk]; exact hxy.le k
  by_cases hnext : 1 < x.toComposition.blocks[j + 1]'hj1_lt_m
  · refine ⟨x.shiftAdjacentAt j hj1_lt_m hj_lt_p hnext,
      x.covBy_shiftAdjacentAt j hj1_lt_m hj_lt_p hnext, ?_,
      Or.inl ⟨j, hj1_lt_m, hj_lt_p, hnext, rfl⟩⟩
    have hk₀_eq : (⟨j + 1, by have := x.toComposition.length_le; omega⟩ : Fin (n + 1)) = k₀ :=
      Fin.ext hj_eq'.symm
    exact hle_update k₀ _ (hk₀_eq ▸ x.prefixSum_shiftAdjacentAt j hj1_lt_m hj_lt_p hnext) (by omega)
  · by_cases hall : ∀ t (ht : t < x.toComposition.length), j + 1 ≤ t → x.toComposition.blocks[t] = 1
    · have hlen2 : 2 ≤ x.toComposition.length := by omega
      have hlast1 : x.toComposition.blocks[x.toComposition.length - 1]'(
          by change _ < x.toComposition.length; omega) = 1 :=
        hall (x.toComposition.length - 1) (by omega) (by omega)
      have hpred_lt : x.toComposition.blocks[x.toComposition.length - 2]'(by
          exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen2) Nat.zero_lt_two) < p := by
        by_cases hjm : j + 1 = x.toComposition.length - 1
        · have heqj : x.toComposition.length - 2 = j := by omega
          simpa [heqj] using hj_lt_p
        · have hlt2 : x.toComposition.length - 2 < x.toComposition.length := by omega
          rw [hall (x.toComposition.length - 2) hlt2 (by omega)]
          exact hp_gt_one
      let z := x.mergeLastOne hlen2 hpred_lt hlast1
      refine ⟨z, x.covBy_mergeLastOne hlen2 hpred_lt hlast1, ?_,
        Or.inr ⟨hlen2, hpred_lt, hlast1, rfl⟩⟩
      refine hle_update ⟨x.toComposition.length - 1, by have := x.toComposition.length_le; omega⟩
        z (x.prefixSum_mergeLastOne hlen2 hpred_lt hlast1) ?_
      simpa [prefixSum_apply, ← hj_eq'] using
        sizeUpTo_add_one_le_of_lt_eq_one (by omega)
          (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen2) Nat.zero_lt_one)
          (by simpa [prefixSum_apply, hj_eq'] using hk₀_lt) (fun t ht ha _ ↦ hall t ht ha)
    · push Not at hall
      let K := Finset.univ.filter fun t : Fin x.toComposition.length ↦
        j + 1 ≤ t.1 ∧ 1 < x.toComposition.blocks[t.1]
      have hK : K.Nonempty := by
        obtain ⟨t, ht, hjt, hgt⟩ := hall
        have htp := x.toComposition.blocks_pos (List.getElem_mem ht)
        have hgt' : 1 < x.toComposition.blocks[(⟨t, ht⟩ : Fin x.toComposition.length).1] := by
          change 1 < x.toComposition.blocks[t]'ht
          omega
        exact ⟨⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt, hgt'⟩⟩
      let kt := K.min' hK
      have hkt_mem := Finset.mem_filter.mp (K.min'_mem hK)
      have hkt_ge : j + 1 ≤ kt.1 := hkt_mem.2.1
      have hkt_lt_len : kt.1 < x.toComposition.length := kt.2
      have hkt_gt : j + 1 < kt.1 := by
        rcases eq_or_lt_of_le hkt_ge with heq | hlt
        · have hblock_eq : x.toComposition.blocks[kt.1]'kt.2 =
              x.toComposition.blocks[j + 1]'hj1_lt_m := by congr 1; exact heq.symm
          exact absurd (hblock_eq ▸ hkt_mem.2.2) hnext
        · exact hlt
      have hkt_pred_lt_len : kt.1 - 1 < x.toComposition.length := by omega
      have hkt_pred_one : x.toComposition.blocks[kt.1 - 1]'hkt_pred_lt_len = 1 := by
        by_contra hne1
        have hp' := x.toComposition.blocks_pos (List.getElem_mem hkt_pred_lt_len)
        let prev : Fin x.toComposition.length := ⟨kt.1 - 1, hkt_pred_lt_len⟩
        have hm' : prev ∈ K := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp only [prev]; omega
          · dsimp only [prev]; omega
        have : kt.1 ≤ kt.1 - 1 := Fin.le_def.mp (Finset.min'_le K prev hm')
        omega
      have hkt_pred_lt : x.toComposition.blocks[kt.1 - 1]'hkt_pred_lt_len < p :=
        hkt_pred_one.symm ▸ hp_gt_one
      have hkt_succ : kt.1 - 1 + 1 < x.toComposition.length := by omega
      have hkt_gt_succ : 1 < x.toComposition.blocks[kt.1 - 1 + 1]'hkt_succ := by
        have hblock_eq : x.toComposition.blocks[kt.1 - 1 + 1]'hkt_succ =
            x.toComposition.blocks[kt.1]'kt.2 := by congr 1; omega
        rw [hblock_eq]; exact hkt_mem.2.2
      let z := x.shiftAdjacentAt (kt.1 - 1) hkt_succ hkt_pred_lt hkt_gt_succ
      refine ⟨z, x.covBy_shiftAdjacentAt _ hkt_succ hkt_pred_lt hkt_gt_succ, ?_,
        Or.inl ⟨kt.1 - 1, hkt_succ, hkt_pred_lt, hkt_gt_succ, rfl⟩⟩
      let idx_k : Fin (n + 1) := ⟨kt.1, by have := x.toComposition.length_le; omega⟩
      have hidx_eq : (⟨kt.1 - 1 + 1, by have := x.toComposition.length_le; omega⟩ : Fin (n + 1)) =
          idx_k := Fin.ext (by dsimp only [idx_k]; omega)
      refine hle_update idx_k z
        (hidx_eq ▸ x.prefixSum_shiftAdjacentAt _ hkt_succ hkt_pred_lt hkt_gt_succ) ?_
      have hone_range : ∀ t (ht : t < x.toComposition.length), j + 1 ≤ t → t < kt.1 →
          x.toComposition.blocks[t] = 1 := by
        intro t ht hjt htk
        by_contra hne1
        have htp := x.toComposition.blocks_pos (List.getElem_mem ht)
        have hmem : (⟨t, ht⟩ : Fin x.toComposition.length) ∈ K := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt, ?_⟩
          simp only; omega
        exact absurd (Finset.min'_le K ⟨t, ht⟩ hmem) (Nat.not_le_of_gt htk)
      simpa [idx_k, prefixSum_apply, ← hj_eq'] using
        sizeUpTo_add_one_le_of_lt_eq_one hkt_gt.le hkt_lt_len
          (by simpa [prefixSum_apply, hj_eq'] using hk₀_lt) hone_range

/-- Exact classification of covering relations $x \lessdot z$ in `BoundedComposition n p`:
$x$ is covered by $z$ iff $z$ is obtained from $x$ by either `shiftAdjacentAt` ($\star$) or
`mergeLastOne` ($\star\star$). -/
theorem covBy_iff {n p : ℕ} {x z : BoundedComposition n p} :
    x ⋖ z ↔
      (∃ (j : ℕ) (hj : j + 1 < x.toComposition.length)
          (ha : x.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) < p)
          (hb : 1 < x.toComposition.blocks[j + 1]'hj), z = x.shiftAdjacentAt j hj ha hb) ∨
      (∃ (hlen : 2 ≤ x.toComposition.length)
          (hp : x.toComposition.blocks[x.toComposition.length - 2]'(by
            exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_two) < p)
          (h1 : x.toComposition.blocks[x.toComposition.length - 1]'(by
            exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen) Nat.zero_lt_one) = 1),
          z = x.mergeLastOne hlen hp h1) := by
  refine ⟨fun hxz ↦ ?_, ?_⟩
  · obtain ⟨w, hxw, hwz, hmove⟩ := exists_move_between_of_lt hxz.lt
    rcases hxz.eq_or_eq hxw.le hwz with rfl | rfl
    · exact absurd rfl hxw.ne
    · exact hmove
  · rintro (⟨j, hj, ha, hb, rfl⟩ | ⟨hlen, hp, h1, rfl⟩)
    · exact x.covBy_shiftAdjacentAt j hj ha hb
    · exact x.covBy_mergeLastOne hlen hp h1

end

@[expose] public section

/-- Number of upper covers of `c : BoundedComposition n p`: the number of adjacent pairs `(a, b)`
with `a < p` and `1 < b`, plus `1` if `c` has length at least `2` and ends with `(i, 1)` for some
`i < p`. -/
def upperCoverCount {n p : ℕ} (c : BoundedComposition n p) : ℕ :=
  #(Finset.univ.filter fun j : Fin (c.toComposition.length - 1) ↦
      c.toComposition.blocks[j.1]'(by
        have := j.2; simp only [Composition.length] at this ⊢; omega) < p ∧
      c.toComposition.blocks[j.1 + 1]'(by
        have := j.2; simp only [Composition.length] at this ⊢; omega) > 1) +
    if h : 2 ≤ c.toComposition.length then
      if c.toComposition.blocks[c.toComposition.length - 2]'(by
          simp only [Composition.length] at h ⊢; omega) < p ∧
          c.toComposition.blocks[c.toComposition.length - 1]'(by
          simp only [Composition.length] at h ⊢; omega) = 1
      then 1 else 0
    else 0

/-- Definitional unfolding of `BoundedComposition.upperCoverCount`. -/
lemma upperCoverCount_def {n p : ℕ} (c : BoundedComposition n p) :
    c.upperCoverCount =
      #(Finset.univ.filter fun j : Fin (c.toComposition.length - 1) ↦
          c.toComposition.blocks[j.1]'(by
            have := j.2; simp only [Composition.length] at this ⊢; omega) < p ∧
          1 < c.toComposition.blocks[j.1 + 1]'(by
            have := j.2; simp only [Composition.length] at this ⊢; omega)) +
        if h : 2 ≤ c.toComposition.length then
          if c.toComposition.blocks[c.toComposition.length - 2]'(by
              simp only [Composition.length] at h ⊢; omega) < p ∧
              c.toComposition.blocks[c.toComposition.length - 1]'(by
              simp only [Composition.length] at h ⊢; omega) = 1
          then 1 else 0
        else 0 :=
  rfl

/-- Number of lower covers of `c : BoundedComposition n p`: the number of adjacent pairs `(a, b)`
with `1 < a` and `b < p`, plus `1` if `c` is nonempty and its last part is `> 1` (for `n ≥ 1`, does
not end with `1`). -/
def lowerCoverCount {n p : ℕ} (c : BoundedComposition n p) : ℕ :=
  #(Finset.univ.filter fun j : Fin (c.toComposition.length - 1) ↦
      1 < c.toComposition.blocks[j.1]'(by
        have := j.2; simp only [Composition.length] at this ⊢; omega) ∧
      c.toComposition.blocks[j.1 + 1]'(by
        have := j.2; simp only [Composition.length] at this ⊢; omega) < p) +
    if h : 0 < c.toComposition.length then
      if 1 < c.toComposition.blocks[c.toComposition.length - 1]'(by
          simp only [Composition.length] at h ⊢; omega)
      then 1 else 0
    else 0

/-- Definitional unfolding of `BoundedComposition.lowerCoverCount`. -/
lemma lowerCoverCount_def {n p : ℕ} (c : BoundedComposition n p) :
    c.lowerCoverCount =
      #(Finset.univ.filter fun j : Fin (c.toComposition.length - 1) ↦
          1 < c.toComposition.blocks[j.1]'(by
            have := j.2; simp only [Composition.length] at this ⊢; omega) ∧
          c.toComposition.blocks[j.1 + 1]'(by
            have := j.2; simp only [Composition.length] at this ⊢; omega) < p) +
        if h : 0 < c.toComposition.length then
          if 1 < c.toComposition.blocks[c.toComposition.length - 1]'(by
              simp only [Composition.length] at h ⊢; omega)
          then 1 else 0
        else 0 :=
  rfl

/-- Decidability of strict dominance `<` on `BoundedComposition n p`. -/
instance instDecidableLT (n p : ℕ) :
    DecidableRel ((· < ·) : BoundedComposition n p → BoundedComposition n p → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- Decidability of the covering relation `⋖` on `BoundedComposition n p`. -/
instance instDecidableRelCovBy (n p : ℕ) :
    DecidableRel ((· ⋖ ·) : BoundedComposition n p → BoundedComposition n p → Prop) :=
  fun a b ↦ decidable_of_iff
    (a < b ∧ ∀ c : BoundedComposition n p, a < c → ¬ c < b)
    ⟨fun h ↦ ⟨h.1, fun _ hc hcb ↦ h.2 _ hc hcb⟩, fun h ↦ ⟨h.1, fun _ hc hcb ↦ h.2 hc hcb⟩⟩

end

public section

/-- Exact enumeration of upper covers of `c : BoundedComposition n p`. -/
theorem card_covBy_right {n p : ℕ} (c : BoundedComposition n p) :
    #{z : BoundedComposition n p | c ⋖ z} = c.upperCoverCount := by
  have hsplit : #{z : BoundedComposition n p | c ⋖ z} =
      #{z : BoundedComposition n p | c ⋖ z ∧ z.toComposition.length = c.toComposition.length} +
      #{z : BoundedComposition n p | c ⋖ z ∧ z.toComposition.length ≠ c.toComposition.length} := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c ⋖ ·))
      (fun z ↦ z.toComposition.length = c.toComposition.length)]
    simp only [Finset.filter_filter]
  rw [hsplit, upperCoverCount_def]
  congr 1
  · refine (Finset.card_bij
      (fun j hj ↦
        have hcond := (Finset.mem_filter.mp hj).2
        c.shiftAdjacentAt j.1 (by have := j.2; omega) hcond.1 hcond.2)
      (fun j hj ↦ by
        have hcond := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c.covBy_shiftAdjacentAt j.1 (by have := j.2; omega) hcond.1 hcond.2,
          c.length_shiftAdjacentAt j.1 (by have := j.2; omega) hcond.1 hcond.2⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hps := congrArg (fun z : BoundedComposition n p ↦
          z.prefixSum ⟨j₁.1 + 1, by have := j₁.2; have := c.toComposition.length_le; omega⟩) heq
        rw [c.prefixSum_shiftAdjacentAt j₁.1 _ h1.1 h1.2,
          c.prefixSum_shiftAdjacentAt j₂.1 _ h2.1 h2.2] at hps
        by_contra hne
        have hne' : (⟨j₁.1 + 1, by have := j₁.2; have := c.toComposition.length_le; omega⟩ :
            Fin (n + 1)) ≠
            ⟨j₂.1 + 1, by have := j₂.2; have := c.toComposition.length_le; omega⟩ := by
          intro h; apply hne; ext; exact Nat.succ.inj (Fin.mk.inj h)
        rw [Function.update_self, Function.update_of_ne hne'] at hps
        omega)
      (fun z hz ↦ by
        obtain ⟨hcov, hlen⟩ := (Finset.mem_filter.mp hz).2
        rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
        · refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩, rfl⟩
        · rw [c.length_mergeLastOne hlen' hp h1] at hlen; omega)).symm
  · split_ifs with hlen hcond
    · rw [Finset.card_eq_one]
      refine ⟨c.mergeLastOne hlen hcond.1 hcond.2, ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hcov, hne⟩ ↦ ?_, fun h ↦ h ▸ ⟨c.covBy_mergeLastOne hlen hcond.1 hcond.2,
        by rw [c.length_mergeLastOne]; omega⟩⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact absurd (c.length_shiftAdjacentAt j hj ha hb) hne
      · rfl
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z _ ⟨hcov, hne⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact hne (c.length_shiftAdjacentAt j hj ha hb)
      · exact hcond ⟨hp, h1⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z _ ⟨hcov, hne⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact hne (c.length_shiftAdjacentAt j hj ha hb)
      · exact hlen hlen'

/-- Exact enumeration of lower covers of `c : BoundedComposition n p`. -/
theorem card_covBy_left {n p : ℕ} (c : BoundedComposition n p) :
    #{d : BoundedComposition n p | d ⋖ c} = c.lowerCoverCount := by
  have hsplit : #{d : BoundedComposition n p | d ⋖ c} =
      #{d : BoundedComposition n p | d ⋖ c ∧ d.toComposition.length = c.toComposition.length} +
      #{d : BoundedComposition n p | d ⋖ c ∧ d.toComposition.length ≠ c.toComposition.length} := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ⋖ c))
      (fun d ↦ d.toComposition.length = c.toComposition.length)]
    simp only [Finset.filter_filter]
  rw [hsplit, lowerCoverCount_def]
  congr 1
  · refine (Finset.card_bij
      (fun j hj ↦
        have hc := (Finset.mem_filter.mp hj).2
        c.unshiftAdjacentAt j.1 (by have := j.2; omega) hc.1 hc.2)
      (fun j hj ↦ by
        have hc := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c.covBy_unshiftAdjacentAt j.1 (by have := j.2; omega) hc.1 hc.2,
          c.length_unshiftAdjacentAt j.1 (by have := j.2; omega) hc.1 hc.2⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hc₁ := (Finset.mem_filter.mp hj₁).2
        have hc₂ := (Finset.mem_filter.mp hj₂).2
        have hps := congrArg (fun d : BoundedComposition n p ↦
          d.prefixSum ⟨j₁.1 + 1, by have := j₁.2; have := c.toComposition.length_le; omega⟩) heq
        rw [c.prefixSum_unshiftAdjacentAt j₁.1 _ hc₁.1 hc₁.2,
          c.prefixSum_unshiftAdjacentAt j₂.1 _ hc₂.1 hc₂.2] at hps
        by_contra hne
        have hne' : (⟨j₁.1 + 1, by have := j₁.2; have := c.toComposition.length_le; omega⟩ :
            Fin (n + 1)) ≠
            ⟨j₂.1 + 1, by have := j₂.2; have := c.toComposition.length_le; omega⟩ := by
          intro h; apply hne; ext; exact Nat.succ.inj (Fin.mk.inj h)
        rw [Function.update_self, Function.update_of_ne hne'] at hps
        have hpos : 0 < c.prefixSum ⟨j₁.1 + 1, by
            have := j₁.2; have := c.toComposition.length_le; omega⟩ :=
          sizeUpTo_strictMono_lt_length c.toComposition (Nat.zero_lt_succ j₁.1)
            (by have := j₁.2; simp only [Composition.length] at *; omega)
        omega)
      (fun d hd ↦ by
        obtain ⟨hcov, hlen⟩ := (Finset.mem_filter.mp hd).2
        rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
        · have hjc : j + 1 < (d.shiftAdjacentAt j hj ha hb).toComposition.length := by simp [hj]
          have hjd : j < ((d.toComposition.blocks.set j
                (d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) + 1)).set
              (j + 1) (d.toComposition.blocks[j + 1]'hj - 1)).length := by
            simpa using Nat.lt_of_succ_lt hj
          have hc1 :
              1 < (d.shiftAdjacentAt j hj ha hb).toComposition.blocks[j]'(
                Nat.lt_of_succ_lt hjc) := by
            have hb' := getElem_set_set hjd
            have heq :
                (d.shiftAdjacentAt j hj ha hb).toComposition.blocks[j]'(
                  Nat.lt_of_succ_lt hjc) =
                  d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) + 1 := by
              simp [blocks_shiftAdjacentAt, hb']
            have := d.toComposition.blocks_pos (List.getElem_mem (Nat.lt_of_succ_lt hj))
            omega
          have hj1d : j + 1 < ((d.toComposition.blocks.set j
                (d.toComposition.blocks[j]'(Nat.lt_of_succ_lt hj) + 1)).set
              (j + 1) (d.toComposition.blocks[j + 1]'hj - 1)).length := by
            simpa using hj
          have hc2 : (d.shiftAdjacentAt j hj ha hb).toComposition.blocks[j + 1]'hjc < p := by
            have hb' := getElem_set_set hj1d
            have heq : (d.shiftAdjacentAt j hj ha hb).toComposition.blocks[j + 1]'hjc =
                d.toComposition.blocks[j + 1]'hj - 1 := by
              simp [blocks_shiftAdjacentAt, hb']
            have := d.blocks_le (List.getElem_mem hj)
            omega
          refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc2⟩, ?_⟩
          exact Eq.trans (ext_blocks rfl) (unshiftAdjacentAt_shiftAdjacentAt d j hj ha hb)
        · rw [d.length_mergeLastOne hlen' hp h1] at hlen; omega)).symm
  · split_ifs with hlen hlast
    · rw [Finset.card_eq_one]
      refine ⟨c.splitLastOne hlen hlast, ?_⟩
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hcov, hne⟩ ↦ ?_, fun h ↦ h ▸ ⟨c.covBy_splitLastOne hlen hlast,
        by rw [c.length_splitLastOne]; omega⟩⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact absurd (d.length_shiftAdjacentAt j hj ha hb).symm hne
      · exact Eq.trans (splitLastOne_mergeLastOne d hlen' hp h1).symm (ext_blocks rfl)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro d _ ⟨hcov, hne⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact hne (d.length_shiftAdjacentAt j hj ha hb).symm
      · have hlast_eq := d.last_mergeLastOne hlen' hp h1
        have hpos :
            0 < d.toComposition.blocks[d.toComposition.length - 2]'(
              Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hlen') Nat.zero_lt_two) :=
          d.toComposition.blocks_pos (List.getElem_mem _)
        omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro d _ ⟨hcov, hne⟩
      rcases covBy_iff.mp hcov with ⟨j, hj, ha, hb, rfl⟩ | ⟨hlen', hp, h1, rfl⟩
      · exact hne (d.length_shiftAdjacentAt j hj ha hb).symm
      · rw [d.length_mergeLastOne hlen' hp h1] at hlen; omega

/-- Meet-irreducibility in `BoundedComposition n p` is equivalent to having
`upperCoverCount = 1`. -/
theorem infIrred_iff_upperCoverCount_eq_one {n p : ℕ} (c : BoundedComposition n p) :
    InfIrred c ↔ c.upperCoverCount = 1 := by
  rw [infIrred_iff_existsUnique_covBy, ← c.card_covBy_right, Finset.card_eq_one]
  refine ⟨fun ⟨z, hz, huniq⟩ ↦ ⟨z, ?_⟩, fun ⟨z, hset⟩ ↦ ⟨z, ?_, fun y hy ↦ ?_⟩⟩
  · ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hz⟩
  · have hm : z ∈ Finset.univ.filter (c ⋖ ·) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hm).2
  · have hm : y ∈ Finset.univ.filter (c ⋖ ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [hset, Finset.mem_singleton] at hm
    exact hm

/-- Join-irreducibility in `BoundedComposition n p` is equivalent to having
`lowerCoverCount = 1`. -/
theorem supIrred_iff_lowerCoverCount_eq_one {n p : ℕ} (c : BoundedComposition n p) :
    SupIrred c ↔ c.lowerCoverCount = 1 := by
  rw [← existsUnique_covBy_iff_supIrred, ← c.card_covBy_left, Finset.card_eq_one]
  refine ⟨fun ⟨d, hd, huniq⟩ ↦ ⟨d, ?_⟩, fun ⟨d, hset⟩ ↦ ⟨d, ?_, fun y hy ↦ ?_⟩⟩
  · ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hd⟩
  · have hm : d ∈ Finset.univ.filter (· ⋖ c) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hm).2
  · have hm : y ∈ Finset.univ.filter (· ⋖ c) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [hset, Finset.mem_singleton] at hm
    exact hm

end

@[expose] public section

/-- Decidable meet-irreducibility on `BoundedComposition n p` via `upperCoverCount`. -/
instance instDecidablePredInfIrred (n p : ℕ) :
    DecidablePred (InfIrred : BoundedComposition n p → Prop) :=
  fun c ↦ decidable_of_iff' (c.upperCoverCount = 1) (infIrred_iff_upperCoverCount_eq_one c)

/-- Decidable join-irreducibility on `BoundedComposition n p` via `lowerCoverCount`. -/
instance instDecidablePredSupIrred (n p : ℕ) :
    DecidablePred (SupIrred : BoundedComposition n p → Prop) :=
  fun c ↦ decidable_of_iff' (c.lowerCoverCount = 1) (supIrred_iff_lowerCoverCount_eq_one c)

end

public section

/-- For any $n \in \mathbb{N}$ and $p \ge 1$ (`[NeZero p]`), `BoundedComposition n p` has the same
number of meet-irreducible and join-irreducible elements. -/
theorem card_infIrred_boundedComposition_eq_card_supIrred (n p : ℕ) [NeZero p] :
    #{x : BoundedComposition n p | InfIrred x} = #{y : BoundedComposition n p | SupIrred y} :=
  card_infIrred_eq_card_supIrred (BoundedComposition n p)

private def listUpperCoverCount (p : ℕ) (l : List ℕ) : ℕ :=
  #(Finset.univ.filter fun j : Fin (l.length - 1) ↦
      l[j.1]'(by omega) < p ∧ 1 < l[j.1 + 1]'(by omega)) +
    if h : 2 ≤ l.length then
      if l[l.length - 2]'(by omega) < p ∧ l[l.length - 1]'(by omega) = 1 then 1 else 0
    else 0

private lemma upperCoverCount_eq_list {n p : ℕ} (c : BoundedComposition n p) :
    c.upperCoverCount = listUpperCoverCount p c.toComposition.blocks :=
  rfl

private theorem blocks_eq_five_three_mem {l : List ℕ} (hpos : ∀ b ∈ l, 0 < b)
    (hle : ∀ b ∈ l, b ≤ 3) (hsum : l.sum = 5) :
    l = [3, 2] ∨ l = [2, 3] ∨ l = [3, 1, 1] ∨ l = [1, 3, 1] ∨ l = [1, 1, 3] ∨
      l = [2, 2, 1] ∨ l = [2, 1, 2] ∨ l = [1, 2, 2] ∨ l = [2, 1, 1, 1] ∨
      l = [1, 2, 1, 1] ∨ l = [1, 1, 2, 1] ∨ l = [1, 1, 1, 2] ∨ l = [1, 1, 1, 1, 1] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l'⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.sum_nil, List.sum_cons,
      forall_eq_or_imp, forall_eq, false_implies] at hpos hle hsum
  · omega
  · omega
  · have hcases : (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hcases : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
        (a = 1 ∧ b = 2 ∧ c = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · have hcases : (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    simp
  · omega

/-- Explicit $(5, 3)$ witness verifying $|\mathbb{F}_5^3| = 13 = F_5^3$ and
$|\mathcal{M}(\mathbb{F}_5^3)| = |\mathcal{J}(\mathbb{F}_5^3)| = 8$. -/
theorem boundedComposition_five_three_witness :
    Fintype.card (BoundedComposition 5 3) = 13 ∧
      #{x : BoundedComposition 5 3 | InfIrred x} = 8 ∧
      #{y : BoundedComposition 5 3 | SupIrred y} = 8 := by
  have hcard13 : Fintype.card (BoundedComposition 5 3) = 13 := by
    have h1 : Finset.Icc 1 (min 3 1) = {1} := by decide
    have h2 : Finset.Icc 1 (min 3 2) = {1, 2} := by decide
    have h3 : Finset.Icc 1 (min 3 3) = {1, 2, 3} := by decide
    have h4 : Finset.Icc 1 (min 3 4) = {1, 2, 3} := by decide
    have h5 : Finset.Icc 1 (min 3 5) = {1, 2, 3} := by decide
    have hf0 : generalizedFib 3 0 = 1 := generalizedFib_zero 3
    have hf1 : generalizedFib 3 1 = 1 := by
      rw [generalizedFib_succ, h1, Finset.sum_singleton]
      exact hf0
    have hf2 : generalizedFib 3 2 = 2 := by
      rw [generalizedFib_succ, h2, Finset.sum_pair (by decide)]
      change generalizedFib 3 1 + generalizedFib 3 0 = 2
      rw [hf1, hf0]
    have hf3 : generalizedFib 3 3 = 4 := by
      rw [generalizedFib_succ, h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change generalizedFib 3 2 + (generalizedFib 3 1 + generalizedFib 3 0) = 4
      rw [hf2, hf1, hf0]
    have hf4 : generalizedFib 3 4 = 7 := by
      rw [generalizedFib_succ, h4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change generalizedFib 3 3 + (generalizedFib 3 2 + generalizedFib 3 1) = 7
      rw [hf3, hf2, hf1]
    have hf5 : generalizedFib 3 5 = 13 := by
      rw [generalizedFib_succ, h5, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change generalizedFib 3 4 + (generalizedFib 3 3 + generalizedFib 3 2) = 13
      rw [hf4, hf3, hf2]
    rw [card_boundedComposition, hf5]
  let miLists : List (List ℕ) :=
    [[2, 3], [3, 1, 1], [1, 3, 1], [2, 1, 2],
      [2, 1, 1, 1], [1, 1, 3], [1, 1, 1, 2], [1, 1, 1, 1, 1]]
  have hmi8 : #{x : BoundedComposition 5 3 | InfIrred x} = 8 := by
    have hmi_card : miLists.toFinset.card = 8 := by decide
    rw [← hmi_card, ← Finset.card_image_of_injective _ (fun _ _ h ↦ ext_blocks h)]
    congr 1; ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      miLists, List.mem_cons, List.not_mem_nil, or_false, infIrred_iff_upperCoverCount_eq_one,
      upperCoverCount_eq_list]
    refine ⟨?_, fun hl ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hm := blocks_eq_five_three_mem (fun _ hb ↦ x.toComposition.blocks_pos hb)
        (fun _ hb ↦ x.blocks_le hb) x.toComposition.blocks_sum
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hx ⊢ <;>
        first | decide | exact absurd hx (by decide)
    · rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨ofList 5 3 _ (by decide) (by decide) (by decide), by decide, rfl⟩
  have hji8 : #{y : BoundedComposition 5 3 | SupIrred y} = 8 := by
    rw [← card_infIrred_boundedComposition_eq_card_supIrred 5 3, hmi8]
  exact ⟨hcard13, hmi8, hji8⟩

end

end BoundedComposition

end Combinatorics
