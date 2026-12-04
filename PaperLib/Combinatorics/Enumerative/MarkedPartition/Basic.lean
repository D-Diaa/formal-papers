module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Marked Integer Partitions and Rectangular-Pair Bijections

Foundational infrastructure for marked integer partitions on Mathlib's canonical
`Nat.Partition n`. A marked partition of `n` consists of a partition `partition : Nat.Partition n`
together with an index `index : Fin partition.parts.card` selecting one part in the weakly
decreasingly sorted part list `partition.parts.sort (· ≥ ·)`.

Marking every part in turn realizes the total number of parts `totalParts F` in a family
`F : Finset (Nat.Partition n)` and the multiplicity sum `totalPartsOf a F` of a fixed part size
`a` as cardinalities of subsets of `MarkedPartition n`. For any restricted family `restricted n P`,
recording the marked part `a`, its occurrence index `b ≥ 1` among equal parts, and the remaining
partition `λ ⊢ n - a * b` establishes a canonical bijection with rectangular pairs `(a, b, λ)`.

## Main definitions

- `PaperLib.Nat.Partition.MarkedPartition`, `PaperLib.Nat.Partition.markedPartitionEquivSigma`,
  `PaperLib.Nat.Partition.instFintypeMarkedPartition`:
  marked partitions of `n`, their canonical sigma equivalence, and finiteness.
- `PaperLib.Nat.Partition.MarkedPartition.markedPart`,
  `PaperLib.Nat.Partition.MarkedPartition.nextPart`,
  `PaperLib.Nat.Partition.MarkedPartition.markedGap`,
  `PaperLib.Nat.Partition.MarkedPartition.eraseMarked`:
  the distinguished part, following part, adjacent gap, and deletion of the marked part.
- `PaperLib.Nat.Partition.totalParts`, `PaperLib.Nat.Partition.totalPartsOf`:
  total part count and part-size multiplicity sums over finite partition families.
- `PaperLib.Nat.Partition.instFintypeRectPair`,
  `PaperLib.Nat.Partition.markedRestrictedEquivRectPair`,
  `PaperLib.Nat.Partition.markedPartEqEquiv`:
  canonical rectangular-pair bijections for `restricted n P`.

## Main results

- `PaperLib.Nat.Partition.MarkedPartition.ext_val`,
  `PaperLib.Nat.Partition.MarkedPartition.ext_parts`,
  `PaperLib.Nat.Partition.card_markedPartition`:
  extensionality and total cardinality of marked partitions.
- `PaperLib.Nat.Partition.MarkedPartition.markedPart_pos`,
  `PaperLib.Nat.Partition.MarkedPartition.markedPart_mem_parts`,
  `PaperLib.Nat.Partition.MarkedPartition.markedPart_le`,
  `PaperLib.Nat.Partition.MarkedPartition.markedPart_le_of_lt`,
  `PaperLib.Nat.Partition.MarkedPartition.nextPart_le_markedPart`,
  `PaperLib.Nat.Partition.MarkedPartition.nextPart_eq_zero_iff`,
  `PaperLib.Nat.Partition.MarkedPartition.nextPart_pos_iff`,
  `PaperLib.Nat.Partition.MarkedPartition.nextPart_mem_parts`,
  `PaperLib.Nat.Partition.MarkedPartition.markedGap_add_nextPart`,
  `PaperLib.Nat.Partition.MarkedPartition.eraseMarked_parts`:
  order, membership, gap, and erasure properties of marked partitions.
- `PaperLib.Nat.Partition.card_markedPartition_filter_eq_totalParts`,
  `PaperLib.Nat.Partition.card_markedPartition_filter_markedPart_eq`,
  `PaperLib.Nat.Partition.totalParts_eq_sum_totalPartsOf`,
  `PaperLib.Nat.Partition.totalParts_restricted_eq_sum`,
  `PaperLib.Nat.Partition.totalPartsOf_restricted_eq_sum`:
  counting formulas via marked partitions and rectangular pairs.
- `PaperLib.Nat.Partition.card_markedPartition_four`,
  `PaperLib.Nat.Partition.totalParts_odds_four`,
  `PaperLib.Nat.Partition.totalParts_distincts_four`:
  small exact evaluations at `n = 4`.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- G. E. Andrews and K. Eriksson, *Integer Partitions*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9781139167239`.
- G. E. Andrews, *Integer Partitions with Even Parts Below Odd Parts and the Mock Theta Functions*,
  Ann. Comb. **22** (2018), 433–445, `doi:10.1007/s00026-018-0398-9`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
-/

public section

open Nat (Partition)
open Nat.Partition

namespace PaperLib.Nat.Partition

/-! ### Private Sorted-List and Counting Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem getElem_congr_list {l₁ l₂ : List ℕ} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  cases h; rfl

private theorem count_sort_parts_eq {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    (p.parts.sort (· ≥ ·)).count a = p.parts.count a := by
  have h := congrArg (Multiset.count a) (Multiset.sort_eq p.parts (· ≥ ·))
  simpa only [Multiset.coe_count] using h

private theorem count_list_eq_card_filter_fin {α : Type*} [DecidableEq α] (l : List α)
    (a : α) : (Finset.univ.filter fun i : Fin l.length ↦ l[i] = a).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (xs.length + 1), if (x :: xs)[i.1] = a then 1 else 0) = (x :: xs).count a
    rw [Fin.sum_univ_succ]
    change (if x = a then 1 else 0) +
      (∑ i : Fin xs.length, if xs[i] = a then 1 else 0) = (x :: xs).count a
    rw [← Finset.card_filter, ih, List.count_cons, Nat.add_comm]
    simp only [beq_iff_eq]

private theorem sort_ge_split_aux (a : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· ≥ ·) →
      l = l.filter (fun x ↦ decide (a < x)) ++ l.filter (fun x ↦ decide (x = a)) ++
        l.filter (fun x ↦ decide (x < a))
  | [], _ => rfl
  | x :: xs, h => by
    have hpair := List.pairwise_cons.mp h
    have hx := hpair.1
    have ih := sort_ge_split_aux a xs hpair.2
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · have h1 : xs.filter (fun y ↦ decide (a < y)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by have hyx := hx y hy; simp; omega
      have h2 : xs.filter (fun y ↦ decide (y = a)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by have hyx := hx y hy; simp; omega
      rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_pos (by simp; omega), h1, h2]
      simp only [List.nil_append]
      rw [h1, h2] at ih
      simpa using congrArg (x :: ·) ih
    · have h1 : xs.filter (fun y ↦ decide (x < y)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by have hyx := hx y hy; simp; omega
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simp),
        List.filter_cons_of_neg (by simp), h1]
      simp only [List.nil_append, List.cons_append]
      rw [h1] at ih
      simpa using congrArg (x :: ·) ih
    · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_neg (by simp; omega)]
      simpa [List.cons_append] using congrArg (x :: ·) ih

private theorem filter_eq_eq_replicate (l : List ℕ) (a : ℕ) :
    l.filter (fun x ↦ decide (x = a)) = List.replicate (l.count a) a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.filter_cons_of_pos, List.count_cons_self, List.replicate_succ, ih]
    · simp [List.filter_cons_of_neg, hxa, ih]

private theorem count_filter_gt_eq_zero (l : List ℕ) (a : ℕ) :
    (l.filter (fun x ↦ decide (a < x))).count a = 0 :=
  List.count_eq_zero.mpr fun h ↦
    Nat.lt_irrefl a (of_decide_eq_true (List.mem_filter.mp h).2)

private theorem length_filter_gt_sort {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    ((p.parts.sort (· ≥ ·)).filter (fun x ↦ decide (a < x))).length =
      (p.parts.filter (a < ·)).card := by
  have hcoe :
      (((p.parts.sort (· ≥ ·)).filter (fun x ↦ decide (a < x)) : List ℕ) : Multiset ℕ) =
        p.parts.filter (a < ·) := by
    rw [← Multiset.filter_coe, Multiset.sort_eq]
  simpa using congrArg Multiset.card hcoe

private theorem sort_forward_idx {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {i : ℕ}
    (hi : i < l.length) :
    let a := l[i]
    let k := (l.filter (fun x ↦ decide (a < x))).length
    k ≤ i ∧
      (l.take (i + 1)).count a = i - k + 1 ∧
      (l.take (i + 1)).count a ≤ l.count a := by
  intro a k
  have hsplit := sort_ge_split_aux a l hl
  have heq := filter_eq_eq_replicate l a
  set gt := l.filter (fun x ↦ decide (a < x))
  set lt := l.filter (fun x ↦ decide (x < a))
  have hsplit' : l = gt ++ List.replicate (l.count a) a ++ lt := by
    simpa [gt, lt, heq] using hsplit
  have hlen : l.length = k + l.count a + lt.length := by
    have h := congrArg List.length hsplit'
    simp only [List.length_append, List.length_replicate] at h
    change l.length = (k + l.count a) + lt.length at h
    exact h
  have hk_le : k ≤ i := by
    by_contra hlt
    have hik : i < k := Nat.lt_of_not_ge hlt
    have hl_i : l[i] = gt[i] := by
      have h1 := getElem_congr_list (hsplit'.trans (List.append_assoc _ _ _)) hi
        (by rw [← List.append_assoc, ← hsplit']; exact hi)
      exact h1.trans (List.getElem_append_left (by simpa [k] using hik))
    have hgt : a < gt[i] := by
      have hd : decide (a < gt[i]) = true := (List.mem_filter.mp (List.getElem_mem _)).2
      exact of_decide_eq_true hd
    omega
  have hi_lt_ge : i < k + l.count a := by
    by_contra hnot
    have hge : k + l.count a ≤ i := Nat.le_of_not_lt hnot
    have hlt_idx : i - (gt ++ List.replicate (l.count a) a).length < lt.length := by
      simp only [List.length_append, List.length_replicate]
      change i - (k + l.count a) < lt.length
      omega
    have hl_i : l[i] = lt[i - (gt ++ List.replicate (l.count a) a).length]'hlt_idx := by
      have h1 := getElem_congr_list hsplit' hi (by rw [← hsplit']; exact hi)
      refine h1.trans (List.getElem_append_right ?_)
      simp only [List.length_append, List.length_replicate]; exact hge
    have hlt : lt[i - (gt ++ List.replicate (l.count a) a).length]'hlt_idx < a := by
      have hd := (List.mem_filter.mp (List.getElem_mem hlt_idx)).2
      dsimp [lt] at hd
      exact of_decide_eq_true hd
    omega
  have htake : l.take (i + 1) = gt ++ List.replicate (i - k + 1) a := by
    conv_lhs => rw [hsplit']
    have hle_take : i + 1 ≤ (gt ++ List.replicate (l.count a) a).length := by
      simp only [List.length_append, List.length_replicate]
      change i + 1 ≤ k + l.count a
      omega
    have hmin : min (i + 1 - gt.length) (l.count a) = i - k + 1 := by
      change min (i + 1 - k) (l.count a) = i - k + 1
      omega
    rw [List.take_append_of_le_length hle_take, List.take_append,
      List.take_of_length_le (hk_le.trans (Nat.le_succ i)), List.take_replicate, hmin]
  have hcnt : (l.take (i + 1)).count a = i - k + 1 := by
    rw [htake, List.count_append]
    dsimp [gt]
    rw [count_filter_gt_eq_zero l a, zero_add]
    simp
  exact ⟨hk_le, hcnt, by rw [hcnt]; omega⟩

private theorem sort_backward_idx {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {a b : ℕ}
    (hb1 : 1 ≤ b) (hbcnt : b ≤ l.count a) :
    let k := (l.filter (fun x ↦ decide (a < x))).length
    ∃ hlt : k + (b - 1) < l.length,
      l[k + (b - 1)]'hlt = a ∧
      (l.take (k + (b - 1) + 1)).count a = b := by
  intro k
  have hsplit := sort_ge_split_aux a l hl
  have heq := filter_eq_eq_replicate l a
  set gt := l.filter (fun x ↦ decide (a < x))
  set lt := l.filter (fun x ↦ decide (x < a))
  have hsplit' : l = gt ++ List.replicate (l.count a) a ++ lt := by
    simpa [gt, lt, heq] using hsplit
  have hlen : l.length = k + l.count a + lt.length := by
    have h := congrArg List.length hsplit'
    simp only [List.length_append, List.length_replicate] at h
    change l.length = (k + l.count a) + lt.length at h
    exact h
  have hklt : k + (b - 1) < l.length := by rw [hlen]; omega
  refine ⟨hklt, ?_, ?_⟩
  · have h1 := getElem_congr_list hsplit' hklt (by rw [← hsplit']; exact hklt)
    have hlt_app : k + (b - 1) < (gt ++ List.replicate (l.count a) a).length := by
      simp only [List.length_append, List.length_replicate]
      change k + (b - 1) < k + l.count a
      omega
    rw [h1, List.getElem_append_left hlt_app,
      List.getElem_append_right (by change k ≤ k + (b - 1); omega), List.getElem_replicate]
  · have htake : l.take (k + (b - 1) + 1) = gt ++ List.replicate b a := by
      conv_lhs => rw [hsplit']
      have hle_take : k + (b - 1) + 1 ≤ (gt ++ List.replicate (l.count a) a).length := by
        simp only [List.length_append, List.length_replicate]
        change k + (b - 1) + 1 ≤ k + l.count a
        omega
      have hmin : min (k + (b - 1) + 1 - gt.length) (l.count a) = b := by
        change min (k + (b - 1) + 1 - k) (l.count a) = b
        omega
      rw [List.take_append_of_le_length hle_take, List.take_append,
        List.take_of_length_le (by change k ≤ k + (b - 1) + 1; omega),
        List.take_replicate, hmin]
    rw [htake, List.count_append]
    dsimp [gt]
    rw [count_filter_gt_eq_zero l a, zero_add]
    simp

private theorem sigma_rect_ext {n : ℕ}
    {x y : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2.parts = y.2.2.parts) : x = y := by
  obtain ⟨a₁, b₁, l₁⟩ := x
  obtain ⟨a₂, b₂, l₂⟩ := y
  dsimp at h1 h2 h3
  subst h1 h2
  exact congrArg
    (fun p : Nat.Partition (n - a₁ * b₁) ↦
      (⟨a₁, b₁, p⟩ : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)))
    (Nat.Partition.ext h3)

private theorem sigma_rect_fixed_ext {n a₀ : ℕ}
    {x y : (b : ℕ) × Nat.Partition (n - a₀ * b)}
    (h1 : x.1 = y.1) (h2 : x.2.parts = y.2.parts) : x = y := by
  obtain ⟨b₁, l₁⟩ := x
  obtain ⟨b₂, l₂⟩ := y
  dsimp at h1 h2
  subst h1
  exact congrArg
    (fun p : Nat.Partition (n - a₀ * b₁) ↦ (⟨b₁, p⟩ : (b : ℕ) × Nat.Partition (n - a₀ * b)))
    (Nat.Partition.ext h2)

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩; exact sort_parts_four p
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem card_odds_three : (restricted 3 (¬ Even ·)).card = 2 := by
  have heq : restricted 3 (¬ Even ·) =
      {ofList 3 [3] (by decide) rfl, ofList 3 [1, 1, 1] (by decide) rfl} := by
    ext q
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      have hs := Multiset.pairwise_sort q.parts (· ≥ ·)
      have hp : ∀ x ∈ q.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ q.parts_pos (by simpa using hx)
      have hsum : (q.parts.sort (· ≥ ·)).sum = 3 := sum_sort_parts q
      have hq3 : q.parts.sort (· ≥ ·) = [3] ∨ q.parts.sort (· ≥ ·) = [2, 1] ∨
          q.parts.sort (· ≥ ·) = [1, 1, 1] := by
        generalize q.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
      rcases hq3 with h | h | h
      · left; exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
      · exfalso
        have hm : (2 : ℕ) ∈ q.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hq 2 hm (by decide)
      · right; exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
    · rintro (rfl | rfl)
      · intro z hz
        simp only [ofList, Multiset.mem_coe, List.mem_singleton] at hz
        subst hz; decide
      · intro z hz
        simp only [ofList, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> decide
  rw [heq, Finset.card_pair (by
    intro h; have := congrArg (fun x : Nat.Partition 3 ↦ x.parts.card) h; simp [ofList] at this)]

private theorem card_odds_two : (restricted 2 (¬ Even ·)).card = 1 := by
  have heq : restricted 2 (¬ Even ·) = {ofList 2 [1, 1] (by decide) rfl} := by
    ext q
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hq
      have hs := Multiset.pairwise_sort q.parts (· ≥ ·)
      have hp : ∀ x ∈ q.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ q.parts_pos (by simpa using hx)
      have hsum : (q.parts.sort (· ≥ ·)).sum = 2 := sum_sort_parts q
      have hq2 : q.parts.sort (· ≥ ·) = [2] ∨ q.parts.sort (· ≥ ·) = [1, 1] := by
        generalize q.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
      rcases hq2 with h | h
      · exfalso
        have hm : (2 : ℕ) ∈ q.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hq 2 hm (by decide)
      · exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
    · rintro rfl; simp [ofList]
  rw [heq, Finset.card_singleton]

/-! ### Marked Partitions -/

/-- A marked partition of `n` consists of an integer partition `partition : Nat.Partition n`
together with an index `index : Fin partition.parts.card` selecting one part in the weakly
decreasingly sorted part list `partition.parts.sort (· ≥ ·)`. -/
@[ext]
structure MarkedPartition (n : ℕ) where
  /-- The underlying integer partition of `n`. -/
  partition : Nat.Partition n
  /-- The zero-based index of the marked part in `partition.parts.sort (· ≥ ·)`. -/
  index : Fin partition.parts.card
deriving DecidableEq

/-- Extensionality for `MarkedPartition n` via equality of underlying partitions and index
values. -/
theorem MarkedPartition.ext_val {n : ℕ} {μ ν : MarkedPartition n}
    (hp : μ.partition = ν.partition) (hi : (μ.index : ℕ) = (ν.index : ℕ)) : μ = ν := by
  obtain ⟨p, i⟩ := μ
  obtain ⟨q, j⟩ := ν
  dsimp at hp hi
  subst hp
  exact congrArg (MarkedPartition.mk p) (Fin.ext hi)

/-- Extensionality for `MarkedPartition n` via equality of underlying part multisets and index
values. -/
theorem MarkedPartition.ext_parts {n : ℕ} {μ ν : MarkedPartition n}
    (hp : μ.partition.parts = ν.partition.parts) (hi : (μ.index : ℕ) = (ν.index : ℕ)) :
    μ = ν :=
  MarkedPartition.ext_val (Nat.Partition.ext hp) hi

/-- Canonical equivalence between `MarkedPartition n` and the sigma type
`(p : Nat.Partition n) × Fin p.parts.card`. -/
@[expose] def markedPartitionEquivSigma (n : ℕ) :
    MarkedPartition n ≃ (p : Nat.Partition n) × Fin p.parts.card where
  toFun μ := ⟨μ.partition, μ.index⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem markedPartitionEquivSigma_apply_fst {n : ℕ} (μ : MarkedPartition n) :
    (markedPartitionEquivSigma n μ).1 = μ.partition := rfl

@[simp]
theorem markedPartitionEquivSigma_apply_snd_val {n : ℕ} (μ : MarkedPartition n) :
    ((markedPartitionEquivSigma n μ).2 : ℕ) = μ.index := rfl

@[simp]
theorem markedPartitionEquivSigma_symm_apply_partition {n : ℕ}
    (x : (p : Nat.Partition n) × Fin p.parts.card) :
    ((markedPartitionEquivSigma n).symm x).partition = x.1 := rfl

@[simp]
theorem markedPartitionEquivSigma_symm_apply_index_val {n : ℕ}
    (x : (p : Nat.Partition n) × Fin p.parts.card) :
    (((markedPartitionEquivSigma n).symm x).index : ℕ) = x.2 := rfl

/-- Finiteness of `MarkedPartition n` via `markedPartitionEquivSigma`. -/
instance instFintypeMarkedPartition (n : ℕ) : Fintype (MarkedPartition n) :=
  Fintype.ofEquiv _ (markedPartitionEquivSigma n).symm

/-- The number of marked partitions of `n` equals the sum of part counts over all partitions of
`n`. -/
@[simp]
theorem card_markedPartition (n : ℕ) :
    Fintype.card (MarkedPartition n) = ∑ p : Nat.Partition n, p.parts.card := by
  rw [Fintype.card_congr (markedPartitionEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- There are no marked partitions of `0`. -/
theorem card_markedPartition_zero : Fintype.card (MarkedPartition 0) = 0 := by
  simp

/-- There is a unique marked partition of `1`. -/
theorem card_markedPartition_one : Fintype.card (MarkedPartition 1) = 1 := by
  simp

/-! ### Marked Part, Next Part, Adjacent Gap, and Deletion -/

namespace MarkedPartition

/-- The distinguished part selected by `μ.index` in `μ.partition.parts.sort (· ≥ ·)`. -/
@[expose] def markedPart {n : ℕ} (μ : MarkedPartition n) : ℕ :=
  (μ.partition.parts.sort (· ≥ ·))[μ.index.1]'(by
    rw [Multiset.length_sort]; exact μ.index.2)

/-- Definitional unfolding of `PaperLib.Nat.Partition.MarkedPartition.markedPart`. -/
theorem markedPart_def {n : ℕ} (μ : MarkedPartition n) :
    μ.markedPart =
      (μ.partition.parts.sort (· ≥ ·))[μ.index.1]'(by
        rw [Multiset.length_sort]; exact μ.index.2) := rfl

/-- The marked part belongs to the multiset of parts of `μ.partition`. -/
theorem markedPart_mem_parts {n : ℕ} (μ : MarkedPartition n) :
    μ.markedPart ∈ μ.partition.parts := by
  rw [markedPart_def, ← Multiset.mem_sort (· ≥ ·)]
  exact List.getElem_mem _

/-- Every marked part is positive. -/
theorem markedPart_pos {n : ℕ} (μ : MarkedPartition n) : 0 < μ.markedPart :=
  μ.partition.parts_pos μ.markedPart_mem_parts

/-- Every marked part of a partition of `n` is at most `n`. -/
theorem markedPart_le {n : ℕ} (μ : MarkedPartition n) : μ.markedPart ≤ n :=
  μ.partition.le_of_mem_parts μ.markedPart_mem_parts

/-- Any part occurring strictly before `μ.index` in `μ.partition.parts.sort (· ≥ ·)` is at least
`μ.markedPart`. -/
theorem markedPart_le_of_lt {n : ℕ} {μ : MarkedPartition n} {i : ℕ} (hi : i < μ.index.1) :
    μ.markedPart ≤
      (μ.partition.parts.sort (· ≥ ·))[i]'(by
        rw [Multiset.length_sort]; exact hi.trans μ.index.2) := by
  rw [markedPart_def]
  have hp := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.partition.parts (· ≥ ·))
  exact hp i μ.index.1 (by rw [Multiset.length_sort]; exact hi.trans μ.index.2)
    (by rw [Multiset.length_sort]; exact μ.index.2) hi

/-- Any part occurring strictly after `μ.index` in `μ.partition.parts.sort (· ≥ ·)` is at most
`μ.markedPart`. -/
theorem le_markedPart_of_lt {n : ℕ} {μ : MarkedPartition n} {i : ℕ}
    (hi_gt : μ.index.1 < i) (hi_len : i < μ.partition.parts.card) :
    (μ.partition.parts.sort (· ≥ ·))[i]'(by rw [Multiset.length_sort]; exact hi_len) ≤
      μ.markedPart := by
  rw [markedPart_def]
  have hp := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.partition.parts (· ≥ ·))
  exact hp μ.index.1 i (by rw [Multiset.length_sort]; exact μ.index.2)
    (by rw [Multiset.length_sort]; exact hi_len) hi_gt

/-- The part immediately following the marked part in `μ.partition.parts.sort (· ≥ ·)`, or `0` if
`μ.index` is the last index. -/
@[expose] def nextPart {n : ℕ} (μ : MarkedPartition n) : ℕ :=
  if h : μ.index.1 + 1 < μ.partition.parts.card then
    (μ.partition.parts.sort (· ≥ ·))[μ.index.1 + 1]'(by rw [Multiset.length_sort]; exact h)
  else
    0

/-- Definitional unfolding of `PaperLib.Nat.Partition.MarkedPartition.nextPart`. -/
theorem nextPart_def {n : ℕ} (μ : MarkedPartition n) :
    μ.nextPart =
      if h : μ.index.1 + 1 < μ.partition.parts.card then
        (μ.partition.parts.sort (· ≥ ·))[μ.index.1 + 1]'(by rw [Multiset.length_sort]; exact h)
      else
        0 := rfl

/-- The next part never exceeds the marked part. -/
theorem nextPart_le_markedPart {n : ℕ} (μ : MarkedPartition n) : μ.nextPart ≤ μ.markedPart := by
  rw [nextPart_def]
  split_ifs with h
  · exact le_markedPart_of_lt (Nat.lt_succ_self _) h
  · exact Nat.zero_le _

/-- When `μ.index` is not the last index, `μ.nextPart` belongs to `μ.partition.parts`. -/
theorem nextPart_mem_parts {n : ℕ} {μ : MarkedPartition n}
    (h : μ.index.1 + 1 < μ.partition.parts.card) :
    μ.nextPart ∈ μ.partition.parts := by
  rw [nextPart_def]
  split_ifs
  rw [← Multiset.mem_sort (· ≥ ·)]
  exact List.getElem_mem _

/-- `μ.nextPart` is positive if and only if `μ.index` is not the last index. -/
theorem nextPart_pos_iff {n : ℕ} {μ : MarkedPartition n} :
    0 < μ.nextPart ↔ μ.index.1 + 1 < μ.partition.parts.card := by
  constructor
  · intro hpos
    by_contra hnot
    have hzero : μ.nextPart = 0 := by rw [nextPart_def]; split_ifs; rfl
    omega
  · intro hlt
    exact μ.partition.parts_pos (nextPart_mem_parts hlt)

/-- `μ.nextPart = 0` if and only if `μ.index` is the last index. -/
theorem nextPart_eq_zero_iff {n : ℕ} {μ : MarkedPartition n} :
    μ.nextPart = 0 ↔ μ.index.1 + 1 = μ.partition.parts.card := by
  have hlt : μ.index.1 < μ.partition.parts.card := μ.index.2
  constructor
  · intro hz
    by_contra hne
    have hpos := μ.nextPart_pos_iff.mpr (by omega)
    omega
  · intro heq
    rw [nextPart_def]
    split_ifs with h
    · omega
    · rfl

/-- Whenever `μ.nextPart` is positive, it belongs to `μ.partition.parts`. -/
theorem nextPart_mem_parts_of_pos {n : ℕ} {μ : MarkedPartition n} (h : 0 < μ.nextPart) :
    μ.nextPart ∈ μ.partition.parts :=
  nextPart_mem_parts (nextPart_pos_iff.mp h)

/-- The non-negative gap `μ.markedPart - μ.nextPart` between the marked part and the next part.
-/
@[expose] def markedGap {n : ℕ} (μ : MarkedPartition n) : ℕ :=
  μ.markedPart - μ.nextPart

/-- Definitional unfolding of `PaperLib.Nat.Partition.MarkedPartition.markedGap`. -/
theorem markedGap_def {n : ℕ} (μ : MarkedPartition n) :
    μ.markedGap = μ.markedPart - μ.nextPart := rfl

@[simp]
theorem markedGap_add_nextPart {n : ℕ} (μ : MarkedPartition n) :
    μ.markedGap + μ.nextPart = μ.markedPart :=
  Nat.sub_add_cancel μ.nextPart_le_markedPart

theorem nextPart_add_markedGap {n : ℕ} (μ : MarkedPartition n) :
    μ.nextPart + μ.markedGap = μ.markedPart := by
  rw [Nat.add_comm, markedGap_add_nextPart]

/-- The partition of `n - μ.markedPart` obtained by erasing one occurrence of `μ.markedPart` from
`μ.partition`. -/
@[expose] def eraseMarked {n : ℕ} (μ : MarkedPartition n) : Nat.Partition (n - μ.markedPart) where
  parts := μ.partition.parts.erase μ.markedPart
  parts_pos hi := μ.partition.parts_pos (Multiset.erase_subset _ _ hi)
  parts_sum := by
    have hsum := congrArg Multiset.sum (Multiset.cons_erase μ.markedPart_mem_parts)
    rw [Multiset.sum_cons, μ.partition.parts_sum] at hsum
    omega

@[simp]
theorem eraseMarked_parts {n : ℕ} (μ : MarkedPartition n) :
    (eraseMarked μ).parts = μ.partition.parts.erase μ.markedPart := rfl

/-- Erasing the marked part preserves `restricted` membership. -/
theorem eraseMarked_mem_restricted {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {μ : MarkedPartition n} (hμ : μ.partition ∈ restricted n P) :
    eraseMarked μ ∈ restricted (n - μ.markedPart) P := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
  intro a ha
  rw [eraseMarked_parts] at ha
  exact hμ a (Multiset.erase_subset _ _ ha)

end MarkedPartition

/-! ### Total Part Counts and Part-Size Multiplicity Sums -/

/-- Total number of parts across all partitions in a finite family
`F : Finset (Nat.Partition n)`. -/
@[expose] def totalParts {n : ℕ} (F : Finset (Nat.Partition n)) : ℕ :=
  ∑ p ∈ F, p.parts.card

/-- Definitional unfolding of `PaperLib.Nat.Partition.totalParts`. -/
theorem totalParts_def {n : ℕ} (F : Finset (Nat.Partition n)) :
    totalParts F = ∑ p ∈ F, p.parts.card := rfl

@[simp, grind =]
theorem totalParts_empty (n : ℕ) : totalParts (∅ : Finset (Nat.Partition n)) = 0 := by
  simp [totalParts_def]

@[simp, grind =]
theorem totalParts_singleton {n : ℕ} (p : Nat.Partition n) : totalParts {p} = p.parts.card := by
  simp [totalParts_def]

@[simp]
theorem totalParts_zero_nat (F : Finset (Nat.Partition 0)) : totalParts F = 0 := by
  simp [totalParts_def]

/-- The number of marked partitions of `n` whose underlying partition lies in `F` equals
`totalParts F`. -/
theorem card_markedPartition_filter_eq_totalParts {n : ℕ} (F : Finset (Nat.Partition n)) :
    (Finset.univ.filter fun μ : MarkedPartition n ↦ μ.partition ∈ F).card = totalParts F := by
  let e : {μ : MarkedPartition n // μ.partition ∈ F} ≃
      (p : {p : Nat.Partition n // p ∈ F}) × Fin p.1.parts.card :=
    { toFun := fun ⟨μ, hμ⟩ ↦ ⟨⟨μ.partition, hμ⟩, μ.index⟩
      invFun := fun ⟨⟨p, hp⟩, i⟩ ↦ ⟨⟨p, i⟩, hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [totalParts_def]
  exact Finset.sum_coe_sort F (fun p ↦ p.parts.card)

/-- `totalParts` over `Finset.univ` equals `Fintype.card (MarkedPartition n)`. -/
theorem totalParts_univ (n : ℕ) :
    totalParts (Finset.univ : Finset (Nat.Partition n)) = Fintype.card (MarkedPartition n) := by
  rw [totalParts_def, card_markedPartition]

/-- The total number of occurrences of part size `a` across all partitions in
`F : Finset (Nat.Partition n)`. -/
@[expose] def totalPartsOf {n : ℕ} (a : ℕ) (F : Finset (Nat.Partition n)) : ℕ :=
  ∑ p ∈ F, p.parts.count a

/-- Definitional unfolding of `PaperLib.Nat.Partition.totalPartsOf`. -/
theorem totalPartsOf_def {n : ℕ} (a : ℕ) (F : Finset (Nat.Partition n)) :
    totalPartsOf a F = ∑ p ∈ F, p.parts.count a := rfl

@[simp, grind =]
theorem totalPartsOf_empty (n a : ℕ) : totalPartsOf a (∅ : Finset (Nat.Partition n)) = 0 := by
  simp [totalPartsOf_def]

@[simp, grind =]
theorem totalPartsOf_singleton {n : ℕ} (a : ℕ) (p : Nat.Partition n) :
    totalPartsOf a {p} = p.parts.count a := by
  simp [totalPartsOf_def]

@[simp]
theorem totalPartsOf_zero {n : ℕ} (F : Finset (Nat.Partition n)) : totalPartsOf 0 F = 0 := by
  simp [totalPartsOf_def]

/-- Part sizes outside `[1, n]` never occur in any partition of `n`. -/
theorem totalPartsOf_eq_zero_of_lt {n a : ℕ} (ha : n < a) (F : Finset (Nat.Partition n)) :
    totalPartsOf a F = 0 := by
  rw [totalPartsOf_def]
  refine Finset.sum_eq_zero fun p _ ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  have hle := p.le_of_mem_parts hmem
  omega

/-- Part sizes failing `P` never occur in `restricted n P`. -/
theorem totalPartsOf_restricted_eq_zero {n a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (ha : ¬ P a) : totalPartsOf a (restricted n P) = 0 := by
  rw [totalPartsOf_def]
  refine Finset.sum_eq_zero fun p hp ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ha (hp a hmem)

/-- `totalParts F` decomposes as the sum of `totalPartsOf a F` over `1 ≤ a ≤ n`. -/
theorem totalParts_eq_sum_totalPartsOf {n : ℕ} (F : Finset (Nat.Partition n)) :
    totalParts F = ∑ a ∈ Finset.Icc 1 n, totalPartsOf a F := by
  rw [totalParts_def]
  simp_rw [totalPartsOf_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun a ha ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp ha),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp ha)⟩
  rw [← Multiset.toFinset_sum_count_eq p.parts]
  exact Finset.sum_subset hsub fun a _ ha ↦
    Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)

/-- The number of marked partitions of `n` with underlying partition in `F` and `markedPart = a`
equals `totalPartsOf a F`. -/
theorem card_markedPartition_filter_markedPart_eq {n : ℕ} (a : ℕ)
    (F : Finset (Nat.Partition n)) :
    (Finset.univ.filter fun μ : MarkedPartition n ↦ μ.partition ∈ F ∧ μ.markedPart = a).card =
      totalPartsOf a F := by
  let e : {μ : MarkedPartition n // μ.partition ∈ F ∧ μ.markedPart = a} ≃
      (p : {p : Nat.Partition n // p ∈ F}) ×
        {i : Fin p.1.parts.card //
          (p.1.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2) = a} :=
    { toFun := fun ⟨μ, hF, ha⟩ ↦
        ⟨⟨μ.partition, hF⟩, ⟨μ.index, by simpa [MarkedPartition.markedPart_def] using ha⟩⟩
      invFun := fun ⟨⟨p, hp⟩, ⟨i, hi⟩⟩ ↦
        ⟨⟨p, i⟩, hp, by simpa [MarkedPartition.markedPart_def] using hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma, totalPartsOf_def,
    ← Finset.sum_coe_sort F (fun p ↦ p.parts.count a)]
  refine Finset.sum_congr rfl fun ⟨p, _⟩ _ ↦ ?_
  rw [Fintype.card_subtype]
  let eFin : Fin (p.parts.sort (· ≥ ·)).length ≃ Fin p.parts.card :=
    (Fin.castOrderIso (Multiset.length_sort (s := p.parts) (· ≥ ·))).toEquiv
  have hcard :
      (Finset.univ.filter fun i : Fin p.parts.card ↦
        (p.parts.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2) = a).card =
      (Finset.univ.filter fun i : Fin (p.parts.sort (· ≥ ·)).length ↦
        (p.parts.sort (· ≥ ·))[i] = a).card := by
    refine Finset.card_bij (fun i _ ↦ eFin.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ eFin.symm.injective h) (fun j hj ↦ ⟨eFin j, ?_, by simp⟩)
    · simpa [eFin] using hi
    · simpa [eFin] using hj
  rw [hcard, count_list_eq_card_filter_fin, count_sort_parts_eq]

/-! ### Rectangular-Pair Bijections for Restricted Partitions -/

/-- Finiteness for rectangular-pair subtypes of `(a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)`
satisfying `1 ≤ a`, `1 ≤ b`, `a * b ≤ n`, and any decidable predicate `R`. -/
scoped instance instFintypeRectPair {n : ℕ}
    (R : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) → Prop) [DecidablePred R] :
    Fintype {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ R x} :=
  let e : {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ R x} ≃
      {y : (a : Fin (n + 1)) × (b : Fin (n + 1)) × Nat.Partition (n - a.1 * b.1) //
        1 ≤ y.1.1 ∧ 1 ≤ y.2.1.1 ∧ y.1.1 * y.2.1.1 ≤ n ∧ R ⟨y.1.1, y.2.1.1, y.2.2⟩} :=
    { toFun := fun x ↦
        have ha : x.1.1 < n + 1 := Nat.lt_succ_of_le (calc
          x.1.1 = x.1.1 * 1 := (Nat.mul_one _).symm
          _ ≤ x.1.1 * x.1.2.1 := Nat.mul_le_mul_left _ x.2.2.1
          _ ≤ n := x.2.2.2.1)
        have hb : x.1.2.1 < n + 1 := Nat.lt_succ_of_le (calc
          x.1.2.1 = 1 * x.1.2.1 := (Nat.one_mul _).symm
          _ ≤ x.1.1 * x.1.2.1 := Nat.mul_le_mul_right _ x.2.1
          _ ≤ n := x.2.2.2.1)
        ⟨⟨⟨x.1.1, ha⟩, ⟨x.1.2.1, hb⟩, x.1.2.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1.1, y.1.2.1.1, y.1.2.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Fintype.ofEquiv _ e.symm

private theorem card_rectPairSubtype_eq_sum {n : ℕ}
    (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ P x.1 ∧
        x.2.2 ∈ restricted (n - x.1 * x.2.1) P} =
      ∑ a ∈ (Finset.Icc 1 n).filter P,
        ∑ b ∈ Finset.Icc 1 (n / a), (restricted (n - a * b) P).card := by
  let S : Finset ((a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b)) :=
    ((Finset.Icc 1 n).filter P).sigma fun a ↦
      (Finset.Icc 1 (n / a)).sigma fun b ↦ restricted (n - a * b) P
  let e : {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ P x.1 ∧
        x.2.2 ∈ restricted (n - x.1 * x.2.1) P} ≃ {x // x ∈ S} :=
    { toFun := fun ⟨⟨a, b, lam⟩, ha1, hb1, hab, hPa, hlam⟩ ↦
        ⟨⟨a, b, lam⟩, by
          have ha_le : a ≤ n := (Nat.le_mul_of_pos_right a hb1).trans hab
          have hb_le : b ≤ n / a := (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hab)
          simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨ha1, ha_le⟩, hPa⟩, ⟨hb1, hb_le⟩, hlam⟩⟩
      invFun := fun ⟨⟨a, b, lam⟩, hx⟩ ↦
        ⟨⟨a, b, lam⟩, by
          simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨⟨⟨ha1, _⟩, hPa⟩, ⟨hb1, hb_le⟩, hlam⟩ := hx
          have hab : a * b ≤ n := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le ha1).mp hb_le
          exact ⟨ha1, hb1, hab, hPa, hlam⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  simp only [S, Finset.card_sigma]

private theorem replicate_le_parts_of_marked {n : ℕ} (μ : MarkedPartition n) :
    let L := μ.partition.parts.sort (· ≥ ·)
    let b := (L.take (μ.index.1 + 1)).count μ.markedPart
    1 ≤ b ∧ Multiset.replicate b μ.markedPart ≤ μ.partition.parts := by
  intro L b
  have hl_sorted := Multiset.pairwise_sort μ.partition.parts (· ≥ ·)
  have hi : μ.index.1 < L.length := by rw [Multiset.length_sort]; exact μ.index.2
  have hfwd := sort_forward_idx hl_sorted hi
  have ha_eq : L[μ.index.1]'hi = μ.markedPart := rfl
  dsimp only [L] at hfwd
  rw [ha_eq] at hfwd
  have hb_eq : b = μ.index.1 - (L.filter (fun x ↦ decide (μ.markedPart < x))).length + 1 :=
    hfwd.2.1
  refine ⟨by rw [hb_eq]; omega, ?_⟩
  rw [Multiset.le_iff_count]
  intro x
  by_cases hxa : x = μ.markedPart
  · subst hxa
    rw [Multiset.count_replicate_self, ← count_sort_parts_eq μ.partition μ.markedPart]
    exact hfwd.2.2
  · simp [Multiset.count_replicate, Ne.symm hxa]

private theorem mul_marked_le_of_marked {n : ℕ} (μ : MarkedPartition n) :
    let L := μ.partition.parts.sort (· ≥ ·)
    let b := (L.take (μ.index.1 + 1)).count μ.markedPart
    μ.markedPart * b ≤ n := by
  intro L b
  have hle := (replicate_le_parts_of_marked μ).2
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.partition.parts_sum,
    Nat.mul_comm] at hsum
  dsimp only [L, b] at hsum ⊢
  omega

private def mkMarkedFromRect {n a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a * b ≤ n)
    (lam : Nat.Partition (n - a * b)) : MarkedPartition n :=
  let p : Nat.Partition n :=
    { parts := lam.parts + Multiset.replicate b a
      parts_pos := fun hz ↦ by
        rcases Multiset.mem_add.mp hz with hz | hz
        · exact lam.parts_pos hz
        · rw [(Multiset.mem_replicate.mp hz).2]; exact ha1
      parts_sum := by
        rw [Multiset.sum_add, lam.parts_sum, Multiset.sum_replicate, smul_eq_mul,
          Nat.mul_comm b a]
        exact Nat.sub_add_cancel hab }
  let L := p.parts.sort (· ≥ ·)
  have hp_sorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hbcnt : b ≤ L.count a := by
    rw [show L.count a = p.parts.count a from count_sort_parts_eq p a]
    change b ≤ (lam.parts + Multiset.replicate b a).count a
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hback := sort_backward_idx hp_sorted hb1 hbcnt
  have hk_eq : (L.filter (fun z ↦ decide (a < z))).length = (lam.parts.filter (a < ·)).card := by
    have hk1 := length_filter_gt_sort p a
    have hnil : (Multiset.replicate b a).filter (a < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ by rw [(Multiset.mem_replicate.mp hz).2]; omega
    have hfilt : p.parts.filter (a < ·) = lam.parts.filter (a < ·) := by
      change (lam.parts + Multiset.replicate b a).filter (a < ·) = lam.parts.filter (a < ·)
      rw [Multiset.filter_add, hnil, add_zero]
    exact hk1.trans (congrArg Multiset.card hfilt)
  ⟨p, ⟨(lam.parts.filter (a < ·)).card + (b - 1), by
    rw [← Multiset.length_sort (s := p.parts) (· ≥ ·), ← hk_eq]
    exact hback.1⟩⟩

private theorem mkMarkedFromRect_spec {n a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a * b ≤ n)
    (lam : Nat.Partition (n - a * b)) :
    let μ := mkMarkedFromRect ha1 hb1 hab lam
    μ.partition.parts = lam.parts + Multiset.replicate b a ∧
      μ.markedPart = a ∧
      ((μ.partition.parts.sort (· ≥ ·)).take (μ.index.1 + 1)).count a = b := by
  intro μ
  have hp_sorted : (μ.partition.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort μ.partition.parts (· ≥ ·)
  have hbcnt : b ≤ (μ.partition.parts.sort (· ≥ ·)).count a := by
    rw [count_sort_parts_eq μ.partition a]
    change b ≤ (lam.parts + Multiset.replicate b a).count a
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  have hk_eq : ((μ.partition.parts.sort (· ≥ ·)).filter (fun z ↦ decide (a < z))).length =
      (lam.parts.filter (a < ·)).card := by
    have hk1 := length_filter_gt_sort μ.partition a
    have hnil : (Multiset.replicate b a).filter (a < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ by rw [(Multiset.mem_replicate.mp hz).2]; omega
    have hfilt : μ.partition.parts.filter (a < ·) = lam.parts.filter (a < ·) := by
      change (lam.parts + Multiset.replicate b a).filter (a < ·) = lam.parts.filter (a < ·)
      rw [Multiset.filter_add, hnil, add_zero]
    exact hk1.trans (congrArg Multiset.card hfilt)
  obtain ⟨hklt, ha_idx, hcnt_idx⟩ := sort_backward_idx hp_sorted hb1 hbcnt
  have hidx_eq : μ.index.1 =
      ((μ.partition.parts.sort (· ≥ ·)).filter (fun z ↦ decide (a < z))).length + (b - 1) := by
    change (lam.parts.filter (a < ·)).card + (b - 1) = _
    rw [hk_eq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [MarkedPartition.markedPart_def]
    simp only [hidx_eq]
    exact ha_idx
  · simp only [hidx_eq]
    exact hcnt_idx

private theorem mkMarkedFromRect_left_inv {n : ℕ} (μ : MarkedPartition n) :
    let a := μ.markedPart
    let b := ((μ.partition.parts.sort (· ≥ ·)).take (μ.index.1 + 1)).count a
    let lam : Nat.Partition (n - a * b) :=
      { parts := μ.partition.parts - Multiset.replicate b a
        parts_pos := fun hi ↦
          μ.partition.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
        parts_sum := by
          have hle := (replicate_le_parts_of_marked μ).2
          have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.partition.parts_sum,
            Nat.mul_comm] at hsum
          change (μ.partition.parts - Multiset.replicate b a).sum = n - a * b
          dsimp only [a, b] at hsum ⊢
          omega }
    mkMarkedFromRect μ.markedPart_pos (replicate_le_parts_of_marked μ).1
      (mul_marked_le_of_marked μ) lam = μ := by
  intro a b lam
  have hl_sorted := Multiset.pairwise_sort μ.partition.parts (· ≥ ·)
  have hidx : μ.index.1 < (μ.partition.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]; exact μ.index.2
  have hfwd := sort_forward_idx hl_sorted hidx
  have hle : Multiset.replicate b a ≤ μ.partition.parts := (replicate_le_parts_of_marked μ).2
  have hp_eq : lam.parts + Multiset.replicate b a = μ.partition.parts :=
    Multiset.sub_add_cancel hle
  refine MarkedPartition.ext_parts hp_eq ?_
  change (lam.parts.filter (a < ·)).card + (b - 1) = μ.index.1
  have hnil : (Multiset.replicate b a).filter (a < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun z hz ↦ by rw [(Multiset.mem_replicate.mp hz).2]; omega
  have hfilt : (lam.parts.filter (a < ·)).card = (μ.partition.parts.filter (a < ·)).card := by
    have hsub_add := congrArg (Multiset.filter (a < ·)) hp_eq
    rw [Multiset.filter_add, hnil, add_zero] at hsub_add
    exact congrArg Multiset.card hsub_add
  rw [hfilt, ← length_filter_gt_sort μ.partition a]
  have ha_eq : (μ.partition.parts.sort (· ≥ ·))[μ.index.1]'hidx = a := rfl
  dsimp only at hfwd
  rw [ha_eq] at hfwd
  omega

/-- Canonical bijection between marked partitions of `n` with parts satisfying `P` and
rectangular pairs `(a, b, λ)` with `1 ≤ a`, `1 ≤ b`, `a * b ≤ n`, `P a`, and `λ` a partition
of `n - a * b` with parts satisfying `P`. -/
def markedRestrictedEquivRectPair (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    {μ : MarkedPartition n // μ.partition ∈ restricted n P} ≃
      {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
        1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ P x.1 ∧
          x.2.2 ∈ restricted (n - x.1 * x.2.1) P} where
  toFun μ :=
    let a := μ.1.markedPart
    let b := ((μ.1.partition.parts.sort (· ≥ ·)).take (μ.1.index.1 + 1)).count a
    have hb1 : 1 ≤ b := (replicate_le_parts_of_marked μ.1).1
    have hle : Multiset.replicate b a ≤ μ.1.partition.parts := (replicate_le_parts_of_marked μ.1).2
    have hab : a * b ≤ n := mul_marked_le_of_marked μ.1
    let lam : Nat.Partition (n - a * b) :=
      { parts := μ.1.partition.parts - Multiset.replicate b a
        parts_pos := fun hi ↦
          μ.1.partition.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
        parts_sum := by
          have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.1.partition.parts_sum,
            Nat.mul_comm] at hsum
          omega }
    have hP : ∀ z ∈ μ.1.partition.parts, P z := by simpa [restricted] using μ.2
    ⟨⟨a, b, lam⟩, μ.1.markedPart_pos, hb1, hab, hP a μ.1.markedPart_mem_parts, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z hz
      exact hP z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)⟩
  invFun x :=
    let μ := mkMarkedFromRect x.2.1 x.2.2.1 x.2.2.2.1 x.1.2.2
    have hlam : ∀ z ∈ x.1.2.2.parts, P z := by simpa [restricted] using x.2.2.2.2.2
    ⟨μ, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z hz
      change z ∈ x.1.2.2.parts + Multiset.replicate x.1.2.1 x.1.1 at hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact hlam z hz
      · rw [(Multiset.mem_replicate.mp hz).2]; exact x.2.2.2.2.1⟩
  left_inv μ := Subtype.ext (mkMarkedFromRect_left_inv μ.1)
  right_inv x := by
    obtain ⟨⟨a, b, lam⟩, ha1, hb1, hab, hPa, hlam⟩ := x
    obtain ⟨hparts, hpa, hpb⟩ := mkMarkedFromRect_spec ha1 hb1 hab lam
    set μ₀ := mkMarkedFromRect ha1 hb1 hab lam
    refine Subtype.ext (sigma_rect_ext hpa ?_ ?_)
    · dsimp; rw [hpa]; exact hpb
    · dsimp
      rw [hpa]
      have hcnt : ((μ₀.partition.parts.sort (· ≥ ·)).take (μ₀.index.1 + 1)).count a = b := hpb
      rw [hcnt, hparts, Multiset.add_sub_cancel_right]

@[simp]
theorem markedRestrictedEquivRectPair_apply_fst (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (μ : {μ : MarkedPartition n // μ.partition ∈ restricted n P}) :
    (markedRestrictedEquivRectPair n P μ).1.1 = μ.1.markedPart := by
  dsimp [markedRestrictedEquivRectPair]

@[simp]
theorem markedRestrictedEquivRectPair_apply_snd_fst (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (μ : {μ : MarkedPartition n // μ.partition ∈ restricted n P}) :
    (markedRestrictedEquivRectPair n P μ).1.2.1 =
      ((μ.1.partition.parts.sort (· ≥ ·)).take (μ.1.index.1 + 1)).count μ.1.markedPart := by
  dsimp [markedRestrictedEquivRectPair]

@[simp]
theorem markedRestrictedEquivRectPair_symm_apply_parts (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (x : {x : (a : ℕ) × (b : ℕ) × Nat.Partition (n - a * b) //
      1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.1 * x.2.1 ≤ n ∧ P x.1 ∧
        x.2.2 ∈ restricted (n - x.1 * x.2.1) P}) :
    ((markedRestrictedEquivRectPair n P).symm x).1.partition.parts =
      x.1.2.2.parts + Multiset.replicate x.1.2.1 x.1.1 := by
  rw [markedRestrictedEquivRectPair]
  rfl

/-- Total number of parts in `restricted n P` expressed as a double sum over part sizes
`a ∈ [1, n]` satisfying `P` and multiplicities `b ∈ [1, n / a]`. -/
theorem totalParts_restricted_eq_sum (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    totalParts (restricted n P) =
      ∑ a ∈ (Finset.Icc 1 n).filter P,
        ∑ b ∈ Finset.Icc 1 (n / a), (restricted (n - a * b) P).card := by
  rw [← card_markedPartition_filter_eq_totalParts, ← Fintype.card_subtype,
    Fintype.card_congr (markedRestrictedEquivRectPair n P), card_rectPairSubtype_eq_sum]

/-- Specific-part specialization of `markedRestrictedEquivRectPair` fixing `markedPart = a₀`
with `1 ≤ a₀` and `P a₀`. -/
def markedPartEqEquiv (n : ℕ) (P : ℕ → Prop) [DecidablePred P] {a₀ : ℕ}
    (ha₀ : 1 ≤ a₀) (hP : P a₀) :
    {μ : MarkedPartition n // μ.partition ∈ restricted n P ∧ μ.markedPart = a₀} ≃
      {x : (b : ℕ) × Nat.Partition (n - a₀ * b) //
        1 ≤ x.1 ∧ a₀ * x.1 ≤ n ∧ x.2 ∈ restricted (n - a₀ * x.1) P} where
  toFun μ :=
    let b := ((μ.1.partition.parts.sort (· ≥ ·)).take (μ.1.index.1 + 1)).count μ.1.markedPart
    have hb1 : 1 ≤ b := (replicate_le_parts_of_marked μ.1).1
    have hle : Multiset.replicate b μ.1.markedPart ≤ μ.1.partition.parts :=
      (replicate_le_parts_of_marked μ.1).2
    have ha : μ.1.markedPart = a₀ := μ.2.2
    have hab : a₀ * b ≤ n := by
      have h := mul_marked_le_of_marked μ.1
      change μ.1.markedPart * b ≤ n at h
      rwa [ha] at h
    let lam : Nat.Partition (n - a₀ * b) :=
      { parts := μ.1.partition.parts - Multiset.replicate b a₀
        parts_pos := fun hi ↦
          μ.1.partition.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
        parts_sum := by
          have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.1.partition.parts_sum,
            Nat.mul_comm, ha] at hsum
          omega }
    have hP_all : ∀ z ∈ μ.1.partition.parts, P z := by simpa [restricted] using μ.2.1
    ⟨⟨b, lam⟩, hb1, hab, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z hz
      exact hP_all z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)⟩
  invFun x :=
    let μ := mkMarkedFromRect ha₀ x.2.1 x.2.2.1 x.1.2
    have hlam : ∀ z ∈ x.1.2.parts, P z := by simpa [restricted] using x.2.2.2
    ⟨μ, ⟨by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z hz
      change z ∈ x.1.2.parts + Multiset.replicate x.1.1 a₀ at hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact hlam z hz
      · rw [(Multiset.mem_replicate.mp hz).2]; exact hP,
      (mkMarkedFromRect_spec ha₀ x.2.1 x.2.2.1 x.1.2).2.1⟩⟩
  left_inv μ := by
    obtain ⟨μ, hP_mem, ha⟩ := μ
    refine Subtype.ext ?_
    have hmk := mkMarkedFromRect_left_inv μ
    subst ha
    exact hmk
  right_inv x := by
    obtain ⟨⟨b, lam⟩, hb1, hab, hlam⟩ := x
    obtain ⟨hparts, hpa, hpb⟩ := mkMarkedFromRect_spec ha₀ hb1 hab lam
    set μ₀ := mkMarkedFromRect ha₀ hb1 hab lam
    refine Subtype.ext (sigma_rect_fixed_ext ?_ ?_)
    · dsimp; rw [hpa]; exact hpb
    · dsimp; rw [hpa, hpb, hparts, Multiset.add_sub_cancel_right]

private def rectPairFixedEquivSigma (n a₀ : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (ha₀ : 1 ≤ a₀) :
    {x : (b : ℕ) × Nat.Partition (n - a₀ * b) //
      1 ≤ x.1 ∧ a₀ * x.1 ≤ n ∧ x.2 ∈ restricted (n - a₀ * x.1) P} ≃
      (b : Finset.Icc 1 (n / a₀)) × {lam : Nat.Partition (n - a₀ * b.1) //
        lam ∈ restricted (n - a₀ * b.1) P} where
  toFun x :=
    have hb_le : x.1.1 ≤ n / a₀ := (Nat.le_div_iff_mul_le ha₀).mpr (by rw [mul_comm]; exact x.2.2.1)
    ⟨⟨x.1.1, Finset.mem_Icc.mpr ⟨x.2.1, hb_le⟩⟩, ⟨x.1.2, x.2.2.2⟩⟩
  invFun y :=
    have hy := Finset.mem_Icc.mp y.1.2
    have hab : a₀ * y.1.1 ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha₀).mp hy.2
    ⟨⟨y.1.1, y.2.1⟩, hy.1, hab, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total multiplicity of part size `a₀` across all partitions in `restricted n P`, for `1 ≤ a₀`
satisfying `P a₀`. -/
theorem totalPartsOf_restricted_eq_sum {n a₀ : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (ha₀ : 1 ≤ a₀) (hP : P a₀) :
    totalPartsOf a₀ (restricted n P) =
      ∑ b ∈ Finset.Icc 1 (n / a₀), (restricted (n - a₀ * b) P).card := by
  let e := (markedPartEqEquiv n P ha₀ hP).trans (rectPairFixedEquivSigma n a₀ P ha₀)
  rw [← card_markedPartition_filter_markedPart_eq, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact Finset.sum_coe_sort (Finset.Icc 1 (n / a₀)) (fun b ↦ (restricted (n - a₀ * b) P).card)

/-! ### Non-Vacuity and Separation Witnesses (`n = 4`) -/

/-- Exact total count of marked partitions of `4`. -/
theorem card_markedPartition_four : Fintype.card (MarkedPartition 4) = 12 := by
  rw [card_markedPartition]
  have hsum : ∑ p : Nat.Partition 4, p.parts.card =
      ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)),
        w.length := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ sort_parts_injective h)]
    exact Finset.sum_congr rfl fun p _ ↦ (Multiset.length_sort (s := p.parts) (· ≥ ·)).symm
  rw [hsum, image_sort_parts_four]
  simp

/-- Exact total number of parts across all odd-part partitions of `4`. -/
theorem totalParts_odds_four : totalParts (odds 4) = 6 := by
  have h1_odds : (restricted 1 (¬ Even ·)).card = 1 := by
    have : restricted 1 (¬ Even ·) = {default} := by
      ext q; simp [restricted, Subsingleton.elim q default]
    rw [this, Finset.card_singleton]
  have h0_odds : (restricted 0 (¬ Even ·)).card = 1 := by
    have : restricted 0 (¬ Even ·) = {default} := by
      ext q; simp [restricted, Subsingleton.elim q default]
    rw [this, Finset.card_singleton]
  have hodds1 : totalPartsOf 1 (odds 4) = 5 := by
    rw [odds, totalPartsOf_restricted_eq_sum (by decide) (by decide)]
    rw [show 4 / 1 = 4 by decide, Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [show 4 - 1 * 1 = 3 by decide, show 4 - 1 * (1 + 1) = 2 by decide,
      show 4 - 1 * (2 + 1) = 1 by decide, show 4 - 1 * (3 + 1) = 0 by decide,
      card_odds_three, card_odds_two, h1_odds, h0_odds]
  have hodds3 : totalPartsOf 3 (odds 4) = 1 := by
    rw [odds, totalPartsOf_restricted_eq_sum (by decide) (by decide)]
    rw [show 4 / 3 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
      show 4 - 3 * 1 = 1 by decide, h1_odds]
  have h2 : totalPartsOf 2 (odds 4) = 0 := totalPartsOf_restricted_eq_zero (by decide)
  have h4 : totalPartsOf 4 (odds 4) = 0 := totalPartsOf_restricted_eq_zero (by decide)
  rw [totalParts_eq_sum_totalPartsOf, Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, show (1 + 1 : ℕ) = 2 by decide,
    show (2 + 1 : ℕ) = 3 by decide, show (3 + 1 : ℕ) = 4 by decide]
  omega

/-- Exact total number of parts across all distinct-part partitions of `4`. -/
theorem totalParts_distincts_four : totalParts (distincts 4) = 3 := by
  have heq : distincts 4 =
      {ofList 4 [4] (by decide) rfl, ofList 4 [3, 1] (by decide) rfl} := by
    ext q
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hnodup
      rcases sort_parts_four q with h | h | h | h | h
      · left; exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
      · right; exact sort_parts_injective (h.trans (sort_coe_of_pairwise (by decide)).symm)
      all_goals
        exfalso
        have hnodup' : (q.parts.sort (· ≥ ·)).Nodup :=
          Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hnodup)
        rw [h] at hnodup'
        revert hnodup'; decide
    · rintro (rfl | rfl) <;> simp [ofList]
  rw [totalParts_def, heq, Finset.sum_pair (by
    intro h; have := congrArg (fun x : Nat.Partition 4 ↦ x.parts.card) h; simp [ofList] at this)]
  simp [ofList]

example :
    (∃ μ₁ μ₂ : MarkedPartition 4,
      μ₁ ≠ μ₂ ∧
      μ₁.partition = μ₂.partition ∧
      μ₁.markedPart = 1 ∧
      μ₂.markedPart = 1 ∧
      μ₁.nextPart = 1 ∧
      μ₂.nextPart = 0 ∧
      μ₁.markedGap = 0 ∧
      μ₂.markedGap = 1 ∧
      μ₁.eraseMarked.parts = {2, 1}) ∧
      totalParts (odds 4) = 6 ∧
      totalPartsOf 1 (odds 4) = 5 ∧
      totalPartsOf 3 (odds 4) = 1 ∧
      totalParts (distincts 4) = 3 := by
  let p : Nat.Partition 4 := ofList 4 [2, 1, 1] (by decide) rfl
  have hsort : p.parts.sort (· ≥ ·) = [2, 1, 1] := sort_coe_of_pairwise (by decide)
  have hcard : p.parts.card = 3 := by
    rw [← Multiset.length_sort (s := p.parts) (· ≥ ·), hsort]; decide
  let μ₁ : MarkedPartition 4 := ⟨p, ⟨1, by omega⟩⟩
  let μ₂ : MarkedPartition 4 := ⟨p, ⟨2, by omega⟩⟩
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have hi : (μ₁.index : ℕ) = (μ₂.index : ℕ) :=
      congrArg (fun μ : MarkedPartition 4 ↦ (μ.index : ℕ)) h
    simp [μ₁, μ₂] at hi
  have hm1 : μ₁.markedPart = 1 := by simp [MarkedPartition.markedPart_def, μ₁, hsort]
  have hm2 : μ₂.markedPart = 1 := by simp [MarkedPartition.markedPart_def, μ₂, hsort]
  have hn1 : μ₁.nextPart = 1 := by simp [MarkedPartition.nextPart_def, μ₁, hcard, hsort]
  have hn2 : μ₂.nextPart = 0 := by simp [MarkedPartition.nextPart_def, μ₂, hcard]
  have hg1 : μ₁.markedGap = 0 := by simp [MarkedPartition.markedGap_def, hm1, hn1]
  have hg2 : μ₂.markedGap = 1 := by simp [MarkedPartition.markedGap_def, hm2, hn2]
  have her : μ₁.eraseMarked.parts = {2, 1} := by
    rw [MarkedPartition.eraseMarked_parts, hm1]
    change (↑[2, 1, 1] : Multiset ℕ).erase 1 = {2, 1}
    rw [← Multiset.cons_coe, Multiset.erase_cons_tail _ (by decide),
      ← Multiset.cons_coe, Multiset.erase_cons_head]
    rfl
  have h1_odds : (restricted 1 (¬ Even ·)).card = 1 := by
    have : restricted 1 (¬ Even ·) = {default} := by
      ext q; simp [restricted, Subsingleton.elim q default]
    rw [this, Finset.card_singleton]
  have h0_odds : (restricted 0 (¬ Even ·)).card = 1 := by
    have : restricted 0 (¬ Even ·) = {default} := by
      ext q; simp [restricted, Subsingleton.elim q default]
    rw [this, Finset.card_singleton]
  have hodds1 : totalPartsOf 1 (odds 4) = 5 := by
    rw [odds, totalPartsOf_restricted_eq_sum (by decide) (by decide)]
    rw [show 4 / 1 = 4 by decide, Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [show 4 - 1 * 1 = 3 by decide, show 4 - 1 * (1 + 1) = 2 by decide,
      show 4 - 1 * (2 + 1) = 1 by decide, show 4 - 1 * (3 + 1) = 0 by decide,
      card_odds_three, card_odds_two, h1_odds, h0_odds]
  have hodds3 : totalPartsOf 3 (odds 4) = 1 := by
    rw [odds, totalPartsOf_restricted_eq_sum (by decide) (by decide)]
    rw [show 4 / 3 = 1 by decide, Finset.Icc_self, Finset.sum_singleton,
      show 4 - 3 * 1 = 1 by decide, h1_odds]
  exact ⟨⟨μ₁, μ₂, hne, rfl, hm1, hm2, hn1, hn2, hg1, hg2, her⟩, totalParts_odds_four, hodds1,
    hodds3, totalParts_distincts_four⟩

end PaperLib.Nat.Partition
