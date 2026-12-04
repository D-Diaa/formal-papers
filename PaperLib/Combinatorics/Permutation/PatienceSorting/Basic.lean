module

public import Mathlib.Data.List.Sort

import Mathlib.Data.List.Pairwise

/-!
# Patience Sorting, Pile Dominance, and Shuffled Up-Sequences

This module develops up-sequence partitions, chain signatures, componentwise sublist pile
dominance, single-element removal, and greedy patience sorting over `[LinearOrder α]` (using
`[LE α]` and `[Preorder α]` where full linear order is unused):

1. **Up-sequence partitions and covers**: `UpSequenceStep`, `IsUpSequenceSteps`,
   `IsUpSequencePartition`, and `IsUpSequenceCover` model left-to-right decompositions of
   `X : List α` into non-empty weakly increasing chains, with sorted endpoints `chainSignature`.
2. **Pile dominance and removal**: `PilesDominate` defines componentwise sublist dominance
   (reflexive, transitive, length-monotone, and preserved under `orderedInsert`), and
   `RemovesOneLe` models deleting a single entry `≤ x`.
3. **Greedy patience sorting**: `removeLargestLe`, `patienceStep`, `patiencePiles`, and
   `shuffledUpSequences` define greedy patience sorting and $\mathrm{SUS}(X)$.
4. **Dominance, optimality, and evaluations**: single-step and trajectory dominance, greedy
   realization, cover equivalence `IsUpSequenceCover k X ↔ shuffledUpSequences X ≤ k`, strictly
   decreasing evaluations, `[2, 4, 3, 1]`, and positive/negative witnesses on `ℕ`.

## Main definitions

- `PaperLib.List.UpSequenceStep`, `PaperLib.List.IsUpSequenceSteps`,
  `PaperLib.List.IsUpSequencePartition`, `PaperLib.List.IsUpSequenceCover`,
  `PaperLib.List.chainSignature`: up-sequence partitions, covers, and sorted chain signatures.
- `PaperLib.List.PilesDominate`, `PaperLib.List.RemovesOneLe`: componentwise sublist dominance
  and single-element removal `≤ x`.
- `PaperLib.List.removeLargestLe`, `PaperLib.List.patienceStep`, `PaperLib.List.patiencePiles`,
  `PaperLib.List.shuffledUpSequences`: greedy patience sorting step, pile tops, and the shuffled
  up-sequences invariant.

## Main results

- `PaperLib.List.pilesDominate_patienceStep_orderedInsert`,
  `PaperLib.List.pilesDominate_patienceStep_of_removesOneLe`,
  `PaperLib.List.pilesDominate_patiencePiles_chainSignature`,
  `PaperLib.List.shuffledUpSequences_le_length_of_isUpSequencePartition`,
  `PaperLib.List.exists_isUpSequencePartition_patiencePiles`,
  `PaperLib.List.isUpSequenceCover_iff`: single-step and trajectory dominance, lower bound, greedy
  realization, and cover characterization.
- `PaperLib.List.patiencePiles_eq_reverse_of_pairwise_gt`,
  `PaperLib.List.shuffledUpSequences_eq_length_of_pairwise_gt`,
  `PaperLib.List.shuffledUpSequences_reverse_range_add_one`,
  `PaperLib.List.shuffledUpSequences_two_four_three_one`: strictly decreasing evaluations and
  concrete `[2, 4, 3, 1]` evaluation.

## References

- Craige Schensted, *Longest Increasing and Decreasing Subsequences*, Canadian Journal of
  Mathematics (1961) (DOI: `10.4153/cjm-1961-015-3`).
- David Aldous and Persi Diaconis, *Longest increasing subsequences: from patience sorting to the
  Baik-Deift-Johansson theorem*, Bulletin of the American Mathematical Society (1999)
  (DOI: `10.1090/s0273-0979-99-00796-x`).
- Sergei Bespamyatnikh and Michael Segal, *Enumerating longest increasing subsequences and
  patience sorting*, Information Processing Letters (2000)
  (DOI: `10.1016/s0020-0190(00)00124-1`).
- Dan Romik, *The Surprising Mathematics of Longest Increasing Subsequences*, Cambridge University
  Press, 2014 (DOI: `10.1017/cbo9781139872003`).
- Miklós Bóna, *Combinatorics of Permutations*, CRC Press, 2022
  (DOI: `10.1201/9780429274107`).
-/

public section

namespace PaperLib.List

open _root_.List

section UpSequencePartitions

variable {α : Type*} [LE α]

/-- One step of constructing an up-sequence partition from left to right: a new element `x` either
starts `[x] :: P` or appends `x` to a non-empty chain `C` whose elements are all `≤ x`. -/
inductive UpSequenceStep (x : α) : List (List α) → List (List α) → Prop
  | newPile (P : List (List α)) : UpSequenceStep x P ([x] :: P)
  | extendHead {C : List α} {P : List (List α)} (hne : C ≠ []) (hle : ∀ y ∈ C, y ≤ x) :
      UpSequenceStep x (C :: P) ((C ++ [x]) :: P)
  | extendTail {C : List α} {P P' : List (List α)} (h : UpSequenceStep x P P') :
      UpSequenceStep x (C :: P) (C :: P')

/-- Multi-step evolution of an up-sequence partition scanning `X` left to right from `P₀` to `P`. -/
inductive IsUpSequenceSteps : List α → List (List α) → List (List α) → Prop
  | nil (P : List (List α)) : IsUpSequenceSteps [] P P
  | cons {x : α} {xs : List α} {P P₁ P₂ : List (List α)}
      (hstep : UpSequenceStep x P P₁) (hrest : IsUpSequenceSteps xs P₁ P₂) :
      IsUpSequenceSteps (x :: xs) P P₂

/-- `P` is an up-sequence partition of `X` if it arises from `[]` by `IsUpSequenceSteps`. -/
@[expose] def IsUpSequencePartition (X : List α) (P : List (List α)) : Prop :=
  IsUpSequenceSteps X [] P

/-- Characterization of `IsUpSequencePartition` as `IsUpSequenceSteps` starting from `[]`. -/
@[simp, grind =]
theorem isUpSequencePartition_iff {X : List α} {P : List (List α)} :
    IsUpSequencePartition X P ↔ IsUpSequenceSteps X [] P :=
  Iff.rfl

/-- `X` admits a `k`-up-sequence cover if there exists an up-sequence partition `P` of `X` with
`P.length ≤ k`. -/
@[expose] def IsUpSequenceCover (k : ℕ) (X : List α) : Prop :=
  ∃ P : List (List α), IsUpSequencePartition X P ∧ P.length ≤ k

/-- `X` admits a `k`-up-sequence cover if and only if it has an up-sequence partition of length at
most `k`. -/
@[grind =]
theorem isUpSequenceCover_iff_exists {k : ℕ} {X : List α} :
    IsUpSequenceCover k X ↔ ∃ P : List (List α), IsUpSequencePartition X P ∧ P.length ≤ k :=
  Iff.rfl

/-- Monotonicity of `IsUpSequenceCover` in the bound `k`. -/
theorem IsUpSequenceCover.mono {m k : ℕ} (hm : m ≤ k) {X : List α} (h : IsUpSequenceCover m X) :
    IsUpSequenceCover k X := by
  obtain ⟨P, hP, hlen⟩ := h
  exact ⟨P, hP, hlen.trans hm⟩

/-- A single up-sequence step preserves non-emptiness of all chains. -/
theorem UpSequenceStep.forall_ne_nil {x : α} {P P' : List (List α)} (h : UpSequenceStep x P P')
    (hP : ∀ C ∈ P, C ≠ []) : ∀ C ∈ P', C ≠ [] := by
  induction h with
  | newPile => intro C hC; rcases mem_cons.mp hC with rfl | hC' <;> simp_all
  | extendHead => intro C hC; rcases mem_cons.mp hC with rfl | hC' <;> simp_all
  | extendTail _ ih =>
    intro C hC
    rcases mem_cons.mp hC with rfl | hC'
    · exact hP C mem_cons_self
    · exact ih (fun D hD ↦ hP D (mem_cons_of_mem _ hD)) C hC'

/-- A single up-sequence step preserves pairwise weak monotonicity `(· ≤ ·)` of every chain. -/
theorem UpSequenceStep.forall_pairwise {x : α} {P P' : List (List α)} (h : UpSequenceStep x P P')
    (hP : ∀ C ∈ P, C.Pairwise (· ≤ ·)) : ∀ C ∈ P', C.Pairwise (· ≤ ·) := by
  induction h with
  | newPile =>
    intro C hC
    rcases mem_cons.mp hC with rfl | hC' <;> [exact pairwise_singleton _ x; exact hP C hC']
  | extendHead _ hle =>
    intro C hC
    rcases mem_cons.mp hC with rfl | hC'
    · exact pairwise_append.mpr ⟨hP _ mem_cons_self, pairwise_singleton _ x,
        fun y hy z hz ↦ (mem_singleton.mp hz) ▸ hle y hy⟩
    · exact hP C (mem_cons_of_mem _ hC')
  | extendTail _ ih =>
    intro C hC
    rcases mem_cons.mp hC with rfl | hC'
    · exact hP C mem_cons_self
    · exact ih (fun D hD ↦ hP D (mem_cons_of_mem _ hD)) C hC'

/-- A single up-sequence step never decreases the number of chains. -/
theorem UpSequenceStep.length_le {x : α} {P P' : List (List α)} (h : UpSequenceStep x P P') :
    P.length ≤ P'.length := by
  induction h with
  | newPile P => exact Nat.le_succ P.length
  | extendHead _ _ => exact le_rfl
  | extendTail _ ih => exact Nat.succ_le_succ ih

/-- Multi-step up-sequence construction preserves non-emptiness of all chains. -/
theorem IsUpSequenceSteps.forall_ne_nil {X : List α} {P₀ P : List (List α)}
    (h : IsUpSequenceSteps X P₀ P) (hP₀ : ∀ C ∈ P₀, C ≠ []) : ∀ C ∈ P, C ≠ [] := by
  induction h with
  | nil => exact hP₀
  | cons hstep _ ih => exact ih (hstep.forall_ne_nil hP₀)

/-- Multi-step up-sequence construction preserves pairwise weak monotonicity of all chains. -/
theorem IsUpSequenceSteps.forall_pairwise {X : List α} {P₀ P : List (List α)}
    (h : IsUpSequenceSteps X P₀ P) (hP₀ : ∀ C ∈ P₀, C.Pairwise (· ≤ ·)) :
    ∀ C ∈ P, C.Pairwise (· ≤ ·) := by
  induction h with
  | nil => exact hP₀
  | cons hstep _ ih => exact ih (hstep.forall_pairwise hP₀)

/-- Multi-step up-sequence construction never decreases the number of chains. -/
theorem IsUpSequenceSteps.length_le {X : List α} {P₀ P : List (List α)}
    (h : IsUpSequenceSteps X P₀ P) : P₀.length ≤ P.length := by
  induction h with
  | nil => exact le_rfl
  | cons hstep _ ih => exact hstep.length_le.trans ih

/-- Concatenating consecutive `IsUpSequenceSteps` derivations gives a derivation for `X ++ Y`. -/
theorem IsUpSequenceSteps.append {X Y : List α} {P₀ P₁ P₂ : List (List α)}
    (h₁ : IsUpSequenceSteps X P₀ P₁) (h₂ : IsUpSequenceSteps Y P₁ P₂) :
    IsUpSequenceSteps (X ++ Y) P₀ P₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Every chain in an up-sequence partition is non-empty. -/
theorem IsUpSequencePartition.forall_ne_nil {X : List α} {P : List (List α)}
    (h : IsUpSequencePartition X P) : ∀ C ∈ P, C ≠ [] :=
  IsUpSequenceSteps.forall_ne_nil h (by simp)

/-- Every chain in an up-sequence partition is weakly increasing (`List.Pairwise (· ≤ ·)`). -/
theorem IsUpSequencePartition.forall_pairwise {X : List α} {P : List (List α)}
    (h : IsUpSequencePartition X P) : ∀ C ∈ P, C.Pairwise (· ≤ ·) :=
  IsUpSequenceSteps.forall_pairwise h (by simp)

private theorem isUpSequenceSteps_map_singleton :
    ∀ (X : List α) (P₀ : List (List α)),
      IsUpSequenceSteps X P₀ (X.reverse.map (fun x ↦ [x]) ++ P₀)
  | [], P₀ => by simp only [reverse_nil, map_nil, nil_append]; exact .nil P₀
  | x :: xs, P₀ => by
    rw [reverse_cons, map_append, map_singleton, append_assoc, singleton_append]
    exact .cons (.newPile P₀) (isUpSequenceSteps_map_singleton xs ([x] :: P₀))

/-- Every sequence `X` admits the trivial up-sequence partition into singleton chains. -/
theorem isUpSequencePartition_map_singleton (X : List α) :
    IsUpSequencePartition X (X.reverse.map (fun x ↦ [x])) := by
  simpa [isUpSequencePartition_iff] using isUpSequenceSteps_map_singleton X []

/-- Every sequence `X` admits an up-sequence cover of size `X.length`. -/
theorem isUpSequenceCover_length (X : List α) : IsUpSequenceCover X.length X :=
  ⟨X.reverse.map (fun x ↦ [x]), isUpSequencePartition_map_singleton X, by simp⟩

end UpSequencePartitions

section ChainSignatures

/-- When every chain in `P` is non-empty, `P.filterMap List.getLast?` has length `P.length`. -/
theorem length_filterMap_getLastOption_of_forall_ne_nil {α : Type*} :
    ∀ {P : List (List α)},
      (∀ C ∈ P, C ≠ []) → (P.filterMap _root_.List.getLast?).length = P.length
  | [], _ => rfl
  | C :: P, hP => by
    have hC : C ≠ [] := hP C mem_cons_self
    have ih :=
      length_filterMap_getLastOption_of_forall_ne_nil (fun D hD ↦ hP D (mem_cons_of_mem C hD))
    simp [getLast?_eq_some_getLast hC, ih]

variable {α : Type*} [LinearOrder α]

/-- The sorted list of last elements of non-empty chains in a partition `P : List (List α)`. -/
@[expose] def chainSignature (P : List (List α)) : List α :=
  (P.filterMap _root_.List.getLast?).insertionSort (· ≤ ·)

/-- Definitional equation for `chainSignature`. -/
theorem chainSignature_def (P : List (List α)) :
    chainSignature P = (P.filterMap _root_.List.getLast?).insertionSort (· ≤ ·) :=
  rfl

/-- The chain signature of the empty partition is empty. -/
@[simp, grind =]
theorem chainSignature_nil : chainSignature ([] : List (List α)) = [] := by
  simp [chainSignature]

/-- Prepending an empty chain does not change the chain signature. -/
@[simp]
theorem chainSignature_cons_nil (P : List (List α)) :
    chainSignature ([] :: P) = chainSignature P := by
  simp [chainSignature, filterMap_cons]

/-- Chain signature of `C :: P` when `C` is non-empty. -/
theorem chainSignature_cons_ne_nil {C : List α} (hC : C ≠ []) (P : List (List α)) :
    chainSignature (C :: P) = orderedInsert (· ≤ ·) (C.getLast hC) (chainSignature P) := by
  simp [chainSignature, getLast?_eq_some_getLast hC]

/-- Prepending a singleton chain `[x]` inserts `x` into the chain signature. -/
@[simp]
theorem chainSignature_cons_singleton (x : α) (P : List (List α)) :
    chainSignature ([x] :: P) = orderedInsert (· ≤ ·) x (chainSignature P) := by
  simp [chainSignature]

/-- Chain signature after appending `x` to the leading chain `C`. -/
theorem chainSignature_cons_append_singleton (C : List α) (x : α) (P : List (List α)) :
    chainSignature ((C ++ [x]) :: P) = orderedInsert (· ≤ ·) x (chainSignature P) := by
  simp [chainSignature, getLast?_append]

/-- The chain signature `chainSignature P` is always sorted in non-decreasing order. -/
theorem pairwise_chainSignature (P : List (List α)) :
    (chainSignature P).Pairwise (· ≤ ·) :=
  pairwise_insertionSort (· ≤ ·) _

/-- When every chain in `P` is non-empty, `(chainSignature P).length = P.length`. -/
theorem length_chainSignature_of_forall_ne_nil {P : List (List α)} (hP : ∀ C ∈ P, C ≠ []) :
    (chainSignature P).length = P.length := by
  rw [chainSignature_def, length_insertionSort,
    length_filterMap_getLastOption_of_forall_ne_nil hP]

end ChainSignatures

section DominanceAndRemoval

section LE

variable {α : Type*} [LE α]

/-- Componentwise sublist dominance: `PilesDominate A B` holds when `A` can be matched in order
against a sublist of `B` with `a ≤ b` at every paired position. -/
inductive PilesDominate : List α → List α → Prop
  | nil : PilesDominate [] []
  | skip {A : List α} {b : α} {B : List α} (h : PilesDominate A B) :
      PilesDominate A (b :: B)
  | cons {a : α} {A : List α} {b : α} {B : List α} (hab : a ≤ b) (h : PilesDominate A B) :
      PilesDominate (a :: A) (b :: B)

/-- The empty pile list dominates every pile list `B`. -/
theorem PilesDominate.nil_left : ∀ B : List α, PilesDominate [] B
  | [] => .nil
  | _ :: bs => .skip (PilesDominate.nil_left bs)

/-- The empty pile list dominates every pile list `B`. -/
@[simp, grind =]
theorem pilesDominate_nil_left_iff (B : List α) : PilesDominate [] B ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ PilesDominate.nil_left B⟩

/-- A pile list dominates the empty pile list if and only if it is empty. -/
@[simp, grind =]
theorem pilesDominate_nil_right_iff {A : List α} : PilesDominate A [] ↔ A = [] :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

/-- If `PilesDominate A B`, then `A.length ≤ B.length`. -/
theorem PilesDominate.length_le {A B : List α} (h : PilesDominate A B) : A.length ≤ B.length := by
  induction h with
  | nil => exact le_rfl
  | skip _ ih => exact Nat.le_succ_of_le ih
  | cons _ _ ih => exact Nat.succ_le_succ ih

/-- `RemovesOneLe x B B'` holds when `B'` deletes a single element `b ≤ x` from `B`. -/
inductive RemovesOneLe (x : α) : List α → List α → Prop
  | head {b : α} {B : List α} (hbx : b ≤ x) : RemovesOneLe x (b :: B) B
  | tail {a : α} {B B' : List α} (h : RemovesOneLe x B B') :
      RemovesOneLe x (a :: B) (a :: B')

/-- Deleting one element `≤ x` yields a sublist of the original list. -/
theorem RemovesOneLe.sublist {x : α} {B B' : List α} (h : RemovesOneLe x B B') : B' <+ B := by
  induction h with
  | head _ => exact sublist_cons_self _ _
  | tail _ ih => exact ih.cons_cons _

/-- Deleting one element `≤ x` yields a subset of the original list. -/
theorem RemovesOneLe.subset {x : α} {B B' : List α} (h : RemovesOneLe x B B') : B' ⊆ B :=
  h.sublist.subset

/-- If `RemovesOneLe x B B'`, then `B.length = B'.length + 1`. -/
theorem RemovesOneLe.length_eq {x : α} {B B' : List α} (h : RemovesOneLe x B B') :
    B.length = B'.length + 1 := by
  induction h with
  | head => rfl
  | tail _ ih => simp [ih]

/-- If `RemovesOneLe x B B'`, then `B` contains an element `b ≤ x`. -/
theorem RemovesOneLe.exists_le {x : α} {B B' : List α} (h : RemovesOneLe x B B') :
    ∃ b ∈ B, b ≤ x := by
  induction h with
  | head hbx => exact ⟨_, mem_cons_self, hbx⟩
  | tail _ ih => obtain ⟨b, hb, hbx⟩ := ih; exact ⟨b, mem_cons_of_mem _ hb, hbx⟩

/-- Removing one element `≤ x` preserves `List.Pairwise (· ≤ ·)`. -/
theorem RemovesOneLe.pairwise {x : α} {B B' : List α} (h : RemovesOneLe x B B')
    (hB : B.Pairwise (· ≤ ·)) : B'.Pairwise (· ≤ ·) :=
  hB.sublist h.sublist

end LE

section Preorder

variable {α : Type*} [Preorder α]

/-- Pile dominance `PilesDominate` is reflexive on every list. -/
@[refl]
theorem PilesDominate.refl : ∀ A : List α, PilesDominate A A
  | [] => .nil
  | _ :: as => .cons le_rfl (PilesDominate.refl as)

/-- Pile dominance `PilesDominate` is transitive. -/
theorem PilesDominate.trans :
    ∀ {A B C : List α}, PilesDominate A B → PilesDominate B C → PilesDominate A C
  | _, _, _, hAB, .nil => (pilesDominate_nil_right_iff.mp hAB) ▸ .nil
  | _, _, _, hAB, .skip hBC => .skip (hAB.trans hBC)
  | _, _, _, .skip hAB, .cons _ hBC => .skip (hAB.trans hBC)
  | _, _, _, .cons hab hAB, .cons hbc hBC => .cons (le_trans hab hbc) (hAB.trans hBC)

/-- Every sublist `A <+ B` satisfies `PilesDominate A B`. -/
theorem Sublist.pilesDominate {A B : List α} (h : A <+ B) : PilesDominate A B := by
  induction h with
  | slnil => exact .nil
  | cons _ _ ih => exact .skip ih
  | cons_cons _ _ ih => exact .cons le_rfl ih

end Preorder

section LinearOrderHelpers

variable {α : Type*} [LinearOrder α]

private theorem orderedInsert_eq_cons_of_forall_le {x : α} :
    ∀ {B : List α}, (∀ b ∈ B, x ≤ b) → orderedInsert (· ≤ ·) x B = x :: B
  | [], _ => by simp
  | b :: _, hB => by simp [orderedInsert_cons, hB b mem_cons_self]

private theorem orderedInsert_cons_eq_cons_of_le {x b : α} {B : List α} (hbx : b ≤ x)
    (hB : (b :: B).Pairwise (· ≤ ·)) :
    orderedInsert (· ≤ ·) x (b :: B) = b :: orderedInsert (· ≤ ·) x B := by
  by_cases hxb : x ≤ b
  · have hbe : x = b := le_antisymm hxb hbx
    subst hbe
    rw [orderedInsert_cons_of_le (· ≤ ·) B le_rfl,
      orderedInsert_eq_cons_of_forall_le (pairwise_cons.mp hB).1]
  · exact orderedInsert_of_not_le (· ≤ ·) B hxb

private theorem orderedInsert_comm (a b : α) :
    ∀ L : List α,
      orderedInsert (· ≤ ·) a (orderedInsert (· ≤ ·) b L) =
        orderedInsert (· ≤ ·) b (orderedInsert (· ≤ ·) a L)
  | [] => by
    by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · simp [le_antisymm hab hba]
      · simp [orderedInsert_cons, hab, hba]
    · simp [orderedInsert_cons, hab, le_of_not_ge hab]
  | c :: cs => by
    by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c
    · by_cases hab : a ≤ b
      · by_cases hba : b ≤ a
        · simp [le_antisymm hab hba]
        · simp [orderedInsert_cons, hac, hbc, hab, hba]
      · simp [orderedInsert_cons, hac, hbc, hab, le_of_not_ge hab]
    · simp [orderedInsert_cons, hac, hbc, show ¬ b ≤ a from fun hba ↦ hbc (le_trans hba hac)]
    · simp [orderedInsert_cons, hac, hbc, show ¬ a ≤ b from fun hab ↦ hac (le_trans hab hbc)]
    · simp [orderedInsert_cons, hac, hbc, orderedInsert_comm a b cs]

/-- Inserting `b ≤ x` in sorted order into `B` yields a list from which `x` can remove `b`. -/
theorem RemovesOneLe.orderedInsert_self {x b : α} (hbx : b ≤ x) :
    ∀ B : List α, RemovesOneLe x (orderedInsert (· ≤ ·) b B) B
  | [] => by rw [orderedInsert_nil]; exact .head hbx
  | c :: cs => by
    simp only [orderedInsert_cons]
    split_ifs
    · exact .head hbx
    · exact .tail (RemovesOneLe.orderedInsert_self hbx cs)

/-- Sorted insertion of `y` into a sorted list `B` preserves `RemovesOneLe x`. -/
theorem RemovesOneLe.orderedInsert {x : α} (y : α) :
    ∀ {B B' : List α}, B.Pairwise (· ≤ ·) → RemovesOneLe x B B' →
      RemovesOneLe x (orderedInsert (· ≤ ·) y B) (orderedInsert (· ≤ ·) y B')
  | b :: bs, _, hB, .head hbx => by
    by_cases hyb : y ≤ b
    · have hy_bs : ∀ z ∈ bs, y ≤ z := fun z hz ↦ le_trans hyb ((pairwise_cons.mp hB).1 z hz)
      rw [orderedInsert_cons_of_le (· ≤ ·) bs hyb, orderedInsert_eq_cons_of_forall_le hy_bs]
      exact .tail (.head hbx)
    · rw [orderedInsert_of_not_le (· ≤ ·) bs hyb]; exact .head hbx
  | a :: bs, _, hB, .tail hrem => by
    by_cases hya : y ≤ a
    · simp only [orderedInsert_cons_of_le (· ≤ ·) _ hya]; exact .tail (.tail hrem)
    · simp only [orderedInsert_of_not_le (· ≤ ·) _ hya]
      exact .tail (RemovesOneLe.orderedInsert y (pairwise_cons.mp hB).2 hrem)

/-- Skipping the head `b` of a sorted list `b :: B` under `orderedInsert (· ≤ ·) x` preserves
`PilesDominate`. -/
theorem PilesDominate.orderedInsert_skip (x b : α) {A B : List α}
    (hB : (b :: B).Pairwise (· ≤ ·)) (hdom : PilesDominate A (orderedInsert (· ≤ ·) x B)) :
    PilesDominate A (orderedInsert (· ≤ ·) x (b :: B)) := by
  by_cases hxb : x ≤ b
  · have hx_B : ∀ z ∈ B, x ≤ z := fun z hz ↦ le_trans hxb ((pairwise_cons.mp hB).1 z hz)
    rw [orderedInsert_cons_of_le (· ≤ ·) B hxb]
    rw [orderedInsert_eq_cons_of_forall_le hx_B] at hdom
    exact hdom.trans
      (Sublist.pilesDominate (Sublist.cons_cons x (Sublist.cons b (Sublist.refl B))))
  · rw [orderedInsert_of_not_le (· ≤ ·) B hxb]; exact .skip hdom

private theorem pilesDominate_orderedInsert_cons_of_forall_ge (x : α) :
    ∀ {A : List α} {b : α} {B : List α},
      PilesDominate A B → (∀ y ∈ b :: B, x ≤ y) →
      PilesDominate (orderedInsert (· ≤ ·) x A) (b :: B)
  | [], _, _, .nil, hB => by simpa using .cons (hB _ mem_cons_self) .nil
  | _, _, _ :: _, .skip hdom, hB => .skip (pilesDominate_orderedInsert_cons_of_forall_ge x hdom
    (fun y hy ↦ hB y (mem_cons_of_mem _ hy)))
  | _ :: _, b, _ :: _, .cons ha₂b₂ hdom, hB => by
    have hxb : x ≤ b := hB b mem_cons_self
    simp only [orderedInsert_cons]
    split_ifs with hxa₂
    · exact .cons hxb (.cons ha₂b₂ hdom)
    · exact .cons (le_trans (le_of_not_ge hxa₂) hxb) (pilesDominate_orderedInsert_cons_of_forall_ge
        x hdom (fun y hy ↦ hB y (mem_cons_of_mem _ hy)))

/-- Sorted insertion of `x` into `A` and `B` preserves `PilesDominate` whenever `B` is sorted. -/
theorem PilesDominate.orderedInsert (x : α) :
    ∀ {A B : List α}, B.Pairwise (· ≤ ·) → PilesDominate A B →
      PilesDominate (orderedInsert (· ≤ ·) x A) (orderedInsert (· ≤ ·) x B)
  | [], [], _, .nil => by simpa using .cons le_rfl .nil
  | _, b :: _, hB, .skip hdom =>
    PilesDominate.orderedInsert_skip x b hB
      (PilesDominate.orderedInsert x (pairwise_cons.mp hB).2 hdom)
  | a :: as, b :: bs, hB, .cons hab hdom => by
    obtain ⟨hb, hBs⟩ := pairwise_cons.mp hB
    by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b <;>
      simp only [orderedInsert_cons, hxa, hxb, ↓reduceIte]
    · exact .cons le_rfl (.cons hab hdom)
    · exact False.elim (hxb (le_trans hxa hab))
    · refine .cons (le_of_not_ge hxa)
        (pilesDominate_orderedInsert_cons_of_forall_ge x hdom fun y hy ↦ ?_)
      rcases mem_cons.mp hy with rfl | hy' <;> [exact hxb; exact le_trans hxb (hb y hy')]
    · exact .cons hab (PilesDominate.orderedInsert x hBs hdom)

end LinearOrderHelpers

end DominanceAndRemoval

section PatienceSorting

variable {α : Type*} [LinearOrder α]

/-- Remove the largest element `≤ x` from a sorted list `A`, or return `A` unchanged if every
element of `A` exceeds `x`. -/
@[expose] def removeLargestLe (x : α) : List α → List α
  | [] => []
  | a :: as =>
    if a ≤ x then
      match as with
      | [] => []
      | b :: bs => if b ≤ x then a :: removeLargestLe x (b :: bs) else b :: bs
    else a :: as

/-- Removing the largest element `≤ x` from the empty list yields the empty list. -/
@[simp, grind =]
theorem removeLargestLe_nil (x : α) : removeLargestLe x ([] : List α) = [] := rfl

/-- `removeLargestLe x [a]` removes `a` if `a ≤ x`, and keeps `[a]` otherwise. -/
@[simp]
theorem removeLargestLe_singleton (x a : α) :
    removeLargestLe x [a] = if a ≤ x then [] else [a] := rfl

/-- Recursive unfolding of `removeLargestLe x` on a list of length at least two. -/
@[simp]
theorem removeLargestLe_cons_cons (x a b : α) (bs : List α) :
    removeLargestLe x (a :: b :: bs) =
      if a ≤ x then (if b ≤ x then a :: removeLargestLe x (b :: bs) else b :: bs)
      else a :: b :: bs :=
  rfl

/-- `removeLargestLe x A` is always a sublist of `A`. -/
theorem removeLargestLe_sublist (x : α) : ∀ A : List α, removeLargestLe x A <+ A
  | [] => Sublist.refl []
  | [a] => by simp only [removeLargestLe_singleton]; split_ifs <;> simp
  | a :: b :: bs => by
    simp only [removeLargestLe_cons_cons]
    split_ifs
    · exact (removeLargestLe_sublist x (b :: bs)).cons_cons a
    · exact sublist_cons_self a (b :: bs)
    · exact Sublist.refl _

/-- Removing the largest element `≤ x` preserves `List.Pairwise (· ≤ ·)`. -/
theorem pairwise_removeLargestLe (x : α) {A : List α} (hA : A.Pairwise (· ≤ ·)) :
    (removeLargestLe x A).Pairwise (· ≤ ·) :=
  hA.sublist (removeLargestLe_sublist x A)

private theorem removeLargestLe_eq_self_of_not_le {x a : α} {as : List α} (hxa : ¬ a ≤ x) :
    removeLargestLe x (a :: as) = a :: as := by
  cases as <;> simp [hxa]

private theorem pilesDominate_cons_removeLargestLe (x : α) :
    ∀ {a b : α} {bs : List α}, b ≤ x → (a :: b :: bs).Pairwise (· ≤ ·) →
      PilesDominate (a :: removeLargestLe x (b :: bs)) (b :: bs)
  | _, _, [], hbx, hpair => by
    have hab := (pairwise_cons.mp hpair).1 _ mem_cons_self
    simpa [hbx] using .cons hab .nil
  | _, _, c :: cs, hbx, hpair => by
    have hab := (pairwise_cons.mp hpair).1 _ mem_cons_self
    by_cases hcx : c ≤ x <;> simp only [removeLargestLe_cons_cons, hbx, hcx, ↓reduceIte]
    · exact .cons hab (pilesDominate_cons_removeLargestLe x hcx (pairwise_cons.mp hpair).2)
    · exact .cons hab (PilesDominate.refl (c :: cs))

/-- If `A` and `B` are sorted with `PilesDominate A B` and `RemovesOneLe x B B_rem`, then
`PilesDominate (removeLargestLe x A) B_rem`. -/
theorem PilesDominate.removeLargestLe {x : α} :
    ∀ {A B B_rem : List α},
      A.Pairwise (· ≤ ·) → B.Pairwise (· ≤ ·) → PilesDominate A B → RemovesOneLe x B B_rem →
      PilesDominate (PaperLib.List.removeLargestLe x A) B_rem
  | _, _, _, _, _, .nil, hrem => by cases hrem
  | A, _ :: _, _, hA, hB, .skip hdom, hrem => by
    cases hrem with
    | head => exact (Sublist.pilesDominate (removeLargestLe_sublist x A)).trans hdom
    | tail hrem' => exact .skip (hdom.removeLargestLe hA (pairwise_cons.mp hB).2 hrem')
  | a :: as, b :: bs, _, hA, hB, .cons hab hdom, hrem => by
    have has : as.Pairwise (· ≤ ·) := (pairwise_cons.mp hA).2
    have hbs : bs.Pairwise (· ≤ ·) := (pairwise_cons.mp hB).2
    by_cases hax : a ≤ x
    · cases as with
      | nil => simp [hax]
      | cons a₂ as' =>
        by_cases ha₂x : a₂ ≤ x <;> simp only [removeLargestLe_cons_cons, hax, ha₂x, ↓reduceIte]
        · cases hrem with
          | head => exact (pilesDominate_cons_removeLargestLe x ha₂x hA).trans hdom
          | tail hrem' => exact .cons hab (hdom.removeLargestLe has hbs hrem')
        · cases hrem with
          | head => exact hdom
          | tail hrem' =>
            exact .skip ((removeLargestLe_eq_self_of_not_le ha₂x) ▸
              hdom.removeLargestLe has hbs hrem')
    · have hbx : ¬ b ≤ x := fun hbx ↦ hax (le_trans hab hbx)
      cases hrem with
      | head hbx' => exact False.elim (hbx hbx')
      | tail hrem' =>
        rw [removeLargestLe_eq_self_of_not_le hax]
        have hrem_as : PaperLib.List.removeLargestLe x as = as := by
          cases as with
          | nil => rfl
          | cons a₂ _ =>
            exact removeLargestLe_eq_self_of_not_le
              (fun ha₂x ↦ hax (le_trans ((pairwise_cons.mp hA).1 a₂ mem_cons_self) ha₂x))
        exact .cons hab (hrem_as ▸ hdom.removeLargestLe has hbs hrem')

/-- One step of greedy patience sorting on a sorted pile-top list `A`: replaces the largest pile
top `a ≤ x` by `x`, or prepends `x` if every pile top exceeds `x`. -/
@[expose] def patienceStep (A : List α) (x : α) : List α :=
  match A with
  | [] => [x]
  | a :: as =>
    if a ≤ x then
      match as with
      | [] => [x]
      | b :: bs => if b ≤ x then a :: patienceStep (b :: bs) x else x :: b :: bs
    else x :: a :: as

/-- A patience sorting step on the empty pile list creates the singleton pile `[x]`. -/
@[simp, grind =]
theorem patienceStep_nil (x : α) : patienceStep ([] : List α) x = [x] := rfl

/-- `patienceStep [a] x` replaces `a` with `x` if `a ≤ x`, and prepends `x` otherwise. -/
@[simp]
theorem patienceStep_singleton (a x : α) :
    patienceStep [a] x = if a ≤ x then [x] else [x, a] := rfl

/-- Recursive unfolding of `patienceStep` on a pile list of length at least two. -/
@[simp]
theorem patienceStep_cons_cons (a b : α) (bs : List α) (x : α) :
    patienceStep (a :: b :: bs) x =
      if a ≤ x then (if b ≤ x then a :: patienceStep (b :: bs) x else x :: b :: bs)
      else x :: a :: b :: bs :=
  rfl

/-- If `x < a`, then `patienceStep (a :: as) x = x :: a :: as`. -/
theorem patienceStep_cons_of_lt {a : α} {as : List α} {x : α} (hxa : x < a) :
    patienceStep (a :: as) x = x :: a :: as := by
  have hax : ¬ a ≤ x := not_le_of_gt hxa
  cases as <;> simp [hax]

/-- If every pile top in `A` is strictly greater than `x`, then `patienceStep A x = x :: A`. -/
theorem patienceStep_eq_cons_of_forall_gt (A : List α) (x : α) (hgt : ∀ a ∈ A, x < a) :
    patienceStep A x = x :: A := by
  cases A with
  | nil => rfl
  | cons a _ => exact patienceStep_cons_of_lt (hgt a mem_cons_self)

/-- Any element of `patienceStep A x` is either `x` or already in `A`. -/
theorem mem_patienceStep {y x : α} :
    ∀ {A : List α}, y ∈ patienceStep A x → y = x ∨ y ∈ A
  | [], hy => Or.inl (mem_singleton.mp hy)
  | [a], hy => by simp only [patienceStep_singleton] at hy; split_ifs at hy <;> simp_all
  | a :: b :: bs, hy => by
    simp only [patienceStep_cons_cons] at hy
    split_ifs at hy
    · rcases mem_cons.mp hy with rfl | hy'
      · exact Or.inr mem_cons_self
      · rcases mem_patienceStep hy' with rfl | hy''
        · exact Or.inl rfl
        · exact Or.inr (mem_cons_of_mem a hy'')
    all_goals rcases mem_cons.mp hy with rfl | hy' <;> simp_all

/-- The inserted card `x` always belongs to `patienceStep A x`. -/
theorem x_mem_patienceStep (x : α) : ∀ A : List α, x ∈ patienceStep A x
  | [] => mem_singleton_self x
  | [a] => by simp only [patienceStep_singleton]; split_ifs <;> simp
  | a :: b :: bs => by
    simp only [patienceStep_cons_cons]; split_ifs
    · exact mem_cons_of_mem a (x_mem_patienceStep x (b :: bs))
    all_goals exact mem_cons_self

/-- `patienceStep A x` preserves sortedness `List.Pairwise (· ≤ ·)`. -/
theorem pairwise_patienceStep (x : α) :
    ∀ {A : List α}, A.Pairwise (· ≤ ·) → (patienceStep A x).Pairwise (· ≤ ·)
  | [], _ => pairwise_singleton _ x
  | [a], _ => by
    simp only [patienceStep_singleton]
    split_ifs with hax
    · exact pairwise_singleton _ x
    · exact pairwise_pair.mpr (le_of_not_ge hax)
  | a :: b :: bs, hA => by
    obtain ⟨ha, hb⟩ := pairwise_cons.mp hA
    simp only [patienceStep_cons_cons]
    split_ifs with hax hbx
    · refine pairwise_cons.mpr ⟨fun y hy ↦ ?_, pairwise_patienceStep x hb⟩
      rcases mem_patienceStep hy with rfl | hy' <;> [exact hax; exact ha y hy']
    · refine pairwise_cons.mpr ⟨fun y hy ↦ ?_, hb⟩
      rcases mem_cons.mp hy with rfl | hy'
      · exact le_of_not_ge hbx
      · exact le_trans (le_of_not_ge hbx) ((pairwise_cons.mp hb).1 y hy')
    · refine pairwise_cons.mpr ⟨fun y hy ↦ ?_, hA⟩
      rcases mem_cons.mp hy with rfl | hy'
      · exact le_of_not_ge hax
      · exact le_trans (le_of_not_ge hax) (ha y hy')

/-- A patience sorting step never decreases the number of piles. -/
theorem length_le_length_patienceStep :
    ∀ (A : List α) (x : α), A.length ≤ (patienceStep A x).length
  | [], _ => Nat.zero_le _
  | [a], x => by simp only [patienceStep_singleton]; split_ifs <;> simp
  | _ :: b :: bs, x => by
    simp only [patienceStep_cons_cons]; split_ifs
    · exact Nat.succ_le_succ (length_le_length_patienceStep (b :: bs) x)
    · exact le_rfl
    · exact Nat.le_succ _

/-- A patience sorting step increases the number of piles by at most one. -/
theorem length_patienceStep_le : ∀ (A : List α) (x : α), (patienceStep A x).length ≤ A.length + 1
  | [], _ => le_rfl
  | [a], x => by simp only [patienceStep_singleton]; split_ifs <;> simp
  | _ :: b :: bs, x => by
    simp only [patienceStep_cons_cons]; split_ifs
    · exact Nat.succ_le_succ (length_patienceStep_le (b :: bs) x)
    · exact Nat.le_succ _
    · exact le_rfl

/-- `patienceStep A x` agrees on sorted lists with `removeLargestLe x A` followed by
`orderedInsert (· ≤ ·) x`. -/
theorem patienceStep_eq_orderedInsert_removeLargestLe (x : α) :
    ∀ {A : List α}, A.Pairwise (· ≤ ·) →
      patienceStep A x = orderedInsert (· ≤ ·) x (removeLargestLe x A)
  | [], _ => by simp
  | [a], _ => by
    simp only [patienceStep_singleton, removeLargestLe_singleton]
    split_ifs with hax <;> simp [orderedInsert_cons, hax, le_of_not_ge]
  | a :: b :: bs, hA => by
    obtain ⟨ha, hB⟩ := pairwise_cons.mp hA
    simp only [patienceStep_cons_cons, removeLargestLe_cons_cons]
    split_ifs with hax hbx
    · have hpair : (a :: removeLargestLe x (b :: bs)).Pairwise (· ≤ ·) :=
        pairwise_cons.mpr ⟨fun z hz ↦ ha z ((removeLargestLe_sublist x (b :: bs)).subset hz),
          pairwise_removeLargestLe x hB⟩
      rw [patienceStep_eq_orderedInsert_removeLargestLe x hB,
        orderedInsert_cons_eq_cons_of_le hax hpair]
    · simp [orderedInsert_cons, le_of_not_ge hbx]
    · simp [orderedInsert_cons, le_of_not_ge hax]

/-- The sorted list of pile tops produced by left-to-right greedy patience sorting on `X`. -/
@[expose] def patiencePiles (X : List α) : List α :=
  X.foldl patienceStep []

/-- Definitional equation for `patiencePiles`. -/
theorem patiencePiles_def (X : List α) : patiencePiles X = X.foldl patienceStep [] := rfl

/-- Greedy patience sorting of the empty list produces no piles. -/
@[simp, grind =]
theorem patiencePiles_nil : patiencePiles ([] : List α) = [] := rfl

/-- Greedy patience sorting of a singleton `[x]` produces the single pile `[x]`. -/
@[simp, grind =]
theorem patiencePiles_singleton (x : α) : patiencePiles [x] = [x] := rfl

/-- Appending one element `x` applies `patienceStep` to the current patience piles. -/
theorem patiencePiles_append_singleton (X : List α) (x : α) :
    patiencePiles (X ++ [x]) = patienceStep (patiencePiles X) x := by
  simp [patiencePiles]

/-- Folding `patienceStep` preserves sortedness `List.Pairwise (· ≤ ·)`. -/
theorem pairwise_foldl_patienceStep :
    ∀ (X : List α) {A : List α}, A.Pairwise (· ≤ ·) →
      (X.foldl patienceStep A).Pairwise (· ≤ ·)
  | [], _, hA => hA
  | x :: xs, _, hA => pairwise_foldl_patienceStep xs (pairwise_patienceStep x hA)

/-- The patience pile list `patiencePiles X` is always sorted in non-decreasing order. -/
theorem pairwise_patiencePiles (X : List α) : (patiencePiles X).Pairwise (· ≤ ·) :=
  pairwise_foldl_patienceStep X Pairwise.nil

/-- The shuffled up-sequences measure $\mathrm{SUS}(X)$, equal to the number of piles produced by
greedy patience sorting on `X`. -/
@[expose] def shuffledUpSequences (X : List α) : ℕ :=
  (patiencePiles X).length

/-- Definitional equation for `shuffledUpSequences`. -/
theorem shuffledUpSequences_def (X : List α) :
    shuffledUpSequences X = (patiencePiles X).length :=
  rfl

/-- The empty list has `shuffledUpSequences` equal to `0`. -/
@[simp, grind =]
theorem shuffledUpSequences_nil : shuffledUpSequences ([] : List α) = 0 := rfl

/-- Every singleton list `[x]` has `shuffledUpSequences` equal to `1`. -/
@[simp, grind =]
theorem shuffledUpSequences_singleton (x : α) : shuffledUpSequences [x] = 1 := rfl

private theorem length_foldl_patienceStep_le :
    ∀ (X A : List α), (X.foldl patienceStep A).length ≤ A.length + X.length
  | [], A => by simp
  | x :: xs, A => by
    have hstep := length_patienceStep_le A x
    have hrest := length_foldl_patienceStep_le xs (patienceStep A x)
    simp only [foldl_cons, length_cons]
    omega

/-- The shuffled up-sequences measure of `X` never exceeds `X.length`. -/
theorem shuffledUpSequences_le_length (X : List α) : shuffledUpSequences X ≤ X.length := by
  simpa [shuffledUpSequences_def, patiencePiles_def] using length_foldl_patienceStep_le X []

end PatienceSorting

section DominanceAndOptimality

variable {α : Type*} [LinearOrder α]

/-- **Single-step pile dominance (new pile in `B`)**: if `A` and `B` are sorted with
`PilesDominate A B`, then `patienceStep A x` dominates `orderedInsert (· ≤ ·) x B`. -/
theorem pilesDominate_patienceStep_orderedInsert {x : α} {A B : List α}
    (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·)) (hdom : PilesDominate A B) :
    PilesDominate (patienceStep A x) (orderedInsert (· ≤ ·) x B) := by
  rw [patienceStep_eq_orderedInsert_removeLargestLe x hA]
  exact ((Sublist.pilesDominate (removeLargestLe_sublist x A)).trans hdom).orderedInsert x hB

/-- **Single-step pile dominance (extending a chain in `B`)**: if `A` and `B` are sorted with
`PilesDominate A B` and `RemovesOneLe x B B_rem`, then `patienceStep A x` dominates
`orderedInsert (· ≤ ·) x B_rem`. -/
theorem pilesDominate_patienceStep_of_removesOneLe {x : α} {A B B_rem : List α}
    (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·))
    (hdom : PilesDominate A B) (hrem : RemovesOneLe x B B_rem) :
    PilesDominate (patienceStep A x) (orderedInsert (· ≤ ·) x B_rem) := by
  rw [patienceStep_eq_orderedInsert_removeLargestLe x hA]
  exact (hdom.removeLargestLe hA hB hrem).orderedInsert x (hrem.pairwise hB)

/-- Effect of a single `UpSequenceStep` on `chainSignature`: either it inserts `x` into
`chainSignature P`, or it removes an element `≤ x` and inserts `x`. -/
theorem UpSequenceStep.chainSignature_eq_or_removesOneLe {x : α} :
    ∀ {P P' : List (List α)}, UpSequenceStep x P P' → (∀ C ∈ P, C ≠ []) →
      chainSignature P' = orderedInsert (· ≤ ·) x (chainSignature P) ∨
        ∃ B_rem : List α,
          RemovesOneLe x (chainSignature P) B_rem ∧
          chainSignature P' = orderedInsert (· ≤ ·) x B_rem
  | P, _, .newPile _, _ => Or.inl (chainSignature_cons_singleton x P)
  | C :: Q, _, .extendHead hne hle, _ => by
    refine Or.inr ⟨chainSignature Q, ?_, chainSignature_cons_append_singleton C x Q⟩
    rw [chainSignature_cons_ne_nil hne Q]
    exact RemovesOneLe.orderedInsert_self (hle _ (getLast_mem hne)) (chainSignature Q)
  | C :: Q, _, .extendTail hstep, hP => by
    have hC : C ≠ [] := hP C mem_cons_self
    have hQ : ∀ D ∈ Q, D ≠ [] := fun D hD ↦ hP D (mem_cons_of_mem C hD)
    rcases UpSequenceStep.chainSignature_eq_or_removesOneLe hstep hQ with h_eq | ⟨B_rem, hrem, h_eq⟩
    · refine Or.inl ?_
      rw [chainSignature_cons_ne_nil hC, h_eq, orderedInsert_comm, ← chainSignature_cons_ne_nil hC]
    · refine Or.inr ⟨orderedInsert (· ≤ ·) (C.getLast hC) B_rem, ?_, ?_⟩
      · rw [chainSignature_cons_ne_nil hC]
        exact hrem.orderedInsert (C.getLast hC) (pairwise_chainSignature Q)
      · rw [chainSignature_cons_ne_nil hC, h_eq, orderedInsert_comm]

private theorem pilesDominate_foldl_patienceStep_chainSignature :
    ∀ {X : List α} {A : List α} {P₀ P : List (List α)},
      A.Pairwise (· ≤ ·) → (∀ C ∈ P₀, C ≠ []) →
      PilesDominate A (chainSignature P₀) → IsUpSequenceSteps X P₀ P →
      PilesDominate (X.foldl patienceStep A) (chainSignature P)
  | [], _, _, _, _, _, hdom, .nil _ => hdom
  | x :: _, A, P₀, _, hA, hP₀, hdom, .cons hstep hrest => by
    rw [foldl_cons]
    refine pilesDominate_foldl_patienceStep_chainSignature
      (pairwise_patienceStep x hA) (hstep.forall_ne_nil hP₀) ?_ hrest
    rcases hstep.chainSignature_eq_or_removesOneLe hP₀ with h_eq | ⟨B_rem, hrem, h_eq⟩
    · rw [h_eq]
      exact pilesDominate_patienceStep_orderedInsert hA (pairwise_chainSignature P₀) hdom
    · rw [h_eq]
      exact pilesDominate_patienceStep_of_removesOneLe hA (pairwise_chainSignature P₀) hdom hrem

/-- **Trajectory dominance**: for any up-sequence partition `P` of `X`, `patiencePiles X`
dominates `chainSignature P`. -/
theorem pilesDominate_patiencePiles_chainSignature {X : List α} {P : List (List α)}
    (hP : IsUpSequencePartition X P) :
    PilesDominate (patiencePiles X) (chainSignature P) :=
  pilesDominate_foldl_patienceStep_chainSignature Pairwise.nil (by simp)
    (by simp [chainSignature_nil]) hP

/-- Every up-sequence partition of `X` has at least `shuffledUpSequences X` chains. -/
theorem shuffledUpSequences_le_length_of_isUpSequencePartition {X : List α} {P : List (List α)}
    (hP : IsUpSequencePartition X P) : shuffledUpSequences X ≤ P.length := by
  have hdom := pilesDominate_patiencePiles_chainSignature hP
  simpa [shuffledUpSequences_def, length_chainSignature_of_forall_ne_nil hP.forall_ne_nil] using
    hdom.length_le

private theorem exists_upSequenceStep_patienceStep (x : α) :
    ∀ {A : List α} {P : List (List α)},
      A.Pairwise (· ≤ ·) → (∀ C ∈ P, C.Pairwise (· ≤ ·)) →
      P.map _root_.List.getLast? = A.map some →
      ∃ P' : List (List α),
        UpSequenceStep x P P' ∧ P'.map _root_.List.getLast? = (patienceStep A x).map some
  | [], [], _, _, _ => ⟨[[x]], .newPile [], rfl⟩
  | [], _ :: _, _, _, hend => by simp at hend
  | _ :: _, [], _, _, hend => by simp at hend
  | a :: as, C :: Q, hA, hP, hend => by
    simp only [map_cons, cons.injEq] at hend
    obtain ⟨hC_last, hQ_last⟩ := hend
    have hC_ne : C ≠ [] := fun hnil ↦ by simp [hnil] at hC_last
    have hC_pair : C.Pairwise (· ≤ ·) := hP C mem_cons_self
    have hQ_pair : ∀ D ∈ Q, D.Pairwise (· ≤ ·) := fun D hD ↦ hP D (mem_cons_of_mem C hD)
    have hC_le_a : ∀ y ∈ C, y ≤ a := fun y hy ↦ by
      have hlast : C.getLast hC_ne = a := by
        simpa [getLast?_eq_some_getLast hC_ne] using hC_last
      exact hlast ▸ hC_pair.rel_getLast hy
    by_cases hax : a ≤ x
    · have hC_le_x : ∀ y ∈ C, y ≤ x := fun y hy ↦ le_trans (hC_le_a y hy) hax
      cases as with
      | nil =>
        cases Q with
        | nil =>
          refine ⟨[C ++ [x]], .extendHead hC_ne hC_le_x, ?_⟩
          simp [patienceStep_singleton, hax, getLast?_append]
        | cons _ _ => simp at hQ_last
      | cons b bs =>
        by_cases hbx : b ≤ x
        · obtain ⟨Q', hstep_Q, hQ'_last⟩ :=
            exists_upSequenceStep_patienceStep x (pairwise_cons.mp hA).2 hQ_pair hQ_last
          refine ⟨C :: Q', .extendTail hstep_Q, ?_⟩
          simp [patienceStep_cons_cons, hax, hbx, hC_last, hQ'_last]
        · refine ⟨(C ++ [x]) :: Q, .extendHead hC_ne hC_le_x, ?_⟩
          simp [patienceStep_cons_cons, hax, hbx, getLast?_append, hQ_last]
    · refine ⟨[x] :: C :: Q, .newPile (C :: Q), ?_⟩
      cases as <;> simp [hax, hC_last, hQ_last]

private theorem exists_isUpSequenceSteps_foldl_patienceStep :
    ∀ (X : List α) {A : List α} {P : List (List α)},
      A.Pairwise (· ≤ ·) → (∀ C ∈ P, C.Pairwise (· ≤ ·)) →
      P.map _root_.List.getLast? = A.map some →
      ∃ P' : List (List α),
        IsUpSequenceSteps X P P' ∧
        P'.map _root_.List.getLast? = (X.foldl patienceStep A).map some
  | [], _, P, _, _, hend => ⟨P, .nil P, hend⟩
  | x :: xs, A, P, hA, hP, hend => by
    obtain ⟨P₁, hstep, hend₁⟩ := exists_upSequenceStep_patienceStep x hA hP hend
    obtain ⟨P₂, hrest, hend₂⟩ :=
      exists_isUpSequenceSteps_foldl_patienceStep xs
        (pairwise_patienceStep x hA) (hstep.forall_pairwise hP) hend₁
    exact ⟨P₂, .cons hstep hrest, hend₂⟩

/-- **Greedy realization**: every sequence `X` admits an up-sequence partition `P` of length
`shuffledUpSequences X`. -/
theorem exists_isUpSequencePartition_patiencePiles (X : List α) :
    ∃ P : List (List α), IsUpSequencePartition X P ∧ P.length = shuffledUpSequences X := by
  obtain ⟨P, hP, hend⟩ :=
    exists_isUpSequenceSteps_foldl_patienceStep X (A := []) (P := []) Pairwise.nil (by simp) rfl
  exact ⟨P, hP, by
    simpa [shuffledUpSequences_def, patiencePiles_def] using congr_arg length hend⟩

/-- **Optimality of patience sorting**: `X` admits a `k`-up-sequence cover if and only if
`shuffledUpSequences X ≤ k`. -/
theorem isUpSequenceCover_iff {k : ℕ} {X : List α} :
    IsUpSequenceCover k X ↔ shuffledUpSequences X ≤ k := by
  constructor
  · rintro ⟨P, hP, hlen⟩
    exact (shuffledUpSequences_le_length_of_isUpSequencePartition hP).trans hlen
  · intro hk
    obtain ⟨P, hP, hlen⟩ := exists_isUpSequencePartition_patiencePiles X
    exact ⟨P, hP, hlen ▸ hk⟩

end DominanceAndOptimality

section DecreasingAndWitnesses

section Decreasing

variable {α : Type*} [LinearOrder α]

private theorem foldl_patienceStep_of_pairwise_gt :
    ∀ {X A : List α}, X.Pairwise (· > ·) → (∀ x ∈ X, ∀ a ∈ A, x < a) →
      X.foldl patienceStep A = X.reverse ++ A
  | [], _, _, _ => by simp
  | x :: xs, A, hX, hgt => by
    obtain ⟨hx_gt, hxs⟩ := pairwise_cons.mp hX
    have hstep : patienceStep A x = x :: A :=
      patienceStep_eq_cons_of_forall_gt A x (hgt x mem_cons_self)
    have hgt' : ∀ y ∈ xs, ∀ a ∈ x :: A, y < a := fun y hy a ha ↦ by
      rcases mem_cons.mp ha with rfl | ha' <;>
        [exact hx_gt y hy; exact hgt y (mem_cons_of_mem x hy) a ha']
    rw [foldl_cons, hstep, foldl_patienceStep_of_pairwise_gt hxs hgt', reverse_cons, append_assoc,
      singleton_append]

/-- For a strictly decreasing sequence `X`, `patiencePiles X = X.reverse`. -/
theorem patiencePiles_eq_reverse_of_pairwise_gt {X : List α} (hX : X.Pairwise (· > ·)) :
    patiencePiles X = X.reverse := by
  rw [patiencePiles_def, foldl_patienceStep_of_pairwise_gt hX (by simp), append_nil]

/-- For a strictly decreasing sequence `X`, `shuffledUpSequences X = X.length`. -/
theorem shuffledUpSequences_eq_length_of_pairwise_gt {X : List α} (hX : X.Pairwise (· > ·)) :
    shuffledUpSequences X = X.length := by
  rw [shuffledUpSequences_def, patiencePiles_eq_reverse_of_pairwise_gt hX, length_reverse]

end Decreasing

/-- For every `k : ℕ`, `[k, k - 1, ..., 1]` has `shuffledUpSequences` equal to `k`. -/
theorem shuffledUpSequences_reverse_range_add_one (k : ℕ) :
    shuffledUpSequences ((range k).reverse.map (· + 1)) = k := by
  have hlt : ((range k).reverse.map (· + 1)).Pairwise (· > ·) := by
    rw [pairwise_map, pairwise_reverse]
    exact pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1
  rw [shuffledUpSequences_eq_length_of_pairwise_gt hlt, length_map, length_reverse, length_range]

/-- Concrete evaluation on `[2, 4, 3, 1]`: `shuffledUpSequences [2, 4, 3, 1] = 3`. -/
theorem shuffledUpSequences_two_four_three_one :
    shuffledUpSequences ([2, 4, 3, 1] : List ℕ) = 3 :=
  rfl

/-- Positive non-vacuity witness for `PilesDominate` on `List ℕ`. -/
theorem exists_pilesDominate : ∃ A B : List ℕ, PilesDominate A B :=
  ⟨[1, 3], [0, 2, 3], .skip (.cons (by decide) (.cons (by decide) .nil))⟩

/-- Negative non-tautology witness for `PilesDominate` on `List ℕ`. -/
theorem exists_not_pilesDominate : ∃ A B : List ℕ, ¬ PilesDominate A B :=
  ⟨[2, 3], [1], fun h ↦ by have hlen := h.length_le; simp at hlen⟩

/-- Positive non-vacuity witness for `RemovesOneLe` on `List ℕ`. -/
theorem exists_removesOneLe : ∃ x : ℕ, ∃ B B' : List ℕ, RemovesOneLe x B B' :=
  ⟨3, [1, 2, 4], [1, 4], .tail (.head (by decide))⟩

/-- Negative non-tautology witness for `RemovesOneLe` on `List ℕ`. -/
theorem exists_not_removesOneLe : ∃ x : ℕ, ∃ B B' : List ℕ, ¬ RemovesOneLe x B B' :=
  ⟨2, [3, 4], [4], fun h ↦ by obtain ⟨b, hb, hbx⟩ := h.exists_le; simp at hb; omega⟩

/-- Positive non-vacuity witness for `IsUpSequencePartition` on `List ℕ`. -/
theorem exists_isUpSequencePartition :
    ∃ (X : List ℕ) (P : List (List ℕ)), IsUpSequencePartition X P :=
  ⟨[2, 4, 3, 1], _, isUpSequencePartition_map_singleton [2, 4, 3, 1]⟩

/-- Negative non-tautology witness for `IsUpSequencePartition` on `List ℕ`. -/
theorem exists_not_isUpSequencePartition :
    ∃ (X : List ℕ) (P : List (List ℕ)), ¬ IsUpSequencePartition X P :=
  ⟨[2, 4, 3, 1], [[2, 4]], fun h ↦ by
    have hle := shuffledUpSequences_le_length_of_isUpSequencePartition h
    rw [shuffledUpSequences_two_four_three_one] at hle; simp at hle⟩

/-- Positive non-vacuity witness for `IsUpSequenceCover` on `List ℕ`. -/
theorem exists_isUpSequenceCover : ∃ X : List ℕ, IsUpSequenceCover 3 X :=
  ⟨[2, 4, 3, 1], isUpSequenceCover_iff.mpr (by rw [shuffledUpSequences_two_four_three_one])⟩

/-- Negative non-tautology witness for `IsUpSequenceCover` on `List ℕ`. -/
theorem exists_not_isUpSequenceCover : ∃ X : List ℕ, ¬ IsUpSequenceCover 2 X :=
  ⟨[2, 4, 3, 1], fun h ↦ by
    have hle := isUpSequenceCover_iff.mp h
    rw [shuffledUpSequences_two_four_three_one] at hle; omega⟩

end DecreasingAndWitnesses

end PaperLib.List
