module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sequential Shelf-Shuffling Machine, Stable Label Sorting, and Output Distributions

This module formalizes the Diaconis–Fulman–Holmes physical sequential $m$-shelf shuffling machine
for a deck of $n$ distinct cards, both in its $p$-biased form ($p \in [0, 1]$) and in its unbiased
form ($p = 1/2$), establishes its exact equivalence with $2m$-label stable sorting, characterizes
the fiber of valid $2m$-label assignments for a given output permutation $w \in \mathfrak{S}_n$,
and constructs the resulting output probability mass functions on `Equiv.Perm (Fin n)`.

## Main definitions

- `PaperLib.ShelfShuffle.placeCardOnShelf`, `PaperLib.ShelfShuffle.concatShelves`,
  `PaperLib.ShelfShuffle.runShelfMachine`, `PaperLib.ShelfShuffle.shelfMachinePerm`: physical
  sequential $m$-shelf shuffling machine processing cards in decreasing order
  $n-1, n-2, \dots, 0$ and returning the output permutation in `Equiv.Perm (Fin n)`.
- `PaperLib.ShelfShuffle.choiceEquivLabel`, `PaperLib.ShelfShuffle.labelSortKey`,
  `PaperLib.ShelfShuffle.labelShufflePerm`: canonical bijection `(Fin m × Bool) ≃ Fin (2 * m)`,
  injective lexicographic sort key with increasing order on even (top) labels and decreasing order
  on odd (bottom) labels, and the resulting stable-sorting permutation.
- `PaperLib.ShelfShuffle.choiceStepPMF`, `PaperLib.ShelfShuffle.choiceTuplePMF`,
  `PaperLib.ShelfShuffle.biasedShelfShufflePMF`, `PaperLib.ShelfShuffle.shelfShufflePMF`,
  `PaperLib.ShelfShuffle.labelTuplePMF`, `PaperLib.ShelfShuffle.labelShufflePMF`: biased and
  unbiased shelf-shuffling probability mass functions on `Equiv.Perm (Fin n)`.

## Main results

- `PaperLib.ShelfShuffle.strictMono_labelSortKey_comp_labelShufflePerm`,
  `PaperLib.ShelfShuffle.eq_labelShufflePerm_iff`, `PaperLib.ShelfShuffle.labelShufflePerm_eq_iff`:
  exact monotonicity and adjacent-entry fiber characterizations of `labelShufflePerm`.
- `PaperLib.ShelfShuffle.shelfMachinePerm_eq_labelShufflePerm`: exact identity between the physical
  sequential $m$-shelf machine and $2m$-label stable sorting.
- `PaperLib.ShelfShuffle.shelfShufflePMF_eq_labelShufflePMF`,
  `PaperLib.ShelfShuffle.shelfShufflePMF_apply_toReal`,
  `PaperLib.ShelfShuffle.biasedShelfShufflePMF_half`,
  `PaperLib.ShelfShuffle.biasedShelfShufflePMF_apply_toReal`,
  `PaperLib.ShelfShuffle.sum_card_labelShufflePerm_fiber`: distributional equivalence between the
  unbiased physical machine and uniform $2m$-label sorting, explicit real probability formulas, and
  fiber normalization via `PMF.sum_toReal_eq_one`.

## References

- P. Diaconis, J. Fulman, and S. Holmes, *Analysis of casino shelf shuffling machines*,
  Ann. Appl. Probab. 23 (2013), no. 4, 1692–1720, DOI `10.1214/12-aap884`.
- D. Bayer and P. Diaconis, *Trailing the Dovetail Shuffle to its Lair*,
  Ann. Appl. Probab. 2 (1992), no. 2, 294–313, DOI `10.1214/aoap/1177005705`.
- D. B. Wilson, *Mixing times of lozenge tiling and card shuffling Markov chains*,
  Ann. Appl. Probab. 14 (2004), no. 1, 274–325, DOI `10.1214/aoap/1075828054`.
- D. Levin, Y. Peres, and E. Wilmer, *Markov Chains and Mixing Times*,
  American Mathematical Society, 2008, DOI `10.1090/mbk/058`.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022,
  DOI `10.1201/9780429274107`.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.ShelfShuffle

/-! ### Physical sequential $m$-shelf machine -/

section PhysicalMachine

/-- Place a card `x` onto shelf `s` of an $m$-shelf state: at the head of shelf `s` when
`isBottom = false` (top) and at the end of shelf `s` when `isBottom = true` (bottom), leaving all
other shelves unchanged. -/
def placeCardOnShelf {m : ℕ} {α : Type*} (shelves : Fin m → List α) (s : Fin m)
    (isBottom : Bool) (x : α) : Fin m → List α :=
  Function.update shelves s (if isBottom then shelves s ++ [x] else x :: shelves s)

lemma placeCardOnShelf_def {m : ℕ} {α : Type*} (shelves : Fin m → List α) (s : Fin m)
    (isBottom : Bool) (x : α) :
    placeCardOnShelf shelves s isBottom x =
      Function.update shelves s (if isBottom then shelves s ++ [x] else x :: shelves s) := by
  unfold placeCardOnShelf; rfl

@[simp, grind =]
lemma placeCardOnShelf_self {m : ℕ} {α : Type*} (shelves : Fin m → List α) (s : Fin m)
    (isBottom : Bool) (x : α) :
    placeCardOnShelf shelves s isBottom x s =
      if isBottom then shelves s ++ [x] else x :: shelves s := by
  rw [placeCardOnShelf_def, Function.update_self]

lemma placeCardOnShelf_self_false {m : ℕ} {α : Type*} (shelves : Fin m → List α) (s : Fin m)
    (x : α) :
    placeCardOnShelf shelves s false x s = x :: shelves s := by
  simp

lemma placeCardOnShelf_self_true {m : ℕ} {α : Type*} (shelves : Fin m → List α) (s : Fin m)
    (x : α) :
    placeCardOnShelf shelves s true x s = shelves s ++ [x] := by
  simp

@[simp, grind =]
lemma placeCardOnShelf_of_ne {m : ℕ} {α : Type*} (shelves : Fin m → List α) {s t : Fin m}
    (h : t ≠ s) (isBottom : Bool) (x : α) :
    placeCardOnShelf shelves s isBottom x t = shelves t := by
  rw [placeCardOnShelf_def, Function.update_of_ne h]

/-- Concatenate the $m$ shelves in increasing shelf order $0, 1, \dots, m - 1$. -/
def concatShelves {m : ℕ} {α : Type*} (shelves : Fin m → List α) : List α :=
  (List.finRange m).flatMap shelves

lemma concatShelves_def {m : ℕ} {α : Type*} (shelves : Fin m → List α) :
    concatShelves shelves = (List.finRange m).flatMap shelves := by
  unfold concatShelves; rfl

@[simp, grind =]
lemma concatShelves_empty {m : ℕ} {α : Type*} :
    concatShelves (fun _ : Fin m ↦ ([] : List α)) = [] := by
  simp [concatShelves]

/-- Placing a card `x` on any shelf (top or bottom) inserts `x` into the multiset of cards in
`concatShelves shelves`. -/
theorem concatShelves_placeCardOnShelf_perm {m : ℕ} {α : Type*} (shelves : Fin m → List α)
    (s : Fin m) (isBottom : Bool) (x : α) :
    (concatShelves (placeCardOnShelf shelves s isBottom x)).Perm (x :: concatShelves shelves) := by
  classical
  rw [List.perm_iff_count]
  intro y
  rw [List.count_cons]
  simp only [concatShelves, List.count_flatMap, ← Fin.sum_univ_def, Function.comp_apply]
  have hsplit : ∀ f : Fin m → ℕ, ∑ t : Fin m, f t = f s + ∑ t ∈ Finset.univ.erase s, f t :=
    fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ s)).symm
  rw [hsplit, hsplit (fun t ↦ (shelves t).count y)]
  have hrest :
      ∑ t ∈ Finset.univ.erase s, (placeCardOnShelf shelves s isBottom x t).count y =
        ∑ t ∈ Finset.univ.erase s, (shelves t).count y := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [placeCardOnShelf_of_ne shelves (Finset.ne_of_mem_erase ht)]
  rw [hrest, placeCardOnShelf_self]
  cases isBottom <;>
    simp [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Run the physical sequential $m$-shelf machine on $n$ cards labeled $0, \dots, n - 1$, processing
them in decreasing order $n - 1, n - 2, \dots, 0$ according to `choices` and concatenating the
resulting shelves in shelf order. -/
def runShelfMachine {n m : ℕ} (choices : Fin n → Fin m × Bool) : List (Fin n) :=
  concatShelves <|
    (List.finRange n).reverse.foldl
      (fun shelves c ↦ placeCardOnShelf shelves (choices c).1 (choices c).2 c)
      (fun _ ↦ [])

lemma runShelfMachine_def {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    runShelfMachine choices =
      concatShelves
        ((List.finRange n).reverse.foldl
          (fun shelves c ↦ placeCardOnShelf shelves (choices c).1 (choices c).2 c)
          (fun _ ↦ [])) := by
  unfold runShelfMachine; rfl

private lemma foldl_placeCardOnShelf_apply {n m : ℕ} (choices : Fin n → Fin m × Bool)
    (l : List (Fin n)) (shelves : Fin m → List (Fin n)) (s : Fin m) :
    (l.foldl (fun sh c ↦ placeCardOnShelf sh (choices c).1 (choices c).2 c) shelves) s =
      (l.filter fun c ↦ decide (choices c = (s, false))).reverse ++ shelves s ++
        (l.filter fun c ↦ decide (choices c = (s, true))) := by
  induction l generalizing shelves with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih]
    rcases hcs : choices c with ⟨sc, bc⟩
    by_cases hsc : sc = s
    · subst hsc
      cases bc
      · simp [hcs, List.reverse_cons, List.append_assoc]
      · simp [hcs, List.append_assoc]
    · have h1 : ¬(sc, bc) = (s, false) := fun h ↦ hsc (congrArg Prod.fst h)
      have h2 : ¬(sc, bc) = (s, true) := fun h ↦ hsc (congrArg Prod.fst h)
      simp [hcs, placeCardOnShelf_of_ne _ (Ne.symm hsc), h1, h2]

private lemma concatShelves_foldl_placeCardOnShelf_perm {n m : ℕ}
    (choices : Fin n → Fin m × Bool) (l : List (Fin n)) (shelves : Fin m → List (Fin n)) :
    (concatShelves
        (l.foldl (fun sh c ↦ placeCardOnShelf sh (choices c).1 (choices c).2 c) shelves)).Perm
      (l ++ concatShelves shelves) := by
  induction l generalizing shelves with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have hstep :=
      (concatShelves_placeCardOnShelf_perm shelves (choices c).1 (choices c).2 c).append_left cs
    exact hstep.trans List.perm_middle

/-- The output list of `runShelfMachine choices` is a permutation of `List.finRange n`. -/
theorem runShelfMachine_perm {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    (runShelfMachine choices).Perm (List.finRange n) := by
  rw [runShelfMachine_def]
  have h1 := concatShelves_foldl_placeCardOnShelf_perm choices (List.finRange n).reverse
    (fun _ ↦ [])
  simp only [concatShelves_empty, List.append_nil] at h1
  exact h1.trans (List.reverse_perm (List.finRange n))

/-- The output list of `runShelfMachine choices` has length `n`. -/
@[simp, grind =]
theorem runShelfMachine_length {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    (runShelfMachine choices).length = n := by
  rw [(runShelfMachine_perm choices).length_eq, List.length_finRange]

/-- The output list of `runShelfMachine choices` has no duplicate cards. -/
theorem runShelfMachine_nodup {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    (runShelfMachine choices).Nodup :=
  (runShelfMachine_perm choices).nodup_iff.mpr (List.nodup_finRange n)

/-- The output permutation in `Equiv.Perm (Fin n)` produced by the physical sequential $m$-shelf
machine for a sequence of card choices `choices : Fin n → Fin m × Bool`. -/
def shelfMachinePerm {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    Equiv.Perm (Fin n) where
  toFun i := (runShelfMachine choices)[i.val]'(by rw [runShelfMachine_length]; exact i.isLt)
  invFun c :=
    ⟨(runShelfMachine choices).idxOf c,
      lt_of_lt_of_eq
        (List.idxOf_lt_length_of_mem
          ((runShelfMachine_perm choices).mem_iff.mpr (List.mem_finRange c)))
        (runShelfMachine_length choices)⟩
  left_inv i := by
    apply Fin.ext
    exact (runShelfMachine_nodup choices).idxOf_getElem i.val
      (by rw [runShelfMachine_length]; exact i.isLt)
  right_inv c := by
    dsimp only
    exact List.getElem_idxOf
      (List.idxOf_lt_length_of_mem
        ((runShelfMachine_perm choices).mem_iff.mpr (List.mem_finRange c)))

@[simp, grind =]
lemma shelfMachinePerm_apply {n m : ℕ} (choices : Fin n → Fin m × Bool) (i : Fin n) :
    shelfMachinePerm choices i =
      (runShelfMachine choices)[i.val]'(by rw [runShelfMachine_length]; exact i.isLt) := by
  unfold shelfMachinePerm; rfl

/-- Converting `shelfMachinePerm choices` back to a list recovers `runShelfMachine choices`. -/
theorem ofFn_shelfMachinePerm {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    List.ofFn (shelfMachinePerm choices) = runShelfMachine choices := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp

end PhysicalMachine

/-! ### $2m$-label stable sorting and equivalence with the physical machine -/

section LabelSorting

/-- Canonical bijection `(Fin m × Bool) ≃ Fin (2 * m)` mapping top of shelf `s` (`(s, false)`) to
the even label `2 * s` and bottom of shelf `s` (`(s, true)`) to the odd label `2 * s + 1`. -/
def choiceEquivLabel (m : ℕ) : (Fin m × Bool) ≃ Fin (2 * m) where
  toFun p :=
    ⟨2 * p.1.val + if p.2 then 1 else 0, by have := p.1.isLt; cases p.2 <;> dsimp <;> omega⟩
  invFun k := (⟨k.val / 2, by have := k.isLt; omega⟩, decide (k.val % 2 = 1))
  left_inv := by
    rintro ⟨⟨s, hs⟩, b⟩
    cases b <;> ext <;> simp; omega
  right_inv := by
    rintro ⟨k, hk⟩
    ext
    dsimp
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

@[simp, grind =]
lemma choiceEquivLabel_apply (m : ℕ) (p : Fin m × Bool) :
    choiceEquivLabel m p =
      ⟨2 * p.1.val + if p.2 then 1 else 0,
        by have := p.1.isLt; cases p.2 <;> dsimp <;> omega⟩ := by
  unfold choiceEquivLabel; rfl

@[simp, grind =]
lemma choiceEquivLabel_symm_apply (m : ℕ) (k : Fin (2 * m)) :
    (choiceEquivLabel m).symm k =
      (⟨k.val / 2, by have := k.isLt; omega⟩, decide (k.val % 2 = 1)) := by
  unfold choiceEquivLabel; rfl

lemma choiceEquivLabel_apply_false (m : ℕ) (s : Fin m) :
    choiceEquivLabel m (s, false) = ⟨2 * s.val, by have := s.isLt; omega⟩ := by
  ext
  simp

lemma choiceEquivLabel_apply_true (m : ℕ) (s : Fin m) :
    choiceEquivLabel m (s, true) = ⟨2 * s.val + 1, by have := s.isLt; omega⟩ := by
  ext
  simp

lemma choiceEquivLabel_val_mod_two (m : ℕ) (p : Fin m × Bool) :
    (choiceEquivLabel m p).val % 2 = if p.2 then 1 else 0 := by
  rcases p with ⟨s, b⟩
  cases b <;> simp

/-- Lexicographic sorting key for $2m$-label shelf sorting: cards are ordered primarily by their
label `a c : Fin (2 * m)`, with ties broken increasingly (`+(c.val : ℤ)`) for even (top) labels and
decreasingly (`-(c.val : ℤ)`) for odd (bottom) labels. -/
def labelSortKey {n m : ℕ} (a : Fin n → Fin (2 * m)) (c : Fin n) : Fin (2 * m) ×ₗ ℤ :=
  toLex (a c, if (a c).val % 2 = 0 then (c.val : ℤ) else -(c.val : ℤ))

lemma labelSortKey_def {n m : ℕ} (a : Fin n → Fin (2 * m)) (c : Fin n) :
    labelSortKey a c =
      toLex (a c, if (a c).val % 2 = 0 then (c.val : ℤ) else -(c.val : ℤ)) := by
  unfold labelSortKey; rfl

@[simp, grind =]
lemma ofLex_labelSortKey_fst {n m : ℕ} (a : Fin n → Fin (2 * m)) (c : Fin n) :
    (ofLex (labelSortKey a c)).1 = a c := by
  unfold labelSortKey; rfl

@[simp, grind =]
lemma ofLex_labelSortKey_snd {n m : ℕ} (a : Fin n → Fin (2 * m)) (c : Fin n) :
    (ofLex (labelSortKey a c)).2 = if (a c).val % 2 = 0 then (c.val : ℤ) else -(c.val : ℤ) := by
  unfold labelSortKey; rfl

/-- The lexicographic sort key `labelSortKey a` is injective on `Fin n`. -/
theorem labelSortKey_injective {n m : ℕ} (a : Fin n → Fin (2 * m)) :
    Function.Injective (labelSortKey a) := by
  intro c₁ c₂ h
  have hfst : a c₁ = a c₂ := congrArg (fun x ↦ (ofLex x).1) h
  have hsnd :
      (if (a c₁).val % 2 = 0 then (c₁.val : ℤ) else -(c₁.val : ℤ)) =
        (if (a c₂).val % 2 = 0 then (c₂.val : ℤ) else -(c₂.val : ℤ)) :=
    congrArg (fun x ↦ (ofLex x).2) h
  rw [hfst] at hsnd
  split_ifs at hsnd <;> apply Fin.ext <;> omega

/-- Explicit comparison characterization of `labelSortKey a`. -/
theorem labelSortKey_lt_iff {n m : ℕ} (a : Fin n → Fin (2 * m)) (c₁ c₂ : Fin n) :
    labelSortKey a c₁ < labelSortKey a c₂ ↔
      a c₁ < a c₂ ∨ (a c₁ = a c₂ ∧ if (a c₁).val % 2 = 0 then c₁ < c₂ else c₂ < c₁) := by
  rw [labelSortKey_def, labelSortKey_def, Prod.Lex.toLex_lt_toLex]
  refine or_congr_right ?_
  refine and_congr_right fun h ↦ ?_
  dsimp only at h ⊢
  rw [h]
  split_ifs
  · exact Int.ofNat_lt.trans Fin.lt_def.symm
  · rw [neg_lt_neg_iff]
    exact Int.ofNat_lt.trans Fin.lt_def.symm

/-- The output permutation in `Equiv.Perm (Fin n)` obtained by sorting `Fin n` by
`labelSortKey a`. -/
def labelShufflePerm {n m : ℕ} (a : Fin n → Fin (2 * m)) : Equiv.Perm (Fin n) :=
  Tuple.sort (labelSortKey a)

lemma labelShufflePerm_def {n m : ℕ} (a : Fin n → Fin (2 * m)) :
    labelShufflePerm a = Tuple.sort (labelSortKey a) := by
  unfold labelShufflePerm; rfl

/-- Composing `labelSortKey a` with `labelShufflePerm a` yields a strictly increasing function. -/
theorem strictMono_labelSortKey_comp_labelShufflePerm {n m : ℕ} (a : Fin n → Fin (2 * m)) :
    StrictMono (labelSortKey a ∘ labelShufflePerm a) :=
  (Tuple.monotone_sort (labelSortKey a)).strictMono_of_injective <|
    (labelSortKey_injective a).comp (labelShufflePerm a).injective

/-- A permutation `w` equals `labelShufflePerm a` if and only if `labelSortKey a ∘ w` is strictly
increasing. -/
theorem eq_labelShufflePerm_iff {n m : ℕ} (a : Fin n → Fin (2 * m)) (w : Equiv.Perm (Fin n)) :
    w = labelShufflePerm a ↔ StrictMono (labelSortKey a ∘ w) := by
  constructor
  · rintro rfl
    exact strictMono_labelSortKey_comp_labelShufflePerm a
  · intro hw
    have hcomp : labelSortKey a ∘ w = labelSortKey a ∘ labelShufflePerm a :=
      Tuple.unique_monotone hw.monotone (Tuple.monotone_sort (labelSortKey a))
    exact Equiv.ext fun i ↦ labelSortKey_injective a (congrFun hcomp i)

private lemma strictMono_fin_iff_adjacent {n : ℕ} {α : Type*} [Preorder α] (f : Fin n → α) :
    StrictMono f ↔ ∀ (i : Fin n) (hi : i.val + 1 < n), f i < f ⟨i.val + 1, hi⟩ := by
  constructor
  · intro hf i hi
    exact hf (Nat.lt_succ_self i.val)
  · intro hadj i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
    induction k generalizing j with
    | zero =>
      have hj : j = ⟨i.val + 1, by have := j.isLt; omega⟩ := Fin.ext (by omega)
      rw [hj]
      exact hadj i (by have := j.isLt; omega)
    | succ k ih =>
      have hj' : i.val + 1 + k < n := by have := j.isLt; omega
      let j' : Fin n := ⟨i.val + 1 + k, hj'⟩
      have h1 : f i < f j' :=
        ih (j := j') (by simp only [j', Fin.lt_def]; omega) (by simp only [j']; omega)
      have hj : j = ⟨j'.val + 1, by have := j.isLt; simp only [j']; omega⟩ :=
        Fin.ext (by simp only [j']; omega)
      rw [hj]
      exact lt_trans h1 (hadj j' (by have := j.isLt; simp only [j']; omega))

/-- Adjacent-entry fiber characterization of `labelShufflePerm`: a label assignment
`a : Fin n → Fin (2 * m)` yields output permutation `w` if and only if adjacent entries along `w`
have nondecreasing labels, with ties broken increasingly on even labels and decreasingly on odd
labels. -/
theorem labelShufflePerm_eq_iff {n m : ℕ} (a : Fin n → Fin (2 * m)) (w : Equiv.Perm (Fin n)) :
    labelShufflePerm a = w ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        a (w i) ≤ a (w ⟨i.val + 1, hi⟩) ∧
          (a (w i) = a (w ⟨i.val + 1, hi⟩) →
            if (a (w i)).val % 2 = 0 then w i < w ⟨i.val + 1, hi⟩
            else w ⟨i.val + 1, hi⟩ < w i) := by
  rw [eq_comm, eq_labelShufflePerm_iff, strictMono_fin_iff_adjacent]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  change labelSortKey a (w i) < labelSortKey a (w ⟨i.val + 1, hi⟩) ↔ _
  rw [labelSortKey_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hcmp⟩)
    · exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    · exact ⟨heq.le, fun _ ↦ hcmp⟩
  · rintro ⟨hle, himp⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, himp heq⟩

private lemma pairwise_runShelfMachine_labelSortKey {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    (runShelfMachine choices).Pairwise
      (fun c₁ c₂ ↦
        labelSortKey (choiceEquivLabel m ∘ choices) c₁ <
          labelSortKey (choiceEquivLabel m ∘ choices) c₂) := by
  have hshelf : ∀ s : Fin m,
      ((List.finRange n).reverse.foldl
        (fun shelves c ↦ placeCardOnShelf shelves (choices c).1 (choices c).2 c)
        (fun _ ↦ [])) s =
        ((List.finRange n).filter fun c ↦ decide (choices c = (s, false))) ++
          ((List.finRange n).filter fun c ↦ decide (choices c = (s, true))).reverse := by
    intro s
    have h := foldl_placeCardOnShelf_apply choices (List.finRange n).reverse (fun _ ↦ []) s
    simpa [List.filter_reverse] using h
  rw [runShelfMachine_def, concatShelves_def, List.pairwise_flatMap]
  refine ⟨fun s _ ↦ ?_, ?_⟩
  · rw [hshelf s, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hlt : ((List.finRange n).filter fun c ↦ decide (choices c = (s, false))).Pairwise
          (· < ·) :=
        (List.pairwise_lt_finRange n).filter _
      refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ h12 ↦ ?_) hlt
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁ hc₂
      rw [labelSortKey_lt_iff]
      refine Or.inr ⟨by simp [hc₁, hc₂], ?_⟩
      have heven : ((choiceEquivLabel m ∘ choices) c₁).val % 2 = 0 := by simp [hc₁]
      simpa only [heven, ite_true] using h12
    · have hgt : ((List.finRange n).filter fun c ↦ decide (choices c = (s, true))).reverse.Pairwise
          (fun c₁ c₂ ↦ c₂ < c₁) := by
        rw [List.pairwise_reverse]
        exact (List.pairwise_lt_finRange n).filter _
      refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ h21 ↦ ?_) hgt
      simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hc₁ hc₂
      rw [labelSortKey_lt_iff]
      refine Or.inr ⟨by simp [hc₁, hc₂], ?_⟩
      have hodd : ((choiceEquivLabel m ∘ choices) c₁).val % 2 ≠ 0 := by
        simp only [Function.comp_apply, hc₁, choiceEquivLabel_apply, ite_true]
        omega
      simpa only [hodd, ite_false] using h21
    · intro c₁ hc₁ c₂ hc₂
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁
      simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hc₂
      rw [labelSortKey_lt_iff]
      left
      simp [hc₁, hc₂, Fin.lt_def]
  · refine (List.pairwise_lt_finRange m).imp fun {s₁ s₂} hs c₁ hc₁ c₂ hc₂ ↦ ?_
    have hmem_shelf : ∀ {s : Fin m} {c : Fin n},
        c ∈ ((List.finRange n).reverse.foldl
            (fun shelves c ↦ placeCardOnShelf shelves (choices c).1 (choices c).2 c)
            (fun _ ↦ [])) s →
          (choices c).1 = s := by
      intro s c hc
      rw [hshelf s, List.mem_append] at hc
      rcases hc with h | h
      · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
        exact congrArg Prod.fst h
      · simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at h
        exact congrArg Prod.fst h
    have hs₁ : (choices c₁).1 = s₁ := hmem_shelf hc₁
    have hs₂ : (choices c₂).1 = s₂ := hmem_shelf hc₂
    rw [labelSortKey_lt_iff]
    left
    simp only [Function.comp_apply, choiceEquivLabel_apply, Fin.lt_def, hs₁, hs₂]
    have _hs' : s₁.val < s₂.val := hs
    cases (choices c₁).2 <;> cases (choices c₂).2 <;> dsimp <;> omega

/-- The physical sequential $m$-shelf machine coincides pointwise with $2m$-label stable sorting
under the canonical shelf-side bijection `choiceEquivLabel m`. -/
theorem shelfMachinePerm_eq_labelShufflePerm {n m : ℕ} (choices : Fin n → Fin m × Bool) :
    shelfMachinePerm choices = labelShufflePerm (choiceEquivLabel m ∘ choices) := by
  rw [eq_labelShufflePerm_iff]
  intro i j hij
  have hp := List.pairwise_iff_getElem.mp (pairwise_runShelfMachine_labelSortKey choices)
  simpa only [Function.comp_apply, shelfMachinePerm_apply] using
    hp i.val j.val (by rw [runShelfMachine_length]; exact i.isLt)
      (by rw [runShelfMachine_length]; exact j.isLt) hij

end LabelSorting

/-! ### Shelf-shuffling probability mass functions -/

section ProbabilityMassFunctions

noncomputable section

private lemma choiceStepWeight_nonneg (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (c : Fin m × Bool) :
    0 ≤ (if c.2 then 1 - p else p) / (m : ℝ) := by
  refine div_nonneg ?_ (Nat.cast_nonneg m)
  cases c.2
  · simpa using hp.1
  · simpa using sub_nonneg.mpr hp.2

/-- Single-card distribution for the $p$-biased $m$-shelf machine: chooses a shelf uniformly from
`Fin m` (probability $1/m$) and independently places the card on top (`false`) with probability $p$
and on bottom (`true`) with probability $1 - p$. -/
def choiceStepPMF {m : ℕ} (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    PMF (Fin m × Bool) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal ((if c.2 then 1 - p else p) / (m : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ choiceStepWeight_nonneg m hp c)]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ c : Fin m × Bool, (if c.2 then 1 - p else p) / (m : ℝ) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      have hpair : (1 - p) / (m : ℝ) + p / (m : ℝ) = 1 / (m : ℝ) := by ring
      simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    rw [hsum, ENNReal.ofReal_one])

@[simp, grind =]
lemma choiceStepPMF_apply {m : ℕ} (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (c : Fin m × Bool) :
    choiceStepPMF hm p hp c = ENNReal.ofReal ((if c.2 then 1 - p else p) / (m : ℝ)) := by
  unfold choiceStepPMF; rfl

/-- Real value of `choiceStepPMF` at a shelf-side pair `c`. -/
lemma choiceStepPMF_apply_toReal {m : ℕ} (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (c : Fin m × Bool) :
    (choiceStepPMF hm p hp c).toReal = (if c.2 then 1 - p else p) / (m : ℝ) :=
  ENNReal.toReal_ofReal (choiceStepWeight_nonneg m hp c)

/-- In the unbiased case $p = 1/2$, `choiceStepPMF` is uniform with mass $(2m)^{-1}$ at every
shelf-side pair. -/
lemma choiceStepPMF_half_apply {m : ℕ} (hm : 1 ≤ m) (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (c : Fin m × Bool) :
    choiceStepPMF hm (1 / 2) hp c = ((2 * m : ℝ≥0∞))⁻¹ := by
  have hval : (if c.2 then 1 - (1 / 2 : ℝ) else 1 / 2) / (m : ℝ) = (2 * (m : ℝ))⁻¹ := by
    cases c.2 <;> simp <;> ring
  rw [choiceStepPMF_apply, hval, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- Independent product distribution on sequences of $n$ shelf-side choices
`Fin n → Fin m × Bool` for the $p$-biased $m$-shelf machine. -/
def choiceTuplePMF (n m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    PMF (Fin n → Fin m × Bool) :=
  PMF.ofFintype (fun choices ↦ ∏ i : Fin n, choiceStepPMF hm p hp (choices i)) (by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact (tsum_fintype _).symm.trans (choiceStepPMF hm p hp).tsum_coe)

@[simp, grind =]
lemma choiceTuplePMF_apply (n m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (choices : Fin n → Fin m × Bool) :
    choiceTuplePMF n m hm p hp choices = ∏ i : Fin n, choiceStepPMF hm p hp (choices i) := by
  unfold choiceTuplePMF; rfl

/-- Real value of `choiceTuplePMF` at a choice tuple `choices`. -/
lemma choiceTuplePMF_apply_toReal (n m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (choices : Fin n → Fin m × Bool) :
    (choiceTuplePMF n m hm p hp choices).toReal =
      ∏ i : Fin n, (if (choices i).2 then 1 - p else p) / (m : ℝ) := by
  rw [choiceTuplePMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact choiceStepPMF_apply_toReal hm p hp (choices i)

/-- In the unbiased case $p = 1/2$, `choiceTuplePMF` is uniform with mass $(2m)^{-n}$. -/
lemma choiceTuplePMF_half_apply (n m : ℕ) (hm : 1 ≤ m) (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (choices : Fin n → Fin m × Bool) :
    choiceTuplePMF n m hm (1 / 2) hp choices = ((2 * m : ℝ≥0∞) ^ n)⁻¹ := by
  rw [choiceTuplePMF_apply]
  simp only [choiceStepPMF_half_apply hm hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_pow]

/-- Output distribution on `Equiv.Perm (Fin n)` of the $p$-biased $m$-shelf shuffling machine. -/
def biasedShelfShufflePMF (n m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    PMF (Equiv.Perm (Fin n)) :=
  (choiceTuplePMF n m hm p hp).map shelfMachinePerm

lemma biasedShelfShufflePMF_def (n m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    biasedShelfShufflePMF n m hm p hp = (choiceTuplePMF n m hm p hp).map shelfMachinePerm := by
  unfold biasedShelfShufflePMF; rfl

/-- Explicit finite-sum formula for the real output probability of a permutation `w` under the
$p$-biased $m$-shelf shuffling machine. -/
theorem biasedShelfShufflePMF_apply_toReal (n m : ℕ) (hm : 1 ≤ m) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (w : Equiv.Perm (Fin n)) :
    ((biasedShelfShufflePMF n m hm p hp) w).toReal =
      ∑ choices ∈ Finset.univ.filter (fun c : Fin n → Fin m × Bool ↦ shelfMachinePerm c = w),
        ∏ i : Fin n, (if (choices i).2 then 1 - p else p) / (m : ℝ) := by
  rw [biasedShelfShufflePMF_def, PMF.map_apply, tsum_fintype]
  trans
    (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin m × Bool ↦ shelfMachinePerm c = w),
      choiceTuplePMF n m hm p hp c).toReal
  · congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : shelfMachinePerm c = w
    · simp [hc]
    · simp [hc, Ne.symm hc]
  · rw [ENNReal.toReal_sum fun c _ ↦ (choiceTuplePMF n m hm p hp).apply_ne_top c]
    refine Finset.sum_congr rfl fun c _ ↦ choiceTuplePMF_apply_toReal n m hm p hp c

/-- Output distribution on `Equiv.Perm (Fin n)` of the unbiased ($p = 1/2$) $m$-shelf shuffling
machine. -/
def shelfShufflePMF (n m : ℕ) (hm : 1 ≤ m) : PMF (Equiv.Perm (Fin n)) :=
  biasedShelfShufflePMF n m hm (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

lemma shelfShufflePMF_def (n m : ℕ) (hm : 1 ≤ m) :
    shelfShufflePMF n m hm =
      biasedShelfShufflePMF n m hm (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) := by
  unfold shelfShufflePMF; rfl

/-- Evaluating the $p$-biased shelf-shuffling distribution at $p = 1/2$ recovers the unbiased
shelf-shuffling distribution `shelfShufflePMF`. -/
theorem biasedShelfShufflePMF_half (n m : ℕ) (hm : 1 ≤ m) :
    biasedShelfShufflePMF n m hm (1 / 2) ⟨by norm_num, by norm_num⟩ = shelfShufflePMF n m hm := by
  rw [shelfShufflePMF_def]

/-- Uniform distribution on $2m$-label assignments `Fin n → Fin (2 * m)`. -/
def labelTuplePMF (n m : ℕ) (hm : 1 ≤ m) : PMF (Fin n → Fin (2 * m)) :=
  PMF.ofFintype (fun _ ↦ ((2 * m : ℝ≥0∞) ^ n)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    refine ENNReal.mul_inv_cancel (pow_ne_zero n ?_) (ENNReal.pow_ne_top ?_)
    · exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top m))

@[simp, grind =]
lemma labelTuplePMF_apply (n m : ℕ) (hm : 1 ≤ m) (a : Fin n → Fin (2 * m)) :
    labelTuplePMF n m hm a = ((2 * m : ℝ≥0∞) ^ n)⁻¹ := by
  unfold labelTuplePMF; rfl

/-- Output distribution on `Equiv.Perm (Fin n)` obtained by pushing the uniform distribution on
$2m$-label assignments forward along `labelShufflePerm`. -/
def labelShufflePMF (n m : ℕ) (hm : 1 ≤ m) : PMF (Equiv.Perm (Fin n)) :=
  (labelTuplePMF n m hm).map labelShufflePerm

lemma labelShufflePMF_def (n m : ℕ) (hm : 1 ≤ m) :
    labelShufflePMF n m hm = (labelTuplePMF n m hm).map labelShufflePerm := by
  unfold labelShufflePMF; rfl

/-- Pushing the unbiased shelf-side choice distribution forward along `choiceEquivLabel m` yields
the uniform distribution on $2m$-label assignments. -/
theorem map_choiceTuplePMF_half_choiceEquivLabel (n m : ℕ) (hm : 1 ≤ m)
    (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1) :
    (choiceTuplePMF n m hm (1 / 2) hp).map (fun choices ↦ choiceEquivLabel m ∘ choices) =
      labelTuplePMF n m hm := by
  ext a
  rw [PMF.map_apply, labelTuplePMF_apply, tsum_fintype]
  let c₀ : Fin n → Fin m × Bool := (choiceEquivLabel m).symm ∘ a
  have hsingle : ∀ c : Fin n → Fin m × Bool, a = choiceEquivLabel m ∘ c ↔ c = c₀ := by
    intro c
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      dsimp only [c₀, Function.comp_apply] at hi ⊢
      rw [hi, Equiv.symm_apply_apply]
    · rintro rfl
      funext i
      exact ((choiceEquivLabel m).apply_symm_apply (a i)).symm
  simp only [hsingle, choiceTuplePMF_half_apply n m hm hp]
  rw [Finset.sum_ite_eq' Finset.univ c₀]
  simp

/-- The unbiased physical $m$-shelf shuffling distribution coincides with the uniform $2m$-label
sorting distribution. -/
theorem shelfShufflePMF_eq_labelShufflePMF (n m : ℕ) (hm : 1 ≤ m) :
    shelfShufflePMF n m hm = labelShufflePMF n m hm := by
  rw [shelfShufflePMF_def, biasedShelfShufflePMF_def, labelShufflePMF_def]
  have hfn :
      (shelfMachinePerm : (Fin n → Fin m × Bool) → Equiv.Perm (Fin n)) =
        labelShufflePerm ∘ (fun choices ↦ choiceEquivLabel m ∘ choices) := by
    funext choices
    exact shelfMachinePerm_eq_labelShufflePerm choices
  rw [hfn, ← PMF.map_comp, map_choiceTuplePMF_half_choiceEquivLabel]

/-- Real output probability of a permutation `w` under `labelShufflePMF` expressed as its fiber
cardinality divided by $(2m)^n$. -/
theorem labelShufflePMF_apply_toReal (n m : ℕ) (hm : 1 ≤ m) (w : Equiv.Perm (Fin n)) :
    ((labelShufflePMF n m hm) w).toReal =
      ((Finset.univ.filter fun a : Fin n → Fin (2 * m) ↦ labelShufflePerm a = w).card : ℝ) /
        (2 * m : ℝ) ^ n := by
  rw [labelShufflePMF_def, PMF.map_apply, tsum_fintype]
  trans
    (((Finset.univ.filter fun a : Fin n → Fin (2 * m) ↦ labelShufflePerm a = w).card : ℝ≥0∞) *
      ((2 * m : ℝ≥0∞) ^ n)⁻¹).toReal
  · congr 1
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : labelShufflePerm a = w
    · simp [ha]
    · simp [ha, Ne.symm ha]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Real output probability of a permutation `w` under the unbiased $m$-shelf shuffling machine,
equal to the number of valid $2m$-label assignments for `w` divided by $(2m)^n$. -/
theorem shelfShufflePMF_apply_toReal (n m : ℕ) (hm : 1 ≤ m) (w : Equiv.Perm (Fin n)) :
    ((shelfShufflePMF n m hm) w).toReal =
      ((Finset.univ.filter fun a : Fin n → Fin (2 * m) ↦ labelShufflePerm a = w).card : ℝ) /
        (2 * m : ℝ) ^ n := by
  rw [shelfShufflePMF_eq_labelShufflePMF, labelShufflePMF_apply_toReal]

/-- The real fiber proportions of `labelShufflePerm` sum to $1$ over all permutations in
`Equiv.Perm (Fin n)`. -/
theorem sum_card_labelShufflePerm_fiber (n m : ℕ) (hm : 1 ≤ m) :
    ∑ w : Equiv.Perm (Fin n),
        ((Finset.univ.filter fun a : Fin n → Fin (2 * m) ↦ labelShufflePerm a = w).card : ℝ) /
          (2 * m : ℝ) ^ n = 1 := by
  have h := PMF.sum_toReal_eq_one (shelfShufflePMF n m hm)
  simpa only [shelfShufflePMF_apply_toReal n m hm] using h

end

end ProbabilityMassFunctions

/-! ### Concrete small-deck witnesses -/

section Witnesses

/-- Under a single unbiased shelf shuffle of $3$ cards, the identity permutation has positive
probability $1/4$ (attained by the two label assignments $(0,0,0)$ and $(0,0,1)$). -/
theorem shelfShufflePMF_three_one_refl :
    ((shelfShufflePMF 3 1 (by omega)) (Equiv.refl (Fin 3))).toReal = 1 / 4 := by
  rw [shelfShufflePMF_apply_toReal]
  have hcard :
      (Finset.univ.filter fun a : Fin 3 → Fin (2 * 1) ↦
          labelShufflePerm a = Equiv.refl (Fin 3)).card = 2 := by
    rw [Finset.filter_congr fun a _ ↦ labelShufflePerm_eq_iff a (Equiv.refl (Fin 3))]
    decide
  rw [hcard]
  norm_num

/-- Under a single unbiased shelf shuffle of $3$ cards, the transposition swapping $0$ and $1$
(which has an interior valley $1 > 0 < 2$) has probability $0$. -/
theorem shelfShufflePMF_three_one_swap_zero_one :
    ((shelfShufflePMF 3 1 (by omega)) (Equiv.swap (0 : Fin 3) 1)).toReal = 0 := by
  rw [shelfShufflePMF_apply_toReal]
  have hcard :
      (Finset.univ.filter fun a : Fin 3 → Fin (2 * 1) ↦
          labelShufflePerm a = Equiv.swap (0 : Fin 3) 1).card = 0 := by
    rw [Finset.filter_congr fun a _ ↦ labelShufflePerm_eq_iff a (Equiv.swap (0 : Fin 3) 1)]
    decide
  rw [hcard]
  norm_num

end Witnesses

end PaperLib.ShelfShuffle
