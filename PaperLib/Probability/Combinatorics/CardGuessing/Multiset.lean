module

public import PaperLib.Probability.Combinatorics.CardGuessing.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Diaconis--Graham Complete-Feedback Card Guessing for Uniform Multiset Decks

This module formalizes complete-feedback card guessing for a uniformly shuffled deck of
$N = \sum_{i \in \iota} s_i$ cards with repeated card types $i \in \iota$ occurring with
prescribed multiplicities $s : \iota \to \mathbb{N}$ (Diaconis--Graham model). The valid deck
orderings form the finite set `PaperLib.ProbabilityTheory.multisetDeckWords s` of cardinality
equal to the multinomial coefficient `Nat.multinomial Finset.univ s`, equipped with the uniform
probability mass function `PaperLib.ProbabilityTheory.multisetDeckPMF s hN`.

By permutation symmetry across the $N - k$ unrevealed positions, after any prefix $h$ of positive
probability the conditional probability that the next card has type $i$ equals the exact fraction
`remainingMult s h i / (N - k)` (`PaperLib.ProbabilityTheory.condNextCardProb_multisetDeckPMF`).
Consequently, every modal strategy that selects a type maximizing `remainingMult s h` is locally
optimal (`PaperLib.ProbabilityTheory.IsModalMultisetStrategy.isLocallyOptimalStrategy`), hence
globally optimal over deterministic, randomized, and auxiliary-randomness strategies, and achieves
the Diaconis--Graham expected reward identity
$$\mathbb{E}[S] = \sum_{t = 1}^N \frac{\mathbb{E}[\max_i R_i(t)]}{t},$$
which specializes to the harmonic number $H_N$ when all cards have multiplicity $1$. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.IsMultisetDeckWord`,
  `PaperLib.ProbabilityTheory.multisetDeckWords`,
  `PaperLib.ProbabilityTheory.multisetDeckPMF`: multiset deck words and the uniform multiset
  deck distribution.
- `PaperLib.ProbabilityTheory.remainingMult`,
  `PaperLib.ProbabilityTheory.maxRemainingMult`,
  `PaperLib.ProbabilityTheory.IsModalMultisetStrategy`,
  `PaperLib.ProbabilityTheory.modalMultisetStrategy`: remaining card multiplicities, maximum
  remaining multiplicity, and modal complete-feedback strategies.

## Main results

- `PaperLib.ProbabilityTheory.card_multisetDeckWords`,
  `PaperLib.ProbabilityTheory.multisetDeckWords_nonempty`: multinomial cardinality and nonemptiness
  of valid multiset deck words.
- `PaperLib.ProbabilityTheory.sum_remainingMult_eq`,
  `PaperLib.ProbabilityTheory.prefixProb_multisetDeckPMF_pos_iff`,
  `PaperLib.ProbabilityTheory.condNextCardProb_multisetDeckPMF`: remaining multiplicity sum,
  valid-prefix characterization, and Diaconis--Graham conditional next-card probability formula
  `remainingMult s h i / (N - k.val)`.
- `PaperLib.ProbabilityTheory.IsModalMultisetStrategy.isLocallyOptimalStrategy`,
  `PaperLib.ProbabilityTheory.expectedCorrect_of_isModalMultisetStrategy`,
  `PaperLib.ProbabilityTheory.expectedCorrect_of_isModalMultisetStrategy_Icc`,
  `PaperLib.ProbabilityTheory.expectedCorrect_multisetDeckPMF_eq_harmonic_of_eq_one`: modal
  strategy optimality, Diaconis--Graham expected reward identities, and recovery of the harmonic
  benchmark $H_N$ for distinct cards.

## References

- P. Diaconis and R. L. Graham, *The Analysis of Sequential Experiments with Feedback to
  Subjects*, Ann. Statist. **9** (1981), no. 1, 3–23, `doi:10.1214/aos/1176345329`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

open scoped BigOperators ENNReal Nat

namespace PaperLib.ProbabilityTheory

section MultisetDeckBasic

variable {ι : Type*} [DecidableEq ι]

/-- A word `w : Fin N → ι` is a multiset deck word for multiplicity profile `s : ι → ℕ` if every
card type `i : ι` appears exactly `s i` times in `w`. -/
def IsMultisetDeckWord (s : ι → ℕ) {N : ℕ} (w : Fin N → ι) : Prop :=
  ∀ i : ι, (Finset.univ.filter fun k : Fin N ↦ w k = i).card = s i

lemma isMultisetDeckWord_def (s : ι → ℕ) {N : ℕ} (w : Fin N → ι) :
    IsMultisetDeckWord s w =
      (∀ i : ι, (Finset.univ.filter fun k : Fin N ↦ w k = i).card = s i) := by
  rfl

@[grind =]
lemma isMultisetDeckWord_iff {s : ι → ℕ} {N : ℕ} {w : Fin N → ι} :
    IsMultisetDeckWord s w ↔
      ∀ i : ι, (Finset.univ.filter fun k : Fin N ↦ w k = i).card = s i := by
  exact Iff.rfl

/-- The remaining multiplicity of card type `i` after revealing the prefix `h : Fin m → ι` from a
deck with initial multiplicity profile `s`. -/
def remainingMult (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) (i : ι) : ℕ :=
  s i - (Finset.univ.filter fun j : Fin m ↦ h j = i).card

lemma remainingMult_def (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) (i : ι) :
    remainingMult s h i = s i - (Finset.univ.filter fun j : Fin m ↦ h j = i).card := by
  rfl

private lemma card_prefix_add_suffix_eq {N : ℕ} (k : Fin N) (w : Fin N → ι) (i : ι) :
    (Finset.univ.filter fun j : Fin k.val ↦ deckPrefix k w j = i).card +
      (Finset.univ.filter fun j : Fin N ↦ k ≤ j ∧ w j = i).card =
        (Finset.univ.filter fun j : Fin N ↦ w j = i).card := by
  have hpref :
      (Finset.univ.filter fun j : Fin k.val ↦ deckPrefix k w j = i).card =
        (Finset.univ.filter fun j : Fin N ↦ j < k ∧ w j = i).card :=
    Finset.card_nbij (fun j : Fin k.val ↦ (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin N))
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq))
      (fun j hj ↦ by
        obtain ⟨hjlt, hji⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, Fin.ext rfl⟩)
  rw [hpref, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_or_ge j k with hlt | hge
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hge, h⟩
  · exact Finset.disjoint_left.mpr fun j h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

/-- For any valid multiset deck word `w` extending `h`, `remainingMult s h i` equals the number of
suffix positions `j ≥ k` at which `w j = i`. -/
lemma remainingMult_eq_card_suffix {N : ℕ} {s : ι → ℕ} {k : Fin N} {h : Fin k.val → ι}
    {w : Fin N → ι} (hw : IsMultisetDeckWord s w) (hpref : deckPrefix k w = h) (i : ι) :
    remainingMult s h i = (Finset.univ.filter fun j : Fin N ↦ k ≤ j ∧ w j = i).card := by
  have hsum := card_prefix_add_suffix_eq k w i
  rw [hpref, hw i] at hsum
  rw [remainingMult_def]
  omega

private lemma card_filter_fin_cons {N : ℕ} (i j : ι) (u : Fin N → ι) :
    (Finset.univ.filter fun k : Fin (N + 1) ↦ Fin.cons (α := fun _ ↦ ι) i u k = j).card =
      (if i = j then 1 else 0) + (Finset.univ.filter fun k : Fin N ↦ u k = j).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, ← Finset.card_filter]

end MultisetDeckBasic

section MultisetDeck

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decidability of `PaperLib.ProbabilityTheory.IsMultisetDeckWord` on finite card-type
spaces. -/
instance instDecidablePredIsMultisetDeckWord (s : ι → ℕ) {N : ℕ} :
    DecidablePred (IsMultisetDeckWord s (N := N)) :=
  fun w ↦ decidable_of_iff
    (∀ i : ι, (Finset.univ.filter fun k : Fin N ↦ w k = i).card = s i)
    isMultisetDeckWord_iff.symm

/-- The finite set of all length-`N` words over `ι` having multiplicity profile `s`. -/
def multisetDeckWords {N : ℕ} (s : ι → ℕ) : Finset (Fin N → ι) :=
  Finset.univ.filter (IsMultisetDeckWord s)

lemma multisetDeckWords_def {N : ℕ} (s : ι → ℕ) :
    multisetDeckWords (N := N) s = Finset.univ.filter (IsMultisetDeckWord s) := by
  rfl

@[simp, grind =]
lemma mem_multisetDeckWords_iff {N : ℕ} {s : ι → ℕ} {w : Fin N → ι} :
    w ∈ multisetDeckWords (N := N) s ↔ IsMultisetDeckWord s w := by
  simp [multisetDeckWords_def]

private lemma card_filter_first_eq {N : ℕ} (s : ι → ℕ) (i : ι) (hi : 0 < s i) :
    ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = i).card =
      (multisetDeckWords (N := N) (Function.update s i (s i - 1))).card := by
  refine Finset.card_nbij (fun w : Fin (N + 1) → ι ↦ fun k : Fin N ↦ w k.succ) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw_word, hw0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    rw [Finset.mem_coe, mem_multisetDeckWords_iff, isMultisetDeckWord_iff]
    rw [mem_multisetDeckWords_iff, isMultisetDeckWord_iff] at hw_word
    intro j
    have hcons : Fin.cons (α := fun _ ↦ ι) i (fun k : Fin N ↦ w k.succ) = w := by
      funext k
      refine Fin.cases ?_ (fun _ ↦ rfl) k
      simpa using hw0.symm
    have hcard := card_filter_fin_cons i j (fun k : Fin N ↦ w k.succ)
    rw [hcons, hw_word j] at hcard
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ↓reduceIte] at hcard ⊢; omega
    · have hij : i ≠ j := Ne.symm hji
      simp only [Function.update_of_ne hji, hij, ↓reduceIte, zero_add] at hcard ⊢; omega
  · intro w₁ hw₁ w₂ hw₂ heq
    have h0₁ : w₁ 0 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
    have h0₂ : w₂ 0 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
    funext k
    exact Fin.cases (h0₁.trans h0₂.symm) (fun j ↦ congrFun heq j) k
  · intro u hu
    rw [Finset.mem_coe, mem_multisetDeckWords_iff, isMultisetDeckWord_iff] at hu
    refine ⟨Fin.cons (α := fun _ ↦ ι) i u,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, by simp⟩), by funext k; simp⟩
    rw [mem_multisetDeckWords_iff, isMultisetDeckWord_iff]
    intro j
    rw [card_filter_fin_cons, hu j]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ↓reduceIte]; omega
    · have hij : i ≠ j := Ne.symm hji
      simp only [Function.update_of_ne hji, hij, ↓reduceIte, zero_add]

/-- The number of multiset deck words of length `N = ∑ i, s i` with multiplicity profile `s` equals
the multinomial coefficient `Nat.multinomial Finset.univ s`. -/
theorem card_multisetDeckWords :
    ∀ {N : ℕ} (s : ι → ℕ), ∑ i : ι, s i = N →
      (multisetDeckWords (N := N) s).card = Nat.multinomial Finset.univ s
  | 0, s, hN => by
    have hs0 : ∀ i : ι, s i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hN)
    have huniv : multisetDeckWords (N := 0) s = Finset.univ := by
      ext w
      simp only [Finset.mem_univ, iff_true, mem_multisetDeckWords_iff, isMultisetDeckWord_iff]
      intro i
      simp [hs0]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.multinomial]
    simp [hs0]
  | N + 1, s, hN => by
    have hpart :
        (multisetDeckWords (N := N + 1) s).card =
          ∑ i : ι, ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = i).card := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext w; simp
    have hprod_pos : 0 < ∏ i : ι, (s i)! :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos (s i)
    refine Nat.eq_of_mul_eq_mul_left hprod_pos ?_
    rw [Nat.multinomial_spec, hN, hpart, Finset.mul_sum]
    have hterm : ∀ i : ι,
        (∏ j : ι, (s j)!) * ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = i).card =
          s i * N ! := by
      intro i
      by_cases hi : s i = 0
      · have hempty : ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hword, h0⟩ := Finset.mem_filter.mp hw
          have hpos : 0 < (Finset.univ.filter fun k : Fin (N + 1) ↦ w k = i).card :=
            Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          rw [(mem_multisetDeckWords_iff.mp hword) i, hi] at hpos
          exact lt_irrefl 0 hpos
        rw [hempty, Finset.card_empty, mul_zero, hi, zero_mul]
      · have hipos : 0 < s i := Nat.pos_of_ne_zero hi
        let s' : ι → ℕ := Function.update s i (s i - 1)
        have hsum' : ∑ j : ι, s' j = N := by
          have h1 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ s' (Finset.mem_univ i)
          have herase : ∑ j ∈ Finset.univ.erase i, s' j = ∑ j ∈ Finset.univ.erase i, s j :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          have hs'i : s' i = s i - 1 := Function.update_self i (s i - 1) s
          rw [herase, hs'i] at h2
          omega
        have hprod_eq : ∏ j : ι, (s j)! = s i * ∏ j : ι, (s' j)! := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (s j)!) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ (s' j)!) (Finset.mem_univ i)]
          have herase :
              ∏ j ∈ Finset.univ.erase i, (s' j)! = ∏ j ∈ Finset.univ.erase i, (s j)! :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [s', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [herase, ← mul_assoc]
          congr 1
          simp only [s', Function.update_self]
          exact (Nat.mul_factorial_pred hi).symm
        rw [card_filter_first_eq s i hipos, card_multisetDeckWords s' hsum', hprod_eq, mul_assoc,
          Nat.multinomial_spec, hsum']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, hN, Nat.factorial_succ]

/-- Whenever `∑ i, s i = N`, at least one multiset deck word of length `N` has multiplicity profile
`s`. -/
lemma multisetDeckWords_nonempty {N : ℕ} (s : ι → ℕ) (hN : ∑ i : ι, s i = N) :
    (multisetDeckWords (N := N) s).Nonempty := by
  rw [← Finset.card_pos, card_multisetDeckWords s hN]
  exact Nat.multinomial_pos Finset.univ s

/-- The uniform probability mass function over all multiset deck words of length `N` with
multiplicity profile `s` satisfying `∑ i, s i = N`. -/
noncomputable def multisetDeckPMF {N : ℕ} (s : ι → ℕ) (hN : ∑ i : ι, s i = N) :
    PMF (Fin N → ι) :=
  PMF.ofFinset
    (fun w ↦ if w ∈ multisetDeckWords (N := N) s then
      ((multisetDeckWords (N := N) s).card : ℝ≥0∞)⁻¹ else 0)
    (multisetDeckWords (N := N) s)
    (by
      have hne : (multisetDeckWords (N := N) s).card ≠ 0 :=
        (Finset.card_pos.mpr (multisetDeckWords_nonempty s hN)).ne'
      rw [Finset.sum_congr rfl (g := fun _ ↦ ((multisetDeckWords (N := N) s).card : ℝ≥0∞)⁻¹)
          fun _ hw ↦ by simp only [hw, ↓reduceIte],
        Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
    (fun _ hw ↦ by simp only [hw, ↓reduceIte])

lemma multisetDeckPMF_def {N : ℕ} (s : ι → ℕ) (hN : ∑ i : ι, s i = N) :
    multisetDeckPMF s hN =
      PMF.ofFinset
        (fun w ↦ if w ∈ multisetDeckWords (N := N) s then
          ((multisetDeckWords (N := N) s).card : ℝ≥0∞)⁻¹ else 0)
        (multisetDeckWords (N := N) s)
        (by
          have hne : (multisetDeckWords (N := N) s).card ≠ 0 :=
            (Finset.card_pos.mpr (multisetDeckWords_nonempty s hN)).ne'
          rw [Finset.sum_congr rfl (g := fun _ ↦ ((multisetDeckWords (N := N) s).card : ℝ≥0∞)⁻¹)
              fun _ hw ↦ by simp only [hw, ↓reduceIte],
            Finset.sum_const, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
        (fun _ hw ↦ by simp only [hw, ↓reduceIte]) := by
  rfl

/-- Real point-mass evaluation of `multisetDeckPMF s hN` on any valid multiset deck word. -/
lemma multisetDeckPMF_apply_toReal_of_isMultisetDeckWord {N : ℕ} {s : ι → ℕ}
    (hN : ∑ i : ι, s i = N) {w : Fin N → ι} (hw : IsMultisetDeckWord s w) :
    (multisetDeckPMF s hN w).toReal = ((multisetDeckWords (N := N) s).card : ℝ)⁻¹ := by
  have hmem : w ∈ multisetDeckWords (N := N) s := mem_multisetDeckWords_iff.mpr hw
  rw [multisetDeckPMF_def, PMF.ofFinset_apply]
  simp only [hmem, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `multisetDeckPMF s hN` assigns probability $0$ to any word failing `IsMultisetDeckWord s`. -/
lemma multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord {N : ℕ} {s : ι → ℕ}
    (hN : ∑ i : ι, s i = N) {w : Fin N → ι} (hw : ¬ IsMultisetDeckWord s w) :
    multisetDeckPMF s hN w = 0 := by
  have hnot : w ∉ multisetDeckWords (N := N) s := by simpa [mem_multisetDeckWords_iff] using hw
  rw [multisetDeckPMF_def, PMF.ofFinset_apply]
  simp only [hnot, ↓reduceIte]

/-! ### Remaining Multiplicities and Conditional Next-Card Formula -/

/-- The maximum remaining multiplicity over all card types `i : ι` after prefix `h`. -/
def maxRemainingMult (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) : ℕ :=
  Finset.univ.sup (remainingMult s h)

lemma maxRemainingMult_def (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) :
    maxRemainingMult s h = Finset.univ.sup (remainingMult s h) := by
  rfl

/-- Every card type's remaining multiplicity is at most `maxRemainingMult s h`. -/
lemma remainingMult_le_maxRemainingMult (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) (i : ι) :
    remainingMult s h i ≤ maxRemainingMult s h :=
  Finset.le_sup (f := remainingMult s h) (Finset.mem_univ i)

/-- On any nonempty card-type space `ι`, `maxRemainingMult s h` is attained by some card type. -/
lemma exists_remainingMult_eq_maxRemainingMult [Nonempty ι] (s : ι → ℕ) {m : ℕ} (h : Fin m → ι) :
    ∃ i : ι, remainingMult s h i = maxRemainingMult s h := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (remainingMult s h)
  exact ⟨i, hi.symm⟩

/-- For any valid prefix `h : Fin k.val → ι` whose type counts do not exceed `s`, the remaining
multiplicities sum to `N - k.val`. -/
lemma sum_remainingMult_eq {N : ℕ} {s : ι → ℕ} (hN : ∑ i : ι, s i = N)
    {k : Fin N} {h : Fin k.val → ι}
    (hvalid : ∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i) :
    ∑ i : ι, remainingMult s h i = N - k.val := by
  have hcount_sum : ∑ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card = k.val := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have huniv :
        Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter fun j : Fin k.val ↦ h j = i) =
          Finset.univ := by ext j; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hadd :
      (∑ i : ι, remainingMult s h i) +
        ∑ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card = ∑ i : ι, s i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hvalid i)
  omega

/-- A prefix `h : Fin k.val → ι` has positive probability under `multisetDeckPMF s hN` if and only
if each card type occurs in `h` at most `s i` times. -/
theorem prefixProb_multisetDeckPMF_pos_iff {N : ℕ} {s : ι → ℕ} (hN : ∑ i : ι, s i = N)
    (k : Fin N) (h : Fin k.val → ι) :
    0 < prefixProb (multisetDeckPMF s hN) k h ↔
      ∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i := by
  rw [prefixProb_pos_iff]
  constructor
  · rintro ⟨w, hpref, hwpos⟩ i
    have hword : IsMultisetDeckWord s w := by
      by_contra hnot
      rw [multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord hN hnot,
        ENNReal.toReal_zero] at hwpos
      exact lt_irrefl 0 hwpos
    have hsum := card_prefix_add_suffix_eq k w i
    rw [hpref, hword i] at hsum
    omega
  · intro hvalid
    have hrem_sum : ∑ i : ι, remainingMult s h i = N - k.val := sum_remainingMult_eq hN hvalid
    obtain ⟨u, hu⟩ := multisetDeckWords_nonempty (remainingMult s h) hrem_sum
    rw [mem_multisetDeckWords_iff] at hu
    let w : Fin N → ι := fun j ↦
      if hj : j.val < k.val then h ⟨j.val, hj⟩ else u ⟨j.val - k.val, by omega⟩
    have hpref : deckPrefix k w = h := funext fun j ↦ by
      change w ⟨j.val, lt_trans j.isLt k.isLt⟩ = h j
      simp only [w, j.isLt, ↓reduceDIte]
    have hword : IsMultisetDeckWord s w := by
      intro i
      rw [← card_prefix_add_suffix_eq k w i, hpref]
      have hsuf :
          (Finset.univ.filter fun j : Fin N ↦ k ≤ j ∧ w j = i).card = remainingMult s h i := by
        rw [← hu i]
        refine Finset.card_nbij (fun j : Fin N ↦ (⟨j.val - k.val, by omega⟩ : Fin (N - k.val)))
          ?_ ?_ ?_
        · intro j hj
          obtain ⟨hkj, hwi⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          have hnotlt : ¬ j.val < k.val := not_lt.mpr hkj
          have hw_eq : w j = u ⟨j.val - k.val, by omega⟩ := by
            simp only [w, hnotlt, ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ hwi⟩)
        · intro j₁ hj₁ j₂ hj₂ heq
          have hk1 : k.val ≤ j₁.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2.1
          have hk2 : k.val ≤ j₂.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2.1
          have hval : j₁.val - k.val = j₂.val - k.val := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro m hm
          have hmi : u m = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
          let j : Fin N := ⟨k.val + m.val, by omega⟩
          have hnotlt : ¬ j.val < k.val := by dsimp [j]; omega
          have hw_eq : w j = u m := by
            have hwj : w j = u ⟨j.val - k.val, by omega⟩ := by
              simp only [w, hnotlt, ↓reduceDIte]
            rw [hwj]
            congr 1; exact Fin.ext (by dsimp [j]; omega)
          refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp [j]; omega, hw_eq.trans hmi⟩),
            Fin.ext (by dsimp [j]; omega)⟩
      rw [hsuf, remainingMult_def]
      exact Nat.add_sub_of_le (hvalid i)
    refine ⟨w, hpref, ?_⟩
    rw [multisetDeckPMF_apply_toReal_of_isMultisetDeckWord hN hword]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (multisetDeckWords_nonempty s hN)))

/-- Diaconis--Graham conditional probability formula: after any positive-probability prefix `h`,
the conditional probability that the next card has type `i` equals the ratio
`remainingMult s h i / (N - k.val)`. -/
theorem condNextCardProb_multisetDeckPMF {N : ℕ} {s : ι → ℕ} (hN : ∑ i : ι, s i = N)
    (k : Fin N) {h : Fin k.val → ι} (hpos : 0 < prefixProb (multisetDeckPMF s hN) k h) (i : ι) :
    condNextCardProb (multisetDeckPMF s hN) k h i =
      (remainingMult s h i : ℝ) / ((N - k.val : ℕ) : ℝ) := by
  let S : Finset (Fin N → ι) := (multisetDeckWords (N := N) s).filter fun w ↦ deckPrefix k w = h
  let c : ℝ := ((multisetDeckWords (N := N) s).card : ℝ)⁻¹
  have hc_pos : 0 < c :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (multisetDeckWords_nonempty s hN)))
  have hpref_eq : prefixProb (multisetDeckPMF s hN) k h = (S.card : ℝ) * c := by
    rw [prefixProb_def]
    have hsub : S ⊆ Finset.univ.filter (fun w : Fin N → ι ↦ deckPrefix k w = h) := fun w hw ↦ by
      simp [(Finset.mem_filter.mp hw).2]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun w hw ↦
          multisetDeckPMF_apply_toReal_of_isMultisetDeckWord hN
            (mem_multisetDeckWords_iff.mp (Finset.mem_filter.mp hw).1),
        Finset.sum_const, nsmul_eq_mul]
    · intro w hw hnotS
      have hnotw : ¬ IsMultisetDeckWord s w := fun hword ↦
        hnotS (Finset.mem_filter.mpr ⟨mem_multisetDeckWords_iff.mpr hword,
          (Finset.mem_filter.mp hw).2⟩)
      rw [multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord hN hnotw, ENNReal.toReal_zero]
  have hjoint_eq :
      jointPrefixNextProb (multisetDeckPMF s hN) k h i =
        ((S.filter fun w ↦ w k = i).card : ℝ) * c := by
    rw [jointPrefixNextProb_def]
    have hsub :
        S.filter (fun w ↦ w k = i) ⊆
          Finset.univ.filter (fun w : Fin N → ι ↦ deckPrefix k w = h ∧ w k = i) := fun w hw ↦ by
      obtain ⟨hwS, hwk⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwS).2, hwk⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun w hw ↦
          multisetDeckPMF_apply_toReal_of_isMultisetDeckWord hN
            (mem_multisetDeckWords_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1),
        Finset.sum_const, nsmul_eq_mul]
    · intro w hw hnot
      obtain ⟨hpref, hwk⟩ := (Finset.mem_filter.mp hw).2
      have hnotw : ¬ IsMultisetDeckWord s w := fun hword ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_multisetDeckWords_iff.mpr hword, hpref⟩, hwk⟩)
      rw [multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord hN hnotw, ENNReal.toReal_zero]
  have hsym : ∀ j : Fin N, k ≤ j →
      (S.filter fun w ↦ w j = i).card = (S.filter fun w ↦ w k = i).card := by
    intro j hkj
    let σ : Equiv.Perm (Fin N) := Equiv.swap k j
    have hmemS : ∀ w ∈ S, w ∘ σ ∈ S := fun w hw ↦ by
      obtain ⟨hword, hpref⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨mem_multisetDeckWords_iff.mpr fun t ↦ ?_, funext fun m ↦ ?_⟩
      · have hcard :
            (Finset.univ.filter fun r : Fin N ↦ (w ∘ σ) r = t).card =
              (Finset.univ.filter fun r : Fin N ↦ w r = t).card :=
          Finset.card_nbij (fun r : Fin N ↦ σ r)
            (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩))
            (fun _ _ _ _ heq ↦ σ.injective heq)
            (fun r hr ↦ ⟨σ r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [σ] using (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩),
              Equiv.swap_apply_self k j r⟩)
        exact hcard.trans (mem_multisetDeckWords_iff.mp hword t)
      · have hmk : (⟨m.val, lt_trans m.isLt k.isLt⟩ : Fin N) ≠ k :=
          fun heq ↦ (ne_of_lt m.isLt) (congrArg Fin.val heq)
        have hmj : (⟨m.val, lt_trans m.isLt k.isLt⟩ : Fin N) ≠ j := fun heq ↦ by
          have hv : m.val = j.val := congrArg Fin.val heq
          have : k.val ≤ j.val := hkj
          omega
        change w (σ ⟨m.val, lt_trans m.isLt k.isLt⟩) = h m
        rw [Equiv.swap_apply_of_ne_of_ne hmk hmj]
        simpa [deckPrefix_apply] using congrFun hpref m
    refine Finset.card_nbij (fun w ↦ w ∘ σ)
      (fun w hw ↦ by
        obtain ⟨hwS, hwj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmemS w hwS, by simp [σ, hwj]⟩))
      (fun _ _ _ _ heq ↦ funext fun r ↦ by
        have := congrFun heq (σ r)
        simpa [σ] using this)
      (fun w hw ↦ by
        obtain ⟨hwS, hwk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        exact ⟨w ∘ σ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmemS w hwS, by simp [σ, hwk]⟩),
          funext fun r ↦ by simp [σ]⟩)
  have hge_card : (Finset.univ.filter fun j : Fin N ↦ k ≤ j).card = N - k.val := by
    have hcompl :
        (Finset.univ.filter fun j : Fin N ↦ k ≤ j) =
          Finset.univ \ (Finset.univ.filter fun j : Fin N ↦ j.val < k.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
      rfl
    have hlt_card : (Finset.univ.filter fun j : Fin N ↦ j.val < k.val).card = k.val :=
      (Finset.card_nbij (fun j : Fin N ↦ j.val)
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq)
        (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range k.val)
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hlt_card]
  have hdouble : (N - k.val) * (S.filter fun w ↦ w k = i).card = S.card * remainingMult s h i := by
    calc
      (N - k.val) * (S.filter fun w ↦ w k = i).card
          = ∑ _ ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j),
              (S.filter fun w ↦ w k = i).card := by rw [Finset.sum_const, smul_eq_mul, hge_card]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j),
            (S.filter fun w ↦ w j = i).card :=
          Finset.sum_congr rfl fun j hj ↦ (hsym j (Finset.mem_filter.mp hj).2).symm
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j),
            ∑ w ∈ S, if w j = i then 1 else 0 := by simp_rw [Finset.card_filter]
      _ = ∑ w ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j),
            if w j = i then 1 else 0 := Finset.sum_comm
      _ = ∑ _ ∈ S, remainingMult s h i := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          obtain ⟨hword, hpref⟩ := Finset.mem_filter.mp hw
          rw [← Finset.card_filter, Finset.filter_filter,
            ← remainingMult_eq_card_suffix (mem_multisetDeckWords_iff.mp hword) hpref i]
      _ = S.card * remainingMult s h i := by rw [Finset.sum_const, smul_eq_mul]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    rw [hpref_eq] at hpos
    exact pos_of_mul_pos_left hpos hc_pos.le
  have hrem_pos : (0 : ℝ) < ((N - k.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
  rw [condNextCardProb_def, hjoint_eq, hpref_eq, mul_div_mul_right _ _ hc_pos.ne',
    div_eq_div_iff hS_pos.ne' hrem_pos.ne']
  have hdoubleR : ((N - k.val : ℕ) : ℝ) * ((S.filter fun w ↦ w k = i).card : ℝ) =
      (S.card : ℝ) * (remainingMult s h i : ℝ) := by exact_mod_cast hdouble
  linarith

/-! ### Modal Strategies and Diaconis--Graham Expectation Identities -/

/-- A deterministic complete-feedback strategy `G` is modal for multiplicity profile `s` if after
every valid prefix `h`, `G k h` selects a card type attaining `maxRemainingMult s h`. -/
def IsModalMultisetStrategy (s : ι → ℕ) {N : ℕ} (G : DetCardStrategy N ι) : Prop :=
  ∀ (k : Fin N) (h : Fin k.val → ι),
    (∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i) →
      remainingMult s h (G k h) = maxRemainingMult s h

lemma isModalMultisetStrategy_def (s : ι → ℕ) {N : ℕ} (G : DetCardStrategy N ι) :
    IsModalMultisetStrategy s G =
      (∀ (k : Fin N) (h : Fin k.val → ι),
        (∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i) →
          remainingMult s h (G k h) = maxRemainingMult s h) := by
  rfl

@[grind =]
lemma isModalMultisetStrategy_iff {s : ι → ℕ} {N : ℕ} {G : DetCardStrategy N ι} :
    IsModalMultisetStrategy s G ↔
      ∀ (k : Fin N) (h : Fin k.val → ι),
        (∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i) →
          remainingMult s h (G k h) = maxRemainingMult s h := by
  exact Iff.rfl

/-- Characterization of `IsModalMultisetStrategy` in terms of positive-probability prefixes under
`multisetDeckPMF s hN`. -/
lemma isModalMultisetStrategy_iff_pos_prefixProb {N : ℕ} {s : ι → ℕ} (hN : ∑ i : ι, s i = N)
    {G : DetCardStrategy N ι} :
    IsModalMultisetStrategy s G ↔
      ∀ (k : Fin N) (h : Fin k.val → ι),
        0 < prefixProb (multisetDeckPMF s hN) k h →
          remainingMult s h (G k h) = maxRemainingMult s h := by
  simp only [isModalMultisetStrategy_iff, prefixProb_multisetDeckPMF_pos_iff hN]

/-- An explicit modal complete-feedback strategy on any nonempty card-type space `ι`, choosing a
type attaining `maxRemainingMult s h` after every prefix `h`. -/
noncomputable def modalMultisetStrategy [Nonempty ι] (s : ι → ℕ) (N : ℕ) :
    DetCardStrategy N ι :=
  fun _ h ↦ (exists_remainingMult_eq_maxRemainingMult s h).choose

lemma modalMultisetStrategy_def [Nonempty ι] (s : ι → ℕ) (N : ℕ) :
    modalMultisetStrategy s N =
      fun _ h ↦ (exists_remainingMult_eq_maxRemainingMult s h).choose := by
  rfl

/-- The explicit strategy `modalMultisetStrategy s N` is modal for multiplicity profile `s`. -/
lemma isModalMultisetStrategy_modalMultisetStrategy [Nonempty ι] (s : ι → ℕ) (N : ℕ) :
    IsModalMultisetStrategy s (modalMultisetStrategy s N) :=
  fun _ h _ ↦ (exists_remainingMult_eq_maxRemainingMult s h).choose_spec

/-- Every modal strategy is locally optimal for the uniform multiset deck `multisetDeckPMF s hN`
(and hence globally optimal across deterministic, randomized, and auxiliary-randomness strategies
by `IsLocallyOptimalStrategy`). -/
theorem IsModalMultisetStrategy.isLocallyOptimalStrategy {N : ℕ} {s : ι → ℕ}
    (hN : ∑ i : ι, s i = N) {G : DetCardStrategy N ι} (hG : IsModalMultisetStrategy s G) :
    IsLocallyOptimalStrategy (multisetDeckPMF s hN) G := by
  intro k h hpos c
  rw [condNextCardProb_multisetDeckPMF hN k hpos c,
    condNextCardProb_multisetDeckPMF hN k hpos (G k h),
    hG k h ((prefixProb_multisetDeckPMF_pos_iff hN k h).mp hpos)]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (remainingMult_le_maxRemainingMult s h c)) (Nat.cast_nonneg _)

/-- Diaconis--Graham expected reward identity (indexed by round `k : Fin N`): any modal strategy
achieves expected correct guesses equal to
`∑ k : Fin N, E[maxRemainingMult s (deckPrefix k W)] / (N - k.val)`. -/
theorem expectedCorrect_of_isModalMultisetStrategy {N : ℕ} {s : ι → ℕ}
    (hN : ∑ i : ι, s i = N) {G : DetCardStrategy N ι} (hG : IsModalMultisetStrategy s G) :
    expectedCorrect (multisetDeckPMF s hN) G =
      ∑ k : Fin N,
        (∑ w : Fin N → ι,
          ((multisetDeckPMF s hN) w).toReal * (maxRemainingMult s (deckPrefix k w) : ℝ)) /
        ((N - k.val : ℕ) : ℝ) := by
  rw [expectedCorrect_eq_sum_condNextCardProb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      ∑ h : Fin k.val → ι,
          prefixProb (multisetDeckPMF s hN) k h *
            condNextCardProb (multisetDeckPMF s hN) k h (G k h) =
        (∑ h : Fin k.val → ι,
          prefixProb (multisetDeckPMF s hN) k h * (maxRemainingMult s h : ℝ)) /
          ((N - k.val : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hpos : 0 < prefixProb (multisetDeckPMF s hN) k h
    · rw [condNextCardProb_multisetDeckPMF hN k hpos (G k h),
        hG k h ((prefixProb_multisetDeckPMF_pos_iff hN k h).mp hpos), mul_div_assoc]
    · rw [le_antisymm (not_lt.mp hpos) (prefixProb_nonneg _ _ _), zero_mul, zero_mul, zero_div]
  rw [hinner]
  congr 1
  simp_rw [prefixProb_def, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := deckPrefix k) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]

/-- Diaconis--Graham expected reward identity (indexed by remaining deck size `t ∈ Icc 1 N`):
$\mathbb{E}[S] = \sum_{t = 1}^N \mathbb{E}[\max_i R_i(t)] / t$. -/
theorem expectedCorrect_of_isModalMultisetStrategy_Icc {N : ℕ} {s : ι → ℕ}
    (hN : ∑ i : ι, s i = N) {G : DetCardStrategy N ι} (hG : IsModalMultisetStrategy s G) :
    expectedCorrect (multisetDeckPMF s hN) G =
      ∑ t ∈ Finset.Icc 1 N,
        (∑ w : Fin N → ι,
          ((multisetDeckPMF s hN) w).toReal *
            (maxRemainingMult s (fun j : Fin (N - t) ↦
              w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le N t)⟩) : ℝ)) /
        (t : ℝ) := by
  rw [expectedCorrect_of_isModalMultisetStrategy hN hG]
  refine Finset.sum_nbij (fun k : Fin N ↦ N - k.val)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by dsimp only at heq; omega))
    (fun t ht ↦ by
      obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
      exact ⟨⟨N - t, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun k _ ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ congrArg _ (congrArg Nat.cast ?_)
  rw [maxRemainingMult_def, maxRemainingMult_def]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [remainingMult_def, remainingMult_def]
  congr 1
  refine Finset.card_nbij (fun j : Fin k.val ↦ (⟨j.val, by omega⟩ : Fin (N - (N - k.val))))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin (N - (N - k.val)) → ℕ) heq))
    (fun j hj ↦ ⟨⟨j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)

/-- When every card type has multiplicity $1$, the maximum remaining multiplicity after any valid
prefix of length `k.val < N` is identically $1$. -/
lemma maxRemainingMult_eq_one_of_eq_one {N : ℕ} {s : ι → ℕ} (hs : ∀ i : ι, s i = 1)
    (hN : ∑ i : ι, s i = N) {k : Fin N} {h : Fin k.val → ι}
    (hvalid : ∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ h j = i).card ≤ s i) :
    maxRemainingMult s h = 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxRemainingMult_def]
    exact Finset.sup_le fun i _ ↦ (Nat.sub_le (s i) _).trans_eq (hs i)
  · have hpos : 0 < ∑ i : ι, remainingMult s h i := by
      rw [sum_remainingMult_eq hN hvalid]
      exact Nat.sub_pos_of_lt k.isLt
    obtain ⟨i, _, hipos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact (Nat.one_le_iff_ne_zero.mpr hipos).trans (remainingMult_le_maxRemainingMult s h i)

/-- Specialization to distinct cards (`∀ i, s i = 1`): every modal strategy on a uniform deck of
`N` distinct cards achieves expected reward equal to the harmonic number `harmonic N`. -/
theorem expectedCorrect_multisetDeckPMF_eq_harmonic_of_eq_one {N : ℕ} {s : ι → ℕ}
    (hs : ∀ i : ι, s i = 1) (hN : ∑ i : ι, s i = N)
    {G : DetCardStrategy N ι} (hG : IsModalMultisetStrategy s G) :
    expectedCorrect (multisetDeckPMF s hN) G = (harmonic N : ℝ) := by
  rw [expectedCorrect_of_isModalMultisetStrategy hN hG]
  have hround : ∀ k : Fin N,
      (∑ w : Fin N → ι,
        ((multisetDeckPMF s hN) w).toReal * (maxRemainingMult s (deckPrefix k w) : ℝ)) = 1 := by
    intro k
    rw [← PMF.sum_toReal_eq_one (multisetDeckPMF s hN)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : IsMultisetDeckWord s w
    · have hvalid : ∀ i : ι, (Finset.univ.filter fun j : Fin k.val ↦ deckPrefix k w j = i).card ≤
          s i := fun i ↦ by
        have hsum := card_prefix_add_suffix_eq k w i
        rw [hw i] at hsum
        omega
      rw [maxRemainingMult_eq_one_of_eq_one hs hN hvalid, Nat.cast_one, mul_one]
    · rw [multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord hN hw,
        ENNReal.toReal_zero, zero_mul]
  simp_rw [hround]
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_nbij (fun k : Fin N ↦ N - 1 - k.val)
    (fun k _ ↦ Finset.mem_range.mpr (by omega))
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by dsimp only at heq; omega))
    (fun i hi ↦ ⟨⟨N - 1 - i, by have := Finset.mem_range.mp hi; omega⟩,
      Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
    (fun k _ ↦ by rw [show N - k.val = N - 1 - k.val + 1 by omega,
      Rat.cast_inv, Rat.cast_natCast, one_div])

end MultisetDeck

/-! ### Nontrivial Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: `id : Fin 2 → Fin 2` is a multiset deck word for the uniform
multiplicity profile `fun _ ↦ 1`. -/
lemma exists_isMultisetDeckWord_fin_two :
    ∃ w : Fin 2 → Fin 2, IsMultisetDeckWord (fun _ : Fin 2 ↦ 1) w := by
  refine ⟨id, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Negative witness on `Fin 2`: the constant word `fun _ ↦ 0` is not a multiset deck word for the
multiplicity profile `fun _ ↦ 1`. -/
lemma exists_not_isMultisetDeckWord_fin_two :
    ∃ w : Fin 2 → Fin 2, ¬ IsMultisetDeckWord (fun _ : Fin 2 ↦ 1) w := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h0 : (Finset.univ.filter fun _ : Fin 2 ↦ (0 : Fin 2) = 0).card = 1 := h 0
  have h2 : (Finset.univ.filter fun _ : Fin 2 ↦ (0 : Fin 2) = 0).card = 2 := by decide
  omega

/-- Positive witness on `Fin 2`: for the repeated-card profile `s = (2, 1)` of size $3$,
`modalMultisetStrategy s 3` is a modal strategy. -/
lemma exists_isModalMultisetStrategy_fin_two :
    ∃ (s : Fin 2 → ℕ) (G : DetCardStrategy 3 (Fin 2)),
      (∑ i : Fin 2, s i = 3) ∧ IsModalMultisetStrategy s G :=
  ⟨fun i ↦ if i = 0 then 2 else 1, modalMultisetStrategy (fun i ↦ if i = 0 then 2 else 1) 3,
    by decide, isModalMultisetStrategy_modalMultisetStrategy _ 3⟩

/-- Negative witness on `Fin 2`: for the repeated-card profile `s = (2, 1)` of size $3$, the
constant strategy always guessing `1` is not modal. -/
lemma exists_not_isModalMultisetStrategy_fin_two :
    ∃ (s : Fin 2 → ℕ) (G : DetCardStrategy 3 (Fin 2)),
      (∑ i : Fin 2, s i = 3) ∧ ¬ IsModalMultisetStrategy s G := by
  let s : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
  refine ⟨s, fun _ _ ↦ 1, by decide, fun hmod ↦ ?_⟩
  let h0 : Fin (0 : Fin 3).val → Fin 2 := Fin.elim0
  have hvalid : ∀ i : Fin 2, (Finset.univ.filter fun j : Fin 0 ↦ h0 j = i).card ≤ s i :=
    fun _ ↦ Nat.zero_le _
  have heq : remainingMult s h0 1 = maxRemainingMult s h0 := hmod 0 h0 hvalid
  have hle : remainingMult s h0 0 ≤ maxRemainingMult s h0 :=
    remainingMult_le_maxRemainingMult s h0 0
  have hr0 : remainingMult s h0 0 = 2 := by simp [remainingMult_def, s]
  have hr1 : remainingMult s h0 1 = 1 := by simp [remainingMult_def, s]
  omega

end Witnesses

end PaperLib.ProbabilityTheory
