module

public import PaperLib.Combinatorics.PositionalGame.BiasedCriteria

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maker–Breaker Scoring Positional Games

Theory of combinatorial Maker–Breaker scoring positional games played on a finite board
`B : Finset X` with winning-set family `𝒲 : Finset (Finset X)`. Players alternate claiming
unclaimed elements of `B \ (M ∪ R)`, where `M` is Maker's claimed set and `R` is Breaker's
claimed set; once the board is exhausted, Maker's payoff equals the number
`(𝒲.filter (· ⊆ M)).card` of winning sets completely occupied by Maker, which Maker maximizes
and Breaker minimizes.

We define the minimax game value `scoringGameVal`, establish its recursive unfolding equations,
prove dual strategy-invariant lower and upper bounds (`le_scoringGameVal_of_invariant` and
`scoringGameVal_le_of_invariant`), deduce monotonicity and basic bounds, prove Theorem 10 of
Bagan–Duchêne–Gahlawat–Parreau–Renault (2024) bounding both the Breaker-starts and Maker-starts
game values via the Erdős–Selfridge exponential potential and maximum pair-degree `ℓ`, connect
`scoringGameVal = 0` to `BreakerWinsBiased 1 1` and `breakerWinsBiased_of_sum_lt`, and provide
non-vacuity and tightness witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `Combinatorics.scoringGameVal`, `Combinatorics.scoringGameVal_def`,
  `Combinatorics.scoringGameVal_terminal`, `Combinatorics.scoringGameVal_true_step`,
  `Combinatorics.scoringGameVal_false_step`
- `Combinatorics.le_scoringGameVal_of_invariant`, `Combinatorics.scoringGameVal_le_of_invariant`
- `Combinatorics.scoringGameVal_mono_family`, `Combinatorics.scoringGameVal_le_card`,
  `Combinatorics.scoringGameVal_empty_family`
- `Combinatorics.scoringGameVal_false_empty_le_sum`,
  `Combinatorics.le_scoringGameVal_true_empty_sub`
- `Combinatorics.scoringGameVal_pos_iff_makerWins`,
  `Combinatorics.scoringGameVal_eq_zero_iff_breakerWins`,
  `Combinatorics.scoringGameVal_true_empty_eq_zero_of_sum_lt`
- `Combinatorics.scoringGameVal_fin_three_fork_true`,
  `Combinatorics.scoringGameVal_fin_three_fork_false`,
  `Combinatorics.scoringGameVal_fin_four_pairs_true`,
  `Combinatorics.scoringGameVal_fin_four_singletons_false`,
  `Combinatorics.scoringGameVal_fin_four_es_witness`
-/

public section

namespace Combinatorics

/-! ### 1. Minimax Value and Recursive Unfolding API -/

section ScoringValue

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B M R : Finset X} {e : X} (he : e ∈ B \ (M ∪ R)) :
    (B \ (insert e M ∪ R)).card < (B \ (M ∪ R)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
    exact ⟨hx.1, fun h ↦ hx.2 (h.elim (Or.inl ∘ Or.inr) Or.inr)⟩
  · have hm := hSub he
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm
    exact hm.2 (Or.inl (Or.inl True.intro))

private lemma card_sdiff_insert_right_lt {B M R : Finset X} {f : X} (hf : f ∈ B \ (M ∪ R)) :
    (B \ (M ∪ insert f R)).card < (B \ (M ∪ R)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
    exact ⟨hx.1, fun h ↦ hx.2 (h.elim Or.inl (Or.inr ∘ Or.inr))⟩
  · have hm := hSub hf
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm
    exact hm.2 (Or.inr (Or.inl True.intro))

/-- Minimax score value of the Maker–Breaker scoring positional game on finite board `B` and
winning-set family `𝒲` from turn `makerTurn` (`true` for Maker, `false` for Breaker) and
claimed sets `(M, R)`. Maker maximizes and Breaker minimizes `(𝒲.filter (· ⊆ M')).card`. -/
def scoringGameVal (B : Finset X) (𝒲 : Finset (Finset X)) (makerTurn : Bool)
    (M R : Finset X) : ℕ :=
  if h : (B \ (M ∪ R)).Nonempty then
    if makerTurn then
      (B \ (M ∪ R)).sup' h fun e ↦
        if _he : e ∈ B \ (M ∪ R) then scoringGameVal B 𝒲 false (insert e M) R else 0
    else
      (B \ (M ∪ R)).inf' h fun f ↦
        if _hf : f ∈ B \ (M ∪ R) then scoringGameVal B 𝒲 true M (insert f R) else 0
  else (𝒲.filter (· ⊆ M)).card
termination_by (B \ (M ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_left_lt _he
  · exact card_sdiff_insert_right_lt _hf

/-- Definitional unfolding of `Combinatorics.scoringGameVal`. -/
theorem scoringGameVal_def (B : Finset X) (𝒲 : Finset (Finset X)) (makerTurn : Bool)
    (M R : Finset X) :
    scoringGameVal B 𝒲 makerTurn M R =
      if h : (B \ (M ∪ R)).Nonempty then
        if makerTurn then
          (B \ (M ∪ R)).sup' h fun e ↦
            if _he : e ∈ B \ (M ∪ R) then scoringGameVal B 𝒲 false (insert e M) R else 0
        else
          (B \ (M ∪ R)).inf' h fun f ↦
            if _hf : f ∈ B \ (M ∪ R) then scoringGameVal B 𝒲 true M (insert f R) else 0
      else (𝒲.filter (· ⊆ M)).card := by
  conv_lhs => rw [scoringGameVal]

/-- Terminal evaluation of `Combinatorics.scoringGameVal`. -/
@[simp, grind =]
lemma scoringGameVal_terminal (B : Finset X) (𝒲 : Finset (Finset X)) (makerTurn : Bool)
    {M R : Finset X} (hEnd : B \ (M ∪ R) = ∅) :
    scoringGameVal B 𝒲 makerTurn M R = (𝒲.filter (· ⊆ M)).card := by
  rw [scoringGameVal_def, dite_eq_right (by simp [hEnd])]

/-- Maker's turn step recurrence for `Combinatorics.scoringGameVal`. -/
@[simp, grind =]
lemma scoringGameVal_true_step (B : Finset X) (𝒲 : Finset (Finset X)) {M R : Finset X}
    (hne : (B \ (M ∪ R)).Nonempty) :
    scoringGameVal B 𝒲 true M R =
      (B \ (M ∪ R)).sup' hne fun e ↦ scoringGameVal B 𝒲 false (insert e M) R := by
  rw [scoringGameVal_def, dite_eq_left hne, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact Finset.sup'_congr hne rfl fun e he ↦ dite_eq_left he

/-- Breaker's turn step recurrence for `Combinatorics.scoringGameVal`. -/
@[simp, grind =]
lemma scoringGameVal_false_step (B : Finset X) (𝒲 : Finset (Finset X)) {M R : Finset X}
    (hne : (B \ (M ∪ R)).Nonempty) :
    scoringGameVal B 𝒲 false M R =
      (B \ (M ∪ R)).inf' hne fun f ↦ scoringGameVal B 𝒲 true M (insert f R) := by
  rw [scoringGameVal_def, dite_eq_left hne, ite_eq_right_iff.mpr fun h ↦ by cases h]
  exact Finset.inf'_congr hne rfl fun f hf ↦ dite_eq_left hf

end ScoringValue

/-! ### 2. Strategy Invariants, Monotonicity, and Basic Bounds -/

section StrategyInvariants

variable {X : Type*} [DecidableEq X]

/-- **Maker strategy invariant lower bound**: if `Inv` holds at `(mt, M, R)`, ensures payoff at
least `target` at every terminal state, gives Maker a legal move preserving `Inv` on `true` turns,
and preserves `Inv` against every legal Breaker move on `false` turns, then
`target ≤ scoringGameVal B 𝒲 mt M R`. -/
theorem le_scoringGameVal_of_invariant {B : Finset X} {𝒲 : Finset (Finset X)} {mt : Bool}
    {M R : Finset X} {target : ℕ} (Inv : Bool → Finset X → Finset X → Prop) (h0 : Inv mt M R)
    (hEnd : ∀ mt' M' R', Inv mt' M' R' → B \ (M' ∪ R') = ∅ →
      target ≤ (𝒲.filter (· ⊆ M')).card)
    (hM : ∀ M' R', Inv true M' R' → (B \ (M' ∪ R')).Nonempty →
      ∃ e ∈ B \ (M' ∪ R'), Inv false (insert e M') R')
    (hB : ∀ M' R', Inv false M' R' → (B \ (M' ∪ R')).Nonempty →
      ∀ f ∈ B \ (M' ∪ R'), Inv true M' (insert f R')) :
    target ≤ scoringGameVal B 𝒲 mt M R := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ M' R' : Finset X,
      (B \ (M' ∪ R')).card = n → Inv mt' M' R' →
      target ≤ scoringGameVal B 𝒲 mt' M' R' from
    this _ mt M R rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' M' R' hn hInv
    by_cases hEnd' : B \ (M' ∪ R') = ∅
    · rw [scoringGameVal_terminal B 𝒲 mt' hEnd']
      exact hEnd mt' M' R' hInv hEnd'
    · have hne : (B \ (M' ∪ R')).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd'
      cases mt'
      · rw [scoringGameVal_false_step B 𝒲 hne, Finset.le_inf'_iff]
        intro f hf
        exact ih _ (hn ▸ card_sdiff_insert_right_lt hf) true M' (insert f R') rfl
          (hB M' R' hInv hne f hf)
      · obtain ⟨e, he, hInv'⟩ := hM M' R' hInv hne
        rw [scoringGameVal_true_step B 𝒲 hne]
        exact (ih _ (hn ▸ card_sdiff_insert_left_lt he) false (insert e M') R' rfl hInv').trans
          (Finset.le_sup' (fun x ↦ scoringGameVal B 𝒲 false (insert x M') R') he)

/-- **Breaker strategy invariant upper bound**: if `Inv` holds at `(mt, M, R)`, ensures payoff at
most `target` at every terminal state, preserves `Inv` against every legal Maker move on `true`
turns, and gives Breaker a legal move preserving `Inv` on `false` turns, then
`scoringGameVal B 𝒲 mt M R ≤ target`. -/
theorem scoringGameVal_le_of_invariant {B : Finset X} {𝒲 : Finset (Finset X)} {mt : Bool}
    {M R : Finset X} {target : ℕ} (Inv : Bool → Finset X → Finset X → Prop) (h0 : Inv mt M R)
    (hEnd : ∀ mt' M' R', Inv mt' M' R' → B \ (M' ∪ R') = ∅ →
      (𝒲.filter (· ⊆ M')).card ≤ target)
    (hM : ∀ M' R', Inv true M' R' → (B \ (M' ∪ R')).Nonempty →
      ∀ e ∈ B \ (M' ∪ R'), Inv false (insert e M') R')
    (hB : ∀ M' R', Inv false M' R' → (B \ (M' ∪ R')).Nonempty →
      ∃ f ∈ B \ (M' ∪ R'), Inv true M' (insert f R')) :
    scoringGameVal B 𝒲 mt M R ≤ target := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ M' R' : Finset X,
      (B \ (M' ∪ R')).card = n → Inv mt' M' R' →
      scoringGameVal B 𝒲 mt' M' R' ≤ target from
    this _ mt M R rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' M' R' hn hInv
    by_cases hEnd' : B \ (M' ∪ R') = ∅
    · rw [scoringGameVal_terminal B 𝒲 mt' hEnd']
      exact hEnd mt' M' R' hInv hEnd'
    · have hne : (B \ (M' ∪ R')).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd'
      cases mt'
      · obtain ⟨f, hf, hInv'⟩ := hB M' R' hInv hne
        rw [scoringGameVal_false_step B 𝒲 hne]
        exact (Finset.inf'_le (fun x ↦ scoringGameVal B 𝒲 true M' (insert x R')) hf).trans
          (ih _ (hn ▸ card_sdiff_insert_right_lt hf) true M' (insert f R') rfl hInv')
      · rw [scoringGameVal_true_step B 𝒲 hne, Finset.sup'_le_iff]
        intro e he
        exact ih _ (hn ▸ card_sdiff_insert_left_lt he) false (insert e M') R' rfl
          (hM M' R' hInv hne e he)

/-- Enlarging the winning-set family monotonically increases `Combinatorics.scoringGameVal`. -/
theorem scoringGameVal_mono_family {B : Finset X} {𝒲₁ 𝒲₂ : Finset (Finset X)}
    (hSub : 𝒲₁ ⊆ 𝒲₂) (mt : Bool) (M R : Finset X) :
    scoringGameVal B 𝒲₁ mt M R ≤ scoringGameVal B 𝒲₂ mt M R := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ M' R' : Finset X, (B \ (M' ∪ R')).card = n →
      scoringGameVal B 𝒲₁ mt' M' R' ≤ scoringGameVal B 𝒲₂ mt' M' R' from
    this _ mt M R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' M' R' hn
    by_cases hEnd : B \ (M' ∪ R') = ∅
    · rw [scoringGameVal_terminal B 𝒲₁ mt' hEnd, scoringGameVal_terminal B 𝒲₂ mt' hEnd]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hSub)
    · have hne : (B \ (M' ∪ R')).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt'
      · rw [scoringGameVal_false_step B 𝒲₁ hne, scoringGameVal_false_step B 𝒲₂ hne,
          Finset.le_inf'_iff]
        intro f hf
        exact (Finset.inf'_le (fun x ↦ scoringGameVal B 𝒲₁ true M' (insert x R')) hf).trans
          (ih _ (hn ▸ card_sdiff_insert_right_lt hf) true M' (insert f R') rfl)
      · rw [scoringGameVal_true_step B 𝒲₁ hne, scoringGameVal_true_step B 𝒲₂ hne,
          Finset.sup'_le_iff]
        intro e he
        exact (ih _ (hn ▸ card_sdiff_insert_left_lt he) false (insert e M') R' rfl).trans
          (Finset.le_sup' (fun x ↦ scoringGameVal B 𝒲₂ false (insert x M') R') he)

/-- `Combinatorics.scoringGameVal` is bounded above by the cardinality of the winning-set
family. -/
theorem scoringGameVal_le_card (B : Finset X) (𝒲 : Finset (Finset X)) (mt : Bool)
    (M R : Finset X) : scoringGameVal B 𝒲 mt M R ≤ 𝒲.card :=
  scoringGameVal_le_of_invariant (fun _ _ _ ↦ True) trivial
    (fun _ _ _ _ _ ↦ Finset.card_filter_le _ _)
    (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ ⟨f, hf⟩ ↦ ⟨f, hf, trivial⟩)

/-- On an empty winning-set family, `Combinatorics.scoringGameVal` vanishes identically. -/
@[simp]
theorem scoringGameVal_empty_family (B : Finset X) (mt : Bool) (M R : Finset X) :
    scoringGameVal B ∅ mt M R = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using scoringGameVal_le_card B ∅ mt M R)

end StrategyInvariants

/-! ### 3. Exponential Potential Bounds (Bagan et al. 2024, Theorem 10) -/

section PotentialBounds

variable {X : Type*} [DecidableEq X]

private noncomputable def scoringPot (𝒲 : Finset (Finset X)) (M R : Finset X) : ℝ :=
  ∑ W ∈ 𝒲, if Disjoint W R then ((2 : ℝ)⁻¹) ^ (W \ M).card else 0

private noncomputable def scoringWeight (𝒲 : Finset (Finset X)) (M R : Finset X)
    (v : X) : ℝ :=
  ∑ W ∈ 𝒲, if Disjoint W R ∧ v ∈ W \ M then ((2 : ℝ)⁻¹) ^ (W \ M).card else 0

private lemma scoringWeight_nonneg (𝒲 : Finset (Finset X)) (M R : Finset X) (v : X) :
    0 ≤ scoringWeight 𝒲 M R v :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma scoringPot_maker_step (𝒲 : Finset (Finset X)) (M R : Finset X) (e : X) :
    scoringPot 𝒲 (insert e M) R = scoringPot 𝒲 M R + scoringWeight 𝒲 M R e := by
  simp only [scoringPot, scoringWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  by_cases hDisj : Disjoint W R
  · by_cases he : e ∈ W \ M
    · have hSdiff : W \ M = insert e (W \ insert e M) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hxW, hxM⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxW, fun h ↦ h.elim hxe hxM⟩
        · rintro (rfl | ⟨hxW, hxIns⟩)
          · exact Finset.mem_sdiff.mp he
          · exact ⟨hxW, fun hxM ↦ hxIns (Or.inr hxM)⟩
      have heNot : e ∉ W \ insert e M := by simp
      have hCard : (W \ M).card = (W \ insert e M).card + 1 := by
        rw [hSdiff, Finset.card_insert_of_notMem heNot]
      simp only [hDisj, he, and_self, ↓reduceIte, hCard, pow_succ']
      ring
    · have hSdiff : W \ insert e M = W \ M := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨hxW, _, hxM⟩ ↦ ⟨hxW, hxM⟩,
          fun ⟨hxW, hxM⟩ ↦
            ⟨hxW, fun hEq ↦ he (hEq ▸ Finset.mem_sdiff.mpr ⟨hxW, hxM⟩), hxM⟩⟩
      simp [hDisj, he, hSdiff]
  · simp [hDisj]

private lemma scoringPot_breaker_step (𝒲 : Finset (Finset X)) (M R : Finset X) {f : X}
    (hfM : f ∉ M) :
    scoringPot 𝒲 M (insert f R) = scoringPot 𝒲 M R - scoringWeight 𝒲 M R f := by
  simp only [scoringPot, scoringWeight, sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  by_cases hDisj : Disjoint W R
  · by_cases hfW : f ∈ W
    · have hNotDisj : ¬ Disjoint W (insert f R) := fun h ↦
        Finset.disjoint_left.mp h hfW (Finset.mem_insert_self f R)
      have hfWM : f ∈ W \ M := Finset.mem_sdiff.mpr ⟨hfW, hfM⟩
      simp [hDisj, hNotDisj, hfWM]
    · have hDisj' : Disjoint W (insert f R) := Finset.disjoint_insert_right.mpr ⟨hfW, hDisj⟩
      have hfWM : f ∉ W \ M := fun h ↦ hfW (Finset.mem_sdiff.mp h).1
      simp [hDisj, hDisj', hfWM]
  · have hNotDisj : ¬ Disjoint W (insert f R) := fun h ↦
      hDisj (h.mono_right (Finset.subset_insert f R))
    simp [hDisj, hNotDisj]

private lemma scoringWeight_anti_R (𝒲 : Finset (Finset X)) {M R₁ R₂ : Finset X}
    (hR : R₁ ⊆ R₂) (v : X) : scoringWeight 𝒲 M R₂ v ≤ scoringWeight 𝒲 M R₁ v := by
  refine Finset.sum_le_sum fun W _ ↦ ?_
  by_cases h₂ : Disjoint W R₂ ∧ v ∈ W \ M
  · have h₁ : Disjoint W R₁ ∧ v ∈ W \ M := ⟨h₂.1.mono_right hR, h₂.2⟩
    simp [h₁, h₂]
  · simp only [h₂, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

private lemma card_filter_subset_le_scoringPot (𝒲 : Finset (Finset X)) {M R : Finset X}
    (hDisj : Disjoint M R) :
    ((𝒲.filter (· ⊆ M)).card : ℝ) ≤ scoringPot 𝒲 M R := by
  have hCast : ((𝒲.filter (· ⊆ M)).card : ℝ) = ∑ W ∈ 𝒲, if W ⊆ M then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.card_filter]
  rw [hCast, scoringPot]
  refine Finset.sum_le_sum fun W _ ↦ ?_
  by_cases hWM : W ⊆ M
  · have hWR : Disjoint W R := hDisj.mono_left hWM
    have hDiff : (W \ M).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hWM)
    simp [hWM, hWR, hDiff]
  · simp only [hWM, ↓reduceIte]
    split_ifs
    · positivity
    · exact le_rfl

private lemma scoringPot_le_card_filter_subset {B : Finset X} {𝒲 : Finset (Finset X)}
    {M R : Finset X} (hSub : ∀ W ∈ 𝒲, W ⊆ B) (hEnd : B \ (M ∪ R) = ∅) :
    scoringPot 𝒲 M R ≤ ((𝒲.filter (· ⊆ M)).card : ℝ) := by
  have hCast : ((𝒲.filter (· ⊆ M)).card : ℝ) = ∑ W ∈ 𝒲, if W ⊆ M then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.card_filter]
  rw [hCast, scoringPot]
  refine Finset.sum_le_sum fun W hW ↦ ?_
  by_cases hWR : Disjoint W R
  · have hWM : W ⊆ M := fun x hxW ↦ by
      by_contra hxM
      have hxR : x ∉ R := Finset.disjoint_left.mp hWR hxW
      have hxU : x ∈ B \ (M ∪ R) :=
        Finset.mem_sdiff.mpr
          ⟨hSub W hW hxW, fun hU ↦ (Finset.mem_union.mp hU).elim hxM hxR⟩
      exact Finset.notMem_empty x (hEnd ▸ hxU)
    have hDiff : (W \ M).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hWM)
    simp [hWR, hWM, hDiff]
  · simp only [hWR, ↓reduceIte]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

private lemma scoringGameVal_false_le_scoringPot_aux (B : Finset X) (𝒲 : Finset (Finset X)) :
    ∀ n : ℕ, ∀ M R : Finset X, (B \ (M ∪ R)).card = n → Disjoint M R →
      (scoringGameVal B 𝒲 false M R : ℝ) ≤ scoringPot 𝒲 M R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M R hn hDisj
    by_cases hEnd : B \ (M ∪ R) = ∅
    · rw [scoringGameVal_terminal B 𝒲 false hEnd]
      exact card_filter_subset_le_scoringPot 𝒲 hDisj
    · have hne : (B \ (M ∪ R)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      obtain ⟨f, hfU, hfMax⟩ :=
        Finset.exists_max_image (B \ (M ∪ R)) (scoringWeight 𝒲 M R) hne
      have hfM : f ∉ M := fun h ↦
        (Finset.mem_sdiff.mp hfU).2 (Finset.mem_union_left _ h)
      have hStep1 :
          scoringGameVal B 𝒲 false M R ≤ scoringGameVal B 𝒲 true M (insert f R) := by
        rw [scoringGameVal_false_step B 𝒲 hne]
        exact Finset.inf'_le (fun x ↦ scoringGameVal B 𝒲 true M (insert x R)) hfU
      have hU'eq : B \ (M ∪ insert f R) = (B \ (M ∪ R)).erase f := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      by_cases hEnd' : B \ (M ∪ insert f R) = ∅
      · have hTerm : scoringGameVal B 𝒲 true M (insert f R) = (𝒲.filter (· ⊆ M)).card :=
          scoringGameVal_terminal B 𝒲 true hEnd'
        have hLe : scoringGameVal B 𝒲 false M R ≤ (𝒲.filter (· ⊆ M)).card :=
          hStep1.trans_eq hTerm
        exact (Nat.cast_le (α := ℝ).mpr hLe).trans (card_filter_subset_le_scoringPot 𝒲 hDisj)
      · have hne' : (B \ (M ∪ insert f R)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd'
        have hValTrue : scoringGameVal B 𝒲 true M (insert f R) =
            (B \ (M ∪ insert f R)).sup' hne'
              fun e ↦ scoringGameVal B 𝒲 false (insert e M) (insert f R) :=
          scoringGameVal_true_step B 𝒲 hne'
        obtain ⟨e, heU', heEq⟩ := Finset.exists_mem_eq_sup' hne'
          fun x ↦ scoringGameVal B 𝒲 false (insert x M) (insert f R)
        have heU : e ∈ B \ (M ∪ R) := by
          rw [hU'eq] at heU'
          exact Finset.erase_subset _ _ heU'
        have heNe : e ≠ f := by
          rw [hU'eq] at heU'
          exact (Finset.mem_erase.mp heU').1
        have heR : e ∉ R := fun h ↦
          (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_right _ h)
        have hDisj' : Disjoint (insert e M) (insert f R) :=
          Finset.disjoint_insert_left.mpr
            ⟨fun h ↦ (Finset.mem_insert.mp h).elim heNe heR,
             Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩⟩
        have hLt : (B \ (insert e M ∪ insert f R)).card < n := by
          rw [← hn]
          exact (card_sdiff_insert_left_lt heU').trans (card_sdiff_insert_right_lt hfU)
        have hIH := ih _ hLt (insert e M) (insert f R) rfl hDisj'
        have hValLe :
            (scoringGameVal B 𝒲 false M R : ℝ) ≤
              scoringGameVal B 𝒲 false (insert e M) (insert f R) := by
          exact_mod_cast (hStep1.trans_eq (hValTrue.trans heEq))
        have hPot1 :
            scoringPot 𝒲 (insert e M) (insert f R) =
              scoringPot 𝒲 M (insert f R) + scoringWeight 𝒲 M (insert f R) e :=
          scoringPot_maker_step 𝒲 M (insert f R) e
        have hPot2 :
            scoringPot 𝒲 M (insert f R) = scoringPot 𝒲 M R - scoringWeight 𝒲 M R f :=
          scoringPot_breaker_step 𝒲 M R hfM
        have hWanti : scoringWeight 𝒲 M (insert f R) e ≤ scoringWeight 𝒲 M R e :=
          scoringWeight_anti_R 𝒲 (Finset.subset_insert f R) e
        have hWmax : scoringWeight 𝒲 M R e ≤ scoringWeight 𝒲 M R f := hfMax e heU
        linarith

/-- **Bagan–Duchêne–Gahlawat–Parreau–Renault (2024) Theorem 10 (Breaker-starts upper bound)**:
on any finite board `B` and winning-set family `𝒲`, the Breaker-starts scoring game value is at
most `∑ W ∈ 𝒲, (2 : ℝ)⁻¹ ^ W.card`. -/
theorem scoringGameVal_false_empty_le_sum (B : Finset X) (𝒲 : Finset (Finset X)) :
    (scoringGameVal B 𝒲 false ∅ ∅ : ℝ) ≤ ∑ W ∈ 𝒲, ((2 : ℝ)⁻¹) ^ W.card := by
  have hPot0 : scoringPot 𝒲 ∅ ∅ = ∑ W ∈ 𝒲, ((2 : ℝ)⁻¹) ^ W.card := by
    simp [scoringPot]
  rw [← hPot0]
  exact scoringGameVal_false_le_scoringPot_aux B 𝒲 _ ∅ ∅ rfl (Finset.disjoint_empty_left _)

private lemma scoringWeight_insert_maker_eq (𝒲 : Finset (Finset X)) (M R : Finset X)
    {e f : X} (hef : e ≠ f) :
    scoringWeight 𝒲 (insert e M) R f =
      scoringWeight 𝒲 M R f +
        ∑ W ∈ 𝒲, if Disjoint W R ∧ e ∈ W \ M ∧ f ∈ W \ M then
          ((2 : ℝ)⁻¹) ^ (W \ M).card else 0 := by
  simp only [scoringWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hfIff : f ∈ W \ insert e M ↔ f ∈ W \ M := by
    simp [Finset.mem_sdiff, Finset.mem_insert, hef.symm]
  by_cases hDisj : Disjoint W R
  · by_cases hfWM : f ∈ W \ M
    · have hfIns : f ∈ W \ insert e M := hfIff.mpr hfWM
      by_cases heWM : e ∈ W \ M
      · have hSdiff : W \ M = insert e (W \ insert e M) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxW, hxM⟩
            by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr ⟨hxW, fun h ↦ h.elim hxe hxM⟩
          · rintro (rfl | ⟨hxW, hxIns⟩)
            · exact Finset.mem_sdiff.mp heWM
            · exact ⟨hxW, fun hxM ↦ hxIns (Or.inr hxM)⟩
        have heNot : e ∉ W \ insert e M := by simp
        have hCard : (W \ M).card = (W \ insert e M).card + 1 := by
          rw [hSdiff, Finset.card_insert_of_notMem heNot]
        simp only [hDisj, hfIns, hfWM, heWM, and_self, ↓reduceIte, hCard, pow_succ']
        ring
      · have hSdiff : W \ insert e M = W \ M := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨hxW, _, hxM⟩ ↦ ⟨hxW, hxM⟩,
            fun ⟨hxW, hxM⟩ ↦
              ⟨hxW, fun hEq ↦ heWM (hEq ▸ Finset.mem_sdiff.mpr ⟨hxW, hxM⟩), hxM⟩⟩
        simp [hDisj, hfWM, heWM, hSdiff]
    · have hfNotIns : f ∉ W \ insert e M := fun h ↦ hfWM (hfIff.mp h)
      simp [hDisj, hfWM, hfNotIns]
  · simp [hDisj]

private lemma scoringWeight_pair_sum_le {B : Finset X} {𝒲 : Finset (Finset X)} {ℓ : ℕ}
    (hPair : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → (𝒲.filter fun W ↦ e ∈ W ∧ f ∈ W).card ≤ ℓ)
    {M R : Finset X} {e f : X} (heB : e ∈ B) (hfB : f ∈ B) (hef : e ≠ f)
    (heM : e ∉ M) (hfM : f ∉ M) :
    (∑ W ∈ 𝒲, if Disjoint W R ∧ e ∈ W \ M ∧ f ∈ W \ M then
        ((2 : ℝ)⁻¹) ^ (W \ M).card else 0) ≤ (ℓ : ℝ) / 4 := by
  let 𝒲ef := 𝒲.filter fun W ↦ e ∈ W ∧ f ∈ W
  have hSub : ∀ W ∈ 𝒲, Disjoint W R ∧ e ∈ W \ M ∧ f ∈ W \ M → W ∈ 𝒲ef :=
    fun W hW ⟨_, he, hf⟩ ↦
      Finset.mem_filter.mpr ⟨hW, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp hf).1⟩
  have hInvLe : ((2 : ℝ)⁻¹) ≤ 1 := by norm_num
  calc (∑ W ∈ 𝒲, if Disjoint W R ∧ e ∈ W \ M ∧ f ∈ W \ M then
        ((2 : ℝ)⁻¹) ^ (W \ M).card else 0)
      ≤ ∑ _W ∈ 𝒲ef, ((2 : ℝ)⁻¹) ^ 2 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (fun W hWf ↦ hSub W (Finset.mem_filter.mp hWf).1 (Finset.mem_filter.mp hWf).2)
          (fun _ _ _ ↦ by positivity)).trans ?_
        refine Finset.sum_le_sum fun W hWef ↦ ?_
        have heW : e ∈ W := (Finset.mem_filter.mp hWef).2.1
        have hfW : f ∈ W := (Finset.mem_filter.mp hWef).2.2
        have h2Sub : ({e, f} : Finset X) ⊆ W \ M := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_sdiff.mpr ⟨heW, heM⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_sdiff.mpr ⟨hfW, hfM⟩
        have hTwo : 2 ≤ (W \ M).card := by
          calc 2 = ({e, f} : Finset X).card := (Finset.card_pair hef).symm
            _ ≤ (W \ M).card := Finset.card_le_card h2Sub
        exact pow_le_pow_of_le_one (by positivity) hInvLe hTwo
    _ = (𝒲ef.card : ℝ) * (1 / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (ℓ : ℝ) * (1 / 4) := by
        have hCard : (𝒲ef.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hPair e heB f hfB hef
        exact mul_le_mul_of_nonneg_right hCard (by norm_num)
    _ = (ℓ : ℝ) / 4 := by ring

private lemma le_scoringGameVal_true_sub_aux {B : Finset X} {𝒲 : Finset (Finset X)} {ℓ : ℕ}
    (hSub : ∀ W ∈ 𝒲, W ⊆ B)
    (hPair : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → (𝒲.filter fun W ↦ e ∈ W ∧ f ∈ W).card ≤ ℓ) :
    ∀ n : ℕ, ∀ M R : Finset X, (B \ (M ∪ R)).card = n → Disjoint M R →
      scoringPot 𝒲 M R - ((n / 2 : ℕ) : ℝ) * ((ℓ : ℝ) / 4) ≤
        (scoringGameVal B 𝒲 true M R : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M R hn hDisj
    rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hnGe2
    · have hnEq0 : n = 0 := by omega
      subst hnEq0
      have hEnd : B \ (M ∪ R) = ∅ := Finset.card_eq_zero.mp hn
      rw [scoringGameVal_terminal B 𝒲 true hEnd]
      have hPot := scoringPot_le_card_filter_subset hSub hEnd
      simp only [Nat.zero_div, Nat.cast_zero, zero_mul, sub_zero]
      exact hPot
    · subst hn1
      have hne : (B \ (M ∪ R)).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heU⟩ := hne
      have hU'eq : B \ (insert e M ∪ R) = (B \ (M ∪ R)).erase e := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hEnd' : B \ (insert e M ∪ R) = ∅ := by
        rw [← Finset.card_eq_zero, hU'eq, Finset.card_erase_of_mem heU, hn]
      have hStep1 :
          scoringGameVal B 𝒲 false (insert e M) R ≤ scoringGameVal B 𝒲 true M R := by
        rw [scoringGameVal_true_step B 𝒲 ⟨e, heU⟩]
        exact Finset.le_sup' (fun x ↦ scoringGameVal B 𝒲 false (insert x M) R) heU
      have hTerm : scoringGameVal B 𝒲 false (insert e M) R = (𝒲.filter (· ⊆ insert e M)).card :=
        scoringGameVal_terminal B 𝒲 false hEnd'
      have hValGe : ((𝒲.filter (· ⊆ insert e M)).card : ℝ) ≤ scoringGameVal B 𝒲 true M R := by
        exact_mod_cast (hTerm.symm.trans_le hStep1)
      have hPot1 : scoringPot 𝒲 (insert e M) R = scoringPot 𝒲 M R + scoringWeight 𝒲 M R e :=
        scoringPot_maker_step 𝒲 M R e
      have hPot2 : scoringPot 𝒲 (insert e M) R ≤ ((𝒲.filter (· ⊆ insert e M)).card : ℝ) :=
        scoringPot_le_card_filter_subset hSub hEnd'
      have hWnn := scoringWeight_nonneg 𝒲 M R e
      have hZero : (1 / 2 : ℕ) = 0 := by decide
      rw [hZero]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      linarith
    · have hGe2 : 2 ≤ n := by omega
      have hne : (B \ (M ∪ R)).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heU, heMax⟩ :=
        Finset.exists_max_image (B \ (M ∪ R)) (scoringWeight 𝒲 M R) hne
      have heB : e ∈ B := (Finset.mem_sdiff.mp heU).1
      have heM : e ∉ M := fun h ↦
        (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_left _ h)
      have heR : e ∉ R := fun h ↦
        (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_right _ h)
      have hU'eq : B \ (insert e M ∪ R) = (B \ (M ∪ R)).erase e := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hU'card : (B \ (insert e M ∪ R)).card = n - 1 := by
        rw [hU'eq, Finset.card_erase_of_mem heU, hn]
      have hne' : (B \ (insert e M ∪ R)).Nonempty := Finset.card_pos.mp (by omega)
      have hStep1 :
          scoringGameVal B 𝒲 false (insert e M) R ≤ scoringGameVal B 𝒲 true M R := by
        rw [scoringGameVal_true_step B 𝒲 hne]
        exact Finset.le_sup' (fun x ↦ scoringGameVal B 𝒲 false (insert x M) R) heU
      have hValFalse : scoringGameVal B 𝒲 false (insert e M) R =
          (B \ (insert e M ∪ R)).inf' hne'
            fun f ↦ scoringGameVal B 𝒲 true (insert e M) (insert f R) :=
        scoringGameVal_false_step B 𝒲 hne'
      obtain ⟨f, hfU', hfEq⟩ := Finset.exists_mem_eq_inf' hne'
        fun x ↦ scoringGameVal B 𝒲 true (insert e M) (insert x R)
      have hfU : f ∈ B \ (M ∪ R) := by
        rw [hU'eq] at hfU'
        exact Finset.erase_subset _ _ hfU'
      have hef : e ≠ f := by
        rw [hU'eq] at hfU'
        exact (Finset.mem_erase.mp hfU').1.symm
      have hfB : f ∈ B := (Finset.mem_sdiff.mp hfU).1
      have hfM : f ∉ M := fun h ↦
        (Finset.mem_sdiff.mp hfU).2 (Finset.mem_union_left _ h)
      have hfR : f ∉ R := fun h ↦
        (Finset.mem_sdiff.mp hfU).2 (Finset.mem_union_right _ h)
      have hfNotIns : f ∉ insert e M := fun h ↦
        (Finset.mem_insert.mp h).elim hef.symm hfM
      have hDisj' : Disjoint (insert e M) (insert f R) :=
        Finset.disjoint_insert_left.mpr
          ⟨fun h ↦ (Finset.mem_insert.mp h).elim hef heR,
           Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩⟩
      have hU''eq : B \ (insert e M ∪ insert f R) = (B \ (insert e M ∪ R)).erase f := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hU''card : (B \ (insert e M ∪ insert f R)).card = n - 2 := by
        rw [hU''eq, Finset.card_erase_of_mem hfU', hU'card]
        omega
      have hIH := ih (n - 2) (by omega) (insert e M) (insert f R) hU''card hDisj'
      have hValGe :
          (scoringGameVal B 𝒲 true (insert e M) (insert f R) : ℝ) ≤
            scoringGameVal B 𝒲 true M R := by
        exact_mod_cast (hfEq.symm.trans_le (hValFalse.symm.trans_le hStep1))
      have hPot1 :
          scoringPot 𝒲 (insert e M) (insert f R) =
            scoringPot 𝒲 (insert e M) R - scoringWeight 𝒲 (insert e M) R f :=
        scoringPot_breaker_step 𝒲 (insert e M) R hfNotIns
      have hPot2 :
          scoringPot 𝒲 (insert e M) R = scoringPot 𝒲 M R + scoringWeight 𝒲 M R e :=
        scoringPot_maker_step 𝒲 M R e
      have hWsplit := scoringWeight_insert_maker_eq 𝒲 M R hef
      have hWmax : scoringWeight 𝒲 M R f ≤ scoringWeight 𝒲 M R e := heMax f hfU
      have hPairBound := scoringWeight_pair_sum_le hPair (R := R) heB hfB hef heM hfM
      have hDivCast : ((n / 2 : ℕ) : ℝ) = (((n - 2) / 2 : ℕ) : ℝ) + 1 := by
        have hEq : n / 2 = (n - 2) / 2 + 1 := by omega
        rw [hEq, Nat.cast_add, Nat.cast_one]
      rw [hDivCast]
      linarith

/-- **Bagan–Duchêne–Gahlawat–Parreau–Renault (2024) Theorem 10 (Maker-starts lower bound)**:
if every winning set `W ∈ 𝒲` satisfies `W ⊆ B` and every pair of distinct elements of `B` lies
in at most `ℓ` sets of `𝒲`, then
`(∑ W ∈ 𝒲, (2 : ℝ)⁻¹ ^ W.card) - B.card * ℓ / 8 ≤ scoringGameVal B 𝒲 true ∅ ∅`. -/
theorem le_scoringGameVal_true_empty_sub {B : Finset X} {𝒲 : Finset (Finset X)} {ℓ : ℕ}
    (hSub : ∀ W ∈ 𝒲, W ⊆ B)
    (hPair : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → (𝒲.filter fun W ↦ e ∈ W ∧ f ∈ W).card ≤ ℓ) :
    (∑ W ∈ 𝒲, ((2 : ℝ)⁻¹) ^ W.card) - (B.card : ℝ) * (ℓ : ℝ) / 8 ≤
      (scoringGameVal B 𝒲 true ∅ ∅ : ℝ) := by
  have hPot0 : scoringPot 𝒲 ∅ ∅ = ∑ W ∈ 𝒲, ((2 : ℝ)⁻¹) ^ W.card := by
    simp [scoringPot]
  have hBound := le_scoringGameVal_true_sub_aux hSub hPair B.card ∅ ∅ (by simp)
    (Finset.disjoint_empty_left _)
  have hDiv : ((B.card / 2 : ℕ) : ℝ) ≤ (B.card : ℝ) / 2 := by
    have hNat : 2 * (B.card / 2) ≤ B.card := Nat.mul_div_le B.card 2
    have hReal : (2 : ℝ) * ((B.card / 2 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hNat
    linarith
  have hMul : ((B.card / 2 : ℕ) : ℝ) * ((ℓ : ℝ) / 4) ≤ (B.card : ℝ) * (ℓ : ℝ) / 8 := by
    have h4 : (0 : ℝ) ≤ (ℓ : ℝ) / 4 := by positivity
    calc ((B.card / 2 : ℕ) : ℝ) * ((ℓ : ℝ) / 4)
        ≤ ((B.card : ℝ) / 2) * ((ℓ : ℝ) / 4) := mul_le_mul_of_nonneg_right hDiv h4
      _ = (B.card : ℝ) * (ℓ : ℝ) / 8 := by ring
  rw [hPot0] at hBound
  linarith

end PotentialBounds

/-! ### 4. Connection to `MakerWins`, `BreakerWinsBiased`, and Erdős–Selfridge -/

section MakerBreakerBridge

variable {X : Type*} [DecidableEq X]

private lemma one_le_scoringGameVal_iff_makerWins_aux (B : Finset X) (𝒲 : Finset (Finset X)) :
    ∀ n : ℕ, ∀ M R : Finset X, (B \ (M ∪ R)).card = n →
      (1 ≤ scoringGameVal B 𝒲 true M R ↔
        ∃ k : ℕ, MakerWins B {D : Finset X | ∃ W ∈ 𝒲, W ⊆ D} k M R) ∧
      (1 ≤ scoringGameVal B 𝒲 false M R ↔
        ∃ k : ℕ, MakerWinsAfterBreaker B {D : Finset X | ∃ W ∈ 𝒲, W ⊆ D} k M R) := by
  let ℱ : Set (Finset X) := {D : Finset X | ∃ W ∈ 𝒲, W ⊆ D}
  have hUpper : IsUpperSet ℱ := fun _ _ hSub ⟨W, hW, hWD⟩ ↦ ⟨W, hW, hWD.trans hSub⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M R hn
    by_cases hEnd : B \ (M ∪ R) = ∅
    · have hTerm : ∀ mt : Bool, 1 ≤ scoringGameVal B 𝒲 mt M R ↔ M ∈ ℱ := fun mt ↦ by
        rw [scoringGameVal_terminal B 𝒲 mt hEnd, Nat.succ_le_iff, Finset.card_pos]
        simp [Finset.Nonempty, ℱ]
      constructor
      · rw [hTerm true]
        refine ⟨fun hM ↦ ⟨0, MakerWins.done hM⟩, fun ⟨k, hk⟩ ↦ ?_⟩
        cases hk with
        | done hM => exact hM
        | step _ hv _ => simp [hEnd] at hv
      · rw [hTerm false]
        refine ⟨fun hM ↦ ⟨0, MakerWinsAfterBreaker.done hM⟩, fun ⟨k, hk⟩ ↦ ?_⟩
        cases hk with
        | done hM => exact hM
        | step hne _ => simp [hEnd] at hne
    · have hne : (B \ (M ∪ R)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      have hM : 1 ≤ scoringGameVal B 𝒲 true M R ↔ ∃ k : ℕ, MakerWins B ℱ k M R := by
        rw [scoringGameVal_true_step B 𝒲 hne]
        have hSup :
            1 ≤ (B \ (M ∪ R)).sup' hne (fun e ↦ scoringGameVal B 𝒲 false (insert e M) R) ↔
              ∃ e ∈ B \ (M ∪ R), 1 ≤ scoringGameVal B 𝒲 false (insert e M) R := by
          constructor
          · intro hLe
            obtain ⟨e, he, hEq⟩ := Finset.exists_mem_eq_sup' hne
              fun x ↦ scoringGameVal B 𝒲 false (insert x M) R
            exact ⟨e, he, hEq ▸ hLe⟩
          · rintro ⟨e, he, hLe⟩
            exact hLe.trans
              (Finset.le_sup' (fun x ↦ scoringGameVal B 𝒲 false (insert x M) R) he)
        rw [hSup]
        constructor
        · rintro ⟨e, he, hVal⟩
          have hLt : (B \ (insert e M ∪ R)).card < n := hn ▸ card_sdiff_insert_left_lt he
          obtain ⟨k, hk⟩ := ((ih _ hLt (insert e M) R rfl).2).mp hVal
          exact ⟨k + 1, MakerWins.step e he hk⟩
        · rintro ⟨k, hk⟩
          cases hk with
          | done hMem =>
            obtain ⟨e, he⟩ := hne
            have hLt : (B \ (insert e M ∪ R)).card < n := hn ▸ card_sdiff_insert_left_lt he
            have hIns : insert e M ∈ ℱ := hUpper (Finset.subset_insert e M) hMem
            exact ⟨e, he, ((ih _ hLt (insert e M) R rfl).2).mpr
              ⟨0, MakerWinsAfterBreaker.done hIns⟩⟩
          | step e he hNext =>
            have hLt : (B \ (insert e M ∪ R)).card < n := hn ▸ card_sdiff_insert_left_lt he
            exact ⟨e, he, ((ih _ hLt (insert e M) R rfl).2).mpr ⟨_, hNext⟩⟩
      have hB :
          1 ≤ scoringGameVal B 𝒲 false M R ↔ ∃ k : ℕ, MakerWinsAfterBreaker B ℱ k M R := by
        rw [scoringGameVal_false_step B 𝒲 hne, Finset.le_inf'_iff]
        constructor
        · intro hAll
          refine ⟨(B \ (M ∪ R)).card, MakerWinsAfterBreaker.step hne fun f hf ↦ ?_⟩
          have hLt : (B \ (M ∪ insert f R)).card < n := hn ▸ card_sdiff_insert_right_lt hf
          obtain ⟨k, hk⟩ := ((ih _ hLt M (insert f R) rfl).1).mp (hAll f hf)
          have hLt' : (B \ (M ∪ insert f R)).card < (B \ (M ∪ R)).card :=
            card_sdiff_insert_right_lt hf
          exact hk.le_ceil_half_sdiff.mono_k (by omega)
        · rintro ⟨k, hk⟩ f hf
          have hLt : (B \ (M ∪ insert f R)).card < n := hn ▸ card_sdiff_insert_right_lt hf
          refine ((ih _ hLt M (insert f R) rfl).1).mpr ?_
          cases hk with
          | done hMem => exact ⟨0, MakerWins.done hMem⟩
          | step _ hNext => exact ⟨_, hNext f hf⟩
      exact ⟨hM, hB⟩

/-- Maker can force a strictly positive score in the Maker-starts scoring game iff Maker has a
winning strategy in the corresponding decision Maker–Breaker game. -/
theorem scoringGameVal_pos_iff_makerWins (B : Finset X) (𝒲 : Finset (Finset X)) :
    0 < scoringGameVal B 𝒲 true ∅ ∅ ↔
      ∃ k : ℕ, MakerWins B {D : Finset X | ∃ W ∈ 𝒲, W ⊆ D} k ∅ ∅ :=
  Nat.succ_le_iff.symm.trans (one_le_scoringGameVal_iff_makerWins_aux B 𝒲 _ ∅ ∅ rfl).1

/-- The Maker-starts scoring game value equals `0` iff Breaker has a winning strategy in the
unbiased `(1, 1)`-Maker–Breaker game for the upper closure of `𝒲`. -/
theorem scoringGameVal_eq_zero_iff_breakerWins (B : Finset X) (𝒲 : Finset (Finset X)) :
    scoringGameVal B 𝒲 true ∅ ∅ = 0 ↔
      BreakerWinsBiased 1 1 B {D : Finset X | ∃ W ∈ 𝒲, W ⊆ D} := by
  have hZero : scoringGameVal B 𝒲 true ∅ ∅ = 0 ↔ ¬ 0 < scoringGameVal B 𝒲 true ∅ ∅ := by omega
  rw [hZero, scoringGameVal_pos_iff_makerWins, breakerWinsBiased_def]
  push Not
  exact forall_congr' fun k ↦ not_congr biasedMakerWins_one_one_iff_makerWins.symm

/-- **Erdős–Selfridge zero-score criterion**: if `∑ W ∈ 𝒲, (2 : ℝ) ^ (-(W.card : ℤ) + 1) < 1`,
then `scoringGameVal B 𝒲 true ∅ ∅ = 0` (via `Combinatorics.breakerWinsBiased_of_sum_lt`). -/
theorem scoringGameVal_true_empty_eq_zero_of_sum_lt (B : Finset X) {𝒲 : Finset (Finset X)}
    (hSum : (∑ W ∈ 𝒲, (2 : ℝ) ^ (-(W.card : ℤ) + 1)) < 1) :
    scoringGameVal B 𝒲 true ∅ ∅ = 0 := by
  rw [scoringGameVal_eq_zero_iff_breakerWins]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hOne : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
  have hTerm : ∀ W : Finset X,
      (2 : ℝ) * ((((1 : ℕ) : ℝ) + 1)⁻¹) ^ W.card = (2 : ℝ) ^ (-(W.card : ℤ) + 1) := by
    intro W
    rw [hOne, zpow_add₀ h2, zpow_neg, zpow_natCast, zpow_one, inv_pow]
    ring
  have hSum' :
      (∑ W ∈ 𝒲, ((((1 : ℕ) : ℝ) + 1)⁻¹) ^ W.card) < (((1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hMulLt : (2 : ℝ) * ∑ W ∈ 𝒲, ((((1 : ℕ) : ℝ) + 1)⁻¹) ^ W.card < 1 := by
      rw [Finset.mul_sum]
      simp_rw [hTerm]
      exact hSum
    rw [hOne]
    linarith
  exact breakerWinsBiased_of_sum_lt (fun _ h ↦ h) hSum'

end MakerBreakerBridge

/-! ### 5. Nontrivial Finite Witnesses and Tightness Examples -/

section Witnesses

/-- Maker-starts evaluation on the `Fin 3` fork `{{0, 1}, {0, 2}}`: Maker wins one edge by
claiming `0` first (`scoringGameVal = 1`). -/
theorem scoringGameVal_fin_three_fork_true :
    scoringGameVal (Finset.univ : Finset (Fin 3))
      {({0, 1} : Finset (Fin 3)), {0, 2}} true ∅ ∅ = 1 := by
  let 𝒲 : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}}
  have hLow : 1 ≤ scoringGameVal (Finset.univ : Finset (Fin 3)) 𝒲 true ∅ ∅ := by
    let Inv : Bool → Finset (Fin 3) → Finset (Fin 3) → Prop := fun mt M R ↦
      Disjoint M R ∧
        ((mt = true ∧ M.card = R.card ∧ (M = ∅ ∨ (0 : Fin 3) ∈ M)) ∨
         (mt = false ∧ M.card = R.card + 1 ∧ (0 : Fin 3) ∈ M))
    refine le_scoringGameVal_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩ ?_ ?_ ?_
    · rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
      have hUni : M' ∪ R' = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hNot
        have hx : x ∈ (Finset.univ : Finset (Fin 3)) \ (M' ∪ R') :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ hNot (Finset.mem_union.mp h)⟩
        rw [hEnd] at hx
        exact Finset.notMem_empty x hx
      have hCardSum : M'.card + R'.card = 3 := by
        calc M'.card + R'.card = (M' ∪ R').card := (Finset.card_union_of_disjoint hDisj).symm
          _ = (Finset.univ : Finset (Fin 3)).card := by rw [hUni]
          _ = 3 := by decide
      rcases hSt with ⟨_, hEq, _⟩ | ⟨_, hEq, hZero⟩
      · omega
      · have hM2 : M'.card = 2 := by omega
        have hHit : ({0, 1} : Finset (Fin 3)) ⊆ M' ∨ ({0, 2} : Finset (Fin 3)) ⊆ M' := by
          by_cases h1 : (1 : Fin 3) ∈ M'
          · left
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hZero
            · rw [Finset.mem_singleton.mp hx']; exact h1
          · right
            have hSub02 : M' ⊆ ({0, 2} : Finset (Fin 3)) := fun x hx ↦ by
              fin_cases x <;> simp_all
            have hEq02 : M' = ({0, 2} : Finset (Fin 3)) :=
              Finset.eq_of_subset_of_card_le hSub02 (by rw [hM2]; decide)
            rw [hEq02]
        rcases hHit with hSub | hSub
        · exact Finset.card_pos.mpr ⟨{0, 1}, Finset.mem_filter.mpr ⟨by simp [𝒲], hSub⟩⟩
        · exact Finset.card_pos.mpr ⟨{0, 2}, Finset.mem_filter.mpr ⟨by simp [𝒲], hSub⟩⟩
    · rintro M' R' ⟨hDisj, ⟨_, hEq, hZero⟩ | ⟨hFalse, _, _⟩⟩ hne
      · rcases hZero with rfl | h0M
        · have hR0 : R' = ∅ := Finset.card_eq_zero.mp (by simpa using hEq.symm)
          subst hR0
          refine ⟨0, by decide, Finset.disjoint_singleton_left.mpr (by simp),
            Or.inr ⟨rfl, by simp, Finset.mem_singleton_self 0⟩⟩
        · obtain ⟨e, he⟩ := hne
          have heM : e ∉ M' := fun h ↦
            (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
          have heR : e ∉ R' := fun h ↦
            (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
          refine ⟨e, he, Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩,
            Or.inr ⟨rfl, ?_, Finset.mem_insert_of_mem h0M⟩⟩
          rw [Finset.card_insert_of_notMem heM, hEq]
      · simp at hFalse
    · rintro M' R' ⟨hDisj, ⟨hTrue, _, _⟩ | ⟨_, hEq, h0M⟩⟩ _ f hf
      · simp at hTrue
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inl ⟨rfl, ?_, Or.inr h0M⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
  have hUp : scoringGameVal (Finset.univ : Finset (Fin 3)) 𝒲 true ∅ ∅ ≤ 1 := by
    let Inv : Bool → Finset (Fin 3) → Finset (Fin 3) → Prop := fun mt M R ↦
      Disjoint M R ∧ ((mt = true ∧ M.card = R.card) ∨ (mt = false ∧ M.card = R.card + 1))
    refine scoringGameVal_le_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩ ?_ ?_ ?_
    · rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
      have hUni : M' ∪ R' = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hNot
        have hx : x ∈ (Finset.univ : Finset (Fin 3)) \ (M' ∪ R') :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ hNot (Finset.mem_union.mp h)⟩
        rw [hEnd] at hx
        exact Finset.notMem_empty x hx
      have hCardSum : M'.card + R'.card = 3 := by
        calc M'.card + R'.card = (M' ∪ R').card := (Finset.card_union_of_disjoint hDisj).symm
          _ = (Finset.univ : Finset (Fin 3)).card := by rw [hUni]
          _ = 3 := by decide
      have hM2 : M'.card = 2 := by
        rcases hSt with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> omega
      by_cases h1 : ({0, 1} : Finset (Fin 3)) ⊆ M'
      · by_cases h2 : ({0, 2} : Finset (Fin 3)) ⊆ M'
        · exfalso
          have hAll : (Finset.univ : Finset (Fin 3)) ⊆ M' := fun x _ ↦ by
            fin_cases x
            · exact h1 (by decide)
            · exact h1 (by decide)
            · exact h2 (by decide)
          have h3 := Finset.card_le_card hAll
          have hUniCard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
          omega
        · have hSub : 𝒲.filter (· ⊆ M') ⊆ {({0, 1} : Finset (Fin 3))} := by
            intro W hW
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp hW).1 with rfl | hW2
            · exact Finset.mem_singleton_self _
            · rw [Finset.mem_singleton.mp hW2] at hW
              exact absurd (Finset.mem_filter.mp hW).2 h2
          exact (Finset.card_le_card hSub).trans (by simp)
      · have hSub : 𝒲.filter (· ⊆ M') ⊆ {({0, 2} : Finset (Fin 3))} := by
          intro W hW
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hW).1 with rfl | hW2
          · exact absurd (Finset.mem_filter.mp hW).2 h1
          · exact hW2
        exact (Finset.card_le_card hSub).trans (by simp)
    · rintro M' R' ⟨hDisj, ⟨_, hEq⟩ | ⟨hFalse, _⟩⟩ _ e he
      · have heM : e ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
        have heR : e ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem heM, hEq]
      · simp at hFalse
    · rintro M' R' ⟨hDisj, ⟨hTrue, _⟩ | ⟨_, hEq⟩⟩ ⟨f, hf⟩
      · simp at hTrue
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨f, hf, Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
  exact le_antisymm hUp hLow

/-- Breaker-starts evaluation on the `Fin 3` fork `{{0, 1}, {0, 2}}`: Breaker blocks both edges
by claiming `0` first (`scoringGameVal = 0`), strictly separating Maker-starts and Breaker-starts
play. -/
theorem scoringGameVal_fin_three_fork_false :
    scoringGameVal (Finset.univ : Finset (Fin 3))
      {({0, 1} : Finset (Fin 3)), {0, 2}} false ∅ ∅ = 0 := by
  let 𝒲 : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}}
  apply Nat.eq_zero_of_le_zero
  let Inv : Bool → Finset (Fin 3) → Finset (Fin 3) → Prop := fun mt M R ↦
    Disjoint M R ∧ ((mt = false ∧ M = ∅ ∧ R = ∅) ∨ (0 : Fin 3) ∈ R)
  refine scoringGameVal_le_of_invariant Inv
    ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl, rfl⟩⟩ ?_ ?_ ?_
  · rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
    rcases hSt with ⟨_, rfl, rfl⟩ | h0R
    · exfalso
      have h0 : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) \ (∅ ∪ ∅) := by decide
      rw [hEnd] at h0
      exact Finset.notMem_empty 0 h0
    · have h0NotM : (0 : Fin 3) ∉ M' := Finset.disjoint_right.mp hDisj h0R
      have hEmp : 𝒲.filter (· ⊆ M') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro W hW hWM
        rcases Finset.mem_insert.mp hW with rfl | hW2
        · exact h0NotM (hWM (by decide))
        · rw [Finset.mem_singleton.mp hW2] at hWM
          exact h0NotM (hWM (by decide))
      rw [hEmp, Finset.card_empty]
  · rintro M' R' ⟨hDisj, ⟨hFalse, _⟩ | h0R⟩ _ e he
    · simp at hFalse
    · have heR : e ∉ R' := fun h ↦
        (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
      exact ⟨Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inr h0R⟩
  · rintro M' R' ⟨hDisj, ⟨_, rfl, rfl⟩ | h0R⟩ hne
    · exact ⟨0, by decide, Finset.disjoint_singleton_right.mpr (by simp),
        Or.inr (Finset.mem_singleton_self 0)⟩
    · obtain ⟨f, hf⟩ := hne
      have hfM : f ∉ M' := fun h ↦
        (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
      exact ⟨f, hf, Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩,
        Or.inr (Finset.mem_insert_of_mem h0R)⟩

/-- Exact tightness witness for Bagan et al. (2024) Theorem 10 (Maker-starts lower bound): on
`Fin 4` with all `6` pairs (`ℓ = 1`), the Maker-starts value equals
`1 = 6 * (1/4) - 4 * 1 / 8`. -/
theorem scoringGameVal_fin_four_pairs_true :
    scoringGameVal (Finset.univ : Finset (Fin 4))
      ((Finset.univ : Finset (Fin 4)).powersetCard 2) true ∅ ∅ = 1 := by
  let 𝒲 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let Inv : Bool → Finset (Fin 4) → Finset (Fin 4) → Prop := fun mt M R ↦
    Disjoint M R ∧ ((mt = true ∧ M.card = R.card) ∨ (mt = false ∧ M.card = R.card + 1))
  have hTermCard : ∀ mt' M' R', Inv mt' M' R' → (Finset.univ : Finset (Fin 4)) \ (M' ∪ R') = ∅ →
      (𝒲.filter (· ⊆ M')).card = 1 := by
    rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
    have hUni : M' ∪ R' = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_contra hNot
      have hx : x ∈ (Finset.univ : Finset (Fin 4)) \ (M' ∪ R') :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ hNot (Finset.mem_union.mp h)⟩
      rw [hEnd] at hx
      exact Finset.notMem_empty x hx
    have hCardSum : M'.card + R'.card = 4 := by
      calc M'.card + R'.card = (M' ∪ R').card := (Finset.card_union_of_disjoint hDisj).symm
        _ = (Finset.univ : Finset (Fin 4)).card := by rw [hUni]
        _ = 4 := by decide
    have hM2 : M'.card = 2 := by
      rcases hSt with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> omega
    have hEqSing : 𝒲.filter (· ⊆ M') = {M'} := by
      ext W
      simp only [𝒲, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hW2, hWM⟩ ↦ Finset.eq_of_subset_of_card_le hWM (by omega), fun hW ↦ ?_⟩
      rw [hW]
      exact ⟨hM2, Finset.Subset.rfl⟩
    rw [hEqSing, Finset.card_singleton]
  have hLow : 1 ≤ scoringGameVal (Finset.univ : Finset (Fin 4)) 𝒲 true ∅ ∅ := by
    refine le_scoringGameVal_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩
      (fun mt' M' R' hI hE ↦ (hTermCard mt' M' R' hI hE).ge) ?_ ?_
    · rintro M' R' ⟨hDisj, ⟨_, hEq⟩ | ⟨hFalse, _⟩⟩ ⟨e, he⟩
      · have heM : e ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
        have heR : e ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
        refine ⟨e, he, Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem heM, hEq]
      · simp at hFalse
    · rintro M' R' ⟨hDisj, ⟨hTrue, _⟩ | ⟨_, hEq⟩⟩ _ f hf
      · simp at hTrue
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
  have hUp : scoringGameVal (Finset.univ : Finset (Fin 4)) 𝒲 true ∅ ∅ ≤ 1 := by
    refine scoringGameVal_le_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩
      (fun mt' M' R' hI hE ↦ (hTermCard mt' M' R' hI hE).le) ?_ ?_
    · rintro M' R' ⟨hDisj, ⟨_, hEq⟩ | ⟨hFalse, _⟩⟩ _ e he
      · have heM : e ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
        have heR : e ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem heM, hEq]
      · simp at hFalse
    · rintro M' R' ⟨hDisj, ⟨hTrue, _⟩ | ⟨_, hEq⟩⟩ ⟨f, hf⟩
      · simp at hTrue
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨f, hf, Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
  exact le_antisymm hUp hLow

/-- Exact tightness witness for Bagan et al. (2024) Theorem 10 (Breaker-starts upper bound): on
`Fin 4` with all `4` singletons, the Breaker-starts value equals `2 = 4 * (1/2)`. -/
theorem scoringGameVal_fin_four_singletons_false :
    scoringGameVal (Finset.univ : Finset (Fin 4))
      ((Finset.univ : Finset (Fin 4)).powersetCard 1) false ∅ ∅ = 2 := by
  let 𝒲 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 1
  let Inv : Bool → Finset (Fin 4) → Finset (Fin 4) → Prop := fun mt M R ↦
    Disjoint M R ∧ ((mt = false ∧ M.card = R.card) ∨ (mt = true ∧ R.card = M.card + 1))
  have hTermCard : ∀ mt' M' R', Inv mt' M' R' → (Finset.univ : Finset (Fin 4)) \ (M' ∪ R') = ∅ →
      (𝒲.filter (· ⊆ M')).card = 2 := by
    rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
    have hUni : M' ∪ R' = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_contra hNot
      have hx : x ∈ (Finset.univ : Finset (Fin 4)) \ (M' ∪ R') :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ hNot (Finset.mem_union.mp h)⟩
      rw [hEnd] at hx
      exact Finset.notMem_empty x hx
    have hCardSum : M'.card + R'.card = 4 := by
      calc M'.card + R'.card = (M' ∪ R').card := (Finset.card_union_of_disjoint hDisj).symm
        _ = (Finset.univ : Finset (Fin 4)).card := by rw [hUni]
        _ = 4 := by decide
    have hM2 : M'.card = 2 := by
      rcases hSt with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> omega
    have hEqPow : 𝒲.filter (· ⊆ M') = M'.powersetCard 1 := by
      ext W
      simp only [𝒲, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hW1, hWM⟩ ↦ ⟨hWM, hW1⟩, fun ⟨hWM, hW1⟩ ↦ ⟨hW1, hWM⟩⟩
    rw [hEqPow, Finset.card_powersetCard, hM2]
    decide
  have hLow : 2 ≤ scoringGameVal (Finset.univ : Finset (Fin 4)) 𝒲 false ∅ ∅ := by
    refine le_scoringGameVal_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩
      (fun mt' M' R' hI hE ↦ (hTermCard mt' M' R' hI hE).ge) ?_ ?_
    · rintro M' R' ⟨hDisj, ⟨hFalse, _⟩ | ⟨_, hEq⟩⟩ ⟨e, he⟩
      · simp at hFalse
      · have heM : e ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
        have heR : e ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
        refine ⟨e, he, Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem heM, hEq]
    · rintro M' R' ⟨hDisj, ⟨_, hEq⟩ | ⟨hTrue, _⟩⟩ _ f hf
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
      · simp at hTrue
  have hUp : scoringGameVal (Finset.univ : Finset (Fin 4)) 𝒲 false ∅ ∅ ≤ 2 := by
    refine scoringGameVal_le_of_invariant Inv
      ⟨Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩
      (fun mt' M' R' hI hE ↦ (hTermCard mt' M' R' hI hE).le) ?_ ?_
    · rintro M' R' ⟨hDisj, ⟨hFalse, _⟩ | ⟨_, hEq⟩⟩ _ e he
      · simp at hFalse
      · have heM : e ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
        have heR : e ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨heR, hDisj⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem heM, hEq]
    · rintro M' R' ⟨hDisj, ⟨_, hEq⟩ | ⟨hTrue, _⟩⟩ ⟨f, hf⟩
      · have hfM : f ∉ M' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_left _ h)
        have hfR : f ∉ R' := fun h ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_union_right _ h)
        refine ⟨f, hf, Finset.disjoint_insert_right.mpr ⟨hfM, hDisj⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [Finset.card_insert_of_notMem hfR, hEq]
      · simp at hTrue
  exact le_antisymm hUp hLow

/-- Erdős–Selfridge zero-score witness on `Fin 4`: for the single `3`-element winning set
`{0, 1, 2}`, `2^(-3 + 1) = 1/4 < 1` forces `scoringGameVal = 0`. -/
theorem scoringGameVal_fin_four_es_witness :
    scoringGameVal (Finset.univ : Finset (Fin 4))
      {({0, 1, 2} : Finset (Fin 4))} true ∅ ∅ = 0 := by
  refine scoringGameVal_true_empty_eq_zero_of_sum_lt (Finset.univ : Finset (Fin 4)) ?_
  have hCard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  simp [hCard]
  norm_num

end Witnesses

end Combinatorics
