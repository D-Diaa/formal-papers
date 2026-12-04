module

public import PaperLib.Combinatorics.PositionalGame.ScoringGame

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Constructor–Blocker Positional Games

General theory of Constructor–Blocker positional games played on a finite board `B : Finset X`
with a legality constraint `legal : Finset X → Prop` on Constructor's claimed set and an arbitrary
terminal payoff `score : Finset X → ℕ`. Two players, Constructor and Blocker, alternate claiming
elements of `B \ (C ∪ R)`: Constructor may only claim an element `e` preserving
`legal (insert e C)` (`cbLegalMoves B legal C R`), whereas Blocker may claim any unclaimed element
`f ∈ B \ (C ∪ R)`. Play ends as soon as `cbLegalMoves B legal C R = ∅`, at which point
Constructor earns `score C`.

We formalize hereditary legality predicates (`IsHereditaryPred`), legal moves (`cbLegalMoves`),
the recursive minimax game value (`cbGameVal`), dual strategy-invariant lower and upper bounds
(`le_cbGameVal_of_invariant`, `cbGameVal_le_of_invariant`), finite-step reachability
(`CtorForces`) with sequential composition (`CtorForces.trans`), score and legality monotonicity
(`cbGameVal_mono_score`, `cbGameVal_mono_legal`), the supremum upper bound over legal subsets of
`B` (`cbGameVal_le_finset_sup_legal`, `cbGameVal_le_sup_legal`), exact coincidence with
`Combinatorics.scoringGameVal` when `legal := fun _ ↦ True` (`cbGameVal_eq_scoringGameVal`), and
concrete separation witnesses on `Fin 3`.

## Main declarations

- `Combinatorics.IsHereditaryPred`, `Combinatorics.isHereditaryPred_def`,
  `Combinatorics.isHereditaryPred_iff`, `Combinatorics.IsHereditaryPred.subset`,
  `Combinatorics.IsHereditaryPred.and`
- `Combinatorics.cbLegalMoves`, `Combinatorics.cbLegalMoves_def`,
  `Combinatorics.mem_cbLegalMoves_iff`, `Combinatorics.cbLegalMoves_subset_sdiff`,
  `Combinatorics.cbLegalMoves_true`
- `Combinatorics.cbGameVal`, `Combinatorics.cbGameVal_def`,
  `Combinatorics.cbGameVal_terminal`, `Combinatorics.cbGameVal_true_step`,
  `Combinatorics.cbGameVal_false_step`
- `Combinatorics.le_cbGameVal_of_invariant`, `Combinatorics.cbGameVal_le_of_invariant`
- `Combinatorics.CtorForces`, `Combinatorics.ctorForces_zero_iff`,
  `Combinatorics.ctorForces_true_succ_iff`, `Combinatorics.ctorForces_false_iff`,
  `Combinatorics.CtorForces.mono_k`, `Combinatorics.CtorForces.mono_goal`,
  `Combinatorics.CtorForces.trans`, `Combinatorics.CtorForces.cbGameVal_ge`
- `Combinatorics.cbGameVal_mono_score`, `Combinatorics.cbGameVal_mono_legal`,
  `Combinatorics.cbGameVal_le_finset_sup_legal`, `Combinatorics.cbGameVal_le_sup_legal`,
  `Combinatorics.cbGameVal_eq_scoringGameVal`
- `Combinatorics.isHereditaryPred_fin_three_conflict`,
  `Combinatorics.cbGameVal_fin_three_conflict_true`,
  `Combinatorics.scoringGameVal_fin_three_singletons_true`,
  `Combinatorics.cbGameVal_fin_three_lt_scoringGameVal`,
  `Combinatorics.ctorForces_fin_three_conflict`
-/

public section

namespace Combinatorics

/-! ### 1. Hereditary Predicates and Legal Constructor Moves -/

section Legality

variable {X : Type*}

/-- A predicate `P : Finset X → Prop` is hereditary if it is closed under passing to subsets. -/
def IsHereditaryPred (P : Finset X → Prop) : Prop :=
  ∀ ⦃A B : Finset X⦄, A ⊆ B → P B → P A

/-- Definitional unfolding of `Combinatorics.IsHereditaryPred`. -/
theorem isHereditaryPred_def (P : Finset X → Prop) :
    IsHereditaryPred P = ∀ ⦃A B : Finset X⦄, A ⊆ B → P B → P A := by
  rw [IsHereditaryPred]

/-- Characterization of `Combinatorics.IsHereditaryPred`. -/
theorem isHereditaryPred_iff (P : Finset X → Prop) :
    IsHereditaryPred P ↔ ∀ ⦃A B : Finset X⦄, A ⊆ B → P B → P A := by
  rw [isHereditaryPred_def]

/-- Subset closure for a hereditary predicate. -/
theorem IsHereditaryPred.subset {P : Finset X → Prop} (hP : IsHereditaryPred P)
    {A B : Finset X} (hAB : A ⊆ B) (hB : P B) : P A := by
  rw [isHereditaryPred_def] at hP
  exact hP hAB hB

/-- The conjunction of two hereditary predicates is hereditary. -/
theorem IsHereditaryPred.and {P Q : Finset X → Prop} (hP : IsHereditaryPred P)
    (hQ : IsHereditaryPred Q) : IsHereditaryPred fun A ↦ P A ∧ Q A := by
  rw [isHereditaryPred_def] at hP hQ ⊢
  exact fun _ _ hAB ⟨hPB, hQB⟩ ↦ ⟨hP hAB hPB, hQ hAB hQB⟩

/-- The finite set of legal moves available to Constructor from state `(C, R)` on board `B`
under legality constraint `legal`. -/
def cbLegalMoves [DecidableEq X] (B : Finset X) (legal : Finset X → Prop)
    [DecidablePred legal] (C R : Finset X) : Finset X :=
  (B \ (C ∪ R)).filter fun e ↦ legal (insert e C)

/-- Definitional unfolding of `Combinatorics.cbLegalMoves`. -/
theorem cbLegalMoves_def [DecidableEq X] (B : Finset X) (legal : Finset X → Prop)
    [DecidablePred legal] (C R : Finset X) :
    cbLegalMoves B legal C R = (B \ (C ∪ R)).filter fun e ↦ legal (insert e C) := by
  rw [cbLegalMoves]

/-- Membership characterization for `Combinatorics.cbLegalMoves`. -/
@[simp, grind =]
theorem mem_cbLegalMoves_iff [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {C R : Finset X} {e : X} :
    e ∈ cbLegalMoves B legal C R ↔ e ∈ B ∧ e ∉ C ∧ e ∉ R ∧ legal (insert e C) := by
  simp only [cbLegalMoves_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or,
    and_assoc]

/-- Every legal Constructor move belongs to the unclaimed board `B \ (C ∪ R)`. -/
theorem cbLegalMoves_subset_sdiff [DecidableEq X] (B : Finset X) (legal : Finset X → Prop)
    [DecidablePred legal] (C R : Finset X) : cbLegalMoves B legal C R ⊆ B \ (C ∪ R) := by
  rw [cbLegalMoves_def]
  exact Finset.filter_subset _ _

/-- Under the vacuous legality constraint `fun _ ↦ True`, every unclaimed board element is a
legal Constructor move. -/
@[simp]
theorem cbLegalMoves_true [DecidableEq X] (B C R : Finset X) :
    cbLegalMoves B (fun _ ↦ True) C R = B \ (C ∪ R) := by
  simp [cbLegalMoves_def]

end Legality

/-! ### 2. Minimax Value and Recursive Unfolding API -/

section GameValue

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B C R : Finset X} {e : X} (he : e ∈ B \ (C ∪ R)) :
    (B \ (insert e C ∪ R)).card < (B \ (C ∪ R)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
    exact ⟨hx.1, fun h ↦ hx.2 (h.elim (Or.inl ∘ Or.inr) Or.inr)⟩
  · have hm := hSub he
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm
    exact hm.2 (Or.inl (Or.inl True.intro))

private lemma card_sdiff_insert_right_lt {B C R : Finset X} {f : X} (hf : f ∈ B \ (C ∪ R)) :
    (B \ (C ∪ insert f R)).card < (B \ (C ∪ R)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
    exact ⟨hx.1, fun h ↦ hx.2 (h.elim Or.inl (Or.inr ∘ Or.inr))⟩
  · have hm := hSub hf
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm
    exact hm.2 (Or.inr (Or.inl True.intro))

/-- Minimax score value of the Constructor–Blocker positional game on finite board `B` with
Constructor legality predicate `legal` and terminal payoff `score`, starting from turn
`ctorTurn` (`true` for Constructor, `false` for Blocker) and claimed sets `(C, R)`. Play stops
whenever `cbLegalMoves B legal C R` is empty, returning `score C`. -/
def cbGameVal (B : Finset X) (legal : Finset X → Prop) [DecidablePred legal]
    (score : Finset X → ℕ) (ctorTurn : Bool) (C R : Finset X) : ℕ :=
  if h : (cbLegalMoves B legal C R).Nonempty then
    if ctorTurn then
      (cbLegalMoves B legal C R).sup' h fun e ↦
        if _he : e ∈ cbLegalMoves B legal C R then
          cbGameVal B legal score false (insert e C) R
        else 0
    else
      (B \ (C ∪ R)).inf' (h.mono (cbLegalMoves_subset_sdiff B legal C R)) fun f ↦
        if _hf : f ∈ B \ (C ∪ R) then
          cbGameVal B legal score true C (insert f R)
        else 0
  else score C
termination_by (B \ (C ∪ R)).card
decreasing_by
  · exact card_sdiff_insert_left_lt (cbLegalMoves_subset_sdiff B legal C R _he)
  · exact card_sdiff_insert_right_lt _hf

/-- Definitional unfolding of `Combinatorics.cbGameVal`. -/
theorem cbGameVal_def (B : Finset X) (legal : Finset X → Prop) [DecidablePred legal]
    (score : Finset X → ℕ) (ctorTurn : Bool) (C R : Finset X) :
    cbGameVal B legal score ctorTurn C R =
      if h : (cbLegalMoves B legal C R).Nonempty then
        if ctorTurn then
          (cbLegalMoves B legal C R).sup' h fun e ↦
            if _he : e ∈ cbLegalMoves B legal C R then
              cbGameVal B legal score false (insert e C) R
            else 0
        else
          (B \ (C ∪ R)).inf' (h.mono (cbLegalMoves_subset_sdiff B legal C R)) fun f ↦
            if _hf : f ∈ B \ (C ∪ R) then
              cbGameVal B legal score true C (insert f R)
            else 0
      else score C := by
  conv_lhs => rw [cbGameVal]

/-- Terminal evaluation of `Combinatorics.cbGameVal` when no legal Constructor moves remain. -/
@[simp, grind =]
theorem cbGameVal_terminal (B : Finset X) (legal : Finset X → Prop) [DecidablePred legal]
    (score : Finset X → ℕ) (ctorTurn : Bool) {C R : Finset X}
    (hEnd : cbLegalMoves B legal C R = ∅) :
    cbGameVal B legal score ctorTurn C R = score C := by
  rw [cbGameVal_def, dite_eq_right (by simp [hEnd])]

/-- Constructor's turn step recurrence for `Combinatorics.cbGameVal`. -/
@[simp, grind =]
theorem cbGameVal_true_step (B : Finset X) (legal : Finset X → Prop) [DecidablePred legal]
    (score : Finset X → ℕ) {C R : Finset X} (hne : (cbLegalMoves B legal C R).Nonempty) :
    cbGameVal B legal score true C R =
      (cbLegalMoves B legal C R).sup' hne
        fun e ↦ cbGameVal B legal score false (insert e C) R := by
  rw [cbGameVal_def, dite_eq_left hne, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact Finset.sup'_congr hne rfl fun e he ↦ dite_eq_left he

/-- Blocker's turn step recurrence for `Combinatorics.cbGameVal`. -/
@[simp, grind =]
theorem cbGameVal_false_step (B : Finset X) (legal : Finset X → Prop) [DecidablePred legal]
    (score : Finset X → ℕ) {C R : Finset X} (hne : (cbLegalMoves B legal C R).Nonempty) :
    cbGameVal B legal score false C R =
      (B \ (C ∪ R)).inf' (hne.mono (cbLegalMoves_subset_sdiff B legal C R))
        fun f ↦ cbGameVal B legal score true C (insert f R) := by
  rw [cbGameVal_def, dite_eq_left hne, ite_eq_right_iff.mpr fun h ↦ by cases h]
  exact Finset.inf'_congr (hne.mono (cbLegalMoves_subset_sdiff B legal C R)) rfl
    fun f hf ↦ dite_eq_left hf

end GameValue

/-! ### 3. Dual Strategy Invariant Principles -/

section StrategyInvariants

variable {X : Type*} [DecidableEq X]

/-- **Constructor strategy invariant lower bound**: if `Inv` holds at `(mt, C, R)`, ensures
`target ≤ score C'` at every terminal state, provides a legal Constructor move preserving `Inv` on
`true` turns, and preserves `Inv` against every unclaimed Blocker reply on `false` turns, then
`target ≤ cbGameVal B legal score mt C R`. -/
theorem le_cbGameVal_of_invariant {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {score : Finset X → ℕ} {mt : Bool} {C R : Finset X} {target : ℕ}
    (Inv : Bool → Finset X → Finset X → Prop) (h0 : Inv mt C R)
    (hEnd : ∀ mt' C' R', Inv mt' C' R' → cbLegalMoves B legal C' R' = ∅ → target ≤ score C')
    (hCtor : ∀ C' R', Inv true C' R' → (cbLegalMoves B legal C' R').Nonempty →
      ∃ e ∈ cbLegalMoves B legal C' R', Inv false (insert e C') R')
    (hBlocker : ∀ C' R', Inv false C' R' → (cbLegalMoves B legal C' R').Nonempty →
      ∀ f ∈ B \ (C' ∪ R'), Inv true C' (insert f R')) :
    target ≤ cbGameVal B legal score mt C R := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ C' R' : Finset X,
      (B \ (C' ∪ R')).card = n → Inv mt' C' R' →
      target ≤ cbGameVal B legal score mt' C' R' from
    this _ mt C R rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' C' R' hn hInv
    by_cases hEnd' : cbLegalMoves B legal C' R' = ∅
    · rw [cbGameVal_terminal B legal score mt' hEnd']
      exact hEnd mt' C' R' hInv hEnd'
    · have hne : (cbLegalMoves B legal C' R').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hEnd'
      cases mt'
      · rw [cbGameVal_false_step B legal score hne, Finset.le_inf'_iff]
        intro f hf
        exact ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C' (insert f R') rfl
          (hBlocker C' R' hInv hne f hf)
      · obtain ⟨e, he, hInv'⟩ := hCtor C' R' hInv hne
        rw [cbGameVal_true_step B legal score hne]
        have heU := cbLegalMoves_subset_sdiff B legal C' R' he
        exact (ih _ (hn ▸ card_sdiff_insert_left_lt heU) false (insert e C') R' rfl hInv').trans
          (Finset.le_sup' (fun x ↦ cbGameVal B legal score false (insert x C') R') he)

/-- **Blocker strategy invariant upper bound**: if `Inv` holds at `(mt, C, R)`, ensures
`score C' ≤ target` at every terminal state, preserves `Inv` against every legal Constructor move
on `true` turns, and provides an unclaimed Blocker reply preserving `Inv` on `false` turns, then
`cbGameVal B legal score mt C R ≤ target`. -/
theorem cbGameVal_le_of_invariant {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {score : Finset X → ℕ} {mt : Bool} {C R : Finset X} {target : ℕ}
    (Inv : Bool → Finset X → Finset X → Prop) (h0 : Inv mt C R)
    (hEnd : ∀ mt' C' R', Inv mt' C' R' → cbLegalMoves B legal C' R' = ∅ → score C' ≤ target)
    (hCtor : ∀ C' R', Inv true C' R' → (cbLegalMoves B legal C' R').Nonempty →
      ∀ e ∈ cbLegalMoves B legal C' R', Inv false (insert e C') R')
    (hBlocker : ∀ C' R', Inv false C' R' → (cbLegalMoves B legal C' R').Nonempty →
      ∃ f ∈ B \ (C' ∪ R'), Inv true C' (insert f R')) :
    cbGameVal B legal score mt C R ≤ target := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ C' R' : Finset X,
      (B \ (C' ∪ R')).card = n → Inv mt' C' R' →
      cbGameVal B legal score mt' C' R' ≤ target from
    this _ mt C R rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' C' R' hn hInv
    by_cases hEnd' : cbLegalMoves B legal C' R' = ∅
    · rw [cbGameVal_terminal B legal score mt' hEnd']
      exact hEnd mt' C' R' hInv hEnd'
    · have hne : (cbLegalMoves B legal C' R').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hEnd'
      cases mt'
      · obtain ⟨f, hf, hInv'⟩ := hBlocker C' R' hInv hne
        rw [cbGameVal_false_step B legal score hne]
        exact (Finset.inf'_le (fun x ↦ cbGameVal B legal score true C' (insert x R')) hf).trans
          (ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C' (insert f R') rfl hInv')
      · rw [cbGameVal_true_step B legal score hne, Finset.sup'_le_iff]
        intro e he
        have heU := cbLegalMoves_subset_sdiff B legal C' R' he
        exact ih _ (hn ▸ card_sdiff_insert_left_lt heU) false (insert e C') R' rfl
          (hCtor C' R' hInv hne e he)

end StrategyInvariants

/-! ### 4. Finite-Step Reachability (`CtorForces`) -/

section Reachability

variable {X : Type*}

/-- Constructor (playing on board `B` under legality predicate `legal`) can force a goal
state satisfying `Goal turn' C' R'` using at most `k` additional Constructor moves starting from
`(turn, C, R)`. -/
inductive CtorForces [DecidableEq X] (B : Finset X) (legal : Finset X → Prop)
    [DecidablePred legal] (Goal : Bool → Finset X → Finset X → Prop) :
    ℕ → Bool → Finset X → Finset X → Prop where
  | done {k turn C R} (h : Goal turn C R) : CtorForces B legal Goal k turn C R
  | ctorStep {k C R} (e : X) (he : e ∈ cbLegalMoves B legal C R)
      (hNext : CtorForces B legal Goal k false (insert e C) R) :
      CtorForces B legal Goal (k + 1) true C R
  | blockerStep {k C R} (hne : (cbLegalMoves B legal C R).Nonempty)
      (hNext : ∀ f ∈ B \ (C ∪ R), CtorForces B legal Goal k true C (insert f R)) :
      CtorForces B legal Goal k false C R

/-- Zero-step forcing from Constructor's turn holds iff the goal already holds. -/
@[simp, grind =]
theorem ctorForces_zero_iff [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {Goal : Bool → Finset X → Finset X → Prop} {C R : Finset X} :
    CtorForces B legal Goal 0 true C R ↔ Goal true C R := by
  constructor
  · intro h
    cases h with
    | done hG => exact hG
  · exact CtorForces.done

/-- Succ-step unfolding for `Combinatorics.CtorForces` on Constructor's turn. -/
theorem ctorForces_true_succ_iff [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {Goal : Bool → Finset X → Finset X → Prop} {k : ℕ}
    {C R : Finset X} :
    CtorForces B legal Goal (k + 1) true C R ↔
      Goal true C R ∨
        ∃ e ∈ cbLegalMoves B legal C R, CtorForces B legal Goal k false (insert e C) R := by
  constructor
  · intro h
    cases h with
    | done hG => exact Or.inl hG
    | ctorStep e he hNext => exact Or.inr ⟨e, he, hNext⟩
  · rintro (hG | ⟨e, he, hNext⟩)
    · exact CtorForces.done hG
    · exact CtorForces.ctorStep e he hNext

/-- Unfolding for `Combinatorics.CtorForces` on Blocker's turn. -/
theorem ctorForces_false_iff [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {Goal : Bool → Finset X → Finset X → Prop} {k : ℕ}
    {C R : Finset X} :
    CtorForces B legal Goal k false C R ↔
      Goal false C R ∨
        ((cbLegalMoves B legal C R).Nonempty ∧
          ∀ f ∈ B \ (C ∪ R), CtorForces B legal Goal k true C (insert f R)) := by
  constructor
  · intro h
    cases h with
    | done hG => exact Or.inl hG
    | blockerStep hne hNext => exact Or.inr ⟨hne, hNext⟩
  · rintro (hG | ⟨hne, hNext⟩)
    · exact CtorForces.done hG
    · exact CtorForces.blockerStep hne hNext

/-- Increasing the move budget preserves `Combinatorics.CtorForces`. -/
theorem CtorForces.mono_k [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {Goal : Bool → Finset X → Finset X → Prop} {k₁ k₂ : ℕ}
    {mt : Bool} {C R : Finset X} (hLe : k₁ ≤ k₂)
    (h : CtorForces B legal Goal k₁ mt C R) : CtorForces B legal Goal k₂ mt C R := by
  induction h generalizing k₂ with
  | done hG => exact CtorForces.done hG
  | ctorStep e he _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact CtorForces.ctorStep e he (ih (by omega))
  | blockerStep hne _ ih =>
    exact CtorForces.blockerStep hne fun f hf ↦ ih f hf hLe

/-- Weakening the target goal preserves `Combinatorics.CtorForces`. -/
theorem CtorForces.mono_goal [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {G₁ G₂ : Bool → Finset X → Finset X → Prop}
    (hG : ∀ mt' C' R', G₁ mt' C' R' → G₂ mt' C' R') {k : ℕ} {mt : Bool} {C R : Finset X}
    (h : CtorForces B legal G₁ k mt C R) : CtorForces B legal G₂ k mt C R := by
  induction h with
  | done hG₁ => exact CtorForces.done (hG _ _ _ hG₁)
  | ctorStep e he _ ih => exact CtorForces.ctorStep e he ih
  | blockerStep hne _ ih => exact CtorForces.blockerStep hne ih

/-- Sequential composition of Constructor forcing strategies. -/
theorem CtorForces.trans [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {G₁ G₂ : Bool → Finset X → Finset X → Prop} {k₁ k₂ : ℕ}
    {mt : Bool} {C R : Finset X} (h₁ : CtorForces B legal G₁ k₁ mt C R)
    (h₂ : ∀ mt' C' R', G₁ mt' C' R' → CtorForces B legal G₂ k₂ mt' C' R') :
    CtorForces B legal G₂ (k₁ + k₂) mt C R := by
  induction h₁ with
  | done hG₁ => exact (h₂ _ _ _ hG₁).mono_k (Nat.le_add_left k₂ _)
  | ctorStep e he _ ih =>
    rw [Nat.succ_add]
    exact CtorForces.ctorStep e he ih
  | blockerStep hne _ ih =>
    exact CtorForces.blockerStep hne ih

/-- If Constructor can force a goal state where `target ≤ cbGameVal B legal score mt' C' R'`,
then `target ≤ cbGameVal B legal score mt C R`. -/
theorem CtorForces.cbGameVal_ge [DecidableEq X] {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {Goal : Bool → Finset X → Finset X → Prop}
    {score : Finset X → ℕ} {target k : ℕ} {mt : Bool} {C R : Finset X}
    (h : CtorForces B legal Goal k mt C R)
    (hGoal : ∀ mt' C' R', Goal mt' C' R' → target ≤ cbGameVal B legal score mt' C' R') :
    target ≤ cbGameVal B legal score mt C R := by
  induction h with
  | done hG => exact hGoal _ _ _ hG
  | @ctorStep _ C' R' e he _ ih =>
    rw [cbGameVal_true_step B legal score ⟨e, he⟩]
    exact ih.trans (Finset.le_sup' (fun x ↦ cbGameVal B legal score false (insert x C') R') he)
  | @blockerStep _ C' R' hne _ ih =>
    rw [cbGameVal_false_step B legal score hne, Finset.le_inf'_iff]
    exact ih

end Reachability

/-! ### 5. Monotonicity, Supremum Bounds, and Scoring-Game Bridge -/

section StructuralBounds

variable {X : Type*} [DecidableEq X]

/-- Pointwise monotonicity of `Combinatorics.cbGameVal` in the terminal score function on
subsets of `B`. -/
theorem cbGameVal_mono_score {B : Finset X} {legal : Finset X → Prop} [DecidablePred legal]
    {score₁ score₂ : Finset X → ℕ} (hScore : ∀ C, C ⊆ B → score₁ C ≤ score₂ C)
    (mt : Bool) {C₀ : Finset X} (hC₀ : C₀ ⊆ B) (R₀ : Finset X) :
    cbGameVal B legal score₁ mt C₀ R₀ ≤ cbGameVal B legal score₂ mt C₀ R₀ := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ C' R' : Finset X, (B \ (C' ∪ R')).card = n → C' ⊆ B →
      cbGameVal B legal score₁ mt' C' R' ≤ cbGameVal B legal score₂ mt' C' R' from
    this _ mt C₀ R₀ rfl hC₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' C' R' hn hC'
    by_cases hEnd : cbLegalMoves B legal C' R' = ∅
    · rw [cbGameVal_terminal B legal score₁ mt' hEnd,
        cbGameVal_terminal B legal score₂ mt' hEnd]
      exact hScore C' hC'
    · have hne : (cbLegalMoves B legal C' R').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt'
      · rw [cbGameVal_false_step B legal score₁ hne, cbGameVal_false_step B legal score₂ hne,
          Finset.le_inf'_iff]
        intro f hf
        exact (Finset.inf'_le (fun x ↦ cbGameVal B legal score₁ true C' (insert x R')) hf).trans
          (ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C' (insert f R') rfl hC')
      · rw [cbGameVal_true_step B legal score₁ hne, cbGameVal_true_step B legal score₂ hne,
          Finset.sup'_le_iff]
        intro e he
        have heU := cbLegalMoves_subset_sdiff B legal C' R' he
        have heB : e ∈ B := (Finset.mem_sdiff.mp heU).1
        have hIns : insert e C' ⊆ B := Finset.insert_subset_iff.mpr ⟨heB, hC'⟩
        exact (ih _ (hn ▸ card_sdiff_insert_left_lt heU) false (insert e C') R' rfl hIns).trans
          (Finset.le_sup' (fun x ↦ cbGameVal B legal score₂ false (insert x C') R') he)

private lemma score_le_cbGameVal_of_mono {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] {score : Finset X → ℕ}
    (hScore : ∀ C₁ C₂, C₁ ⊆ C₂ → score C₁ ≤ score C₂) :
    ∀ n : ℕ, ∀ mt : Bool, ∀ C R : Finset X, (B \ (C ∪ R)).card = n →
      score C ≤ cbGameVal B legal score mt C R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt C R hn
    by_cases hEnd : cbLegalMoves B legal C R = ∅
    · rw [cbGameVal_terminal B legal score mt hEnd]
    · have hne : (cbLegalMoves B legal C R).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      cases mt
      · rw [cbGameVal_false_step B legal score hne, Finset.le_inf'_iff]
        intro f hf
        exact ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C (insert f R) rfl
      · obtain ⟨e, he⟩ := hne
        have heU := cbLegalMoves_subset_sdiff B legal C R he
        rw [cbGameVal_true_step B legal score ⟨e, he⟩]
        exact (hScore C (insert e C) (Finset.subset_insert e C)).trans
          ((ih _ (hn ▸ card_sdiff_insert_left_lt heU) false (insert e C) R rfl).trans
            (Finset.le_sup' (fun x ↦ cbGameVal B legal score false (insert x C) R) he))

/-- Relaxing Constructor's legality predicate monotonically increases `Combinatorics.cbGameVal`
whenever `score` is monotone under set inclusion. -/
theorem cbGameVal_mono_legal {B : Finset X} {legal₁ legal₂ : Finset X → Prop}
    [DecidablePred legal₁] [DecidablePred legal₂] (hLegal : ∀ C, legal₁ C → legal₂ C)
    {score : Finset X → ℕ} (hScore : ∀ C₁ C₂, C₁ ⊆ C₂ → score C₁ ≤ score C₂)
    (mt : Bool) (C R : Finset X) :
    cbGameVal B legal₁ score mt C R ≤ cbGameVal B legal₂ score mt C R := by
  have hMovesSub : ∀ C' R', cbLegalMoves B legal₁ C' R' ⊆ cbLegalMoves B legal₂ C' R' := by
    intro C' R' e he
    rw [mem_cbLegalMoves_iff] at he ⊢
    exact ⟨he.1, he.2.1, he.2.2.1, hLegal _ he.2.2.2⟩
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ C' R' : Finset X, (B \ (C' ∪ R')).card = n →
      cbGameVal B legal₁ score mt' C' R' ≤ cbGameVal B legal₂ score mt' C' R' from
    this _ mt C R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' C' R' hn
    by_cases hEnd₁ : cbLegalMoves B legal₁ C' R' = ∅
    · rw [cbGameVal_terminal B legal₁ score mt' hEnd₁]
      exact score_le_cbGameVal_of_mono hScore _ mt' C' R' rfl
    · have hne₁ : (cbLegalMoves B legal₁ C' R').Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hEnd₁
      have hne₂ : (cbLegalMoves B legal₂ C' R').Nonempty := hne₁.mono (hMovesSub C' R')
      cases mt'
      · rw [cbGameVal_false_step B legal₁ score hne₁, cbGameVal_false_step B legal₂ score hne₂,
          Finset.le_inf'_iff]
        intro f hf
        exact (Finset.inf'_le (fun x ↦ cbGameVal B legal₁ score true C' (insert x R')) hf).trans
          (ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C' (insert f R') rfl)
      · rw [cbGameVal_true_step B legal₁ score hne₁, cbGameVal_true_step B legal₂ score hne₂,
          Finset.sup'_le_iff]
        intro e he
        have heU := cbLegalMoves_subset_sdiff B legal₁ C' R' he
        exact (ih _ (hn ▸ card_sdiff_insert_left_lt heU) false (insert e C') R' rfl).trans
          (Finset.le_sup' (fun x ↦ cbGameVal B legal₂ score false (insert x C') R')
            (hMovesSub C' R' he))

/-- `Combinatorics.cbGameVal` starting from a legal subset `C₀ ⊆ B` is bounded above by the
maximum of `score` over all legal subsets of `B`. -/
theorem cbGameVal_le_finset_sup_legal {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] (score : Finset X → ℕ) (mt : Bool) {C₀ : Finset X}
    (hC₀ : C₀ ⊆ B) (hLegalC₀ : legal C₀) (R₀ : Finset X) :
    cbGameVal B legal score mt C₀ R₀ ≤ (B.powerset.filter legal).sup score := by
  refine cbGameVal_le_of_invariant (fun _ C _ ↦ C ⊆ B ∧ legal C) ⟨hC₀, hLegalC₀⟩ ?_ ?_ ?_
  · rintro _ C' _ ⟨hC', hLegalC'⟩ _
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC', hLegalC'⟩)
  · rintro C' R' ⟨hC', _⟩ _ e he
    rw [mem_cbLegalMoves_iff] at he
    exact ⟨Finset.insert_subset_iff.mpr ⟨he.1, hC'⟩, he.2.2.2⟩
  · rintro C' R' hInv hne
    obtain ⟨f, hf⟩ := hne.mono (cbLegalMoves_subset_sdiff B legal C' R')
    exact ⟨f, hf, hInv⟩

/-- `Combinatorics.cbGameVal` starting from a legal subset `C₀ ⊆ B` is bounded above by
`sSup (score '' {C | C ⊆ B ∧ legal C})`. -/
theorem cbGameVal_le_sup_legal {B : Finset X} {legal : Finset X → Prop}
    [DecidablePred legal] (score : Finset X → ℕ) (mt : Bool) {C₀ : Finset X}
    (hC₀ : C₀ ⊆ B) (hLegalC₀ : legal C₀) (R₀ : Finset X) :
    cbGameVal B legal score mt C₀ R₀ ≤ sSup (score '' {C | C ⊆ B ∧ legal C}) := by
  have hBdd : BddAbove (score '' {C | C ⊆ B ∧ legal C}) := by
    refine ⟨(B.powerset.filter legal).sup score, ?_⟩
    rintro _ ⟨C, ⟨hCB, hLC⟩, rfl⟩
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCB, hLC⟩)
  refine (cbGameVal_le_finset_sup_legal score mt hC₀ hLegalC₀ R₀).trans ?_
  refine Finset.sup_le fun C hC ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  exact le_csSup hBdd ⟨C, hC, rfl⟩

/-- Under the vacuous legality constraint `fun _ ↦ True` and family-counting payoff
`fun C ↦ (𝒲.filter (· ⊆ C)).card`, `Combinatorics.cbGameVal` coincides identically with
`Combinatorics.scoringGameVal`. -/
theorem cbGameVal_eq_scoringGameVal (B : Finset X) (𝒲 : Finset (Finset X)) (mt : Bool)
    (C R : Finset X) :
    cbGameVal B (fun _ ↦ True) (fun C' ↦ (𝒲.filter (· ⊆ C')).card) mt C R =
      scoringGameVal B 𝒲 mt C R := by
  suffices ∀ n : ℕ, ∀ mt' : Bool, ∀ C' R' : Finset X, (B \ (C' ∪ R')).card = n →
      cbGameVal B (fun _ ↦ True) (fun D ↦ (𝒲.filter (· ⊆ D)).card) mt' C' R' =
        scoringGameVal B 𝒲 mt' C' R' from
    this _ mt C R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mt' C' R' hn
    by_cases hEnd : B \ (C' ∪ R') = ∅
    · have hEndCB : cbLegalMoves B (fun _ ↦ True) C' R' = ∅ := by
        rw [cbLegalMoves_true, hEnd]
      rw [cbGameVal_terminal _ _ _ _ hEndCB, scoringGameVal_terminal B 𝒲 mt' hEnd]
    · have hne : (B \ (C' ∪ R')).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEnd
      have hneCB : (cbLegalMoves B (fun _ ↦ True) C' R').Nonempty := by
        rw [cbLegalMoves_true]; exact hne
      cases mt'
      · rw [cbGameVal_false_step _ _ _ hneCB, scoringGameVal_false_step B 𝒲 hne]
        exact Finset.inf'_congr
          (hneCB.mono (cbLegalMoves_subset_sdiff B (fun _ ↦ True) C' R')) rfl
          fun f hf ↦ ih _ (hn ▸ card_sdiff_insert_right_lt hf) true C' (insert f R') rfl
      · rw [cbGameVal_true_step _ _ _ hneCB, scoringGameVal_true_step B 𝒲 hne]
        refine Finset.sup'_congr hneCB (cbLegalMoves_true B C' R') fun e he ↦ ?_
        rw [cbLegalMoves_true] at he
        exact ih _ (hn ▸ card_sdiff_insert_left_lt he) false (insert e C') R' rfl

end StructuralBounds

/-! ### 6. Concrete Separation and Reachability Witnesses on `Fin 3` -/

section Witnesses

/-- The local-conflict constraint on `Fin 3` forbidding `0` from co-occurring with `1` or `2` is
hereditary. -/
theorem isHereditaryPred_fin_three_conflict :
    IsHereditaryPred (fun C : Finset (Fin 3) ↦ (0 : Fin 3) ∈ C → C.card ≤ 1) := by
  rw [isHereditaryPred_iff]
  intro A B hAB hB h0A
  exact (Finset.card_le_card hAB).trans (hB (hAB h0A))

/-- Constructor–Blocker evaluation on `Fin 3` with singleton payoff and local conflict at `0`:
`cbGameVal = 1` when Constructor starts. -/
theorem cbGameVal_fin_three_conflict_true :
    cbGameVal (Finset.univ : Finset (Fin 3))
      (fun C : Finset (Fin 3) ↦ (0 : Fin 3) ∈ C → C.card ≤ 1)
      (fun C ↦ (((Finset.univ : Finset (Fin 3)).powersetCard 1).filter (· ⊆ C)).card)
      true ∅ ∅ = 1 := by
  let B : Finset (Fin 3) := Finset.univ
  let legal : Finset (Fin 3) → Prop := fun C ↦ (0 : Fin 3) ∈ C → C.card ≤ 1
  let 𝒲 : Finset (Finset (Fin 3)) := B.powersetCard 1
  let score : Finset (Fin 3) → ℕ := fun C ↦ (𝒲.filter (· ⊆ C)).card
  have hEnd0 : cbLegalMoves B legal {0} ∅ = ∅ := by decide
  have h0Mem : (0 : Fin 3) ∈ cbLegalMoves B legal ∅ ∅ := by decide
  have h0ne : (cbLegalMoves B legal ∅ ∅).Nonempty := ⟨0, h0Mem⟩
  have hLow : 1 ≤ cbGameVal B legal score true ∅ ∅ := by
    rw [cbGameVal_true_step B legal score h0ne]
    have hStep0 : cbGameVal B legal score false (insert (0 : Fin 3) ∅) ∅ = 1 := by
      change cbGameVal B legal score false ({0} : Finset (Fin 3)) ∅ = 1
      rw [cbGameVal_terminal B legal score false hEnd0]
      decide
    exact hStep0.symm.trans_le
      (Finset.le_sup' (fun x ↦ cbGameVal B legal score false (insert x ∅) ∅) h0Mem)
  have hUp : cbGameVal B legal score true ∅ ∅ ≤ 1 := by
    rw [cbGameVal_true_step B legal score h0ne, Finset.sup'_le_iff]
    intro e _
    have he : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
    rcases he with rfl | rfl | rfl
    · change cbGameVal B legal score false ({0} : Finset (Fin 3)) ∅ ≤ 1
      rw [cbGameVal_terminal B legal score false hEnd0]
      decide
    · have h2Mem : (2 : Fin 3) ∈ cbLegalMoves B legal {1} ∅ := by decide
      have h2ne : (cbLegalMoves B legal {1} ∅).Nonempty := ⟨2, h2Mem⟩
      have h2U : (2 : Fin 3) ∈ B \ ({1} ∪ ∅) := by decide
      have hEnd12 : cbLegalMoves B legal {1} {2} = ∅ := by decide
      change cbGameVal B legal score false ({1} : Finset (Fin 3)) ∅ ≤ 1
      rw [cbGameVal_false_step B legal score h2ne]
      refine (Finset.inf'_le (fun f ↦ cbGameVal B legal score true {1} (insert f ∅)) h2U).trans ?_
      change cbGameVal B legal score true {1} ({2} : Finset (Fin 3)) ≤ 1
      rw [cbGameVal_terminal B legal score true hEnd12]
      decide
    · have h1Mem : (1 : Fin 3) ∈ cbLegalMoves B legal {2} ∅ := by decide
      have h1ne : (cbLegalMoves B legal {2} ∅).Nonempty := ⟨1, h1Mem⟩
      have h1U : (1 : Fin 3) ∈ B \ ({2} ∪ ∅) := by decide
      have hEnd21 : cbLegalMoves B legal {2} {1} = ∅ := by decide
      change cbGameVal B legal score false ({2} : Finset (Fin 3)) ∅ ≤ 1
      rw [cbGameVal_false_step B legal score h1ne]
      refine (Finset.inf'_le (fun f ↦ cbGameVal B legal score true {2} (insert f ∅)) h1U).trans ?_
      change cbGameVal B legal score true {2} ({1} : Finset (Fin 3)) ≤ 1
      rw [cbGameVal_terminal B legal score true hEnd21]
      decide
  exact le_antisymm hUp hLow

/-- Unrestricted Maker–Breaker scoring evaluation on `Fin 3` with all `3` singletons:
`scoringGameVal = 2` when Maker starts. -/
theorem scoringGameVal_fin_three_singletons_true :
    scoringGameVal (Finset.univ : Finset (Fin 3))
      ((Finset.univ : Finset (Fin 3)).powersetCard 1) true ∅ ∅ = 2 := by
  let 𝒲 : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powersetCard 1
  let Inv : Bool → Finset (Fin 3) → Finset (Fin 3) → Prop := fun mt M R ↦
    Disjoint M R ∧ ((mt = true ∧ M.card = R.card) ∨ (mt = false ∧ M.card = R.card + 1))
  have hTermCard : ∀ mt' M' R', Inv mt' M' R' → (Finset.univ : Finset (Fin 3)) \ (M' ∪ R') = ∅ →
      (𝒲.filter (· ⊆ M')).card = 2 := by
    rintro mt' M' R' ⟨hDisj, hSt⟩ hEnd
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
    have hEqPow : 𝒲.filter (· ⊆ M') = M'.powersetCard 1 := by
      ext W
      simp only [𝒲, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hW1, hWM⟩ ↦ ⟨hWM, hW1⟩, fun ⟨hWM, hW1⟩ ↦ ⟨hW1, hWM⟩⟩
    rw [hEqPow, Finset.card_powersetCard, hM2]
    decide
  have hLow : 2 ≤ scoringGameVal (Finset.univ : Finset (Fin 3)) 𝒲 true ∅ ∅ := by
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
  have hUp : scoringGameVal (Finset.univ : Finset (Fin 3)) 𝒲 true ∅ ∅ ≤ 2 := by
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

/-- Strict separation witness between a hereditarily restricted Constructor–Blocker game and the
corresponding unrestricted scoring game on `Fin 3` (`1 < 2`). -/
theorem cbGameVal_fin_three_lt_scoringGameVal :
    cbGameVal (Finset.univ : Finset (Fin 3))
      (fun C : Finset (Fin 3) ↦ (0 : Fin 3) ∈ C → C.card ≤ 1)
      (fun C ↦ (((Finset.univ : Finset (Fin 3)).powersetCard 1).filter (· ⊆ C)).card)
      true ∅ ∅ <
      scoringGameVal (Finset.univ : Finset (Fin 3))
        ((Finset.univ : Finset (Fin 3)).powersetCard 1) true ∅ ∅ := by
  rw [cbGameVal_fin_three_conflict_true, scoringGameVal_fin_three_singletons_true]
  decide

/-- Non-empty `Combinatorics.CtorForces` witness on `Fin 3`: Constructor forces a terminal state
of score `1` in a single move by claiming `0`. -/
theorem ctorForces_fin_three_conflict :
    CtorForces (Finset.univ : Finset (Fin 3))
      (fun C : Finset (Fin 3) ↦ (0 : Fin 3) ∈ C → C.card ≤ 1)
      (fun _ C R ↦
        cbLegalMoves (Finset.univ : Finset (Fin 3))
          (fun C : Finset (Fin 3) ↦ (0 : Fin 3) ∈ C → C.card ≤ 1) C R = ∅ ∧
        1 ≤ (((Finset.univ : Finset (Fin 3)).powersetCard 1).filter (· ⊆ C)).card)
      1 true ∅ ∅ :=
  CtorForces.ctorStep 0 (by decide) (CtorForces.done ⟨by decide, by decide⟩)

end Witnesses

end Combinatorics
