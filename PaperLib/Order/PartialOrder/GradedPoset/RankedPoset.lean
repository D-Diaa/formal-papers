module

public import PaperLib.Order.Chain.SaturatedChain
public import Mathlib.Order.Grade

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Grade

/-!
# Ranked Posets, Graded Posets, and Rank Functions

This module formalizes grounded rank functions (`PaperLib.Order.IsGroundedRankFunction`),
ranked posets (`PaperLib.Order.IsRankedPoset`), maximal saturated chains
(`PaperLib.Order.IsMaximalSaturatedChain`), and graded posets (`PaperLib.Order.IsGradedPoset`),
proved using standard Lean axioms.

## Main definitions

* `PaperLib.Order.IsGroundedRankFunction`: rank functions `rk : P → ℕ` vanishing on minimal
  elements and incrementing by `1` across covering relations.
* `PaperLib.Order.IsRankedPoset`: partial orders admitting a grounded rank function.
* `PaperLib.Order.IsMaximalSaturatedChain`: finite saturated covering chains from a minimal
  element to a maximal element.
* `PaperLib.Order.IsGradedPoset`: partial orders in which all maximal saturated chains have the
  same length.
* `PaperLib.Order.TwoChainPlusPoint`: concrete three-element ranked poset that is not graded.

## Main results

* `PaperLib.Order.isGroundedRankFunction_iff_bot`,
  `PaperLib.Order.IsGroundedRankFunction.isSaturatedChain_add_length`: characterization on
  orders with `⊥` and length-increment formula along saturated chains.
* `PaperLib.Order.isMaximalSaturatedChain_iff_isMaximalChain`,
  `PaperLib.Order.isGradedPoset_iff_isMaximalChain`,
  `PaperLib.Order.IsRankedPoset.isGradedPoset_of_bounded`: bridges with `BoundedOrder`.
* `PaperLib.Order.isGroundedRankFunction_grade`, `PaperLib.Order.isRankedPoset_of_gradeMinOrder`:
  bridges with `GradeMinOrder ℕ`.
* `PaperLib.Order.IsGroundedRankFunction.strictMono_of_locallyFinite`,
  `PaperLib.Order.IsGroundedRankFunction.strictMono_of_finite`,
  `PaperLib.Order.isRankedPoset_iff_nonempty_gradeMinOrder_of_finite`: strict monotonicity and
  `GradeMinOrder ℕ` characterization on finite posets.
* `PaperLib.Order.IsGradedPoset.isRankedPoset_of_locallyFinite_bounded`,
  `PaperLib.Order.IsGradedPoset.isRankedPoset_of_finite_bounded`,
  `PaperLib.Order.isGradedPoset_iff_isRankedPoset_of_finite_bounded`: equivalence of graded and
  ranked finite bounded posets.
* `PaperLib.Order.isRankedPoset_finset`, `PaperLib.Order.isRankedPoset_finset_fin_two`,
  `PaperLib.Order.isGradedPoset_finset_fin_two`,
  `PaperLib.Order.exists_isMaximalSaturatedChain_finset_fin_two`,
  `PaperLib.Order.exists_isRankedPoset_not_isGradedPoset`,
  `PaperLib.Order.exists_bounded_not_isGradedPoset`: positive, separation, and negative witnesses.

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge University Press, 2012.
* Konrad Engel, *Sperner Theory*, Cambridge University Press, 1997,
  DOI: 10.1017/cbo9780511574719.
-/

public section

namespace PaperLib.Order

open _root_.Order

/-! ### Core Definitions and Unfolding API -/

section Definitions

/-- A rank function on a partial order `P` is a map `rk : P → ℕ` sending every minimal element to
`0` and increasing by `1` across every covering relation `x ⋖ y`. -/
@[expose] def IsGroundedRankFunction {P : Type*} [PartialOrder P] (rk : P → ℕ) : Prop :=
  (∀ x : P, IsMin x → rk x = 0) ∧ (∀ x y : P, x ⋖ y → rk y = rk x + 1)

/-- Definitional unfolding of `PaperLib.Order.IsGroundedRankFunction`. -/
theorem isGroundedRankFunction_def {P : Type*} [PartialOrder P] (rk : P → ℕ) :
    IsGroundedRankFunction rk ↔
      (∀ x : P, IsMin x → rk x = 0) ∧ (∀ x y : P, x ⋖ y → rk y = rk x + 1) :=
  Iff.rfl

/-- Characterization of rank functions on partial orders with a bottom element `⊥`. -/
theorem isGroundedRankFunction_iff_bot {P : Type*} [PartialOrder P] [OrderBot P] (rk : P → ℕ) :
    IsGroundedRankFunction rk ↔ rk ⊥ = 0 ∧ ∀ x y : P, x ⋖ y → rk y = rk x + 1 := by
  simp only [isGroundedRankFunction_def, isMin_iff_eq_bot]
  exact and_congr_left' ⟨fun h ↦ h ⊥ rfl, fun h x hx ↦ hx ▸ h⟩

/-- A partial order `P` is ranked if it admits a rank function `rk : P → ℕ`. -/
@[expose] def IsRankedPoset (P : Type*) [PartialOrder P] : Prop :=
  ∃ rk : P → ℕ, IsGroundedRankFunction rk

/-- Definitional unfolding of `PaperLib.Order.IsRankedPoset`. -/
theorem isRankedPoset_def {P : Type*} [PartialOrder P] :
    IsRankedPoset P ↔ ∃ rk : P → ℕ, IsGroundedRankFunction rk :=
  Iff.rfl

/-- A finite list `c` in `P` is a maximal saturated chain if it is a saturated covering chain from
some minimal element `a` to some maximal element `b`. -/
@[expose] def IsMaximalSaturatedChain {P : Type*} [PartialOrder P] (c : List P) : Prop :=
  ∃ a b : P, IsMin a ∧ IsMax b ∧ IsSaturatedChain a b c

/-- Definitional unfolding of `PaperLib.Order.IsMaximalSaturatedChain`. -/
theorem isMaximalSaturatedChain_def {P : Type*} [PartialOrder P] (c : List P) :
    IsMaximalSaturatedChain c ↔ ∃ a b : P, IsMin a ∧ IsMax b ∧ IsSaturatedChain a b c :=
  Iff.rfl

/-- A partial order `P` is graded if every two maximal saturated chains in `P` have the same
saturated chain length. -/
@[expose] def IsGradedPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ ⦃c₁ c₂ : List P⦄, IsMaximalSaturatedChain c₁ → IsMaximalSaturatedChain c₂ →
    saturatedChainLength c₁ = saturatedChainLength c₂

/-- Definitional unfolding of `PaperLib.Order.IsGradedPoset`. -/
theorem isGradedPoset_def {P : Type*} [PartialOrder P] :
    IsGradedPoset P ↔
      ∀ ⦃c₁ c₂ : List P⦄, IsMaximalSaturatedChain c₁ → IsMaximalSaturatedChain c₂ →
        saturatedChainLength c₁ = saturatedChainLength c₂ :=
  Iff.rfl

end Definitions

/-! ### Basic Properties of Rank Functions and Maximal Saturated Chains -/

section BasicProperties

variable {P : Type*} [PartialOrder P]

/-- A rank function vanishes on every minimal element. -/
theorem IsGroundedRankFunction.map_eq_zero_of_isMin {rk : P → ℕ}
    (hrk : IsGroundedRankFunction rk) {x : P} (hx : IsMin x) : rk x = 0 := hrk.1 x hx

/-- A rank function increases by `1` across every covering step `x ⋖ y`. -/
theorem IsGroundedRankFunction.map_covBy {rk : P → ℕ} (hrk : IsGroundedRankFunction rk) {x y : P}
    (hxy : x ⋖ y) : rk y = rk x + 1 := hrk.2 x y hxy

/-- In a partial order with `⊥`, every rank function sends `⊥` to `0`. -/
theorem IsGroundedRankFunction.map_bot [OrderBot P] {rk : P → ℕ} (hrk : IsGroundedRankFunction rk) :
    rk (⊥ : P) = 0 := hrk.map_eq_zero_of_isMin isMin_bot

/-- Along any saturated covering chain from `a` to `b`, a rank function increments by the chain
length. -/
theorem IsGroundedRankFunction.isSaturatedChain_add_length {rk : P → ℕ}
    (hrk : IsGroundedRankFunction rk) {a b : P} {c : List P} (hc : IsSaturatedChain a b c) :
    rk b = rk a + saturatedChainLength c := by
  induction c generalizing a with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us ih =>
    rcases hc with ⟨hch, hhead, hlast⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases us with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; simp
    | cons v vs =>
      have hcons : IsSaturatedChain u b (u :: v :: vs) := ⟨hch, rfl, hlast⟩
      obtain ⟨huv, htail⟩ := isSaturatedChain_cons_cons.mp hcons
      have hih := ih htail; have hcov : rk v = rk u + 1 := hrk.map_covBy huv
      rw [saturatedChainLength_cons_cons, hih, hcov]; omega

/-- Every maximal saturated chain is nonempty. -/
theorem IsMaximalSaturatedChain.ne_nil {c : List P} (hc : IsMaximalSaturatedChain c) : c ≠ [] :=
  let ⟨_, _, _, _, hsat⟩ := hc; hsat.ne_nil

/-- Every maximal saturated chain is strictly increasing. -/
theorem IsMaximalSaturatedChain.strictMono {c : List P} (hc : IsMaximalSaturatedChain c) :
    c.IsChain (· < ·) :=
  let ⟨_, _, _, _, hsat⟩ := hc; hsat.strictMono

/-- Every maximal saturated chain has no duplicate elements. -/
theorem IsMaximalSaturatedChain.nodup {c : List P} (hc : IsMaximalSaturatedChain c) : c.Nodup :=
  let ⟨_, _, _, _, hsat⟩ := hc; hsat.nodup

end BasicProperties

/-! ### Bridges with `BoundedOrder` and `GradeMinOrder ℕ` -/

section Bridges

/-- In a bounded partial order, maximal saturated chains coincide with `Order.IsMaximalChain`. -/
theorem isMaximalSaturatedChain_iff_isMaximalChain {P : Type*} [PartialOrder P]
    [BoundedOrder P] {c : List P} : IsMaximalSaturatedChain c ↔ IsMaximalChain c := by
  constructor
  · rintro ⟨a, b, ha, hb, hsat⟩; rw [ha.eq_bot, hb.eq_top] at hsat; exact hsat
  · intro hc; exact ⟨⊥, ⊤, isMin_bot, isMax_top, hc⟩

/-- In a bounded partial order, `PaperLib.Order.IsGradedPoset` asserts that all
`Order.IsMaximalChain`s have equal length. -/
theorem isGradedPoset_iff_isMaximalChain {P : Type*} [PartialOrder P] [BoundedOrder P] :
    IsGradedPoset P ↔
      ∀ ⦃c₁ c₂ : List P⦄, IsMaximalChain c₁ → IsMaximalChain c₂ →
        saturatedChainLength c₁ = saturatedChainLength c₂ := by
  simp only [isGradedPoset_def, isMaximalSaturatedChain_iff_isMaximalChain]

/-- Every bounded ranked poset is graded: all maximal saturated chains have length `rk ⊤`. -/
theorem IsRankedPoset.isGradedPoset_of_bounded {P : Type*} [PartialOrder P] [BoundedOrder P]
    (h : IsRankedPoset P) : IsGradedPoset P := by
  obtain ⟨rk, hrk⟩ := h
  rw [isGradedPoset_iff_isMaximalChain]
  intro c₁ c₂ hc₁ hc₂
  have h1 := hrk.isSaturatedChain_add_length (isMaximalChain_def.mp hc₁)
  have h2 := hrk.isSaturatedChain_add_length (isMaximalChain_def.mp hc₂)
  rw [hrk.map_bot, zero_add] at h1 h2; omega

/-- The grading function `grade ℕ` of a `GradeMinOrder ℕ P` is a
`PaperLib.Order.IsGroundedRankFunction`. -/
theorem isGroundedRankFunction_grade {P : Type*} [PartialOrder P] [GradeMinOrder ℕ P] :
    IsGroundedRankFunction (grade ℕ : P → ℕ) :=
  ⟨fun _ hx ↦ (hx.grade ℕ).eq_bot, fun _ _ hxy ↦ (Nat.covBy_iff_add_one_eq.mp (hxy.grade ℕ)).symm⟩

/-- Every poset carrying `GradeMinOrder ℕ P` is ranked. -/
theorem isRankedPoset_of_gradeMinOrder {P : Type*} [PartialOrder P] [GradeMinOrder ℕ P] :
    IsRankedPoset P := ⟨grade ℕ, isGroundedRankFunction_grade⟩

end Bridges

/-! ### Finite Posets: Strict Monotonicity and Graded–Ranked Equivalence -/

section FiniteEquivalence

private lemma isSaturatedChain_length_pos_of_lt {P : Type*} [PartialOrder P] {a b : P}
    {c : List P} (hc : IsSaturatedChain a b c) (hab : a < b) :
    0 < saturatedChainLength c := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us =>
    cases us with
    | nil =>
      rcases hc with ⟨_, hhead, hlast⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact (hab.ne (hhead.symm.trans hlast)).elim
    | cons _ _ => simp

private lemma isSaturatedChain_length_eq_zero_of_eq {P : Type*} [PartialOrder P] {a b : P}
    (hab : a = b) {c : List P} (hc : IsSaturatedChain a b c) :
    saturatedChainLength c = 0 := by
  subst hab
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us =>
    have hua : u = a := by
      have hh := hc.2.1
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact hh
    subst hua
    cases us with
    | nil => simp
    | cons v vs =>
      obtain ⟨huv, htail⟩ := isSaturatedChain_cons_cons.mp hc
      exact (huv.lt.not_ge (htail.mem_Icc v (by simp)).2).elim

/-- In a locally finite poset, every rank function is strictly monotone. -/
theorem IsGroundedRankFunction.strictMono_of_locallyFinite {P : Type*} [PartialOrder P]
    [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : IsGroundedRankFunction rk) :
    StrictMono rk := by
  intro a b hab
  obtain ⟨c, hc⟩ := exists_isSaturatedChain_of_le_of_locallyFinite hab.le
  have hadd := hrk.isSaturatedChain_add_length hc
  have hpos := isSaturatedChain_length_pos_of_lt hc hab
  omega

/-- In a finite poset, every rank function is strictly monotone. -/
theorem IsGroundedRankFunction.strictMono_of_finite {P : Type*} [PartialOrder P] [Finite P]
    {rk : P → ℕ} (hrk : IsGroundedRankFunction rk) : StrictMono rk := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  exact hrk.strictMono_of_locallyFinite

/-- A finite poset is ranked if and only if it admits a `GradeMinOrder ℕ P` structure. -/
theorem isRankedPoset_iff_nonempty_gradeMinOrder_of_finite {P : Type*} [PartialOrder P]
    [Finite P] : IsRankedPoset P ↔ Nonempty (GradeMinOrder ℕ P) := by
  constructor
  · rintro ⟨rk, hrk⟩
    exact ⟨{
      grade := rk
      grade_strictMono := hrk.strictMono_of_finite
      covBy_grade := fun _ _ h ↦ Nat.covBy_iff_add_one_eq.mpr (hrk.map_covBy h).symm
      isMin_grade := fun _ hx ↦ by rw [hrk.map_eq_zero_of_isMin hx]; exact isMin_bot }⟩
  · rintro ⟨_⟩; exact isRankedPoset_of_gradeMinOrder

/-- Every locally finite bounded graded poset is ranked. -/
theorem IsGradedPoset.isRankedPoset_of_locallyFinite_bounded {P : Type*} [PartialOrder P]
    [BoundedOrder P] [LocallyFiniteOrder P] (h : IsGradedPoset P) : IsRankedPoset P := by
  classical
  let rk : P → ℕ := fun x ↦
    saturatedChainLength
      (exists_isSaturatedChain_of_le_of_locallyFinite (bot_le : (⊥ : P) ≤ x)).choose
  refine ⟨rk, fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact isSaturatedChain_length_eq_zero_of_eq hx.eq_bot.symm
      (exists_isSaturatedChain_of_le_of_locallyFinite (bot_le : (⊥ : P) ≤ x)).choose_spec
  · have hcx :=
      (exists_isSaturatedChain_of_le_of_locallyFinite (bot_le : (⊥ : P) ≤ x)).choose_spec
    have hcy :=
      (exists_isSaturatedChain_of_le_of_locallyFinite (bot_le : (⊥ : P) ≤ y)).choose_spec
    have hxy_ch : IsSaturatedChain x y [x, y] :=
      isSaturatedChain_cons_cons.mpr ⟨hxy, isSaturatedChain_singleton.mpr rfl⟩
    have hcxy := hcx.concat hxy_ch
    obtain ⟨d, hd⟩ := exists_isSaturatedChain_of_le_of_locallyFinite (le_top : y ≤ (⊤ : P))
    have hm1 : IsMaximalSaturatedChain
        (saturatedChainConcat (saturatedChainConcat _ [x, y]) d) :=
      isMaximalSaturatedChain_iff_isMaximalChain.mpr (hcxy.concat hd)
    have hm2 : IsMaximalSaturatedChain (saturatedChainConcat _ d) :=
      isMaximalSaturatedChain_iff_isMaximalChain.mpr (hcy.concat hd)
    have hlen := h hm1 hm2
    rw [hcxy.length_concat hd, hcx.length_concat hxy_ch, hcy.length_concat hd] at hlen
    change rk x + saturatedChainLength [x, y] + saturatedChainLength d =
      rk y + saturatedChainLength d at hlen
    have hstep : saturatedChainLength [x, y] = 1 := rfl
    omega

/-- Every finite bounded graded poset is ranked. -/
theorem IsGradedPoset.isRankedPoset_of_finite_bounded {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Finite P] (h : IsGradedPoset P) : IsRankedPoset P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  exact h.isRankedPoset_of_locallyFinite_bounded

/-- For finite bounded posets, being graded is equivalent to being ranked. -/
theorem isGradedPoset_iff_isRankedPoset_of_finite_bounded {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Finite P] : IsGradedPoset P ↔ IsRankedPoset P :=
  ⟨IsGradedPoset.isRankedPoset_of_finite_bounded, IsRankedPoset.isGradedPoset_of_bounded⟩

end FiniteEquivalence

/-! ### Concrete Positive, Separation, and Negative Witnesses -/

section PositiveWitness

/-- The powerset lattice `Finset α` is ranked for every type `α`. -/
theorem isRankedPoset_finset (α : Type*) : IsRankedPoset (Finset α) :=
  isRankedPoset_of_gradeMinOrder

/-- Positive witness: `Finset (Fin 2)` is a ranked poset. -/
theorem isRankedPoset_finset_fin_two : IsRankedPoset (Finset (Fin 2)) :=
  isRankedPoset_finset (Fin 2)

/-- Positive witness: `Finset (Fin 2)` is a graded poset. -/
theorem isGradedPoset_finset_fin_two : IsGradedPoset (Finset (Fin 2)) :=
  isRankedPoset_finset_fin_two.isGradedPoset_of_bounded

/-- Non-vacuity witness: `Finset (Fin 2)` has a maximal saturated chain `[∅, {0}, Finset.univ]`
of length `2`. -/
theorem exists_isMaximalSaturatedChain_finset_fin_two :
    ∃ c : List (Finset (Fin 2)), IsMaximalSaturatedChain c ∧ saturatedChainLength c = 2 := by
  have hc : IsMaximalSaturatedChain ([∅, {0}, Finset.univ] : List (Finset (Fin 2))) := by
    rw [isMaximalSaturatedChain_iff_isMaximalChain, isMaximalChain_def,
      Finset.bot_eq_empty, Finset.top_eq_univ]
    refine isSaturatedChain_cons_cons.mpr ⟨Finset.empty_covBy_singleton 0, ?_⟩
    refine isSaturatedChain_cons_cons.mpr ⟨?_, isSaturatedChain_singleton.mpr rfl⟩
    exact Finset.covBy_iff_exists_insert.mpr ⟨1, by decide, by decide⟩
  exact ⟨[∅, {0}, Finset.univ], hc, rfl⟩

end PositiveWitness

/-! #### Separation Witness: Ranked but Not Graded -/

/-- A three-element partial order consisting of a two-element covering chain `a ⋖ b` together with
an isolated element `c` that is both minimal and maximal. -/
inductive TwoChainPlusPoint : Type
  /-- Minimal element of the two-element chain. -/
  | a : TwoChainPlusPoint
  /-- Maximal element of the two-element chain. -/
  | b : TwoChainPlusPoint
  /-- Isolated minimal and maximal element. -/
  | c : TwoChainPlusPoint
  deriving DecidableEq

namespace TwoChainPlusPoint

/-- Boolean comparison relation on `PaperLib.Order.TwoChainPlusPoint`. -/
@[expose] def leBool : TwoChainPlusPoint → TwoChainPlusPoint → Bool
  | .a, .a | .a, .b | .b, .b | .c, .c => true
  | _, _ => false

theorem leBool_def (x y : TwoChainPlusPoint) :
    leBool x y = (x == .a && y == .a || x == .a && y == .b ||
      x == .b && y == .b || x == .c && y == .c) := by
  cases x <;> cases y <;> rfl

/-- Partial order structure on `PaperLib.Order.TwoChainPlusPoint`. -/
instance instPartialOrder : PartialOrder TwoChainPlusPoint where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable `≤` relation on `PaperLib.Order.TwoChainPlusPoint`. -/
instance instDecidableLE : DecidableRel (· ≤ · : TwoChainPlusPoint → TwoChainPlusPoint → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable `<` relation on `PaperLib.Order.TwoChainPlusPoint`. -/
instance instDecidableLT : DecidableRel (· < · : TwoChainPlusPoint → TwoChainPlusPoint → Prop) :=
  fun _ _ ↦ instDecidableAnd

/-- Finite enumeration of `PaperLib.Order.TwoChainPlusPoint`. -/
instance instFintype : Fintype TwoChainPlusPoint where
  elems := {.a, .b, .c}
  complete x := by cases x <;> decide

/-- Explicit rank function on `PaperLib.Order.TwoChainPlusPoint`
(`a ↦ 0`, `b ↦ 1`, `c ↦ 0`). -/
@[expose] def rank : TwoChainPlusPoint → ℕ
  | .a => 0 | .b => 1 | .c => 0

@[simp] theorem rank_a : rank .a = 0 := rfl

@[simp] theorem rank_b : rank .b = 1 := rfl

@[simp] theorem rank_c : rank .c = 0 := rfl

/-- `PaperLib.Order.TwoChainPlusPoint.rank` is a rank function. -/
theorem isGroundedRankFunction_rank : IsGroundedRankFunction rank := by
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · cases x
    · rfl
    · have := hx (by decide : TwoChainPlusPoint.a ≤ .b); revert this; decide
    · rfl
  · cases x <;> cases y
    · exact absurd hxy.lt (by decide)
    · rfl
    all_goals exact absurd hxy.lt (by decide)

/-- `PaperLib.Order.TwoChainPlusPoint` is a ranked poset. -/
theorem isRankedPoset : IsRankedPoset TwoChainPlusPoint := ⟨rank, isGroundedRankFunction_rank⟩

/-- `PaperLib.Order.TwoChainPlusPoint` is not a graded poset: `[a, b]` has length `1` while `[c]`
has length `0`. -/
theorem not_isGradedPoset : ¬ IsGradedPoset TwoChainPlusPoint := by
  intro hgrad
  have ha : IsMin TwoChainPlusPoint.a := fun z hz ↦ by cases z <;> revert hz <;> decide
  have hb : IsMax TwoChainPlusPoint.b := fun z hz ↦ by cases z <;> revert hz <;> decide
  have hc : IsMin TwoChainPlusPoint.c := fun z hz ↦ by cases z <;> revert hz <;> decide
  have hc' : IsMax TwoChainPlusPoint.c := fun z hz ↦ by cases z <;> revert hz <;> decide
  have hab : TwoChainPlusPoint.a ⋖ .b :=
    ⟨by decide, fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide⟩
  have hm1 : IsMaximalSaturatedChain [TwoChainPlusPoint.a, .b] :=
    ⟨.a, .b, ha, hb, isSaturatedChain_cons_cons.mpr ⟨hab, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hm2 : IsMaximalSaturatedChain [TwoChainPlusPoint.c] :=
    ⟨.c, .c, hc, hc', isSaturatedChain_singleton.mpr rfl⟩
  have hlen := hgrad hm1 hm2
  simp at hlen

end TwoChainPlusPoint

/-- Separation witness: there exists a finite partial order (`PaperLib.Order.TwoChainPlusPoint`)
that is ranked (`IsRankedPoset`) but not graded (`¬ IsGradedPoset`). -/
theorem exists_isRankedPoset_not_isGradedPoset :
    ∃ (P : Type) (_ : PartialOrder P), Finite P ∧ IsRankedPoset P ∧ ¬ IsGradedPoset P :=
  ⟨TwoChainPlusPoint, inferInstance, inferInstance,
    TwoChainPlusPoint.isRankedPoset, TwoChainPlusPoint.not_isGradedPoset⟩

/-! #### Negative Witness: Finite Bounded Pentagon $N_5$ -/

private inductive PentagonWitness : Type
  | bot | a | b | c | top
  deriving DecidableEq

namespace PentagonWitness

private def leBool : PentagonWitness → PentagonWitness → Bool
  | .bot, _ | _, .top | .a, .a | .a, .b | .b, .b | .c, .c => true
  | _, _ => false

private instance instPartialOrder : PartialOrder PentagonWitness where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private instance instBoundedOrder : BoundedOrder PentagonWitness where
  top := .top; bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

private instance instDecidableLE : DecidableRel (· ≤ · : PentagonWitness → PentagonWitness →
    Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

private instance instDecidableLT : DecidableRel (· < · : PentagonWitness → PentagonWitness →
    Prop) :=
  fun _ _ ↦ instDecidableAnd

private instance instFintype : Fintype PentagonWitness where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

private lemma not_isGradedPoset : ¬ IsGradedPoset PentagonWitness := by
  intro hgrad
  have hcov (u v : PentagonWitness) (h1 : u < v) (h2 : ∀ z : PentagonWitness, u < z → ¬ z < v) :
      u ⋖ v := ⟨h1, h2⟩
  have hba : PentagonWitness.bot ⋖ .a :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hab : PentagonWitness.a ⋖ .b :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hbt : PentagonWitness.b ⋖ .top :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hbc : PentagonWitness.bot ⋖ .c :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hct : PentagonWitness.c ⋖ .top :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hm1 : IsMaximalSaturatedChain [PentagonWitness.bot, .a, .b, .top] := by
    rw [isMaximalSaturatedChain_iff_isMaximalChain, isMaximalChain_def]
    exact isSaturatedChain_cons_cons.mpr ⟨hba, isSaturatedChain_cons_cons.mpr ⟨hab,
      isSaturatedChain_cons_cons.mpr ⟨hbt, isSaturatedChain_singleton.mpr rfl⟩⟩⟩
  have hm2 : IsMaximalSaturatedChain [PentagonWitness.bot, .c, .top] := by
    rw [isMaximalSaturatedChain_iff_isMaximalChain, isMaximalChain_def]
    exact isSaturatedChain_cons_cons.mpr ⟨hbc,
      isSaturatedChain_cons_cons.mpr ⟨hct, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hlen := hgrad hm1 hm2
  simp at hlen

end PentagonWitness

/-- Negative witness: there exists a finite bounded partial order (the pentagon $N_5$) that is
neither graded nor ranked. -/
theorem exists_bounded_not_isGradedPoset :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P),
      Finite P ∧ ¬ IsGradedPoset P ∧ ¬ IsRankedPoset P :=
  ⟨PentagonWitness, inferInstance, inferInstance, inferInstance,
    PentagonWitness.not_isGradedPoset,
    fun hr ↦ PentagonWitness.not_isGradedPoset hr.isGradedPoset_of_bounded⟩

end PaperLib.Order
