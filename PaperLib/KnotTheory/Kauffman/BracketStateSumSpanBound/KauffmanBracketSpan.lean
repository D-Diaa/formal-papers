/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.BraidWord.PDCode

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import TauCeti.KnotTheory.PDCode.VertexResolution

/-!
# Kauffman Bracket State-Hypercube Combinatorics, Extreme-Degree Span, and Writhe Constraints

This module develops the Boolean state-hypercube combinatorics `(Fin n → Bool)` underlying the
Kauffman bracket state sum of planar-diagram codes, derives regular-isotopy invariance and
universal span bounds including the Kauffman–Murasugi–Thistlethwaite equality and minimal
crossing-number theorem, and proves the normalized-bracket writhe-twist, mirror-conjugation, and
amphicheiral writhe-constraint identities under standard Lean axioms.

## Main declarations

* `PaperLib.KnotTheory.AlternatingKauffmanAlex.allAState`, `allBState`, `flipState`,
  `stateHammingDist`, `stateSignedSum`, `stateMaxExp`, `stateMinExp`: state-hypercube coordinates,
  signed-sum exponents, and per-state extremal exponent bounds.
* `PaperLib.KnotTheory.AlternatingKauffmanAlex.stateMaxExp_flipState_le_of_true`,
  `stateMaxExp_le_allAState`, `allBState_le_stateMinExp`,
  `stateMaxExp_le_sub_four_of_isPlusAdequate`,
  `allBState_add_four_le_stateMinExp_of_isMinusAdequate`: state-hypercube monotonicity and strict
  degree drop on adequate diagrams.
* `PaperLib.KnotTheory.AlternatingKauffmanAlex.kauffmanStateSum_reidemeisterTwoThree_inv`,
  `kauffmanBracket_reidemeisterTwo_insertClasp`,
  `kauffmanBracket_reidemeisterTwo_insertCircleClasp`,
  `kauffmanBracket_reidemeisterTwo_adjoinTwoCircleClasp`,
  `kauffmanBracket_reidemeisterThree_inv`, `kauffmanBracket_regularEquiv_inv`,
  `kauffmanBracket_reidemeisterOne_twist`, `kauffmanBracket_reidemeisterOne_adjoinKink`,
  `kauffmanBracket_unknot_norm`, `kauffmanBracket_adjoinCircle_mul`,
  `kauffmanBracket_disjointUnion_mul`, `kauffmanBracket_one_unit_eq`: R2, R3, regular-isotopy
  invariance, R1 framing factor, loop/disjoint-union normalizations, and `a = 1` specialization.
* `PaperLib.KnotTheory.AlternatingKauffmanAlex.kauffmanBracket_spanLeFourCrossings_altEq`:
  universal span bounds, adequate equality, and alternating reduced planar equality (plus KMT
  crossing minimality).
* `PaperLib.KnotTheory.AlternatingKauffmanAlex.normalizedBracket_writheTwist_mirrorConj`:
  normalized Kauffman bracket writhe twist, mirror conjugation, R1 and ambient isotopy invariance,
  exact normalized extremal degrees, the amphicheiral writhe identity
  `3 * D.writhe = s_A - s_B`, balanced amphicheiral writhe vanishing, and the mod-3 chirality
  obstruction.
* Concrete witnesses on `rightHandedTrefoilPDCode`, `PDCode.kink`, `OrientedPDCode.positiveKink`,
  `hopfLinkClosure`, and `figureEightClosure`.

## References

* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395–407;
  K. Murasugi, *Jones polynomials and classical conjectures in knot theory*, Topology 26 (1987),
  187–194; M. B. Thistlethwaite, *A spanning tree expansion of the Jones polynomial*, Topology 26
  (1987), 297–309; W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer, 1997,
  Ch. 5.

## Implementation notes

`hopfLinkClosure` and `figureEightClosure` are constructed directly as braid closures on
`TauCeti.KnotTheory.BraidWord.PDCode`, with explicit matching involutions and swap-forest
decompositions for their state and face permutations.
-/

public section

open scoped Finset LaurentPolynomial

namespace PaperLib.KnotTheory.AlternatingKauffmanAlex

open Equiv Finset _root_.LaurentPolynomial PaperLib.LaurentPolynomial TauCeti TemperleyLieb

/-! ### 1. State Hypercube Combinatorics (`Fin n → Bool`) -/

section StateHypercube

/-- The all-`A` smoothing state `fun _ ↦ true` on `n` crossings. -/
def allAState (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- Definitional unfolding of `allAState`. -/
theorem allAState_def (n : ℕ) : allAState n = fun _ ↦ true := (rfl)

/-- Every coordinate of `allAState n` is `true`. -/
@[simp] theorem allAState_apply (n : ℕ) (i : Fin n) : allAState n i = true := (rfl)

/-- The all-`B` smoothing state `fun _ ↦ false` on `n` crossings. -/
def allBState (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional unfolding of `allBState`. -/
theorem allBState_def (n : ℕ) : allBState n = fun _ ↦ false := (rfl)

/-- Every coordinate of `allBState n` is `false`. -/
@[simp] theorem allBState_apply (n : ℕ) (i : Fin n) : allBState n i = false := (rfl)

/-- Flipping a state `s : Fin n → Bool` at crossing coordinate `c`. -/
def flipState {n : ℕ} (s : Fin n → Bool) (c : Fin n) : Fin n → Bool :=
  Function.update s c (!s c)

/-- Definitional unfolding of `flipState`. -/
theorem flipState_def {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    flipState s c = Function.update s c (!s c) := (rfl)

/-- Flipping at `c` negates coordinate `c`. -/
@[simp] theorem flipState_apply_self {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    flipState s c c = !s c := by simp [flipState_def]

/-- Flipping at `c` leaves every coordinate `i ≠ c` unchanged. -/
@[simp] theorem flipState_apply_ne {n : ℕ} {s : Fin n → Bool} {c i : Fin n} (hi : i ≠ c) :
    flipState s c i = s i := by simp [flipState_def, hi]

/-- Pointwise evaluation of `flipState`. -/
theorem flipState_apply {n : ℕ} (s : Fin n → Bool) (c i : Fin n) :
    flipState s c i = if i = c then !s c else s i := by by_cases hi : i = c <;> simp [hi]

/-- Flipping the same coordinate `c` twice recovers the original state. -/
@[simp] theorem flipState_flipState {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    flipState (flipState s c) c = s := by funext i; by_cases hi : i = c <;> simp [hi]

/-- Flipping at coordinate `c` always produces a distinct state. -/
theorem flipState_ne {n : ℕ} (s : Fin n → Bool) (c : Fin n) : flipState s c ≠ s := by
  intro h; have hc := congrFun h c; cases hs : s c <;> simp [hs] at hc

/-- Flipping commutes with state complementation. -/
theorem flipState_not {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    flipState (fun i ↦ !s i) c = fun i ↦ !flipState s c i := by
  funext i; by_cases hi : i = c <;> simp [hi]

/-- Hamming distance between two smoothing states `s, t : Fin n → Bool`. -/
def stateHammingDist {n : ℕ} (s t : Fin n → Bool) : ℕ := #{i : Fin n | s i ≠ t i}

/-- Definitional unfolding of `stateHammingDist`. -/
theorem stateHammingDist_def {n : ℕ} (s t : Fin n → Bool) :
    stateHammingDist s t = #{i : Fin n | s i ≠ t i} := (rfl)

/-- Hamming distance from a state to itself is `0`. -/
@[simp] theorem stateHammingDist_self {n : ℕ} (s : Fin n → Bool) :
    stateHammingDist s s = 0 := by simp [stateHammingDist_def]

/-- Hamming distance vanishes iff the two states are equal. -/
@[simp] theorem stateHammingDist_eq_zero_iff {n : ℕ} (s t : Fin n → Bool) :
    stateHammingDist s t = 0 ↔ s = t := by
  rw [stateHammingDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun i ↦ by_contra fun hne ↦ h (mem_univ i) hne, fun h i _ ↦ by simp [h]⟩

/-- Symmetry of Hamming distance on smoothing states. -/
theorem stateHammingDist_comm {n : ℕ} (s t : Fin n → Bool) :
    stateHammingDist s t = stateHammingDist t s := by simp only [stateHammingDist_def, ne_comm]

/-- Triangle inequality for Hamming distance on smoothing states. -/
theorem stateHammingDist_triangle {n : ℕ} (s t u : Fin n → Bool) :
    stateHammingDist s u ≤ stateHammingDist s t + stateHammingDist t u := by
  rw [stateHammingDist_def, stateHammingDist_def, stateHammingDist_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  by_contra h; push Not at h; exact hi (h.1.trans h.2)

/-- A single coordinate flip changes a state by Hamming distance `1`. -/
@[simp] theorem stateHammingDist_flipState_self {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    stateHammingDist s (flipState s c) = 1 := by
  have hfilt : (univ.filter fun i : Fin n ↦ s i ≠ flipState s c i) = {c} := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, flipState_apply]
    by_cases hi : i = c <;> [(subst hi; cases s i <;> simp); simp [hi]]
  rw [stateHammingDist_def, hfilt, Finset.card_singleton]

/-- Hamming distance from `allAState n` counts the `false` coordinates of `s`. -/
theorem stateHammingDist_allAState {n : ℕ} (s : Fin n → Bool) :
    stateHammingDist s (allAState n) = #{i : Fin n | s i = false} := by
  rw [stateHammingDist_def]; exact congrArg Finset.card (Finset.ext fun i ↦ by cases s i <;> simp)

/-- Hamming distance from `allBState n` counts the `true` coordinates of `s`. -/
theorem stateHammingDist_allBState {n : ℕ} (s : Fin n → Bool) :
    stateHammingDist s (allBState n) = #{i : Fin n | s i = true} := by
  rw [stateHammingDist_def]; exact congrArg Finset.card (Finset.ext fun i ↦ by cases s i <;> simp)

/-- Hamming distances from `allAState n` and `allBState n` sum to `n`. -/
theorem stateHammingDist_allAState_add_allBState {n : ℕ} (s : Fin n → Bool) :
    stateHammingDist s (allAState n) + stateHammingDist s (allBState n) = n := by
  rw [stateHammingDist_allAState, stateHammingDist_allBState,
    show (univ.filter fun i : Fin n ↦ s i = true) =
      univ.filter fun i : Fin n ↦ ¬ (s i = false) from by ext i; cases s i <;> simp,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Every Hamming distance in `(Fin n → Bool)` is at most `n`. -/
theorem stateHammingDist_le {n : ℕ} (s t : Fin n → Bool) : stateHammingDist s t ≤ n := by
  rw [stateHammingDist_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Complementation preserves Hamming distance. -/
theorem stateHammingDist_not_not {n : ℕ} (s t : Fin n → Bool) :
    stateHammingDist (fun i ↦ !s i) (fun i ↦ !t i) = stateHammingDist s t := by
  simp only [stateHammingDist_def, ne_eq, Bool.not_inj_iff]

/-- Flipping a `true` coordinate increases Hamming distance to `allAState n` by `1`. -/
theorem stateHammingDist_flipState_allAState_of_true {n : ℕ} {s : Fin n → Bool} {c : Fin n}
    (hc : s c = true) :
    stateHammingDist (flipState s c) (allAState n) = stateHammingDist s (allAState n) + 1 := by
  have hfilt : (univ.filter fun i : Fin n ↦ flipState s c i = false) =
      insert c (univ.filter fun i : Fin n ↦ s i = false) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, flipState_apply]
    by_cases hi : i = c <;> [(subst hi; simp [hc]); simp [hi]]
  rw [stateHammingDist_allAState, stateHammingDist_allAState, hfilt,
    Finset.card_insert_of_notMem (by simp [hc])]

/-- Flipping a `false` coordinate decreases Hamming distance to `allAState n` by `1`. -/
theorem stateHammingDist_flipState_allAState_of_false {n : ℕ} {s : Fin n → Bool} {c : Fin n}
    (hc : s c = false) :
    stateHammingDist (flipState s c) (allAState n) + 1 = stateHammingDist s (allAState n) := by
  simpa only [flipState_flipState] using
    (stateHammingDist_flipState_allAState_of_true (s := flipState s c) (c := c) (by simp [hc])).symm

/-- Flipping a `false` coordinate increases Hamming distance to `allBState n` by `1`. -/
theorem stateHammingDist_flipState_allBState_of_false {n : ℕ} {s : Fin n → Bool} {c : Fin n}
    (hc : s c = false) :
    stateHammingDist (flipState s c) (allBState n) = stateHammingDist s (allBState n) + 1 := by
  have hfilt : (univ.filter fun i : Fin n ↦ flipState s c i = true) =
      insert c (univ.filter fun i : Fin n ↦ s i = true) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, flipState_apply]
    by_cases hi : i = c <;> [(subst hi; simp [hc]); simp [hi]]
  rw [stateHammingDist_allBState, stateHammingDist_allBState, hfilt,
    Finset.card_insert_of_notMem (by simp [hc])]

/-- Signed exponent sum `A(s) - B(s)` of a smoothing state `s : Fin n → Bool`. -/
def stateSignedSum {n : ℕ} (s : Fin n → Bool) : ℤ :=
  (#{i : Fin n | s i = true} : ℤ) - (#{i : Fin n | s i = false} : ℤ)

/-- Definitional unfolding of `stateSignedSum`. -/
theorem stateSignedSum_def {n : ℕ} (s : Fin n → Bool) :
    stateSignedSum s = (#{i : Fin n | s i = true} : ℤ) - (#{i : Fin n | s i = false} : ℤ) :=
  (rfl)

/-- The signed sum of `allAState n` equals `n`. -/
@[simp] theorem stateSignedSum_allAState (n : ℕ) : stateSignedSum (allAState n) = n := by
  simp [stateSignedSum_def]

/-- The signed sum of `allBState n` equals `-n`. -/
@[simp] theorem stateSignedSum_allBState (n : ℕ) : stateSignedSum (allBState n) = -(n : ℤ) := by
  simp [stateSignedSum_def]

/-- Complementing every coordinate negates `stateSignedSum`. -/
@[simp] theorem stateSignedSum_not {n : ℕ} (s : Fin n → Bool) :
    stateSignedSum (fun i ↦ !s i) = -stateSignedSum s := by
  simp only [stateSignedSum_def,
    show (univ.filter fun i : Fin n ↦ (!s i) = true) = univ.filter fun i : Fin n ↦ s i = false by
      ext i; cases s i <;> simp,
    show (univ.filter fun i : Fin n ↦ (!s i) = false) = univ.filter fun i : Fin n ↦ s i = true by
      ext i; cases s i <;> simp]
  ring

/-- `stateSignedSum s` expressed via Hamming distance from `allAState n`. -/
theorem stateSignedSum_eq_sub_two_mul_hamming {n : ℕ} (s : Fin n → Bool) :
    stateSignedSum s = (n : ℤ) - 2 * (stateHammingDist s (allAState n) : ℤ) := by
  have hsum := stateHammingDist_allAState_add_allBState s
  rw [stateSignedSum_def, ← stateHammingDist_allBState, ← stateHammingDist_allAState]; omega

/-- `stateSignedSum s` expressed via Hamming distance from `allBState n`. -/
theorem stateSignedSum_eq_neg_add_two_mul_hamming {n : ℕ} (s : Fin n → Bool) :
    stateSignedSum s = -(n : ℤ) + 2 * (stateHammingDist s (allBState n) : ℤ) := by
  have hsum := stateHammingDist_allAState_add_allBState s
  rw [stateSignedSum_def, ← stateHammingDist_allBState, ← stateHammingDist_allAState]; omega

/-- Exact single-flip step for `stateSignedSum`. -/
theorem stateSignedSum_flipState {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    stateSignedSum (flipState s c) = stateSignedSum s + (if s c then -2 else 2) := by
  rw [stateSignedSum_eq_sub_two_mul_hamming, stateSignedSum_eq_sub_two_mul_hamming]
  cases hc : s c
  · have := stateHammingDist_flipState_allAState_of_false hc; simp; omega
  · have := stateHammingDist_flipState_allAState_of_true hc; simp; omega

/-- In `ℤ[T;T⁻¹]`, the state weight at `T` equals `T (stateSignedSum s)`. -/
theorem stateWeight_unit_T_eq_T_stateSignedSum {n : ℕ} (s : Fin n → Bool) :
    (PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T (stateSignedSum s) := by
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  rw [PDCode.stateWeight_def, Units.coe_prod]
  have hterm (i : Fin n) :
      ((bif s i then (isUnit_T (R := ℤ) 1).unit else (isUnit_T (R := ℤ) 1).unit⁻¹ :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (if s i = true then 1 else -1) := by
    cases s i <;> simp [hu_inv]
  simp_rw [hterm, ← LaurentPolynomial.T_sum]
  congr 1
  rw [stateSignedSum_def, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

/-- Per-state upper Laurent exponent bound `stateSignedSum s + 2 * (ℓ_D(s) - 1)`. -/
noncomputable def stateMaxExp {n : ℕ} (D : PDCode n) (s : Fin n → Bool) : ℤ :=
  stateSignedSum s + 2 * ((D.stateLoopCount s : ℤ) - 1)

/-- Definitional unfolding of `stateMaxExp`. -/
theorem stateMaxExp_def {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMaxExp D s = stateSignedSum s + 2 * ((D.stateLoopCount s : ℤ) - 1) := (rfl)

/-- Per-state lower Laurent exponent bound `stateSignedSum s - 2 * (ℓ_D(s) - 1)`. -/
noncomputable def stateMinExp {n : ℕ} (D : PDCode n) (s : Fin n → Bool) : ℤ :=
  stateSignedSum s - 2 * ((D.stateLoopCount s : ℤ) - 1)

/-- Definitional unfolding of `stateMinExp`. -/
theorem stateMinExp_def {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMinExp D s = stateSignedSum s - 2 * ((D.stateLoopCount s : ℤ) - 1) := (rfl)

/-- Evaluating `stateMaxExp` at `allAState n` recovers `n + 2 * (s_A(D) - 1)`. -/
@[simp] theorem stateMaxExp_allAState {n : ℕ} (D : PDCode n) :
    stateMaxExp D (allAState n) = (n : ℤ) + 2 * ((D.allALoopCount : ℤ) - 1) := by
  rw [stateMaxExp_def, stateSignedSum_allAState, PDCode.allALoopCount_def, allAState_def]

/-- Evaluating `stateMinExp` at `allBState n` recovers `-n - 2 * (s_B(D) - 1)`. -/
@[simp] theorem stateMinExp_allBState {n : ℕ} (D : PDCode n) :
    stateMinExp D (allBState n) = -(n : ℤ) - 2 * ((D.allBLoopCount : ℤ) - 1) := by
  rw [stateMinExp_def, stateSignedSum_allBState, PDCode.allBLoopCount_def, allBState_def]

/-- Mirror reflection exchanges `stateMaxExp` and `-stateMinExp` on complementary states. -/
theorem stateMaxExp_mirror {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMaxExp D.mirror s = -stateMinExp D (fun i ↦ !s i) := by
  simp only [stateMaxExp_def, stateMinExp_def, stateSignedSum_not, PDCode.stateLoopCount_mirror]
  ring

/-- Mirror reflection exchanges `stateMinExp` and `-stateMaxExp` on complementary states. -/
theorem stateMinExp_mirror {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMinExp D.mirror s = -stateMaxExp D (fun i ↦ !s i) := by
  simp only [stateMinExp_def, stateMaxExp_def, stateSignedSum_not, PDCode.stateLoopCount_mirror]
  ring

/-- Flipping a `true` coordinate cannot increase `stateMaxExp`. -/
theorem stateMaxExp_flipState_le_of_true {n : ℕ} (D : PDCode n) {s : Fin n → Bool} {c : Fin n}
    (hc : s c = true) : stateMaxExp D (flipState s c) ≤ stateMaxExp D s := by
  have hloop := D.stateLoopCount_le_stateLoopCount_add_one (s := s) (t := flipState s c) (c := c)
    (fun j hj ↦ (flipState_apply_ne hj).symm)
  have hsum := stateSignedSum_flipState s c; rw [hc] at hsum; simp only [↓reduceIte] at hsum
  rw [stateMaxExp_def, stateMaxExp_def, hsum]; omega

/-- Flipping a `false` coordinate cannot decrease `stateMinExp`. -/
theorem stateMinExp_le_flipState_of_false {n : ℕ} (D : PDCode n) {s : Fin n → Bool} {c : Fin n}
    (hc : s c = false) : stateMinExp D s ≤ stateMinExp D (flipState s c) := by
  have hloop := D.stateLoopCount_le_stateLoopCount_add_one (s := s) (t := flipState s c) (c := c)
    (fun j hj ↦ (flipState_apply_ne hj).symm)
  have hsum := stateSignedSum_flipState s c; rw [hc] at hsum
  simp only [Bool.false_eq_true, ↓reduceIte] at hsum
  rw [stateMinExp_def, stateMinExp_def, hsum]; omega

/-- Pointwise dominance `s ≤ t` on the state hypercube preserves `stateMaxExp`. -/
theorem stateMaxExp_le_of_le {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    (hst : ∀ i, s i = true → t i = true) : stateMaxExp D s ≤ stateMaxExp D t := by
  suffices h : ∀ k : ℕ, ∀ s t : Fin n → Bool, stateHammingDist s t = k →
      (∀ i, s i = true → t i = true) → stateMaxExp D s ≤ stateMaxExp D t from
    h (stateHammingDist s t) s t rfl hst
  intro k; induction k with
  | zero =>
    intro s t hk _; obtain rfl : s = t := (stateHammingDist_eq_zero_iff s t).mp hk; exact le_rfl
  | succ k ih =>
    intro s t hk hle
    have hne : s ≠ t := fun heq ↦ by subst heq; simp at hk
    obtain ⟨c, hct⟩ := Function.ne_iff.mp hne
    have hsc : s c = false := by
      cases hs : s c <;> [rfl; exact absurd (hle c hs) (by simpa [hs] using hct)]
    have htc : t c = true := Bool.eq_true_of_not_eq_false (by simpa [hsc] using hct.symm)
    let t' := flipState t c
    have hdist : stateHammingDist s t' = k := by
      have hfilt : (univ.filter fun i : Fin n ↦ s i ≠ t i) =
          insert c (univ.filter fun i : Fin n ↦ s i ≠ t' i) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, t', flipState_apply]
        by_cases hi : i = c <;> [(subst hi; simp [hsc, htc]); simp [hi]]
      have hcard := (congrArg Finset.card hfilt).trans
        (Finset.card_insert_of_notMem (by simp [t', hsc, htc]))
      rw [← stateHammingDist_def, ← stateHammingDist_def] at hcard; omega
    have hle' : ∀ i, s i = true → t' i = true := fun i hi ↦ by
      by_cases hic : i = c <;> [(subst hic; simp [hi] at hsc); simp [t', hic, hle i hi]]
    exact (ih s t' hdist hle').trans (stateMaxExp_flipState_le_of_true D htc)

/-- Pointwise dominance `s ≤ t` on the state hypercube preserves `stateMinExp`. -/
theorem stateMinExp_le_of_le {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    (hst : ∀ i, s i = true → t i = true) : stateMinExp D s ≤ stateMinExp D t := by
  have hmir := stateMaxExp_le_of_le D.mirror (s := fun i ↦ !t i) (t := fun i ↦ !s i) fun i hi ↦ by
    have hti : t i = false := by simpa using hi
    by_contra hsi; exact Bool.false_ne_true
      (hti.symm.trans (hst i (Bool.eq_true_of_not_eq_false (by simpa using hsi))))
  rw [stateMaxExp_mirror, stateMaxExp_mirror, show (fun i ↦ !(!t i)) = t from funext fun i ↦
    Bool.not_not _, show (fun i ↦ !(!s i)) = s from funext fun i ↦ Bool.not_not _] at hmir
  omega

/-- Every state `s` satisfies `stateMaxExp D s ≤ stateMaxExp D (allAState n)`. -/
theorem stateMaxExp_le_allAState {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMaxExp D s ≤ stateMaxExp D (allAState n) := stateMaxExp_le_of_le D fun _ _ ↦ rfl

/-- Every state `s` satisfies `stateMinExp D (allBState n) ≤ stateMinExp D s`. -/
theorem allBState_le_stateMinExp {n : ℕ} (D : PDCode n) (s : Fin n → Bool) :
    stateMinExp D (allBState n) ≤ stateMinExp D s := stateMinExp_le_of_le D fun _ h ↦ by simp at h

/-- On a plus-adequate diagram, flipping any single crossing from `allAState n` drops
`stateMaxExp` by exactly `4`. -/
theorem stateMaxExp_flipState_allAState_of_isPlusAdequate {n : ℕ} {D : PDCode n}
    (hD : D.IsPlusAdequate) (c : Fin n) :
    stateMaxExp D (flipState (allAState n) c) = stateMaxExp D (allAState n) - 4 := by
  let s₁ := flipState (allAState n) c
  have hst : ∀ j, j ≠ c → allAState n j = s₁ j := fun j hj ↦ by simp [s₁, hj]
  have h2 : #(D.circlesAt (allAState n) c) = 2 := by
    rw [allAState_def]; exact PDCode.isPlusAdequate_iff.mp hD c
  have h1 : #(D.circlesAt s₁ c) = 1 :=
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst (by simp [s₁]) h2
  have hadd := D.stateLoopCount_add_card_circlesAt hst; rw [h1, h2] at hadd
  have hsum := stateSignedSum_flipState (allAState n) c
  simp only [allAState_apply, ↓reduceIte] at hsum
  change stateMaxExp D s₁ = stateMaxExp D (allAState n) - 4
  rw [stateMaxExp_def, stateMaxExp_def, hsum]; omega

/-- On a minus-adequate diagram, flipping any single crossing from `allBState n` raises
`stateMinExp` by exactly `4`. -/
theorem stateMinExp_flipState_allBState_of_isMinusAdequate {n : ℕ} {D : PDCode n}
    (hD : D.IsMinusAdequate) (c : Fin n) :
    stateMinExp D (flipState (allBState n) c) = stateMinExp D (allBState n) + 4 := by
  have h := stateMaxExp_flipState_allAState_of_isPlusAdequate
    ((PDCode.isPlusAdequate_mirror_iff D).mpr hD) c
  have hf : (fun i ↦ !(flipState (allAState n) c i)) = flipState (allBState n) c := by
    funext i; by_cases hi : i = c <;> simp [hi]
  rw [stateMaxExp_mirror, stateMaxExp_mirror, hf,
    show (fun i ↦ !allAState n i) = allBState n from funext fun _ ↦ rfl] at h; omega

/-- On a plus-adequate diagram, every state `s ≠ allAState n` drops `stateMaxExp` by at least
`4`. -/
theorem stateMaxExp_le_sub_four_of_isPlusAdequate {n : ℕ} {D : PDCode n} (hD : D.IsPlusAdequate)
    {s : Fin n → Bool} (hs : s ≠ allAState n) :
    stateMaxExp D s ≤ stateMaxExp D (allAState n) - 4 := by
  obtain ⟨c, hsc⟩ := Function.ne_iff.mp hs
  have hscf : s c = false := Bool.eq_false_iff.mpr hsc
  exact (stateMaxExp_le_of_le D fun i hi ↦ by
    by_cases hic : i = c <;> [(subst hic; simp [hi] at hscf); simp [hic]]).trans
    (stateMaxExp_flipState_allAState_of_isPlusAdequate hD c).le

/-- Strict separation at the top of the state hypercube for plus-adequate diagrams. -/
theorem stateMaxExp_lt_allAState_of_isPlusAdequate {n : ℕ} {D : PDCode n} (hD : D.IsPlusAdequate)
    {s : Fin n → Bool} (hs : s ≠ allAState n) :
    stateMaxExp D s < stateMaxExp D (allAState n) :=
  (stateMaxExp_le_sub_four_of_isPlusAdequate hD hs).trans_lt (by omega)

/-- On a minus-adequate diagram, every state `s ≠ allBState n` raises `stateMinExp` by at least
`4`. -/
theorem allBState_add_four_le_stateMinExp_of_isMinusAdequate {n : ℕ} {D : PDCode n}
    (hD : D.IsMinusAdequate) {s : Fin n → Bool} (hs : s ≠ allBState n) :
    stateMinExp D (allBState n) + 4 ≤ stateMinExp D s := by
  obtain ⟨c, hsc⟩ := Function.ne_iff.mp hs
  have hsct : s c = true := Bool.eq_true_of_not_eq_false (by simpa using hsc)
  exact (stateMinExp_flipState_allBState_of_isMinusAdequate hD c).symm.trans_le
    (stateMinExp_le_of_le D fun i hi ↦ by
      by_cases hic : i = c <;> [(subst hic; exact hsct); simp [hic] at hi])

/-- Strict separation at the bottom of the state hypercube for minus-adequate diagrams. -/
theorem allBState_lt_stateMinExp_of_isMinusAdequate {n : ℕ} {D : PDCode n} (hD : D.IsMinusAdequate)
    {s : Fin n → Bool} (hs : s ≠ allBState n) :
    stateMinExp D (allBState n) < stateMinExp D s :=
  lt_of_lt_of_le (by omega) (allBState_add_four_le_stateMinExp_of_isMinusAdequate hD hs)

private theorem coeff_jonesDelta_unit_T_pow_succ (k : ℕ) (d : ℤ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (k + 1)).coeff d =
      -((jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d - 2) +
        (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (d + 2)) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hδ : jonesDelta (isUnit_T (R := ℤ) 1).unit = -(T 2 + T (-2)) := by
    rw [jonesDelta_def, hu, hu_inv, T_pow, T_pow]; rfl
  rw [pow_succ', hδ, neg_mul, add_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_T_mul, sub_neg_eq_add]

private theorem coeff_jonesDelta_unit_T_pow_eq_zero {k : ℕ} {d : ℤ}
    (hd : 2 * (k : ℤ) < d ∨ d < -2 * (k : ℤ)) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff d = 0 := by
  induction k generalizing d with
  | zero => rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff]; omega
  | succ k ih => rw [coeff_jonesDelta_unit_T_pow_succ, ih (by omega), ih (by omega)]; simp

private theorem coeff_jonesDelta_unit_T_pow_max (k : ℕ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (2 * (k : ℤ)) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [← T_zero]
  | succ k ih =>
    rw [coeff_jonesDelta_unit_T_pow_succ, coeff_jonesDelta_unit_T_pow_eq_zero (k := k)
      (d := 2 * ((k + 1 : ℕ) : ℤ) + 2) (.inl (by omega)), add_zero,
      show 2 * ((k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) by omega, ih, pow_succ', neg_one_mul]

private theorem coeff_jonesDelta_unit_T_pow_min (k : ℕ) :
    (jonesDelta (isUnit_T (R := ℤ) 1).unit ^ k).coeff (-2 * (k : ℤ)) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [← T_zero]
  | succ k ih =>
    rw [coeff_jonesDelta_unit_T_pow_succ, coeff_jonesDelta_unit_T_pow_eq_zero (k := k)
      (d := -2 * ((k + 1 : ℕ) : ℤ) - 2) (.inr (by omega)), zero_add,
      show -2 * ((k + 1 : ℕ) : ℤ) + 2 = -2 * (k : ℤ) by omega, ih, pow_succ', neg_one_mul]

/-- The Kauffman-bracket summand of state `s` vanishes above `stateMaxExp D s` and below
`stateMinExp D s`. -/
theorem coeff_stateTerm_eq_zero_of_outside {n : ℕ} {D : PDCode n} (hc : 0 < D.componentCount)
    (s : Fin n → Bool) {d : ℤ} (hd : stateMaxExp D s < d ∨ d < stateMinExp D s) :
    ((PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
      jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (D.stateLoopCount s - 1)).coeff d = 0 := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  rw [stateWeight_unit_T_eq_T_stateSignedSum, LaurentPolynomial.coeff_T_mul]
  rcases hd with hgt | hlt
  · exact coeff_jonesDelta_unit_T_pow_eq_zero (.inl (by rw [stateMaxExp_def] at hgt; omega))
  · exact coeff_jonesDelta_unit_T_pow_eq_zero (.inr (by rw [stateMinExp_def] at hlt; omega))

/-- Exact leading coefficient `(-1) ^ (ℓ_D(s) - 1)` of the state-`s` summand at
`stateMaxExp D s`. -/
theorem coeff_stateTerm_stateMaxExp {n : ℕ} {D : PDCode n} (hc : 0 < D.componentCount)
    (s : Fin n → Bool) :
    ((PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
      jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (D.stateLoopCount s - 1)).coeff
        (stateMaxExp D s) = (-1 : ℤ) ^ (D.stateLoopCount s - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  rw [stateWeight_unit_T_eq_T_stateSignedSum, LaurentPolynomial.coeff_T_mul, stateMaxExp_def,
    show stateSignedSum s + 2 * ((D.stateLoopCount s : ℤ) - 1) - stateSignedSum s =
      2 * (((D.stateLoopCount s - 1 : ℕ) : ℤ)) by omega, coeff_jonesDelta_unit_T_pow_max]

/-- Exact trailing coefficient `(-1) ^ (ℓ_D(s) - 1)` of the state-`s` summand at
`stateMinExp D s`. -/
theorem coeff_stateTerm_stateMinExp {n : ℕ} {D : PDCode n} (hc : 0 < D.componentCount)
    (s : Fin n → Bool) :
    ((PDCode.stateWeight s (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) *
      jonesDelta (isUnit_T (R := ℤ) 1).unit ^ (D.stateLoopCount s - 1)).coeff
        (stateMinExp D s) = (-1 : ℤ) ^ (D.stateLoopCount s - 1) := by
  have hpos := D.one_le_stateLoopCount_of_componentCount_pos hc s
  rw [stateWeight_unit_T_eq_T_stateSignedSum, LaurentPolynomial.coeff_T_mul, stateMinExp_def,
    show stateSignedSum s - 2 * ((D.stateLoopCount s : ℤ) - 1) - stateSignedSum s =
      -2 * (((D.stateLoopCount s - 1 : ℕ) : ℤ)) by omega, coeff_jonesDelta_unit_T_pow_min]

/-- Non-cancellation on plus-adequate diagrams: only `allAState n` contributes at the top
exponent `stateMaxExp D (allAState n)`. -/
theorem coeff_intKauffmanBracket_stateMaxExp_of_isPlusAdequate {n : ℕ} {D : PDCode n}
    (hD : D.IsPlusAdequate) (hc : 0 < D.componentCount) :
    D.intKauffmanBracket.coeff (stateMaxExp D (allAState n)) =
      (-1 : ℤ) ^ (D.allALoopCount - 1) := by
  rw [PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_def, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Finset.sum_eq_single (allAState n)]
  · rw [coeff_stateTerm_stateMaxExp hc, allAState_def, PDCode.allALoopCount_def]
  · intro s _ hs
    exact coeff_stateTerm_eq_zero_of_outside hc s
      (.inl (stateMaxExp_lt_allAState_of_isPlusAdequate hD hs))
  · intro hmem; exact absurd (mem_univ _) hmem

/-- Non-cancellation on minus-adequate diagrams: only `allBState n` contributes at the bottom
exponent `stateMinExp D (allBState n)`. -/
theorem coeff_intKauffmanBracket_stateMinExp_of_isMinusAdequate {n : ℕ} {D : PDCode n}
    (hD : D.IsMinusAdequate) (hc : 0 < D.componentCount) :
    D.intKauffmanBracket.coeff (stateMinExp D (allBState n)) =
      (-1 : ℤ) ^ (D.allBLoopCount - 1) := by
  rw [PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_def, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Finset.sum_eq_single (allBState n)]
  · rw [coeff_stateTerm_stateMinExp hc, allBState_def, PDCode.allBLoopCount_def]
  · intro s _ hs
    exact coeff_stateTerm_eq_zero_of_outside hc s
      (.inr (allBState_lt_stateMinExp_of_isMinusAdequate hD hs))
  · intro hmem; exact absurd (mem_univ _) hmem

end StateHypercube

/-! ### 2. Regular Isotopy (R2 / R3) Invariance and R1 Framing Factor -/

section RegularIsotopyAndSkein

/-- Reidemeister II clasp-insertion invariance of `kauffmanBracket` over any commutative ring. -/
theorem kauffmanBracket_reidemeisterTwo_insertClasp {R : Type*} [CommRing R] {n : ℕ}
    (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (a : Rˣ) : (D.insertClasp p q b hqp hqe).kauffmanBracket a = D.kauffmanBracket a :=
  D.kauffmanBracket_insertClasp p q b hqp hqe a

/-- Reidemeister II circle-and-arc clasp invariance of `kauffmanBracket`. -/
theorem kauffmanBracket_reidemeisterTwo_insertCircleClasp {R : Type*} [CommRing R] {n : ℕ}
    (D : PDCode n) (p : Fin (4 * n)) (b : Bool) (a : Rˣ) :
    (D.insertCircleClasp p b).kauffmanBracket a = D.adjoinCircle.kauffmanBracket a :=
  D.kauffmanBracket_insertCircleClasp p b a

/-- Reidemeister II two-circle clasp invariance of `kauffmanBracket`. -/
theorem kauffmanBracket_reidemeisterTwo_adjoinTwoCircleClasp {R : Type*} [CommRing R] {n : ℕ}
    (D : PDCode n) (b : Bool) (a : Rˣ) :
    (D.adjoinTwoCircleClasp b).kauffmanBracket a = D.adjoinCircle.adjoinCircle.kauffmanBracket a :=
  D.kauffmanBracket_adjoinTwoCircleClasp b a

/-- Reidemeister III invariance of `kauffmanBracket` across a valid triangle. -/
theorem kauffmanBracket_reidemeisterThree_inv {R : Type*} [CommRing R] {n : ℕ} (D : PDCode n)
    (c : Fin 3 ↪ Fin n) (ht : D.HasReidemeisterThreeTriangle c) (a : Rˣ) :
    (D.reidemeisterThree c).kauffmanBracket a = D.kauffmanBracket a :=
  PDCode.kauffmanBracket_reidemeisterThree D c ht a

/-- Full regular-isotopy invariance of `kauffmanBracket` over any commutative ring. -/
theorem kauffmanBracket_regularEquiv_inv {R : Type*} [CommRing R] {n m : ℕ} {D : PDCode n}
    {D' : PDCode m} (h : PDCode.RegularEquiv D D') (a : Rˣ) :
    D.kauffmanBracket a = D'.kauffmanBracket a :=
  h.kauffmanBracket_eq a

/-- Reidemeister I framing twist factor `-a^3` or `-a^(-3)` on `kauffmanBracket`. -/
theorem kauffmanBracket_reidemeisterOne_twist {R : Type*} [CommRing R] {n : ℕ} (D : PDCode n)
    (h : Fin (4 * n)) (b : Bool) (a : Rˣ) :
    (D.reidemeisterOne h b).kauffmanBracket a =
      -(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3) * D.kauffmanBracket a :=
  PDCode.kauffmanBracket_reidemeisterOne D h b a

/-- Reidemeister I framing twist on an isolated circle kink. -/
theorem kauffmanBracket_reidemeisterOne_adjoinKink {R : Type*} [CommRing R] {n : ℕ}
    (D : PDCode n) (b : Bool) (a : Rˣ) :
    (D.adjoinKink b).kauffmanBracket a =
      -(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3) * D.adjoinCircle.kauffmanBracket a :=
  D.kauffmanBracket_adjoinKink b a

/-- Normalization of `kauffmanBracket` on any crossing-free `1`-component unknot diagram. -/
theorem kauffmanBracket_unknot_norm {R : Type*} [CommRing R] (D : PDCode 0)
    (hc : D.crossinglessComponentCount = 1) (a : Rˣ) : D.kauffmanBracket a = 1 := by
  rw [D.kauffmanBracket_eq_jonesDelta_pow a, hc, Nat.sub_self, pow_zero]

/-- Loop normalization: adjoining a crossing-free circle multiplies `kauffmanBracket` by
`jonesDelta a`. -/
theorem kauffmanBracket_adjoinCircle_mul {R : Type*} [CommRing R] {n : ℕ} (D : PDCode n)
    (hc : 0 < D.componentCount) (a : Rˣ) :
    D.adjoinCircle.kauffmanBracket a = jonesDelta a * D.kauffmanBracket a :=
  D.kauffmanBracket_adjoinCircle hc a

/-- Disjoint-union multiplicativity of `kauffmanBracket` up to `jonesDelta a`. -/
theorem kauffmanBracket_disjointUnion_mul {R : Type*} [CommRing R] {n m : ℕ} (D : PDCode n)
    (E : PDCode m) (hD : 0 < D.componentCount) (hE : 0 < E.componentCount) (a : Rˣ) :
    (D.disjointUnion E).kauffmanBracket a =
      jonesDelta a * D.kauffmanBracket a * E.kauffmanBracket a :=
  PDCode.kauffmanBracket_disjointUnion D E a hD hE

/-- Specialization of `kauffmanBracket` at the identity unit `1 : Rˣ` for nonempty diagrams. -/
theorem kauffmanBracket_one_unit_eq {R : Type*} [CommRing R] {n : ℕ} (D : PDCode n)
    (hc : 0 < D.componentCount) :
    D.kauffmanBracket (1 : Rˣ) =
      (((-1 : ℤ) ^ (n + D.componentCount + 1) * (2 : ℤ) ^ (D.componentCount - 1) : ℤ) : R) := by
  have hsum := D.sum_neg_two_pow_stateLoopCount
  have hjdZ : jonesDelta (1 : ℤˣ) = (-2 : ℤ) := by rw [jonesDelta_def]; norm_num
  have hz : D.kauffmanBracket (1 : ℤˣ) =
      (-1 : ℤ) ^ (n + D.componentCount + 1) * (2 : ℤ) ^ (D.componentCount - 1) := by
    have hbr : (-2 : ℤ) * D.kauffmanBracket (1 : ℤˣ) =
        ∑ s : Fin n → Bool, (-2 : ℤ) ^ D.stateLoopCount s := by
      rw [PDCode.kauffmanBracket_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (PDCode.stateWeight s (1 : ℤˣ) : ℤ) = 1 from by simp [PDCode.stateWeight_def],
        one_mul, hjdZ, ← pow_succ',
        Nat.sub_add_cancel (D.one_le_stateLoopCount_of_componentCount_pos hc s)]
    set k := D.componentCount
    have hpow : (-1 : ℤ) ^ (n + k) * (2 : ℤ) ^ k =
        (-2 : ℤ) * ((-1 : ℤ) ^ (n + k + 1) * (2 : ℤ) ^ (k - 1)) := by
      nth_rw 2 [← Nat.sub_add_cancel hc]
      rw [pow_succ (2 : ℤ), pow_succ (-1 : ℤ) (n + k)]; ring
    linarith
  have hring : D.kauffmanBracket (1 : Rˣ) = ((D.kauffmanBracket (1 : ℤˣ) : ℤ) : R) := by
    rw [PDCode.kauffmanBracket_def, PDCode.kauffmanBracket_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsZ : (PDCode.stateWeight s (1 : ℤˣ) : ℤ) = 1 := by simp [PDCode.stateWeight_def]
    have hsR : (PDCode.stateWeight s (1 : Rˣ) : R) = 1 := by simp [PDCode.stateWeight_def]
    have hjdR : jonesDelta (1 : Rˣ) = (-2 : R) := by
      rw [jonesDelta_def, inv_one, Units.val_one, one_pow]; linear_combination
    rw [hsZ, hsR, one_mul, one_mul, hjdZ, hjdR, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
  rw [hring, hz]

/-- **Bundled Kauffman bracket regular-isotopy invariance and R1 framing theorem**:
R2 clasp insertion, R3 triangle slide, full `PDCode.RegularEquiv` invariance, and the R1 framing
twist factor hold over every commutative ring `R` and unit `a : Rˣ`. -/
theorem kauffmanStateSum_reidemeisterTwoThree_inv {R : Type*} [CommRing R] {n : ℕ} (D : PDCode n)
    (a : Rˣ) :
    (∀ (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p),
      (D.insertClasp p q b hqp hqe).kauffmanBracket a = D.kauffmanBracket a) ∧
    (∀ (c : Fin 3 ↪ Fin n), D.HasReidemeisterThreeTriangle c →
      (D.reidemeisterThree c).kauffmanBracket a = D.kauffmanBracket a) ∧
    (∀ {m : ℕ} {D' : PDCode m}, PDCode.RegularEquiv D D' →
      D.kauffmanBracket a = D'.kauffmanBracket a) ∧
    (∀ (h : Fin (4 * n)) (b : Bool),
      (D.reidemeisterOne h b).kauffmanBracket a =
        -(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3) * D.kauffmanBracket a) :=
  ⟨fun p q b hqp hqe ↦ D.kauffmanBracket_insertClasp p q b hqp hqe a,
   fun c ht ↦ PDCode.kauffmanBracket_reidemeisterThree D c ht a,
   fun h ↦ h.kauffmanBracket_eq a,
   fun h b ↦ PDCode.kauffmanBracket_reidemeisterOne D h b a⟩

end RegularIsotopyAndSkein

/-! ### 3. Universal Span Bounds, Alternating Equality, and KMT Crossing Minimality -/

section SpanBoundsAndKMT

/-- State-sum breadth bound in terms of extremal smoothing loop counts `s_A(D)` and `s_B(D)`. -/
theorem kauffmanSpread_le_stateLoops_of_componentCount_pos {n : ℕ} {D : PDCode n}
    (hc : 0 < D.componentCount) :
    D.kauffmanSpread ≤ 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) :=
  PDCode.kauffmanSpread_le_of_componentCount_pos hc

/-- Universal `4 * n` breadth bound for non-split diagrams (`c_gr(D) + c₀(D) ≤ 1`). -/
theorem kauffmanSpread_le_four_mul_of_nonSplit {n : ℕ} {D : PDCode n}
    (hm : Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1) :
    D.kauffmanSpread ≤ 4 * n :=
  PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hm

/-- Universal `4 * n` breadth bound for diagrams with at most one link component. -/
theorem kauffmanSpread_le_four_mul_of_componentCount_le_one {n : ℕ} {D : PDCode n}
    (hc : D.componentCount ≤ 1) : D.kauffmanSpread ≤ 4 * n :=
  PDCode.kauffmanSpread_le_four_mul_of_componentCount_le_one hc

/-- Unconditional link-component breadth bound `D.kauffmanSpread ≤ 4 * n + 4 * (c(D) - 1)`. -/
theorem kauffmanSpread_le_add_componentCount_uncond {n : ℕ} (D : PDCode n) :
    D.kauffmanSpread ≤ 4 * n + 4 * (D.componentCount - 1) :=
  D.kauffmanSpread_le_add_componentCount

/-- Exact Kauffman bracket span for adequate diagrams with `0 < D.componentCount`. -/
theorem kauffmanSpread_eq_of_isAdequate {n : ℕ} {D : PDCode n} (hAdq : D.IsAdequate)
    (hc : 0 < D.componentCount) :
    D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) :=
  hAdq.kauffmanSpread_eq hc

/-- Exact `4 * n` Kauffman bracket span for connected planar reduced alternating diagrams. -/
theorem kauffmanSpread_eq_four_mul_of_alternating {n : ℕ} {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    D.kauffmanSpread = 4 * n :=
  hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn

/-- Exact `2 * n` Jones `T`-spread for oriented connected planar reduced alternating diagrams. -/
theorem jonesSpread_eq_two_mul_of_alternating {n : ℕ} {D : OrientedPDCode n}
    (hAlt : D.toPDCode.IsAlternating) (hRed : D.toPDCode.IsReduced) (hPlan : D.toPDCode.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPDCode.toPermutationTriple.MonodromyOrbit ≤ 1) :
    D.jonesSpread = 2 * n :=
  hAlt.jonesSpread_eq_two_mul hRed hPlan hc₀ hConn D rfl

/-- Ambient-isotopy (`PDCode.ReidemeisterEquiv`) invariance of the Kauffman bracket spread. -/
theorem kauffmanSpread_reidemeisterEquiv_inv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : PDCode.ReidemeisterEquiv D D') : D.kauffmanSpread = D'.kauffmanSpread :=
  h.kauffmanSpread_eq

/-- **Universal Kauffman bracket span bound and exact alternating equality**:
bundles the state-loop breadth bound, the non-split `4 * n` bound, exact adequate equality, and
exact `4 * n` equality for connected planar reduced alternating diagrams. -/
theorem kauffmanBracket_spanLeFourCrossings_altEq {n : ℕ} (D : PDCode n) :
    (0 < D.componentCount →
      D.kauffmanSpread ≤ 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2)) ∧
    (Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 →
      D.kauffmanSpread ≤ 4 * n) ∧
    (D.IsAdequate → 0 < D.componentCount →
      D.kauffmanSpread = 2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2)) ∧
    (D.IsAlternating → D.IsReduced → D.IsPlanar →
      D.crossinglessComponentCount = 0 →
      Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 →
      D.kauffmanSpread = 4 * n) :=
  ⟨fun hc ↦ PDCode.kauffmanSpread_le_of_componentCount_pos hc,
   fun hm ↦ PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hm,
   fun hAdq hc ↦ hAdq.kauffmanSpread_eq hc,
   fun hAlt hRed hPlan hc₀ hConn ↦ hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn⟩

/-- **Kauffman–Murasugi–Thistlethwaite Minimal Crossing Number Theorem (non-split diagrams)**:
a connected planar reduced alternating diagram minimizes crossings among non-split diagrams in
its unoriented Reidemeister class. -/
theorem minimalCrossing_of_alternating_nonSplit {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1)
    (hEq : PDCode.ReidemeisterEquiv D D')
    (hD' : Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1) :
    n ≤ m :=
  hAlt.le_crossing_of_reidemeisterEquiv_of_monodromyOrbit_add_le_one hRed hPlan hc₀ hConn hEq hD'

/-- **Kauffman–Murasugi–Thistlethwaite Minimal Crossing Number Theorem (`componentCount ≤ 1`)**:
a reduced planar alternating knot diagram (`c ≤ 1`, `c₀ = 0`) minimizes crossings across its
entire unoriented Reidemeister equivalence class. -/
theorem minimalCrossing_of_alternating_componentCount_le_one {n m : ℕ} {D : PDCode n}
    {D' : PDCode m} (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0) (hc : D.componentCount ≤ 1)
    (hEq : PDCode.ReidemeisterEquiv D D') : n ≤ m :=
  hAlt.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one hRed hPlan hc₀ hc hEq

/-- **Kauffman–Murasugi–Thistlethwaite Minimal Crossing Number Theorem (oriented knots)**:
oriented version of crossing minimality for reduced planar alternating knot diagrams. -/
theorem minimalCrossing_of_oriented_alternating {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (hAlt : D.toPDCode.IsAlternating) (hRed : D.toPDCode.IsReduced)
    (hPlan : D.toPDCode.IsPlanar) (hc₀ : D.crossinglessComponentCount = 0)
    (hc : D.toPDCode.componentCount ≤ 1) (hEq : OrientedPDCode.ReidemeisterEquiv D D') :
    n ≤ m :=
  OrientedPDCode.le_crossing_of_reidemeisterEquiv_of_isAlternating hAlt hRed hPlan hc₀ hc hEq

end SpanBoundsAndKMT

/-! ### 4. Normalized Bracket, Writhe Twist, Mirror Conjugation, and Amphicheiral Writhe -/

section NormalizedBracketAndWrithe

/-- Mirror reflection conjugates the normalized Kauffman bracket by inverting `a`. -/
theorem normalizedKauffmanBracket_mirror_eq {R : Type*} [CommRing R] {n : ℕ}
    (D : OrientedPDCode n) (a : Rˣ) :
    D.mirror.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a⁻¹ := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, OrientedPDCode.normalizedKauffmanBracket_def,
    D.writhe_mirror, neg_neg, D.mirror_toPDCode, PDCode.kauffmanBracket_mirror,
    show ((-a ^ 3 : Rˣ) ^ D.writhe) = (-(a⁻¹ ^ 3) : Rˣ) ^ (-D.writhe) by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_pow, inv_inv]]

/-- Oriented Reidemeister equivalence is preserved by mirror reflection. -/
theorem reidemeisterEquiv_mirror_inv {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedPDCode.ReidemeisterEquiv D D') :
    OrientedPDCode.ReidemeisterEquiv D.mirror D'.mirror := h.mirror

/-- **Bundled normalized Kauffman bracket, writhe twist, mirror conjugation, and invariance**:
collects the writhe-normalization formula, mirror conjugation, writhe negation under mirroring,
R1 invariance, and full ambient isotopy invariance over every commutative ring `R` and unit
`a : Rˣ`. -/
theorem normalizedBracket_writheTwist_mirrorConj {R : Type*} [CommRing R] {n : ℕ}
    (D : OrientedPDCode n) (a : Rˣ) :
    D.normalizedKauffmanBracket a =
      (((-a ^ 3) ^ (-D.writhe) : Rˣ) : R) * D.toPDCode.kauffmanBracket a ∧
    D.mirror.normalizedKauffmanBracket a = D.normalizedKauffmanBracket a⁻¹ ∧
    D.mirror.writhe = -D.writhe ∧
    (∀ (h : Fin (4 * n)) (b : Bool),
      (D.reidemeisterOne h b).normalizedKauffmanBracket a = D.normalizedKauffmanBracket a) ∧
    (∀ {m : ℕ} {D' : OrientedPDCode m}, OrientedPDCode.ReidemeisterEquiv D D' →
      D.normalizedKauffmanBracket a = D'.normalizedKauffmanBracket a) :=
  ⟨D.normalizedKauffmanBracket_def a, normalizedKauffmanBracket_mirror_eq D a, D.writhe_mirror,
   fun h b ↦ D.normalizedKauffmanBracket_reidemeisterOne h b a,
   fun hEq ↦ hEq.normalizedKauffmanBracket_eq a⟩

private theorem neg_unit_T_cube_zpow (k : ℤ) :
    (((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((-1 : ℤ) ^ k.natAbs) * T (3 * k) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu_inv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  have hbase : ((-((isUnit_T (R := ℤ) 1).unit ^ 3) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C (-1) * T 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, hu, T_pow, map_neg, map_one, neg_one_mul]; rfl
  have hbase_inv : (((-((isUnit_T (R := ℤ) 1).unit ^ 3))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (-1) * T (-3) := by
    rw [inv_neg, Units.val_neg, Units.inv_pow_eq_pow_inv, hu_inv, T_pow, map_neg, map_one,
      neg_one_mul]; rfl
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, hbase, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
      Int.natAbs_natCast, pow_succ, map_mul, show (C ((-1 : ℤ) ^ m) * T (3 * (m : ℤ))) *
        (C (-1) * T 3) = (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * (m : ℤ)) * T 3) by ring, ← T_add]
    exact congrArg (_ * T ·) (by ring)
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hbase_inv, ← sub_eq_add_neg,
      show (-(m : ℤ) - 1).natAbs = m + 1 by omega, show (-(m : ℤ)).natAbs = m by omega,
      pow_succ, map_mul, show (C ((-1 : ℤ) ^ m) * T (3 * -(m : ℤ))) * (C (-1) * T (-3)) =
        (C ((-1 : ℤ) ^ m) * C (-1)) * (T (3 * -(m : ℤ)) * T (-3)) by ring, ← T_add]
    exact congrArg (_ * T ·) (by ring)

private theorem maxExp_neg_eq (P : ℤ[T;T⁻¹]) : maxExp (-P) = maxExp P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · exact (maxExp_eq_iff (neg_ne_zero.mpr hP) _).mpr ⟨by simpa using coeff_maxExp_ne_zero hP,
      fun m hm ↦ by simpa using coeff_eq_zero_of_maxExp_lt P hm⟩

private theorem minExp_neg_eq (P : ℤ[T;T⁻¹]) : minExp (-P) = minExp P := by
  rw [minExp_def, minExp_def, map_neg, maxExp_neg_eq]

private theorem maxExp_C_pm_mul_T_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (e : ℤ) {P : ℤ[T;T⁻¹]}
    (hP : P ≠ 0) : maxExp ((C s * T e) * P) = maxExp P + e := by
  rcases hs with rfl | rfl
  · rw [map_one, one_mul, mul_comm, maxExp_mul_T hP e]
  · rw [map_neg, map_one, neg_one_mul, neg_mul, maxExp_neg_eq, mul_comm, maxExp_mul_T hP e]

private theorem minExp_C_pm_mul_T_mul {s : ℤ} (hs : s = 1 ∨ s = -1) (e : ℤ) {P : ℤ[T;T⁻¹]}
    (hP : P ≠ 0) : minExp ((C s * T e) * P) = minExp P + e := by
  rcases hs with rfl | rfl
  · rw [map_one, one_mul, mul_comm, minExp_mul_T hP e]
  · rw [map_neg, map_one, neg_one_mul, neg_mul, minExp_neg_eq, mul_comm, minExp_mul_T hP e]

/-- At the Laurent generator `T`, mirroring inverts the indeterminate of
`normalizedKauffmanBracket`. -/
theorem normalizedKauffmanBracket_mirror_unit_T {n : ℕ} (D : OrientedPDCode n) :
    D.mirror.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit =
      LaurentPolynomial.invert (D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit) := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, OrientedPDCode.normalizedKauffmanBracket_def,
    D.writhe_mirror, neg_neg, D.mirror_toPDCode, ← PDCode.intKauffmanBracket_def,
    ← PDCode.intKauffmanBracket_def, PDCode.intKauffmanBracket_mirror,
    neg_unit_T_cube_zpow, neg_unit_T_cube_zpow, map_mul, map_mul, invert_C, invert_T]
  simp

/-- A plus-adequate oriented diagram with `0 < D.toPDCode.componentCount` has nonzero
normalized Kauffman bracket at `T`. -/
theorem normalizedKauffmanBracket_unit_T_ne_zero_of_isPlusAdequate {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsPlusAdequate) (hc : 0 < D.toPDCode.componentCount) :
    D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit ≠ 0 := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, ← PDCode.intKauffmanBracket_def]
  exact mul_ne_zero (Units.ne_zero _) (hD.intKauffmanBracket_ne_zero hc)

/-- A minus-adequate oriented diagram with `0 < D.toPDCode.componentCount` has nonzero
normalized Kauffman bracket at `T`. -/
theorem normalizedKauffmanBracket_unit_T_ne_zero_of_isMinusAdequate {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsMinusAdequate) (hc : 0 < D.toPDCode.componentCount) :
    D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit ≠ 0 := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, ← PDCode.intKauffmanBracket_def]
  exact mul_ne_zero (Units.ne_zero _) (hD.intKauffmanBracket_ne_zero hc)

/-- **Exact maximum Laurent exponent of `normalizedKauffmanBracket` on plus-adequate diagrams**:
`maxExp (D.normalizedKauffmanBracket T) = -3 * D.writhe + n + 2 * (s_A(D) - 1)`. -/
theorem maxExp_normalizedKauffmanBracket_of_isPlusAdequate {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsPlusAdequate) (hc : 0 < D.toPDCode.componentCount) :
    PaperLib.LaurentPolynomial.maxExp (D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit) =
      -3 * D.writhe + (n : ℤ) + 2 * ((D.toPDCode.allALoopCount : ℤ) - 1) := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, ← PDCode.intKauffmanBracket_def,
    neg_unit_T_cube_zpow, maxExp_C_pm_mul_T_mul (neg_one_pow_eq_or ℤ _) _
      (hD.intKauffmanBracket_ne_zero hc), ← PDCode.kauffmanMaxExp_def, hD.kauffmanMaxExp_eq hc]
  omega

/-- **Exact minimum Laurent exponent of `normalizedKauffmanBracket` on minus-adequate diagrams**:
`minExp (D.normalizedKauffmanBracket T) = -3 * D.writhe - n - 2 * (s_B(D) - 1)`. -/
theorem minExp_normalizedKauffmanBracket_of_isMinusAdequate {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsMinusAdequate) (hc : 0 < D.toPDCode.componentCount) :
    PaperLib.LaurentPolynomial.minExp (D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit) =
      -3 * D.writhe - (n : ℤ) - 2 * ((D.toPDCode.allBLoopCount : ℤ) - 1) := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, ← PDCode.intKauffmanBracket_def,
    neg_unit_T_cube_zpow, minExp_C_pm_mul_T_mul (neg_one_pow_eq_or ℤ _) _
      (hD.intKauffmanBracket_ne_zero hc), ← PDCode.kauffmanMinExp_def, hD.kauffmanMinExp_eq hc]
  omega

/-- **Palindromic / Amphicheiral Writhe Identity**:
if `D.toPDCode` is adequate with `0 < D.toPDCode.componentCount` and
`D.normalizedKauffmanBracket T = D.mirror.normalizedKauffmanBracket T`, then
`3 * D.writhe = s_A(D) - s_B(D)`. -/
theorem palindromic_writhe_eq_of_isAdequate {n : ℕ} {D : OrientedPDCode n}
    (hAdq : D.toPDCode.IsAdequate) (hc : 0 < D.toPDCode.componentCount)
    (hpal : D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit =
      D.mirror.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit) :
    3 * D.writhe = (D.toPDCode.allALoopCount : ℤ) - (D.toPDCode.allBLoopCount : ℤ) := by
  have hAdq' := PDCode.isAdequate_iff.mp hAdq
  have hmax := maxExp_normalizedKauffmanBracket_of_isPlusAdequate hAdq'.1 hc
  have hmin := minExp_normalizedKauffmanBracket_of_isMinusAdequate hAdq'.2 hc
  have hmir := congrArg PaperLib.LaurentPolynomial.maxExp hpal
  rw [normalizedKauffmanBracket_mirror_unit_T, maxExp_invert, hmax, hmin] at hmir
  omega

/-- **Amphicheiral Writhe Identity (unconditional on component count)**:
every oriented diagram `D` with adequate `D.toPDCode` that is oriented Reidemeister equivalent
to `D.mirror` satisfies `3 * D.writhe = s_A(D) - s_B(D)`. -/
theorem amphicheiral_writhe_eq_of_isAdequate {n : ℕ} {D : OrientedPDCode n}
    (hAdq : D.toPDCode.IsAdequate) (hAmph : OrientedPDCode.ReidemeisterEquiv D D.mirror) :
    3 * D.writhe = (D.toPDCode.allALoopCount : ℤ) - (D.toPDCode.allBLoopCount : ℤ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [OrientedPDCode.writhe_def, PDCode.allALoopCount_def, PDCode.allBLoopCount_def,
      PDCode.stateLoopCount_eq_crossinglessComponentCount, Finset.univ_eq_empty, Finset.sum_empty,
      sub_self, mul_zero]
  · exact palindromic_writhe_eq_of_isAdequate hAdq (D.toPDCode.componentCount_pos hn)
      (hAmph.normalizedKauffmanBracket_eq _)

/-- **Corollary 1 (Amphicheiral Writhe Vanishing on Balanced Reduced Alternating Diagrams)**:
if `D` is reduced alternating, balanced (`s_A(D) = s_B(D)`), and has palindromic normalized
bracket (in particular whenever `D` is amphicheiral), then `D.writhe = 0`. -/
theorem amphicheiral_writhe_eq_zero_of_balanced_alternating {n : ℕ} {D : OrientedPDCode n}
    (hAlt : D.toPDCode.IsAlternating) (hRed : D.toPDCode.IsReduced)
    (hBal : D.toPDCode.allALoopCount = D.toPDCode.allBLoopCount)
    (hpal : D.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit =
      D.mirror.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit) :
    D.writhe = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [OrientedPDCode.writhe_def]
  · have h3 := palindromic_writhe_eq_of_isAdequate (hAlt.isAdequate_iff_isReduced.mpr hRed)
      (D.toPDCode.componentCount_pos hn) hpal
    omega

/-- **Corollary 2 (Mod-3 Chirality Obstruction)**:
if `D` is reduced alternating with `0 < D.toPDCode.componentCount` and
`¬ (3 : ℤ) ∣ (s_A(D) - s_B(D))`, then `D` is chiral (`¬ ReidemeisterEquiv D D.mirror`). -/
theorem not_reidemeisterEquiv_mirror_of_not_dvd_three {n : ℕ} {D : OrientedPDCode n}
    (hAlt : D.toPDCode.IsAlternating) (hRed : D.toPDCode.IsReduced)
    (hc : 0 < D.toPDCode.componentCount)
    (hndvd : ¬ (3 : ℤ) ∣ ((D.toPDCode.allALoopCount : ℤ) - (D.toPDCode.allBLoopCount : ℤ))) :
    ¬ OrientedPDCode.ReidemeisterEquiv D D.mirror := by
  intro hAmph
  have h3 := palindromic_writhe_eq_of_isAdequate (hAlt.isAdequate_iff_isReduced.mpr hRed) hc
    (hAmph.normalizedKauffmanBracket_eq _)
  exact hndvd ⟨D.writhe, by omega⟩

end NormalizedBracketAndWrithe

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

private theorem intKauffmanBracket_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.intKauffmanBracket = -T 5 - T (-3) + T (-7) := by
  let u := (isUnit_T (R := ℤ) 1).unit
  rw [PDCode.intKauffmanBracket_def, kauffmanBracket_rightHandedTrefoilPDCode,
    show (u : ℤ[T;T⁻¹]) = T 1 from IsUnit.unit_spec _,
    show ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) from by
      simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1,
    T_pow, T_pow, T_pow]; norm_num

/-- The all-`A` smoothing of `rightHandedTrefoilPDCode` has `2` circles (`s_A = 2`). -/
@[simp] theorem allALoopCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.allALoopCount = 2 := by
  have hmax : rightHandedTrefoilPDCode.toPDCode.kauffmanMaxExp = 5 := by
    rw [PDCode.kauffmanMaxExp_def, intKauffmanBracket_rightHandedTrefoilPDCode]
    refine (maxExp_eq_iff (by intro h; have := congrArg (·.coeff 5) h; simp [T_apply] at this)
      5).mpr ⟨by simp [T_apply], fun m hm ↦ by simp [T_apply]; omega⟩
  have hplus := (PDCode.isAdequate_iff.mp PDCode.isAdequate_rightHandedTrefoilPDCode).1
  have hEq := hplus.kauffmanMaxExp_eq (by rw [rightHandedTrefoilPDCode_componentCount]; decide)
  have hpos := rightHandedTrefoilPDCode.toPDCode.one_le_stateLoopCount (by decide) (fun _ ↦ true)
  rw [← PDCode.allALoopCount_def] at hpos; rw [hmax] at hEq; omega

/-- The all-`B` smoothing of `rightHandedTrefoilPDCode` has `3` circles (`s_B = 3`). -/
@[simp] theorem allBLoopCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.allBLoopCount = 3 := by
  have hmin : rightHandedTrefoilPDCode.toPDCode.kauffmanMinExp = -7 := by
    rw [PDCode.kauffmanMinExp_def, intKauffmanBracket_rightHandedTrefoilPDCode]
    refine (minExp_eq_iff (by intro h; have := congrArg (·.coeff (-7)) h; simp [T_apply] at this)
      (-7)).mpr ⟨by simp [T_apply], fun m hm ↦ by simp [T_apply]; omega⟩
  have hminus := (PDCode.isAdequate_iff.mp PDCode.isAdequate_rightHandedTrefoilPDCode).2
  have hEq := hminus.kauffmanMinExp_eq (by rw [rightHandedTrefoilPDCode_componentCount]; decide)
  have hpos := rightHandedTrefoilPDCode.toPDCode.one_le_stateLoopCount (by decide) (fun _ ↦ false)
  rw [← PDCode.allBLoopCount_def] at hpos; rw [hmin] at hEq; omega

/-- The mod-3 chirality obstruction detects chirality of `rightHandedTrefoilPDCode`
(`s_A - s_B = -1`, not divisible by `3`). -/
theorem not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror_modThree :
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror :=
  not_reidemeisterEquiv_mirror_of_not_dvd_three
    PDCode.isAlternating_rightHandedTrefoilPDCode PDCode.isReduced_rightHandedTrefoilPDCode
    (by rw [rightHandedTrefoilPDCode_componentCount]; decide) (by simp)

/-- The amphicheiral writhe identity also refutes amphicheirality of `rightHandedTrefoilPDCode`
(`3 * 3 ≠ 2 - 3`). -/
theorem not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror_of_writhe :
    ¬ OrientedPDCode.ReidemeisterEquiv
      rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror := by
  intro hAmph
  have h3 := amphicheiral_writhe_eq_of_isAdequate PDCode.isAdequate_rightHandedTrefoilPDCode hAmph
  rw [rightHandedTrefoilPDCode_writhe, allALoopCount_rightHandedTrefoilPDCode,
    allBLoopCount_rightHandedTrefoilPDCode] at h3; norm_num at h3

/-- Non-vacuity and mod-3 chirality witness on `rightHandedTrefoilPDCode` (`n = 3`). -/
private theorem rightHandedTrefoilPDCode_witness :
    rightHandedTrefoilPDCode.toPDCode.IsAdequate ∧
    rightHandedTrefoilPDCode.toPDCode.IsAlternating ∧
    rightHandedTrefoilPDCode.toPDCode.IsReduced ∧
    rightHandedTrefoilPDCode.toPDCode.kauffmanSpread = 4 * 3 ∧
    rightHandedTrefoilPDCode.toPDCode.allALoopCount = 2 ∧
    rightHandedTrefoilPDCode.toPDCode.allBLoopCount = 3 ∧
    rightHandedTrefoilPDCode.toPDCode.allALoopCount ≠
      rightHandedTrefoilPDCode.toPDCode.allBLoopCount ∧
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror :=
  ⟨PDCode.isAdequate_rightHandedTrefoilPDCode, PDCode.isAlternating_rightHandedTrefoilPDCode,
   PDCode.isReduced_rightHandedTrefoilPDCode, by simp, allALoopCount_rightHandedTrefoilPDCode,
   allBLoopCount_rightHandedTrefoilPDCode, by simp,
   not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror_modThree⟩

/-- Strict sharpness witness for reducedness in the span equality: `PDCode.kink` (`n = 1`) is
alternating and not reduced, and satisfies `kauffmanSpread = 0 < 4 * 1`. -/
private theorem kink_sharpness_witness :
    PDCode.kink.IsAlternating ∧ ¬ PDCode.kink.IsReduced ∧ PDCode.kink.kauffmanSpread = 0 ∧
    PDCode.kink.kauffmanSpread < 4 * 1 ∧ OrientedPDCode.positiveKink.toPDCode = PDCode.kink :=
  ⟨PDCode.isAlternating_kink, PDCode.not_isReduced_kink, PDCode.kauffmanSpread_kink,
   PDCode.kauffmanSpread_kink_lt_four, OrientedPDCode.toPDCode_positiveKink⟩

open Equiv.Perm

private theorem orbitCount_permCongr_swapForest {n : ℕ} {π : Perm (Fin n × Fin 4)}
    {fl : List ((Fin n × Fin 4) × (Fin n × Fin 4))} (hf : fl.IsSwapForest)
    (hloc : π = (fl.reverse.map (Function.uncurry Equiv.swap)).prod) :
    orbitCount ((PDCode.crossingSlotEquiv n).permCongr π) = 4 * n - fl.length := by
  have hct := hf.orbitCount_add_length
  have hcd : Nat.card (Fin n × Fin 4) = 4 * n := by simp [mul_comm]
  rw [orbitCount_permCongr, hloc]; omega

private abbrev hopfBraidWord : BraidWord 2 := [(0, 1), (0, 1)]

/-- Standard `2`-crossing oriented PD-code of the positive Hopf link via braid closure of
`σ₀² ∈ B₂`. -/
def hopfLinkClosure : OrientedPDCode 2 := BraidWord.closure (n := 2) [(0, 1), (0, 1)]

/-- Definitional unfolding of `hopfLinkClosure`. -/
theorem hopfLinkClosure_def :
    hopfLinkClosure = BraidWord.closure (n := 2) [(0, 1), (0, 1)] := (rfl)

private def hopfMatchMap : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun p ↦
  (p.1 + 1, if p.2 = 0 then 1 else if p.2 = 1 then 0 else if p.2 = 2 then 3 else 2)

private def hopfMatchPerm : Perm (Fin 2 × Fin 4) :=
  ⟨hopfMatchMap, hopfMatchMap, by decide, by decide⟩

private theorem edgePair_hopfLinkClosure_apply (c : Fin 2) (s : Fin 4) :
    hopfLinkClosure.edgePair.val (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (hopfMatchPerm (c, s)) := by
  have hcr : ∀ p : Fin 2, hopfBraidWord.crossingsAt p = [0, 1] := fun p ↦ by
    rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
    fin_cases p <;> simp [Fin.ext_iff]
  have hnext (q : Fin 2) : hopfBraidWord.nextCrossing q = Equiv.swap 0 1 := by
    rw [BraidWord.nextCrossing_def, hcr]; decide
  let M : PerfectMatching (Fin (4 * 2)) := PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
    (PerfectMatching.mk hopfMatchPerm (by decide) (by decide))
  have hep := hopfBraidWord.edgePair_closure_eq_of_outgoingSlot (M := M) fun j p hj ↦ by
    have hlhs := hopfBraidWord.edgePair_closure_outgoingSlot hj
    simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
    change (PDCode.crossingSlotEquiv 2) ((hopfBraidWord.nextCrossing p) j,
      hopfBraidWord.incomingSlot ((hopfBraidWord.nextCrossing p) j) p) =
      M.val ((PDCode.crossingSlotEquiv 2) (j, hopfBraidWord.outgoingSlot j p))
    rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk, hnext]
    rcases hopfBraidWord.mem_crossingsAt.mp hj with rfl | rfl
    · rw [hopfBraidWord.outgoingSlot_strand]; fin_cases j <;>
        exact congrArg (PDCode.crossingSlotEquiv 2)
          (Prod.ext (by decide) (hopfBraidWord.incomingSlot_strand _))
    · rw [hopfBraidWord.outgoingSlot_strandSucc]; fin_cases j <;>
        exact congrArg (PDCode.crossingSlotEquiv 2)
          (Prod.ext (by decide) (hopfBraidWord.incomingSlot_strandSucc _))
  change hopfBraidWord.closure.edgePair.val _ = _
  rw [hep, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]

/-- Concrete witness on the `2`-crossing positive Hopf link (`hopfLinkClosure`): alternating,
reduced, adequate, `kauffmanSpread = 8 = 4 * 2`, `writhe = 2`, `s_A = s_B = 2`, and chiral via
the amphicheiral writhe identity (`3 * 2 ≠ 2 - 2`). -/
private theorem hopfLinkClosure_witness :
    hopfLinkClosure.toPDCode.IsAlternating ∧ hopfLinkClosure.toPDCode.IsReduced ∧
    hopfLinkClosure.toPDCode.IsAdequate ∧ hopfLinkClosure.toPDCode.kauffmanSpread = 4 * 2 ∧
    hopfLinkClosure.writhe = 2 ∧ hopfLinkClosure.toPDCode.allALoopCount = 2 ∧
    hopfLinkClosure.toPDCode.allBLoopCount = 2 ∧
    ¬ OrientedPDCode.ReidemeisterEquiv hopfLinkClosure hopfLinkClosure.mirror := by
  have hcr (c : Fin 2) (s : Fin 4) :
      hopfLinkClosure.crossing c s = PDCode.crossingSlotEquiv 2 (c, s) :=
    hopfBraidWord.crossing_closure c s
  have hover (c : Fin 2) : hopfLinkClosure.overPair c = true := by
    rw [hopfLinkClosure_def, BraidWord.overPair_closure]; fin_cases c <;> decide
  have hAlt : hopfLinkClosure.toPDCode.IsAlternating := by
    rw [PDCode.isAlternating_iff]; intro h
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
    rw [edgePair_hopfLinkClosure_apply, ← hcr, ← hcr, PDCode.halfEdgeIsOver_crossing,
      PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def, PDCode.isOver_def, hover, hover]
    fin_cases c <;> fin_cases s <;> decide
  have hfacePerm : hopfLinkClosure.toPDCode.facePerm = (PDCode.crossingSlotEquiv 2).permCongr
      (hopfMatchPerm * prodCongrRight fun _ : Fin 2 ↦ finRotate 4) := by
    refine Equiv.ext fun h ↦ ?_; obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
    rw [PDCode.facePerm_apply, show hopfLinkClosure.toPDCode.crossingRotation
      (PDCode.crossingSlotEquiv 2 (c, s)) = PDCode.crossingSlotEquiv 2 (c, s + 1) from by
        simpa [hopfLinkClosure_def, BraidWord.halfEdge_closure, hcr] using
          hopfLinkClosure.toPDCode.crossingRotation_crossing c s,
      permCongr_apply, symm_apply_apply, Perm.mul_apply, prodCongrRight_apply, finRotate_apply]
    exact edgePair_hopfLinkClosure_apply c (s + 1)
  have hRed : hopfLinkClosure.toPDCode.IsReduced := by
    rw [PDCode.isReduced_iff]; intro c
    rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff, hcr, hcr,
      hcr, hcr, hfacePerm, sameCycle_permCongr, sameCycle_permCongr]; revert c; decide
  have hAdq : hopfLinkClosure.toPDCode.IsAdequate := hAlt.isAdequate_iff_isReduced.mpr hRed
  have hc0 : hopfLinkClosure.crossinglessComponentCount = 0 := by
    rw [hopfLinkClosure_def, BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ h; rw [BraidWord.crossingsAt_eq_nil_iff] at h
    have h0 := h 0; simp only [ne_eq, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc] at h0; fin_cases p <;> omega
  have hA : hopfLinkClosure.toPDCode.allALoopCount = 2 := by
    let fl : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
      [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))]
    have hloc : prodCongrRight (fun _ : Fin 2 ↦ PDCode.slotSmoothing true) * hopfMatchPerm =
        (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
      simp only [PDCode.slotSmoothing_true, fl]; decide
    have hst : hopfLinkClosure.toPDCode.statePerm (fun _ ↦ true) =
        (PDCode.crossingSlotEquiv 2).permCongr
          (fl.reverse.map (Function.uncurry Equiv.swap)).prod :=
      Equiv.ext fun h ↦ by
        obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
        rw [PDCode.statePerm_apply, edgePair_hopfLinkClosure_apply, permCongr_apply,
          symm_apply_apply, ← hloc, Perm.mul_apply, prodCongrRight_apply]
        have ht := hopfLinkClosure.toPDCode.smoothingTurn_crossing
          (hopfLinkClosure.toPDCode.smoothingChoice (fun _ ↦ true)) (hopfMatchPerm (c, s)).1
          (hopfMatchPerm (c, s)).2
        rw [hopfLinkClosure_def, BraidWord.halfEdge_closure, Perm.coe_one, id_eq] at ht
        rw [← hopfLinkClosure_def, hcr, PDCode.smoothingChoice_of_true _ rfl, hover] at ht
        exact ht
    rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hc0, hst,
      orbitCount_permCongr_swapForest (by simp [fl, Equiv.swap_apply_def]) rfl]; simp [fl]
  have hface : hopfLinkClosure.toPDCode.faceCount = 4 := by
    let fl : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
      [((0, 0), (1, 0)), ((0, 1), (1, 3)), ((0, 2), (1, 2)), ((0, 3), (1, 1))]
    rw [PDCode.faceCount_def, hfacePerm, orbitCount_permCongr_swapForest (fl := fl)
      (by simp [fl, Equiv.swap_apply_def]) (by simp only [fl, hopfMatchPerm]; decide)]; simp [fl]
  have hB : hopfLinkClosure.toPDCode.allBLoopCount = 2 := by
    have hsum := hAlt.allALoopCount_add_allBLoopCount; rw [hA, hface, hc0] at hsum; omega
  have hwr : hopfLinkClosure.writhe = 2 := by
    rw [OrientedPDCode.writhe_def, Fin.sum_univ_two]
    simp only [hopfLinkClosure_def, BraidWord.crossingSign_closure]; decide
  have hsp : hopfLinkClosure.toPDCode.kauffmanSpread = 4 * 2 := by
    rw [hAdq.kauffmanSpread_eq (hopfLinkClosure.toPDCode.componentCount_pos (by decide)), hA, hB]
  refine ⟨hAlt, hRed, hAdq, hsp, hwr, hA, hB, fun hAmph ↦ ?_⟩
  have h3 := amphicheiral_writhe_eq_of_isAdequate hAdq hAmph; rw [hwr, hA, hB] at h3; norm_num at h3

private abbrev fig8Word (ε₀ ε₁ ε₂ ε₃ : ℤˣ) : BraidWord 3 := [(0, ε₀), (1, ε₁), (0, ε₂), (1, ε₃)]

private abbrev fig8BraidWord : BraidWord 3 := fig8Word 1 (-1) 1 (-1)

private abbrev fig8MirWord : BraidWord 3 := fig8Word (-1) 1 (-1) 1

/-- Standard `4`-crossing oriented PD-code of the figure-eight knot via braid closure of
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B₃`. -/
def figureEightClosure : OrientedPDCode 4 :=
  BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- Definitional unfolding of `figureEightClosure`. -/
theorem figureEightClosure_def :
    figureEightClosure = BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] := (rfl)

private def fig8MatchMap : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (3, 2) | (0, 1) => (1, 3) | (0, 2) => (2, 3) | (0, 3) => (2, 2)
  | (1, 0) => (3, 1) | (1, 1) => (3, 0) | (1, 2) => (2, 0) | (1, 3) => (0, 1)
  | (2, 0) => (1, 2) | (2, 1) => (3, 3) | (2, 2) => (0, 3) | (2, 3) => (0, 2)
  | (3, 0) => (1, 1) | (3, 1) => (1, 0) | (3, 2) => (0, 0) | (3, 3) => (2, 1)

private def fig8MatchPerm : Perm (Fin 4 × Fin 4) :=
  ⟨fig8MatchMap, fig8MatchMap, by decide, by decide⟩

private theorem fig8_dec : (∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) ∧
    ([0, 2] : List (Fin 4)).SortedLT ∧ ([0, 1, 2, 3] : List (Fin 4)).SortedLT ∧
    ([1, 3] : List (Fin 4)).SortedLT ∧ ([0, 2] : List (Fin 4)).formPerm 0 = 2 ∧
    ([0, 1, 2, 3] : List (Fin 4)).formPerm 1 = 2 ∧ ([0, 2] : List (Fin 4)).formPerm 2 = 0 ∧
    ([0, 1, 2, 3] : List (Fin 4)).formPerm 3 = 0 ∧
    ([0, 1, 2, 3] : List (Fin 4)).formPerm 0 = 1 ∧ ([1, 3] : List (Fin 4)).formPerm 1 = 3 ∧
    ([0, 1, 2, 3] : List (Fin 4)).formPerm 2 = 3 ∧ ([1, 3] : List (Fin 4)).formPerm 3 = 1 := by
      decide

private theorem fig8_edgePair_eq (ε₀ ε₁ ε₂ ε₃ : ℤˣ) :
    (fig8Word ε₀ ε₁ ε₂ ε₃).closure.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk fig8MatchPerm (by decide) (by decide)) := by
  let w := fig8Word ε₀ ε₁ ε₂ ε₃
  have hcr0 : w.crossingsAt 0 = [0, 2] :=
    List.SortedLT.eq_of_mem_iff (w.sortedLT_crossingsAt 0) fig8_dec.2.1 fun k ↦ by
      rw [BraidWord.mem_crossingsAt]
      rcases fig8_dec.1 k with rfl | rfl | rfl | rfl <;> simp [w, fig8Word, Fin.ext_iff]
  have hcr1 : w.crossingsAt 1 = [0, 1, 2, 3] :=
    List.SortedLT.eq_of_mem_iff (w.sortedLT_crossingsAt 1) fig8_dec.2.2.1 fun k ↦ by
      rw [BraidWord.mem_crossingsAt]
      rcases fig8_dec.1 k with rfl | rfl | rfl | rfl <;> simp [w, fig8Word, Fin.ext_iff]
  have hcr2 : w.crossingsAt 2 = [1, 3] :=
    List.SortedLT.eq_of_mem_iff (w.sortedLT_crossingsAt 2) fig8_dec.2.2.2.1 fun k ↦ by
      rw [BraidWord.mem_crossingsAt]
      rcases fig8_dec.1 k with rfl | rfl | rfl | rfl <;> simp [w, fig8Word, Fin.ext_iff]
  have hn0 : w.nextCrossing 0 0 = 2 ∧ w.nextCrossing 0 2 = 0 := by
    rw [BraidWord.nextCrossing_def, hcr0]; exact ⟨fig8_dec.2.2.2.2.1, fig8_dec.2.2.2.2.2.2.1⟩
  have hn1 : w.nextCrossing 1 0 = 1 ∧ w.nextCrossing 1 1 = 2 ∧ w.nextCrossing 1 2 = 3 ∧
      w.nextCrossing 1 3 = 0 := by
    rw [BraidWord.nextCrossing_def, hcr1]
    exact ⟨fig8_dec.2.2.2.2.2.2.2.2.1, fig8_dec.2.2.2.2.2.1,
      fig8_dec.2.2.2.2.2.2.2.2.2.2.1, fig8_dec.2.2.2.2.2.2.2.1⟩
  have hn2 : w.nextCrossing 2 1 = 3 ∧ w.nextCrossing 2 3 = 1 := by
    rw [BraidWord.nextCrossing_def, hcr2]
    exact ⟨fig8_dec.2.2.2.2.2.2.2.2.2.1, fig8_dec.2.2.2.2.2.2.2.2.2.2.2⟩
  have hst0 (k : Fin 4) (h : w[k.1].1 = 0) : BraidGroup.strand w[k.1].1 = 0 := Fin.ext (by simp [h])
  have hst1 (k : Fin 4) (h : w[k.1].1 = 1) : BraidGroup.strand w[k.1].1 = 1 := Fin.ext (by simp [h])
  have hss0 (k : Fin 4) (h : w[k.1].1 = 0) : BraidGroup.strandSucc w[k.1].1 = 1 :=
    Fin.ext (by simp [h])
  have hss1 (k : Fin 4) (h : w[k.1].1 = 1) : BraidGroup.strandSucc w[k.1].1 = 2 :=
    Fin.ext (by simp [h])
  refine BraidWord.edgePair_closure_eq_of_outgoingSlot w fun (j : Fin 4) p hj ↦ ?_
  have hlhs := w.edgePair_closure_outgoingSlot (j := j) (p := p) hj
  simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (PDCode.crossingSlotEquiv 4)
      ((w.nextCrossing p) j, w.incomingSlot ((w.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 4) (PerfectMatching.mk fig8MatchPerm
      (by decide) (by decide))).val ((PDCode.crossingSlotEquiv 4) (j, w.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]
  rcases w.mem_crossingsAt.mp hj with rfl | rfl
  · rw [w.outgoingSlot_strand]; rcases fig8_dec.1 j with rfl | rfl | rfl | rfl
    · rw [hst0 0 rfl, hn0.1, ← hst0 2 rfl, w.incomingSlot_strand]; rfl
    · rw [hst1 1 rfl, hn1.2.1, ← hss0 2 rfl, w.incomingSlot_strandSucc]; rfl
    · rw [hst0 2 rfl, hn0.2, ← hst0 0 rfl, w.incomingSlot_strand]; rfl
    · rw [hst1 3 rfl, hn1.2.2.2, ← hss0 0 rfl, w.incomingSlot_strandSucc]; rfl
  · rw [w.outgoingSlot_strandSucc]; rcases fig8_dec.1 j with rfl | rfl | rfl | rfl
    · rw [hss0 0 rfl, hn1.1, ← hst1 1 rfl, w.incomingSlot_strand]; rfl
    · rw [hss1 1 rfl, hn2.1, ← hss1 3 rfl, w.incomingSlot_strandSucc]; rfl
    · rw [hss0 2 rfl, hn1.2.2.1, ← hst1 3 rfl, w.incomingSlot_strand]; rfl
    · rw [hss1 3 rfl, hn2.2, ← hss1 1 rfl, w.incomingSlot_strandSucc]; rfl

private theorem fig8_crossingless (ε₀ ε₁ ε₂ ε₃ : ℤˣ) :
    (fig8Word ε₀ ε₁ ε₂ ε₃).closure.crossinglessComponentCount = 0 := by
  rw [BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h; rw [BraidWord.crossingsAt_eq_nil_iff] at h
  have h0 := h ⟨0, by simp [fig8Word]⟩; have h1 := h ⟨1, by simp [fig8Word]⟩
  simp only [fig8Word, List.getElem_cons_zero, List.getElem_cons_succ, ne_eq, Fin.ext_iff,
    BraidGroup.val_strand, BraidGroup.val_strandSucc, Fin.val_zero, Fin.val_one] at h0 h1
  have := p.isLt; omega

private theorem edgePair_figureEightClosure_apply (c s : Fin 4) :
    figureEightClosure.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (fig8MatchPerm (c, s)) := by
  change fig8BraidWord.closure.edgePair.val _ = _
  rw [fig8_edgePair_eq 1 (-1) 1 (-1), PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
    PerfectMatching.val_mk]

private theorem fig8MirWord_closure_eq : fig8MirWord.closure = figureEightClosure.mirror := by
  have hcm := fig8_crossingless (-1) 1 (-1) 1
  have hcb := fig8_crossingless 1 (-1) 1 (-1)
  refine OrientedPDCode.ext (PDCode.ext ?_ ?_ ?_ ?_) ?_ ?_
  · rw [BraidWord.halfEdge_closure, OrientedPDCode.mirror_toPDCode, PDCode.mirror_halfEdge,
      figureEightClosure_def, BraidWord.halfEdge_closure]
  · rw [fig8_edgePair_eq (-1) 1 (-1) 1, OrientedPDCode.mirror_toPDCode, PDCode.mirror_edgePair,
      figureEightClosure_def, fig8_edgePair_eq 1 (-1) 1 (-1)]
  · rw [hcm, OrientedPDCode.mirror_toPDCode, PDCode.mirror_crossinglessComponentCount,
      figureEightClosure_def, hcb]
  · funext c; rw [BraidWord.overPair_closure, OrientedPDCode.mirror_toPDCode,
      PDCode.mirror_overPair, figureEightClosure_def, BraidWord.overPair_closure]
    fin_cases c <;> decide
  · funext h; obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    rw [OrientedPDCode.mirror_orientation, figureEightClosure_def]
    exact (fig8MirWord.orientation_closure c s).trans (fig8BraidWord.orientation_closure c s).symm
  · exact (Multiset.card_eq_zero.mp (by rw [OrientedPDCode.card_crossinglessComponents, hcm])).trans
      (Multiset.card_eq_zero.mp (by rw [OrientedPDCode.card_crossinglessComponents,
        figureEightClosure_def, OrientedPDCode.mirror_toPDCode,
        PDCode.mirror_crossinglessComponentCount, hcb])).symm

/-- The `4`-crossing figure-eight knot diagram `figureEightClosure` is oriented Reidemeister
equivalent to its mirror image `figureEightClosure.mirror`. -/
theorem reidemeisterEquiv_figureEightClosure_mirror :
    OrientedPDCode.ReidemeisterEquiv figureEightClosure figureEightClosure.mirror := by
  let s0 : BraidGroup 3 := BraidGroup.sigma 0; let s1 : BraidGroup 3 := BraidGroup.sigma 1
  let Δ : BraidGroup 3 := s0 * s1 * s0; let c : BraidGroup 3 := s1 * Δ
  have hb : s0 * s1 * s0 = s1 * s0 * s1 := BraidGroup.sigma_braid (Or.inl rfl)
  have h01 : Δ * s0 = s1 * Δ := by simpa [Δ, mul_assoc] using congrArg (· * s0) hb
  have h10 : Δ * s1 = s0 * Δ := by simpa [Δ, mul_assoc] using (congrArg (s0 * ·) hb).symm
  have h0inv : Δ * s0⁻¹ = s1⁻¹ * Δ := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h01, mul_inv_cancel_right]
  have hconj_base : c * (s0⁻¹ * s1) * c⁻¹ = s0 * s1⁻¹ := by
    dsimp [c]; rw [mul_assoc s1 Δ, ← mul_assoc Δ s0⁻¹, h0inv, mul_assoc s1⁻¹ Δ s1, h10]; group
  have hsq : c * (s0⁻¹ * (s1 * (s0⁻¹ * s1))) * c⁻¹ = s0 * (s1⁻¹ * (s0 * s1⁻¹)) := by
    rw [show c * (s0⁻¹ * (s1 * (s0⁻¹ * s1))) * c⁻¹ =
      (c * (s0⁻¹ * s1) * c⁻¹) * (c * (s0⁻¹ * s1) * c⁻¹) by group, hconj_base]; group
  have hconj : fig8BraidWord.toBraid = c * fig8MirWord.toBraid * c⁻¹ := by
    simp only [fig8BraidWord, fig8MirWord, fig8Word, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, mul_one]
    dsimp only [s0, s1] at hsq; exact hsq.symm
  have hm := (TauCeti.IsMarkovMove.conj (n := 2) fig8MirWord.toBraid c).reidemeisterEquiv_closure
    (w := fig8BraidWord) (w' := fig8MirWord) hconj rfl
  rw [← figureEightClosure_def, fig8MirWord_closure_eq] at hm; exact hm

/-- Concrete witness on the `4`-crossing figure-eight knot (`figureEightClosure`): alternating,
reduced, adequate, balanced (`s_A = s_B = 3`), amphicheiral, `writhe = 0` via
`amphicheiral_writhe_eq_zero_of_balanced_alternating`, and `kauffmanSpread = 16 = 4 * 4`. -/
private theorem figureEightClosure_witness :
    figureEightClosure.toPDCode.IsAdequate ∧ figureEightClosure.toPDCode.IsAlternating ∧
    figureEightClosure.toPDCode.IsReduced ∧ figureEightClosure.toPDCode.allALoopCount = 3 ∧
    figureEightClosure.toPDCode.allBLoopCount = 3 ∧ figureEightClosure.writhe = 0 ∧
    figureEightClosure.toPDCode.kauffmanSpread = 4 * 4 ∧
    OrientedPDCode.ReidemeisterEquiv figureEightClosure figureEightClosure.mirror := by
  have hcr (c s : Fin 4) : figureEightClosure.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) :=
    fig8BraidWord.crossing_closure c s
  have hover (c : Fin 4) : figureEightClosure.overPair c = decide (c.val % 2 = 0) := by
    rw [figureEightClosure_def, BraidWord.overPair_closure]; fin_cases c <;> decide
  have hAlt : figureEightClosure.toPDCode.IsAlternating := by
    rw [PDCode.isAlternating_iff]; intro h; obtain ⟨⟨c, s⟩, rfl⟩ :=
      (PDCode.crossingSlotEquiv 4).surjective h
    rw [edgePair_figureEightClosure_apply, ← hcr, ← hcr, PDCode.halfEdgeIsOver_crossing,
      PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def, PDCode.isOver_def, hover, hover]
    fin_cases c <;> fin_cases s <;> decide
  have hfacePerm : figureEightClosure.toPDCode.facePerm = (PDCode.crossingSlotEquiv 4).permCongr
      (fig8MatchPerm * prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
    refine Equiv.ext fun h ↦ ?_; obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    rw [PDCode.facePerm_apply, show figureEightClosure.toPDCode.crossingRotation
      (PDCode.crossingSlotEquiv 4 (c, s)) = PDCode.crossingSlotEquiv 4 (c, s + 1) from by
        simpa [figureEightClosure_def, BraidWord.halfEdge_closure, hcr] using
          figureEightClosure.toPDCode.crossingRotation_crossing c s,
      permCongr_apply, symm_apply_apply, Perm.mul_apply, prodCongrRight_apply, finRotate_apply]
    exact edgePair_figureEightClosure_apply c (s + 1)
  have hRed : figureEightClosure.toPDCode.IsReduced := by
    rw [PDCode.isReduced_iff]; intro c
    rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff, hcr, hcr,
      hcr, hcr, hfacePerm, sameCycle_permCongr, sameCycle_permCongr]; revert c; decide
  have hAdq : figureEightClosure.toPDCode.IsAdequate := hAlt.isAdequate_iff_isReduced.mpr hRed
  have hc0 : figureEightClosure.crossinglessComponentCount = 0 := fig8_crossingless 1 (-1) 1 (-1)
  have hA : figureEightClosure.toPDCode.allALoopCount = 3 := by
    let fl : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      [((3, 1), (1, 3)), ((0, 0), (3, 1)), ((1, 0), (3, 2)), ((0, 1), (1, 0)), ((0, 2), (2, 2)),
       ((0, 3), (2, 3)), ((3, 3), (2, 0)), ((1, 1), (3, 3)), ((2, 1), (3, 0)), ((1, 2), (2, 1))]
    have hloc : prodCongrRight (fun c : Fin 4 ↦ PDCode.slotSmoothing (decide (c.val % 2 = 0))) *
        fig8MatchPerm = (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
      refine Equiv.ext fun ⟨c, s⟩ ↦ ?_; fin_cases c <;> fin_cases s <;>
        simp [fl, fig8MatchPerm, fig8MatchMap, PDCode.slotSmoothing_true,
          PDCode.slotSmoothing_false, Equiv.swap_apply_def]
    have hst : figureEightClosure.toPDCode.statePerm (fun _ ↦ true) =
        (PDCode.crossingSlotEquiv 4).permCongr
          (fl.reverse.map (Function.uncurry Equiv.swap)).prod :=
      Equiv.ext fun h ↦ by
        obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
        rw [PDCode.statePerm_apply, edgePair_figureEightClosure_apply, permCongr_apply,
          symm_apply_apply, ← hloc, Perm.mul_apply, prodCongrRight_apply]
        have ht := figureEightClosure.toPDCode.smoothingTurn_crossing
          (figureEightClosure.toPDCode.smoothingChoice (fun _ ↦ true)) (fig8MatchPerm (c, s)).1
          (fig8MatchPerm (c, s)).2
        rw [figureEightClosure_def, BraidWord.halfEdge_closure, Perm.coe_one, id_eq] at ht
        rw [← figureEightClosure_def, hcr, PDCode.smoothingChoice_of_true _ rfl, hover] at ht
        exact ht
    rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hc0, hst,
      orbitCount_permCongr_swapForest (by simp [fl, Equiv.swap_apply_def]) rfl]; simp [fl]
  have hface : figureEightClosure.toPDCode.faceCount = 6 := by
    let fl : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      [((0, 0), (1, 3)), ((0, 0), (3, 1)), ((0, 1), (2, 3)), ((0, 1), (1, 2)), ((0, 2), (2, 2)),
       ((0, 3), (3, 2)), ((0, 3), (2, 1)), ((1, 0), (3, 0)), ((1, 1), (2, 0)), ((1, 1), (3, 3))]
    have hloc : fig8MatchPerm * prodCongrRight (fun _ : Fin 4 ↦ finRotate 4) =
        (fl.reverse.map (Function.uncurry Equiv.swap)).prod := by
      refine Equiv.ext fun ⟨c, s⟩ ↦ ?_; fin_cases c <;> fin_cases s <;>
        simp [fl, fig8MatchPerm, fig8MatchMap, finRotate_apply, Equiv.swap_apply_def]
    rw [PDCode.faceCount_def, hfacePerm,
      orbitCount_permCongr_swapForest (by simp [fl, Equiv.swap_apply_def]) hloc]; simp [fl]
  have hB : figureEightClosure.toPDCode.allBLoopCount = 3 := by
    have hsum := hAlt.allALoopCount_add_allBLoopCount; rw [hA, hface, hc0] at hsum; omega
  have hwr : figureEightClosure.writhe = 0 :=
    amphicheiral_writhe_eq_zero_of_balanced_alternating hAlt hRed (by rw [hA, hB])
      (reidemeisterEquiv_figureEightClosure_mirror.normalizedKauffmanBracket_eq _)
  have hsp : figureEightClosure.toPDCode.kauffmanSpread = 4 * 4 := by
    rw [hAdq.kauffmanSpread_eq (figureEightClosure.toPDCode.componentCount_pos (by decide)), hA, hB]
  exact ⟨hAdq, hAlt, hRed, hA, hB, hwr, hsp, reidemeisterEquiv_figureEightClosure_mirror⟩

end ConcreteWitnesses

end PaperLib.KnotTheory.AlternatingKauffmanAlex
