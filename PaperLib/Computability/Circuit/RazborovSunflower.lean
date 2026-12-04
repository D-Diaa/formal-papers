/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.Monotone
public import PaperLib.Computability.Circuit.MonotoneApprox
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Jukna's Symmetric Monotone Circuit Lower Bound and Partial Designs

This module formalizes Jukna's symmetric hitting-set tree version of Razborov's monotone circuit
approximation method on straight-line monotone circuits (`BooleanCircuit.Circuit` with
`C.IsMonotone`), and deduces a monotone circuit size lower bound for partial $(k, b, \lambda)$
designs. Rather than invoking the Erdős–Rado sunflower lemma directly, it achieves the Razborov
approximation framework via depth-bounded hitting-set trees:

1. **Depth-bounded hitting-set tree approximation**: a single symmetric branching tree approximates
   every AND and OR gate of a monotone circuit by width-bounded DNF/CNF pairs `(𝒜, ℬ)` satisfying
   `dnfEval 𝒜 ≤ cnfEval ℬ`, yielding `PaperLib.BooleanCircuit.monotone_circuit_dichotomy`.
2. **Jukna's Symmetric Criterion (`PaperLib.BooleanCircuit.jukna_symmetric_criterion`)**: combining
   `PaperLib.BooleanCircuit.monotone_circuit_dichotomy` with `bernoulliWeight` proves that every
   monotone circuit accepting all $k$-element sets in $\mathcal{M}$ ($|\mathcal{M}| \ge 2$,
   $M_r \ge 1$) and rejecting all hitting zero-sets has size at least
   $\min\{\tfrac{1}{2}(k / (2 r \ln |\mathcal{M}|))^a, (|\mathcal{M}| - a M_1) / (a^r M_r)\}$.
3. **Partial $(k, b, \lambda)$ designs**: `PaperLib.BooleanCircuit.IsPartialDesign` (with unfolding
   and closure lemmas), double-counting degree bound
   `PaperLib.BooleanCircuit.IsPartialDesign.degree_mul_choose_le`, and the monotone circuit lower
   bound `PaperLib.BooleanCircuit.partial_design_monotone_circuit_size_bound` (together with its
   `HasMonotoneCircuitSize` contrapositive
   `PaperLib.BooleanCircuit.not_hasMonotoneCircuitSize_of_partial_design`).

## Main definitions

- `PaperLib.BooleanCircuit.IsPartialDesign`: predicate characterizing partial $(k, b, \lambda)$
  designs over `Finset α`.

## Main results

- `PaperLib.BooleanCircuit.monotone_circuit_dichotomy`: general DNF/CNF approximation dichotomy on
  `Circuit.IsMonotone`.
- `PaperLib.BooleanCircuit.jukna_symmetric_criterion`: proof of Jukna's symmetric criterion for
  monotone straight-line circuits.
- `PaperLib.BooleanCircuit.isPartialDesign_iff`, `PaperLib.BooleanCircuit.IsPartialDesign.card_eq`,
  `PaperLib.BooleanCircuit.IsPartialDesign.card_filter_subset_le`,
  `PaperLib.BooleanCircuit.isPartialDesign_empty`,
  `PaperLib.BooleanCircuit.IsPartialDesign.mono_lam`,
  `PaperLib.BooleanCircuit.IsPartialDesign.subset`,
  `PaperLib.BooleanCircuit.isPartialDesign_singleton`: unfolding and basic API lemmas for
  `IsPartialDesign`.
- `PaperLib.BooleanCircuit.IsPartialDesign.degree_mul_choose_le`: double-counting degree bound for
  partial designs.
- `PaperLib.BooleanCircuit.partial_design_monotone_circuit_size_bound`,
  `PaperLib.BooleanCircuit.not_hasMonotoneCircuitSize_of_partial_design`: monotone circuit lower
  bound for partial designs and its `HasMonotoneCircuitSize` contrapositive.

## References

* S. Jukna, *Extremal Combinatorics: With Applications in Computer Science* (2011), 2nd ed.,
  Texts in Theoretical Computer Science. An EATCS Series, Springer, Chapter 9,
  ISBN 978-3-642-17363-9.
* A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean functions*, Doklady
  Akademii Nauk SSSR **281** (1985), 798–801.

## Tags

monotone circuit, circuit lower bound, hitting-set tree, Jukna symmetric criterion, partial design
-/

public section

open BooleanCircuit

namespace PaperLib.BooleanCircuit

/-! ### Hitting-Set Tree Approximation and Jukna's Symmetric Criterion -/

section HittingTreeAndJukna

variable {α : Type*}

private lemma exists_missed [DecidableEq α] {𝒢 : Finset (Finset α)} {R : Finset α}
    (h : ¬ ∀ B ∈ 𝒢, (R ∩ B).Nonempty) : ∃ B, B ∈ 𝒢 ∧ R ∩ B = ∅ := by
  push Not at h
  exact h

private noncomputable def firstMissed [DecidableEq α] (𝒢 : Finset (Finset α)) (R : Finset α)
    (h : ¬ ∀ B ∈ 𝒢, (R ∩ B).Nonempty) : Finset α :=
  Classical.choose (exists_missed h)

private lemma firstMissed_spec [DecidableEq α] {𝒢 : Finset (Finset α)} {R : Finset α}
    (h : ¬ ∀ B ∈ 𝒢, (R ∩ B).Nonempty) :
    firstMissed 𝒢 R h ∈ 𝒢 ∧ R ∩ firstMissed 𝒢 R h = ∅ :=
  Classical.choose_spec (exists_missed h)

/-- Depth-bounded hitting-set branching tree for a family `𝒢 : Finset (Finset α)`: starting from a
partial hitting set `R`, produces `(good, bad)` where `good` consists of hitting sets of `𝒢` of
size at most `R.card + d`, and `bad` consists of truncated leaves of exact size `R.card + d`. -/
private noncomputable def hittingTree [DecidableEq α] (𝒢 : Finset (Finset α)) :
    ℕ → Finset α → Finset (Finset α) × Finset (Finset α)
  | 0, R =>
    if ∀ B ∈ 𝒢, (R ∩ B).Nonempty then ({R}, ∅) else (∅, {R})
  | d + 1, R =>
    if h : ∀ B ∈ 𝒢, (R ∩ B).Nonempty then ({R}, ∅)
    else
      let B₀ : Finset α := firstMissed 𝒢 R h
      (B₀.biUnion (fun x ↦ (hittingTree 𝒢 d (insert x R)).1),
        B₀.biUnion (fun x ↦ (hittingTree 𝒢 d (insert x R)).2))

private lemma hittingTree_good_hits [DecidableEq α] (𝒢 : Finset (Finset α)) :
    ∀ (d : ℕ) (R S : Finset α), S ∈ (hittingTree 𝒢 d R).1 → ∀ B ∈ 𝒢, (S ∩ B).Nonempty := by
  intro d
  induction d with
  | zero =>
    intro R S hS
    simp only [hittingTree] at hS
    split_ifs at hS with h
    · rw [Finset.mem_singleton.mp hS]; exact h
    · simp at hS
  | succ d ih =>
    intro R S hS
    simp only [hittingTree] at hS
    split_ifs at hS with h
    · rw [Finset.mem_singleton.mp hS]; exact h
    · obtain ⟨x, _, hSx⟩ := Finset.mem_biUnion.mp hS
      exact ih (insert x R) S hSx

private lemma hittingTree_good_card_le [DecidableEq α] (𝒢 : Finset (Finset α)) :
    ∀ (d : ℕ) (R S : Finset α), S ∈ (hittingTree 𝒢 d R).1 → S.card ≤ R.card + d := by
  intro d
  induction d with
  | zero =>
    intro R S hS
    simp only [hittingTree] at hS
    split_ifs at hS with h
    · rw [Finset.mem_singleton.mp hS]; omega
    · simp at hS
  | succ d ih =>
    intro R S hS
    simp only [hittingTree] at hS
    split_ifs at hS with h
    · rw [Finset.mem_singleton.mp hS]; omega
    · obtain ⟨x, _, hSx⟩ := Finset.mem_biUnion.mp hS
      have h1 := ih (insert x R) S hSx
      have h2 : (insert x R).card ≤ R.card + 1 := Finset.card_insert_le x R
      omega

private lemma hittingTree_bad_card_eq [DecidableEq α] (𝒢 : Finset (Finset α)) :
    ∀ (d : ℕ) (R T : Finset α), T ∈ (hittingTree 𝒢 d R).2 → T.card = R.card + d := by
  intro d
  induction d with
  | zero =>
    intro R T hT
    simp only [hittingTree] at hT
    split_ifs at hT with h
    · simp at hT
    · rw [Finset.mem_singleton.mp hT]; omega
  | succ d ih =>
    intro R T hT
    simp only [hittingTree] at hT
    split_ifs at hT with h
    · simp at hT
    · obtain ⟨x, hxB₀, hTx⟩ := Finset.mem_biUnion.mp hT
      have hB₀ := firstMissed_spec h
      have hxnotR : x ∉ R := fun hxR ↦ by
        have hne : (R ∩ firstMissed 𝒢 R h).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxR, hxB₀⟩⟩
        rw [hB₀.2] at hne
        exact Finset.not_nonempty_empty hne
      have h1 := ih (insert x R) T hTx
      rw [Finset.card_insert_of_notMem hxnotR] at h1
      omega

private lemma hittingTree_bad_count_le [DecidableEq α] {𝒢 : Finset (Finset α)} {b : ℕ}
    (hb : ∀ B ∈ 𝒢, B.card ≤ b) :
    ∀ (d : ℕ) (R : Finset α), (hittingTree 𝒢 d R).2.card ≤ b ^ d := by
  intro d
  induction d with
  | zero =>
    intro R
    simp only [hittingTree, pow_zero]
    split_ifs <;> simp
  | succ d ih =>
    intro R
    simp only [hittingTree]
    split_ifs with h
    · simp
    · have hB₀ := firstMissed_spec h
      calc ((firstMissed 𝒢 R h).biUnion (fun x ↦ (hittingTree 𝒢 d (insert x R)).2)).card
        _ ≤ ∑ x ∈ firstMissed 𝒢 R h, (hittingTree 𝒢 d (insert x R)).2.card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ firstMissed 𝒢 R h, b ^ d := Finset.sum_le_sum fun x _ ↦ ih (insert x R)
        _ = (firstMissed 𝒢 R h).card * b ^ d := by simp
        _ ≤ b * b ^ d := Nat.mul_le_mul_right _ (hb _ hB₀.1)
        _ = b ^ (d + 1) := by rw [pow_succ']

private lemma hittingTree_cover [DecidableEq α] (𝒢 : Finset (Finset α)) :
    ∀ (d : ℕ) (R X : Finset α), R ⊆ X → (∀ B ∈ 𝒢, (X ∩ B).Nonempty) →
      (∃ S ∈ (hittingTree 𝒢 d R).1, S ⊆ X) ∨ (∃ T ∈ (hittingTree 𝒢 d R).2, T ⊆ X) := by
  intro d
  induction d with
  | zero =>
    intro R X hRX _
    simp only [hittingTree]
    split_ifs with h
    · exact Or.inl ⟨R, Finset.mem_singleton_self R, hRX⟩
    · exact Or.inr ⟨R, Finset.mem_singleton_self R, hRX⟩
  | succ d ih =>
    intro R X hRX hXhit
    simp only [hittingTree]
    split_ifs with h
    · exact Or.inl ⟨R, Finset.mem_singleton_self R, hRX⟩
    · have hB₀ := firstMissed_spec h
      obtain ⟨x, hx⟩ := hXhit _ hB₀.1
      rcases Finset.mem_inter.mp hx with ⟨hxX, hxB₀⟩
      rcases ih (insert x R) X (Finset.insert_subset_iff.mpr ⟨hxX, hRX⟩) hXhit with
        ⟨S, hS, hSX⟩ | ⟨T, hT, hTX⟩
      · exact Or.inl ⟨S, Finset.mem_biUnion.mpr ⟨x, hxB₀, hS⟩, hSX⟩
      · exact Or.inr ⟨T, Finset.mem_biUnion.mpr ⟨x, hxB₀, hT⟩, hTX⟩

/-- Helper assigning approximating `(𝒜, ℬ)` pairs to stage wires given prior gate pairs. -/
private noncomputable def approxWireVal {k : ℕ}
    (prev : Fin k → Finset (Finset α) × Finset (Finset α)) :
    Wire α k → Finset (Finset α) × Finset (Finset α)
  | .const false => (∅, {∅})
  | .const true => ({∅}, ∅)
  | .input i => ({{i}}, {{i}})
  | .gate j => prev j

/-- Recursive DNF/CNF approximator `(𝒜_k, ℬ_k)` at gate `k` of a monotone circuit `C`. -/
private noncomputable def approxGatePair [DecidableEq α] (C : Circuit α) (r a : ℕ)
    (k : Fin C.size) : Finset (Finset α) × Finset (Finset α) :=
  let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
    fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  match C.gates k with
  | .compl _ => (∅, {∅})
  | .inf w₁ w₂ =>
    let ℬ := (approxWireVal prev w₁).2 ∪ (approxWireVal prev w₂).2
    ((hittingTree ℬ r ∅).1, ℬ)
  | .sup w₁ w₂ =>
    let 𝒜 := (approxWireVal prev w₁).1 ∪ (approxWireVal prev w₂).1
    (𝒜, (hittingTree 𝒜 a ∅).1)
termination_by k.val

private lemma approxGatePair_eq [DecidableEq α] (C : Circuit α) (r a : ℕ) (k : Fin C.size) :
    approxGatePair C r a k =
      let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
        fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      match C.gates k with
      | .compl _ => (∅, {∅})
      | .inf w₁ w₂ =>
        let ℬ := (approxWireVal prev w₁).2 ∪ (approxWireVal prev w₂).2
        ((hittingTree ℬ r ∅).1, ℬ)
      | .sup w₁ w₂ =>
        let 𝒜 := (approxWireVal prev w₁).1 ∪ (approxWireVal prev w₂).1
        (𝒜, (hittingTree 𝒜 a ∅).1) := by
  rw [approxGatePair]

/-- Truncated bad leaves (new 1-error witnesses of size `r`) produced at an AND gate `k`. -/
private noncomputable def andGateBad [DecidableEq α] (C : Circuit α) (r a : ℕ)
    (k : Fin C.size) : Finset (Finset α) :=
  let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
    fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  match C.gates k with
  | .inf w₁ w₂ => (hittingTree ((approxWireVal prev w₁).2 ∪ (approxWireVal prev w₂).2) r ∅).2
  | _ => ∅

/-- Truncated bad leaves (new 0-error witnesses of size `a`) produced at an OR gate `k`. -/
private noncomputable def orGateBad [DecidableEq α] (C : Circuit α) (r a : ℕ)
    (k : Fin C.size) : Finset (Finset α) :=
  let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
    fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  match C.gates k with
  | .sup w₁ w₂ => (hittingTree ((approxWireVal prev w₁).1 ∪ (approxWireVal prev w₂).1) a ∅).2
  | _ => ∅

private lemma approxWireVal_inv [DecidableEq α] {r a k : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    {prev : Fin k → Finset (Finset α) × Finset (Finset α)}
    (hprev : ∀ j, (∀ A ∈ (prev j).1, A.card ≤ r) ∧ (∀ B ∈ (prev j).2, B.card ≤ a) ∧
      (∀ A ∈ (prev j).1, ∀ B ∈ (prev j).2, (A ∩ B).Nonempty)) (w : Wire α k) :
    (∀ A ∈ (approxWireVal prev w).1, A.card ≤ r) ∧
    (∀ B ∈ (approxWireVal prev w).2, B.card ≤ a) ∧
    (∀ A ∈ (approxWireVal prev w).1, ∀ B ∈ (approxWireVal prev w).2, (A ∩ B).Nonempty) := by
  cases w with
  | const b =>
    cases b with
    | false =>
      refine ⟨fun _ h ↦ by simp [approxWireVal] at h, fun B hB ↦ ?_,
        fun _ h ↦ by simp [approxWireVal] at h⟩
      simp only [approxWireVal, Finset.mem_singleton] at hB
      subst hB; simp
    | true =>
      refine ⟨fun A hA ↦ ?_, fun _ h ↦ by simp [approxWireVal] at h,
        fun _ _ _ h ↦ by simp [approxWireVal] at h⟩
      simp only [approxWireVal, Finset.mem_singleton] at hA
      subst hA; simp
  | input i =>
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_, fun A hA B hB ↦ ?_⟩
    · simp only [approxWireVal, Finset.mem_singleton] at hA; subst hA; simpa using hr
    · simp only [approxWireVal, Finset.mem_singleton] at hB; subst hB; simpa using ha
    · simp only [approxWireVal, Finset.mem_singleton] at hA hB; subst hA; subst hB; simp
  | gate j => exact hprev j

private lemma approxGatePair_inv [DecidableEq α] (C : Circuit α) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (k : Fin C.size) :
    (∀ A ∈ (approxGatePair C r a k).1, A.card ≤ r) ∧
    (∀ B ∈ (approxGatePair C r a k).2, B.card ≤ a) ∧
    (∀ A ∈ (approxGatePair C r a k).1, ∀ B ∈ (approxGatePair C r a k).2, (A ∩ B).Nonempty) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    have hprev : ∀ j : Fin k.val,
        (∀ A ∈ (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).1, A.card ≤ r) ∧
        (∀ B ∈ (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).2, B.card ≤ a) ∧
        (∀ A ∈ (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).1,
          ∀ B ∈ (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).2, (A ∩ B).Nonempty) :=
      fun j ↦ ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl
    rw [approxGatePair_eq]
    cases C.gates k with
    | compl w =>
      refine ⟨fun _ h ↦ by simp at h, fun B hB ↦ ?_, fun _ h ↦ by simp at h⟩
      simp only [Finset.mem_singleton] at hB; subst hB; simp
    | inf w₁ w₂ =>
      have hw₁ := approxWireVal_inv hr ha hprev w₁
      have hw₂ := approxWireVal_inv hr ha hprev w₂
      refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_, fun A hA B hB ↦ ?_⟩
      · simpa only [Finset.card_empty, zero_add] using hittingTree_good_card_le _ r ∅ A hA
      · rcases Finset.mem_union.mp hB with h | h
        · exact hw₁.2.1 B h
        · exact hw₂.2.1 B h
      · exact hittingTree_good_hits _ r ∅ A hA B hB
    | sup w₁ w₂ =>
      have hw₁ := approxWireVal_inv hr ha hprev w₁
      have hw₂ := approxWireVal_inv hr ha hprev w₂
      refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_, fun A hA B hB ↦ ?_⟩
      · rcases Finset.mem_union.mp hA with h | h
        · exact hw₁.1 A h
        · exact hw₂.1 A h
      · simpa only [Finset.card_empty, zero_add] using hittingTree_good_card_le _ a ∅ B hB
      · rw [Finset.inter_comm]
        exact hittingTree_good_hits _ a ∅ B hB A hA

private lemma andGateBad_spec [DecidableEq α] (C : Circuit α) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (k : Fin C.size) :
    (∀ T ∈ andGateBad C r a k, T.card = r) ∧ (andGateBad C r a k).card ≤ a ^ r := by
  dsimp only [andGateBad]
  cases C.gates k with
  | compl _ | sup _ _ => exact ⟨fun _ h ↦ by simp at h, by simp⟩
  | inf w₁ w₂ =>
    let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
      fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hprev := fun j : Fin k.val ↦
      approxGatePair_inv C hr ha ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hw₁ := approxWireVal_inv hr ha hprev w₁
    have hw₂ := approxWireVal_inv hr ha hprev w₂
    have hB : ∀ B ∈ (approxWireVal prev w₁).2 ∪ (approxWireVal prev w₂).2, B.card ≤ a := by
      intro B hB
      rcases Finset.mem_union.mp hB with h | h
      · exact hw₁.2.1 B h
      · exact hw₂.2.1 B h
    refine ⟨fun T hT ↦ ?_, hittingTree_bad_count_le hB r ∅⟩
    simpa only [Finset.card_empty, zero_add] using hittingTree_bad_card_eq _ r ∅ T hT

private lemma orGateBad_spec [DecidableEq α] (C : Circuit α) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (k : Fin C.size) :
    (∀ T ∈ orGateBad C r a k, T.card = a) ∧ (orGateBad C r a k).card ≤ r ^ a := by
  dsimp only [orGateBad]
  cases C.gates k with
  | compl _ | inf _ _ => exact ⟨fun _ h ↦ by simp at h, by simp⟩
  | sup w₁ w₂ =>
    let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
      fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hprev := fun j : Fin k.val ↦
      approxGatePair_inv C hr ha ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hw₁ := approxWireVal_inv hr ha hprev w₁
    have hw₂ := approxWireVal_inv hr ha hprev w₂
    have hA : ∀ A ∈ (approxWireVal prev w₁).1 ∪ (approxWireVal prev w₂).1, A.card ≤ r := by
      intro A hA
      rcases Finset.mem_union.mp hA with h | h
      · exact hw₁.1 A h
      · exact hw₂.1 A h
    refine ⟨fun T hT ↦ ?_, hittingTree_bad_count_le hA a ∅⟩
    simpa only [Finset.card_empty, zero_add] using hittingTree_bad_card_eq _ a ∅ T hT

private lemma approxWireVal_pos_ok [DecidableEq α] {k : ℕ} {X : Finset α}
    {prev : Fin k → Finset (Finset α) × Finset (Finset α)} {vals : Fin k → Bool}
    (hprev : ∀ j, vals j = true → dnfEval (prev j).1 (indicator X) = true) (w : Wire α k) :
    w.evalVal (indicator X) vals = true →
      dnfEval (approxWireVal prev w).1 (indicator X) = true := by
  cases w with
  | const b => cases b <;> simp [approxWireVal]
  | input i => simp [approxWireVal]
  | gate j => exact hprev j

private lemma approxWireVal_neg_ok [DecidableEq α] {k : ℕ} {E : Finset α}
    {prev : Fin k → Finset (Finset α) × Finset (Finset α)} {vals : Fin k → Bool}
    (hprev : ∀ j, vals j = false → cnfEval (prev j).2 (complIndicator E) = false) (w : Wire α k) :
    w.evalVal (complIndicator E) vals = false →
      cnfEval (approxWireVal prev w).2 (complIndicator E) = false := by
  cases w with
  | const b => cases b <;> simp [approxWireVal]
  | input i => simp [approxWireVal]
  | gate j => exact hprev j

/-- Positive error tracing: if `X` avoids every truncated AND-gate bad leaf, then every true gate
evaluates to `true` under its DNF approximator. -/
private lemma approxGatePair_pos_ok [DecidableEq α] {C : Circuit α} (hC : C.IsMonotone)
    {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) {X : Finset α}
    (hno : ∀ k : Fin C.size, ∀ T ∈ andGateBad C r a k, ¬ T ⊆ X) (k : Fin C.size) :
    C.gateVal (indicator X) k = true →
      dnfEval (approxGatePair C r a k).1 (indicator X) = true := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    intro htrue
    rw [Circuit.gateVal_eq] at htrue
    rw [approxGatePair_eq]
    have hprev_ok : ∀ j : Fin k.val,
        C.gateVal (indicator X) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = true →
          dnfEval (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).1
            (indicator X) = true :=
      fun j ↦ ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl
    have hprev_inv := fun j : Fin k.val ↦
      approxGatePair_inv C hr ha ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    cases hg : C.gates k with
    | compl w =>
      have := hC k; rw [hg] at this; exact absurd this (Gate.isMonotone_compl w)
    | sup w₁ w₂ =>
      have hmax : ∀ b₁ b₂ : Bool, max b₁ b₂ = (b₁ || b₂) := by decide
      rw [hg, Gate.evalVal_sup, hmax, Bool.or_eq_true] at htrue
      simp only [dnfEval_union, Bool.or_eq_true]
      rcases htrue with h1 | h2
      · exact Or.inl (approxWireVal_pos_ok hprev_ok w₁ h1)
      · exact Or.inr (approxWireVal_pos_ok hprev_ok w₂ h2)
    | inf w₁ w₂ =>
      let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
        fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have hmin : ∀ b₁ b₂ : Bool, min b₁ b₂ = (b₁ && b₂) := by decide
      rw [hg, Gate.evalVal_inf, hmin, Bool.and_eq_true] at htrue
      have hd1 := approxWireVal_pos_ok hprev_ok w₁ htrue.1
      have hd2 := approxWireVal_pos_ok hprev_ok w₂ htrue.2
      have hc1 : cnfEval (approxWireVal prev w₁).2 (indicator X) = true :=
        eq_top_iff.mpr (hd1.symm.le.trans
          (dnfEval_le_cnfEval_of_inter_nonempty (approxWireVal_inv hr ha hprev_inv w₁).2.2 _))
      have hc2 : cnfEval (approxWireVal prev w₂).2 (indicator X) = true :=
        eq_top_iff.mpr (hd2.symm.le.trans
          (dnfEval_le_cnfEval_of_inter_nonempty (approxWireVal_inv hr ha hprev_inv w₂).2.2 _))
      have hhit : ∀ B ∈ (approxWireVal prev w₁).2 ∪ (approxWireVal prev w₂).2,
          (X ∩ B).Nonempty := by
        rw [← cnfEval_indicator_eq_true_iff, cnfEval_union, hc1, hc2]; rfl
      rcases hittingTree_cover _ r ∅ X (Finset.empty_subset X) hhit with
        ⟨S, hS, hSX⟩ | ⟨T, hT, hTX⟩
      · exact dnfEval_indicator_eq_true_iff.mpr ⟨S, hS, hSX⟩
      · have hTbad : T ∈ andGateBad C r a k := by dsimp only [andGateBad]; rw [hg]; exact hT
        exact absurd hTX (hno k T hTbad)

/-- Negative error tracing: if zero-set `E` avoids every truncated OR-gate bad leaf, then every
false gate evaluates to `false` under its CNF approximator. -/
private lemma approxGatePair_neg_ok [DecidableEq α] {C : Circuit α} (hC : C.IsMonotone)
    {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) {E : Finset α}
    (hno : ∀ k : Fin C.size, ∀ T ∈ orGateBad C r a k, ¬ T ⊆ E) (k : Fin C.size) :
    C.gateVal (complIndicator E) k = false →
      cnfEval (approxGatePair C r a k).2 (complIndicator E) = false := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    intro hfalse
    rw [Circuit.gateVal_eq] at hfalse
    rw [approxGatePair_eq]
    have hprev_ok : ∀ j : Fin k.val,
        C.gateVal (complIndicator E) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = false →
          cnfEval (approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).2
            (complIndicator E) = false :=
      fun j ↦ ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl
    have hprev_inv := fun j : Fin k.val ↦
      approxGatePair_inv C hr ha ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    cases hg : C.gates k with
    | compl w =>
      have := hC k; rw [hg] at this; exact absurd this (Gate.isMonotone_compl w)
    | inf w₁ w₂ =>
      have hmin : ∀ b₁ b₂ : Bool, min b₁ b₂ = (b₁ && b₂) := by decide
      rw [hg, Gate.evalVal_inf, hmin, Bool.and_eq_false_iff] at hfalse
      simp only [cnfEval_union, Bool.and_eq_false_iff]
      rcases hfalse with h1 | h2
      · exact Or.inl (approxWireVal_neg_ok hprev_ok w₁ h1)
      · exact Or.inr (approxWireVal_neg_ok hprev_ok w₂ h2)
    | sup w₁ w₂ =>
      let prev : Fin k.val → Finset (Finset α) × Finset (Finset α) :=
        fun j ↦ approxGatePair C r a ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have hmax : ∀ b₁ b₂ : Bool, max b₁ b₂ = (b₁ || b₂) := by decide
      rw [hg, Gate.evalVal_sup, hmax, Bool.or_eq_false_iff] at hfalse
      have hc1 := approxWireVal_neg_ok hprev_ok w₁ hfalse.1
      have hc2 := approxWireVal_neg_ok hprev_ok w₂ hfalse.2
      have hd1 : dnfEval (approxWireVal prev w₁).1 (complIndicator E) = false :=
        eq_bot_iff.mpr ((dnfEval_le_cnfEval_of_inter_nonempty
          (approxWireVal_inv hr ha hprev_inv w₁).2.2 _).trans hc1.le)
      have hd2 : dnfEval (approxWireVal prev w₂).1 (complIndicator E) = false :=
        eq_bot_iff.mpr ((dnfEval_le_cnfEval_of_inter_nonempty
          (approxWireVal_inv hr ha hprev_inv w₂).2.2 _).trans hc2.le)
      have hhit : ∀ A ∈ (approxWireVal prev w₁).1 ∪ (approxWireVal prev w₂).1,
          (E ∩ A).Nonempty := by
        rw [← dnfEval_complIndicator_eq_false_iff, dnfEval_union, hd1, hd2]; rfl
      rcases hittingTree_cover _ a ∅ E (Finset.empty_subset E) hhit with
        ⟨S, hS, hSE⟩ | ⟨T, hT, hTE⟩
      · exact cnfEval_complIndicator_eq_false_iff.mpr ⟨S, hS, hSE⟩
      · have hTbad : T ∈ orGateBad C r a k := by dsimp only [orGateBad]; rw [hg]; exact hT
        exact absurd hTE (hno k T hTbad)

/-- **Symmetric Monotone Circuit Dichotomy**: for any monotone circuit `C`, positive family `ℳ`
with single-element degree bound `M₁` and `r`-subset degree bound `Mᵣ`, and nonnegative weight
function `w : Finset α → ℝ` supported on negative zero-sets with `a`-subset weight bound `Wₐ`,
either `ℳ.card ≤ a * M₁ + C.size * a ^ r * Mᵣ` or `∑ E, w E ≤ C.size * r ^ a * Wₐ`. -/
theorem monotone_circuit_dichotomy [Fintype α] [DecidableEq α]
    {C : Circuit α} (hC : C.IsMonotone)
    {r a M₁ Mᵣ : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    {ℳ : Finset (Finset α)}
    (hpos : ∀ X ∈ ℳ, C.eval (indicator X) = true)
    (hM₁ : ∀ i : α, (ℳ.filter (fun X ↦ i ∈ X)).card ≤ M₁)
    (hMᵣ : ∀ T : Finset α, T.card = r → (ℳ.filter (fun X ↦ T ⊆ X)).card ≤ Mᵣ)
    {w : Finset α → ℝ} {Wₐ : ℝ}
    (hw_nonneg : ∀ E, 0 ≤ w E) (hWₐ_nonneg : 0 ≤ Wₐ)
    (hneg : ∀ E : Finset α, w E ≠ 0 → C.eval (complIndicator E) = false)
    (hWₐ : ∀ T : Finset α, T.card = a →
      ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), w E ≤ Wₐ) :
    ℳ.card ≤ a * M₁ + C.size * a ^ r * Mᵣ ∨
      ∑ E : Finset α, w E ≤ (C.size : ℝ) * (r : ℝ) ^ a * Wₐ := by
  -- Step 1: Extract the output approximator pair and its cross-intersection invariant.
  let outPair := approxWireVal (approxGatePair C r a) C.output
  have hout_inv := approxWireVal_inv hr ha (fun j ↦ approxGatePair_inv C hr ha j) C.output
  by_cases hB : outPair.2.Nonempty
  · -- Step 2: When outPair.2 is nonempty, cover ℳ by a witness clause and AND-gate bad leaves.
    left
    obtain ⟨B₀, hB₀⟩ := hB
    have hcover : ℳ ⊆ (B₀.biUnion (fun i ↦ ℳ.filter (fun X ↦ i ∈ X))) ∪
        (Finset.univ : Finset (Fin C.size)).biUnion (fun k ↦
          (andGateBad C r a k).biUnion (fun T ↦ ℳ.filter (fun X ↦ T ⊆ X))) := by
      intro X hX
      by_cases hbad : ∃ k : Fin C.size, ∃ T ∈ andGateBad C r a k, T ⊆ X
      · rcases hbad with ⟨k, T, hT, hTX⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨hX, hTX⟩⟩⟩)
      · push Not at hbad
        have htrue : C.eval (indicator X) = true := hpos X hX
        rw [Circuit.eval_def, Circuit.wireVal_def] at htrue
        have hd : dnfEval outPair.1 (indicator X) = true :=
          approxWireVal_pos_ok (fun j ↦ approxGatePair_pos_ok hC hr ha hbad j) C.output htrue
        have hc : cnfEval outPair.2 (indicator X) = true :=
          eq_top_iff.mpr (hd.symm.le.trans
            (dnfEval_le_cnfEval_of_inter_nonempty hout_inv.2.2 _))
        obtain ⟨i, hi⟩ := (cnfEval_indicator_eq_true_iff.mp hc) B₀ hB₀
        rcases Finset.mem_inter.mp hi with ⟨hiX, hiB₀⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, hiB₀, Finset.mem_filter.mpr ⟨hX, hiX⟩⟩)
    have h1 : (B₀.biUnion (fun i ↦ ℳ.filter (fun X ↦ i ∈ X))).card ≤ a * M₁ := by
      calc (B₀.biUnion (fun i ↦ ℳ.filter (fun X ↦ i ∈ X))).card
        _ ≤ ∑ i ∈ B₀, (ℳ.filter (fun X ↦ i ∈ X)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ B₀, M₁ := Finset.sum_le_sum fun i _ ↦ hM₁ i
        _ = B₀.card * M₁ := by simp
        _ ≤ a * M₁ := Nat.mul_le_mul_right M₁ (hout_inv.2.1 B₀ hB₀)
    have h2 : ((Finset.univ : Finset (Fin C.size)).biUnion (fun k ↦
          (andGateBad C r a k).biUnion (fun T ↦ ℳ.filter (fun X ↦ T ⊆ X)))).card ≤
        C.size * a ^ r * Mᵣ := by
      calc _
        _ ≤ ∑ k : Fin C.size,
              ((andGateBad C r a k).biUnion (fun T ↦ ℳ.filter (fun X ↦ T ⊆ X))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ k : Fin C.size,
              ∑ T ∈ andGateBad C r a k, (ℳ.filter (fun X ↦ T ⊆ X)).card :=
          Finset.sum_le_sum fun k _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ k : Fin C.size, ∑ _T ∈ andGateBad C r a k, Mᵣ :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun T hT ↦
            hMᵣ T ((andGateBad_spec C hr ha k).1 T hT)
        _ = ∑ k : Fin C.size, (andGateBad C r a k).card * Mᵣ := by simp
        _ ≤ ∑ _k : Fin C.size, a ^ r * Mᵣ :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right Mᵣ (andGateBad_spec C hr ha k).2
        _ = C.size * (a ^ r * Mᵣ) := by simp
        _ = C.size * a ^ r * Mᵣ := by ring
    exact (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
  · -- Step 3: When outPair.2 is empty, cover negative zero-sets by OR-gate bad leaves.
    right
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hE_cover : ∀ E : Finset α, w E ≠ 0 →
        ∃ k : Fin C.size, ∃ T ∈ orGateBad C r a k, T ⊆ E := by
      intro E hwE
      by_contra hno
      push Not at hno
      have hfalse : C.eval (complIndicator E) = false := hneg E hwE
      rw [Circuit.eval_def, Circuit.wireVal_def] at hfalse
      have hc : cnfEval outPair.2 (complIndicator E) = false :=
        approxWireVal_neg_ok (fun j ↦ approxGatePair_neg_ok hC hr ha hno j) C.output hfalse
      rw [hB, cnfEval_empty] at hc
      exact Bool.false_ne_true hc.symm
    have hpt : ∀ E : Finset α, w E ≤ ∑ k : Fin C.size, ∑ T ∈ orGateBad C r a k,
        if T ⊆ E then w E else 0 := by
      intro E
      have hterm_nonneg : ∀ T : Finset α, 0 ≤ if T ⊆ E then w E else 0 := fun T ↦ by
        split_ifs
        · exact hw_nonneg E
        · exact le_rfl
      by_cases hwE : w E = 0
      · rw [hwE]
        simp
      · obtain ⟨k₀, T₀, hT₀, hT₀E⟩ := hE_cover E hwE
        have hinner : w E ≤ ∑ T ∈ orGateBad C r a k₀, if T ⊆ E then w E else 0 := by
          have hle := Finset.single_le_sum (f := fun T ↦ if T ⊆ E then w E else 0)
            (fun T _ ↦ hterm_nonneg T) hT₀
          simpa only [hT₀E, ↓reduceIte] using hle
        exact hinner.trans (Finset.single_le_sum
          (f := fun k ↦ ∑ T ∈ orGateBad C r a k, if T ⊆ E then w E else 0)
          (fun k _ ↦ Finset.sum_nonneg fun T _ ↦ hterm_nonneg T) (Finset.mem_univ k₀))
    calc ∑ E : Finset α, w E
      _ ≤ ∑ E : Finset α, ∑ k : Fin C.size, ∑ T ∈ orGateBad C r a k,
            if T ⊆ E then w E else 0 := Finset.sum_le_sum fun E _ ↦ hpt E
      _ = ∑ k : Fin C.size, ∑ T ∈ orGateBad C r a k,
            ∑ E : Finset α, if T ⊆ E then w E else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k : Fin C.size, ∑ T ∈ orGateBad C r a k,
            ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), w E := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.sum_filter]
      _ ≤ ∑ k : Fin C.size, ∑ _T ∈ orGateBad C r a k, Wₐ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun T hT ↦
          hWₐ T ((orGateBad_spec C hr ha k).1 T hT)
      _ = ∑ k : Fin C.size, ((orGateBad C r a k).card : ℝ) * Wₐ := by simp
      _ ≤ ∑ _k : Fin C.size, ((r : ℝ) ^ a) * Wₐ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast (orGateBad_spec C hr ha k).2) hWₐ_nonneg
      _ = (C.size : ℝ) * (r : ℝ) ^ a * Wₐ := by simp [mul_assoc]

/-- Helper: when `a * M₁ < ℳ.card` and `1 ≤ k`, any circuit separating `ℳ` from hitting zero-sets
must have at least one internal gate (`1 ≤ C.size`). -/
private lemma one_le_circuit_size_of_separating [DecidableEq α]
    {C : Circuit α} {k a M₁ : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a)
    {ℳ : Finset (Finset α)} (hsmall : a * M₁ < ℳ.card)
    (hcard_k : ∀ A ∈ ℳ, A.card = k)
    (hM₁ : ∀ i : α, (ℳ.filter (fun A ↦ i ∈ A)).card ≤ M₁)
    (hpos : ∀ A ∈ ℳ, C.eval (indicator A) = true)
    (hneg : ∀ E : Finset α, (∀ A ∈ ℳ, (A ∩ E).Nonempty) → C.eval (complIndicator E) = false) :
    1 ≤ C.size := by
  by_contra h0
  have hsz : C.size = 0 := by omega
  cases hout : C.output with
  | const b =>
    cases b with
    | false =>
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < ℳ.card)
      have hp := hpos A hA
      rw [Circuit.eval_def, hout, Circuit.wireVal_const_bool] at hp
      exact Bool.false_ne_true hp
    | true =>
      have hn := hneg (ℳ.biUnion id) fun A hA ↦ by
        obtain ⟨i, hiA⟩ := Finset.card_pos.mp (by rw [hcard_k A hA]; omega)
        exact ⟨i, Finset.mem_inter.mpr ⟨hiA, Finset.mem_biUnion.mpr ⟨A, hA, hiA⟩⟩⟩
      rw [Circuit.eval_def, hout, Circuit.wireVal_const_bool] at hn
      exact Bool.false_ne_true hn.symm
  | input i =>
    have hall : ∀ A ∈ ℳ, i ∈ A := fun A hA ↦ by
      have hp := hpos A hA
      rw [Circuit.eval_def, hout, Circuit.wireVal_input, indicator_eq_true_iff] at hp
      exact hp
    have hle : ℳ.card ≤ M₁ := by
      have hfilt : ℳ.filter (fun A ↦ i ∈ A) = ℳ := Finset.filter_eq_self.mpr hall
      simpa only [hfilt] using hM₁ i
    have : M₁ ≤ a * M₁ := Nat.le_mul_of_pos_left M₁ (by omega)
    omega
  | gate j => exact Fin.elim0 (hsz ▸ j)

/-- Helper: Bernoulli weight of zero-sets hitting every $k$-element block of `ℳ` is at least
`1 / 2` when `p = (log |ℳ| + 1) / k ≤ 1` and `3 ≤ |ℳ|`. -/
private lemma half_le_sum_hitting_bernoulliWeight [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) {ℳ : Finset (Finset α)} (hcard3 : 3 ≤ ℳ.card)
    (hcard_k : ∀ A ∈ ℳ, A.card = k)
    (hkp : Real.log (ℳ.card : ℝ) + 1 ≤ (k : ℝ)) :
    let p : ℝ := (Real.log (ℳ.card : ℝ) + 1) / (k : ℝ)
    (1 / 2 : ℝ) ≤ ∑ E : Finset α,
      if (∀ A ∈ ℳ, (A ∩ E).Nonempty) then bernoulliWeight p E else 0 := by
  intro p
  set L : ℝ := Real.log (ℳ.card : ℝ)
  have h3le : (3 : ℝ) ≤ (ℳ.card : ℝ) := by exact_mod_cast hcard3
  have hM_pos : (0 : ℝ) < (ℳ.card : ℝ) := by linarith
  have hLgt1 : 1 < L := by
    have hlt : Real.exp 1 < (ℳ.card : ℝ) := Real.exp_one_lt_three.trans_le h3le
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hk_pos).mpr hkp
  let w : Finset α → ℝ := fun E ↦
    if (∀ A ∈ ℳ, (A ∩ E).Nonempty) then bernoulliWeight p E else 0
  have hbad_sum : ∑ E : Finset α, (bernoulliWeight p E - w E) ≤
      (ℳ.card : ℝ) * (1 - p) ^ k := by
    have hpt : ∀ E : Finset α, bernoulliWeight p E - w E ≤
        ∑ A ∈ ℳ, if Disjoint A E then bernoulliWeight p E else 0 := by
      intro E
      have hterm_nonneg : ∀ A : Finset α,
          0 ≤ if Disjoint A E then bernoulliWeight p E else 0 := fun _ ↦ by
        split_ifs
        · exact bernoulliWeight_nonneg hp0 hp1 E
        · exact le_rfl
      dsimp only [w]
      split_ifs with hhit
      · rw [sub_self]
        exact Finset.sum_nonneg fun A _ ↦ hterm_nonneg A
      · rw [sub_zero]
        push Not at hhit
        obtain ⟨A₀, hA₀, hdisj⟩ := hhit
        have hdisj' : Disjoint A₀ E := Finset.disjoint_iff_inter_eq_empty.mpr hdisj
        have hle := Finset.single_le_sum
          (f := fun A ↦ if Disjoint A E then bernoulliWeight p E else 0)
          (fun A _ ↦ hterm_nonneg A) hA₀
        simpa only [hdisj', ↓reduceIte] using hle
    calc ∑ E : Finset α, (bernoulliWeight p E - w E)
      _ ≤ ∑ E : Finset α, ∑ A ∈ ℳ, if Disjoint A E then bernoulliWeight p E else 0 :=
        Finset.sum_le_sum fun E _ ↦ hpt E
      _ = ∑ A ∈ ℳ, ∑ E : Finset α, if Disjoint A E then bernoulliWeight p E else 0 :=
        Finset.sum_comm
      _ = ∑ A ∈ ℳ, ∑ E ∈ Finset.univ.filter (fun E ↦ Disjoint A E), bernoulliWeight p E := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [Finset.sum_filter]
      _ = ∑ A ∈ ℳ, (1 - p) ^ A.card :=
        Finset.sum_congr rfl fun A _ ↦ sum_bernoulliWeight_filter_disjoint p A
      _ = ∑ _A ∈ ℳ, (1 - p) ^ k :=
        Finset.sum_congr rfl fun A hA ↦ by rw [hcard_k A hA]
      _ = (ℳ.card : ℝ) * (1 - p) ^ k := by simp
  have hexp_le : (1 - p) ^ k ≤ Real.exp (-(L + 1)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h2 : (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    rw [← Real.exp_nat_mul] at h2
    have hkp_eq : (k : ℝ) * (-p) = -(L + 1) := by
      dsimp only [p, L]
      rw [mul_neg, mul_div_cancel₀ _ hk_pos.ne']
    rwa [hkp_eq] at h2
  have hprod_le : (ℳ.card : ℝ) * (1 - p) ^ k ≤ Real.exp (-1) := by
    calc (ℳ.card : ℝ) * (1 - p) ^ k
      _ ≤ (ℳ.card : ℝ) * Real.exp (-(L + 1)) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
      _ = Real.exp L * Real.exp (-(L + 1)) := by rw [Real.exp_log hM_pos]
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have htot : ∑ E : Finset α, (bernoulliWeight p E - w E) = 1 - ∑ E : Finset α, w E := by
    rw [Finset.sum_sub_distrib, sum_bernoulliWeight]
  linarith [Real.exp_neg_one_lt_half]

/-- **Jukna's Symmetric Criterion**: let `ℳ : Finset (Finset α)` be a family of `k`-element sets
(`1 ≤ k`, `2 ≤ ℳ.card`) with single-element degree at most `M₁` and `r`-subset degree at most
`Mᵣ` (`1 ≤ r`, `1 ≤ a`, `1 ≤ Mᵣ`). Every monotone circuit `C : Circuit α` accepting `indicator A`
for all `A ∈ ℳ` and rejecting `complIndicator E` whenever `E` hits every `A ∈ ℳ` satisfies
\[
  \min\left\{\frac{1}{2}\left(\frac{k}{2 r \ln |\mathcal{M}|}\right)^a,\;
    \frac{|\mathcal{M}| - a M_1}{a^r M_r}\right\} \le \mathrm{size}(C).
\] -/
theorem jukna_symmetric_criterion [Finite α] [DecidableEq α]
    {C : Circuit α} (hC : C.IsMonotone)
    {k r a M₁ Mᵣ : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (ha : 1 ≤ a) (hMr : 1 ≤ Mᵣ)
    {ℳ : Finset (Finset α)} (hℳ : 2 ≤ ℳ.card) (hcard_k : ∀ A ∈ ℳ, A.card = k)
    (hM₁ : ∀ i : α, (ℳ.filter (fun A ↦ i ∈ A)).card ≤ M₁)
    (hMᵣ : ∀ T : Finset α, T.card = r → (ℳ.filter (fun A ↦ T ⊆ A)).card ≤ Mᵣ)
    (hpos : ∀ A ∈ ℳ, C.eval (indicator A) = true)
    (hneg : ∀ E : Finset α, (∀ A ∈ ℳ, (A ∩ E).Nonempty) → C.eval (complIndicator E) = false) :
    min ((1 / 2 : ℝ) * ((k : ℝ) / (2 * (r : ℝ) * Real.log (ℳ.card : ℝ))) ^ a)
        (((ℳ.card : ℝ) - (a : ℝ) * (M₁ : ℝ)) / ((a : ℝ) ^ r * (Mᵣ : ℝ))) ≤ (C.size : ℝ) := by
  cases nonempty_fintype α
  -- Step 1: Handle the degenerate cardinality regimes ℳ.card ≤ a * M₁ and ℳ.card = 2.
  by_cases hsmall : ℳ.card ≤ a * M₁
  · refine (min_le_right _ _).trans ?_
    have hnum : (ℳ.card : ℝ) - (a : ℝ) * (M₁ : ℝ) ≤ 0 := by
      have h : (ℳ.card : ℝ) ≤ (a : ℝ) * (M₁ : ℝ) := by exact_mod_cast hsmall
      linarith
    exact (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)).trans (Nat.cast_nonneg _)
  · push Not at hsmall
    -- Step 2: Establish 1 ≤ C.size and 1 ≤ M₁, and dispose of ℳ.card = 2 and k < L + 1.
    have hCpos := one_le_circuit_size_of_separating hk ha hsmall hcard_k hM₁ hpos hneg
    have hM₁_pos : 1 ≤ M₁ := by
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < ℳ.card)
      obtain ⟨i, hiA⟩ := Finset.card_pos.mp (by rw [hcard_k A hA]; omega)
      exact (Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hiA⟩⟩).trans_le (hM₁ i)
    by_cases hcard3 : ℳ.card ≤ 2
    · refine (min_le_right _ _).trans ?_
      have ha1 : a = 1 := by nlinarith
      have hM1 : M₁ = 1 := by nlinarith
      have hℳ2 : ℳ.card = 2 := by omega
      rw [ha1, hM1, hℳ2]
      push_cast
      have hMr1 : (1 : ℝ) ≤ (Mᵣ : ℝ) := by exact_mod_cast hMr
      have hdiv : ((2 : ℝ) - (1 : ℝ) * (1 : ℝ)) / ((1 : ℝ) ^ r * (Mᵣ : ℝ)) ≤ 1 := by
        rw [one_pow, one_mul, one_mul, div_le_one (by linarith)]
        linarith
      have hC1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hCpos
      exact hdiv.trans hC1
    · push Not at hcard3
      set L : ℝ := Real.log (ℳ.card : ℝ)
      have h3le : (3 : ℝ) ≤ (ℳ.card : ℝ) := by exact_mod_cast hcard3
      have hLgt1 : 1 < L := by
        have hlt : Real.exp 1 < (ℳ.card : ℝ) := Real.exp_one_lt_three.trans_le h3le
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h2rL_pos : 0 < 2 * (r : ℝ) * L :=
        mul_pos (mul_pos two_pos hr_pos) (zero_lt_one.trans hLgt1)
      by_cases hkp : (k : ℝ) < L + 1
      · refine (min_le_left _ _).trans ?_
        have hratio_le : (k : ℝ) / (2 * (r : ℝ) * L) ≤ 1 := by
          rw [div_le_one h2rL_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          nlinarith
        have hpow_le : ((k : ℝ) / (2 * (r : ℝ) * L)) ^ a ≤ 1 :=
          pow_le_one₀ (div_pos hk_pos h2rL_pos).le hratio_le
        have hC1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hCpos
        linarith
      · -- Step 3: Set p = (L + 1) / k, define the hitting-set weight w, and apply dichotomy.
        push Not at hkp
        set p : ℝ := (L + 1) / (k : ℝ)
        have hp0 : 0 ≤ p := by positivity
        have hp1 : p ≤ 1 := (div_le_one hk_pos).mpr hkp
        let w : Finset α → ℝ := fun E ↦
          if (∀ A ∈ ℳ, (A ∩ E).Nonempty) then bernoulliWeight p E else 0
        have hw_nonneg : ∀ E, 0 ≤ w E := fun E ↦ by
          dsimp only [w]
          split_ifs
          · exact bernoulliWeight_nonneg hp0 hp1 E
          · exact le_rfl
        have hneg' : ∀ E, w E ≠ 0 → C.eval (complIndicator E) = false := fun E hne ↦ by
          dsimp only [w] at hne
          split_ifs at hne with hhit
          · exact hneg E hhit
          · exact absurd rfl hne
        have hWa : ∀ T : Finset α, T.card = a →
            ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), w E ≤ p ^ a := by
          intro T hT
          calc ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), w E
            _ ≤ ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ T ⊆ E), bernoulliWeight p E :=
              Finset.sum_le_sum fun E _ ↦ by
                dsimp only [w]
                split_ifs
                · exact le_rfl
                · exact bernoulliWeight_nonneg hp0 hp1 E
            _ = p ^ T.card := sum_bernoulliWeight_filter_subset p T
            _ = p ^ a := by rw [hT]
        -- Step 4: Translate both branches of the dichotomy into the symmetric lower bound.
        rcases monotone_circuit_dichotomy hC hr ha hpos hM₁ hMᵣ hw_nonneg (by positivity)
            hneg' hWa with hpos_bd | hneg_bd
        · refine (min_le_right _ _).trans ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
          have hMr_pos : (0 : ℝ) < (Mᵣ : ℝ) := Nat.cast_pos.mpr hMr
          have hden_pos : (0 : ℝ) < (a : ℝ) ^ r * (Mᵣ : ℝ) :=
            mul_pos (pow_pos ha_pos r) hMr_pos
          rw [div_le_iff₀ hden_pos]
          have hreal : (ℳ.card : ℝ) ≤
              (a : ℝ) * (M₁ : ℝ) + (C.size : ℝ) * (a : ℝ) ^ r * (Mᵣ : ℝ) := by
            exact_mod_cast hpos_bd
          linarith
        · refine (min_le_left _ _).trans ?_
          have hsum_w := half_le_sum_hitting_bernoulliWeight hk hcard3 hcard_k hkp
          have hrp_le : (r : ℝ) * p ≤ (2 * (r : ℝ) * L) / (k : ℝ) := by
            dsimp only [p]
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hk_pos]
            nlinarith
          have hpow_rp : ((r : ℝ) * p) ^ a ≤ ((2 * (r : ℝ) * L) / (k : ℝ)) ^ a :=
            pow_le_pow_left₀ (by positivity) hrp_le a
          have hhalf_le : (1 / 2 : ℝ) ≤ (C.size : ℝ) * ((2 * (r : ℝ) * L) / (k : ℝ)) ^ a := by
            have hmul_pow : (r : ℝ) ^ a * p ^ a = ((r : ℝ) * p) ^ a := (mul_pow _ _ _).symm
            calc (1 / 2 : ℝ)
              _ ≤ ∑ E : Finset α, w E := hsum_w
              _ ≤ (C.size : ℝ) * (r : ℝ) ^ a * p ^ a := hneg_bd
              _ = (C.size : ℝ) * ((r : ℝ) * p) ^ a := by rw [mul_assoc, hmul_pow]
              _ ≤ (C.size : ℝ) * ((2 * (r : ℝ) * L) / (k : ℝ)) ^ a :=
                mul_le_mul_of_nonneg_left hpow_rp (Nat.cast_nonneg _)
          have hfac_pos : (0 : ℝ) < ((k : ℝ) / (2 * (r : ℝ) * L)) ^ a :=
            pow_pos (div_pos hk_pos h2rL_pos) a
          have hinv : ((2 * (r : ℝ) * L) / (k : ℝ)) ^ a *
              ((k : ℝ) / (2 * (r : ℝ) * L)) ^ a = 1 := by
            rw [← mul_pow]
            have h1 : (2 * (r : ℝ) * L) / (k : ℝ) * ((k : ℝ) / (2 * (r : ℝ) * L)) = 1 := by
              rw [div_mul_div_comm, mul_comm (2 * (r : ℝ) * L) (k : ℝ),
                div_self (mul_ne_zero hk_pos.ne' h2rL_pos.ne')]
            rw [h1, one_pow]
          have hmul := mul_le_mul_of_nonneg_right hhalf_le hfac_pos.le
          rw [mul_assoc (C.size : ℝ), hinv, mul_one] at hmul
          exact hmul

end HittingTreeAndJukna

/-! ### Partial Designs and Unconditional Monotone Circuit Lower Bound Corollary -/

section PartialDesign

variable {α : Type*}

/-- A finite family `ℱ : Finset (Finset α)` is a *partial $(k, b, \lambda)$ design* if every block
`A ∈ ℱ` has cardinality `k` and every `b`-element set `B` is contained in at most `lam` blocks of
`ℱ`. -/
@[expose]
def IsPartialDesign [DecidableEq α] (ℱ : Finset (Finset α)) (k b lam : ℕ) : Prop :=
  (∀ A ∈ ℱ, A.card = k) ∧ ∀ B : Finset α, B.card = b → (ℱ.filter (fun A ↦ B ⊆ A)).card ≤ lam

/-- Definitional unfolding of `IsPartialDesign`. -/
lemma isPartialDesign_def [DecidableEq α] (ℱ : Finset (Finset α)) (k b lam : ℕ) :
    IsPartialDesign ℱ k b lam =
      ((∀ A ∈ ℱ, A.card = k) ∧
        ∀ B : Finset α, B.card = b → (ℱ.filter (fun A ↦ B ⊆ A)).card ≤ lam) := rfl

/-- Equivalence unfolding `IsPartialDesign`. -/
lemma isPartialDesign_iff [DecidableEq α] {ℱ : Finset (Finset α)} {k b lam : ℕ} :
    IsPartialDesign ℱ k b lam ↔
      (∀ A ∈ ℱ, A.card = k) ∧
        ∀ B : Finset α, B.card = b → (ℱ.filter (fun A ↦ B ⊆ A)).card ≤ lam := Iff.rfl

/-- Every block `A ∈ ℱ` of a partial `(k, b, lam)` design has cardinality `k`. -/
lemma IsPartialDesign.card_eq [DecidableEq α] {ℱ : Finset (Finset α)} {k b lam : ℕ}
    (hℱ : IsPartialDesign ℱ k b lam) {A : Finset α} (hA : A ∈ ℱ) : A.card = k :=
  hℱ.1 A hA

/-- Every `b`-element set `B` is contained in at most `lam` blocks of a partial `(k, b, lam)`
design `ℱ`. -/
lemma IsPartialDesign.card_filter_subset_le [DecidableEq α] {ℱ : Finset (Finset α)}
    {k b lam : ℕ} (hℱ : IsPartialDesign ℱ k b lam) {B : Finset α} (hB : B.card = b) :
    (ℱ.filter (fun A ↦ B ⊆ A)).card ≤ lam :=
  hℱ.2 B hB

/-- The empty family is trivially a partial `(k, b, lam)` design for all `k, b, lam : ℕ`. -/
@[simp]
lemma isPartialDesign_empty [DecidableEq α] (k b lam : ℕ) :
    IsPartialDesign (∅ : Finset (Finset α)) k b lam := by
  simp [IsPartialDesign]

/-- Increasing the multiplicity bound `lam` preserves `IsPartialDesign`. -/
lemma IsPartialDesign.mono_lam [DecidableEq α] {ℱ : Finset (Finset α)} {k b lam lam' : ℕ}
    (hℱ : IsPartialDesign ℱ k b lam) (hlam : lam ≤ lam') :
    IsPartialDesign ℱ k b lam' :=
  ⟨hℱ.1, fun B hB ↦ (hℱ.2 B hB).trans hlam⟩

/-- Every subfamily of a partial `(k, b, lam)` design is a partial `(k, b, lam)` design. -/
lemma IsPartialDesign.subset [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)} {k b lam : ℕ}
    (h𝒢 : IsPartialDesign 𝒢 k b lam) (hsub : ℱ ⊆ 𝒢) : IsPartialDesign ℱ k b lam :=
  ⟨fun A hA ↦ h𝒢.1 A (hsub hA), fun B hB ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (h𝒢.2 B hB)⟩

/-- A singleton family `{A}` with `A.card = k` is a partial `(k, b, lam)` design whenever
`1 ≤ lam`. -/
lemma isPartialDesign_singleton [DecidableEq α] {A : Finset α} {k b lam : ℕ}
    (hk : A.card = k) (hlam : 1 ≤ lam) : IsPartialDesign {A} k b lam := by
  refine ⟨fun B hB ↦ ?_, fun B _ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hB]; exact hk
  · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_singleton]; exact hlam)

private lemma card_image_insert_powersetCard_erase [DecidableEq α] (S : Finset α)
    (x : α) (m : ℕ) :
    (((S.erase x).powersetCard m).image (insert x)).card = (S.erase x).card.choose m := by
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro T₁ hT₁ T₂ hT₂ heq
  have hx₁ : x ∉ T₁ := fun h ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
  have hx₂ : x ∉ T₂ := fun h ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
  rw [← Finset.erase_insert hx₁, heq, Finset.erase_insert hx₂]

/-- Double-counting degree bound for a partial $(k, b, \lambda)$ design on a finite ground set `α`
with `1 ≤ b`: for every element `x : α`,
`deg_ℱ(x) * (k - 1).choose (b - 1) ≤ lam * (Fintype.card α - 1).choose (b - 1)`. -/
theorem IsPartialDesign.degree_mul_choose_le [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k b lam : ℕ} (hℱ : IsPartialDesign ℱ k b lam)
    (hb : 1 ≤ b) (x : α) :
    (ℱ.filter (fun A ↦ x ∈ A)).card * (k - 1).choose (b - 1) ≤
      lam * (Fintype.card α - 1).choose (b - 1) := by
  let ℬₓ : Finset (Finset α) :=
    ((Finset.univ.erase x).powersetCard (b - 1)).image (insert x)
  have hℬₓ_card : ℬₓ.card = (Fintype.card α - 1).choose (b - 1) := by
    rw [card_image_insert_powersetCard_erase, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
  have hℬₓ_size : ∀ B ∈ ℬₓ, B.card = b := by
    intro B hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    have hxS : x ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
    rw [Finset.card_insert_of_notMem hxS, hScard]
    omega
  have hlhs : ∑ A ∈ ℱ.filter (fun A ↦ x ∈ A), (ℬₓ.filter (fun B ↦ B ⊆ A)).card =
      (ℱ.filter (fun A ↦ x ∈ A)).card * (k - 1).choose (b - 1) := by
    have hconst : ∀ A ∈ ℱ.filter (fun A ↦ x ∈ A),
        (ℬₓ.filter (fun B ↦ B ⊆ A)).card = (k - 1).choose (b - 1) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAℱ, hxA⟩
      have heq : ℬₓ.filter (fun B ↦ B ⊆ A) =
          ((A.erase x).powersetCard (b - 1)).image (insert x) := by
        ext B
        simp only [ℬₓ, Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨S, ⟨hSsub, hScard⟩, rfl⟩, hBA⟩
          refine ⟨S, ⟨fun y hy ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (hSsub hy)).1, hBA (Finset.mem_insert_of_mem hy)⟩, hScard⟩, rfl⟩
        · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
          refine ⟨⟨S, ⟨fun y hy ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (hSsub hy)).1, Finset.mem_univ y⟩, hScard⟩, rfl⟩,
            Finset.insert_subset_iff.mpr ⟨hxA, fun y hy ↦ Finset.mem_of_mem_erase (hSsub hy)⟩⟩
      rw [heq, card_image_insert_powersetCard_erase, Finset.card_erase_of_mem hxA,
        hℱ.card_eq hAℱ]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hswap : ∑ A ∈ ℱ.filter (fun A ↦ x ∈ A), (ℬₓ.filter (fun B ↦ B ⊆ A)).card =
      ∑ B ∈ ℬₓ, ((ℱ.filter (fun A ↦ x ∈ A)).filter (fun A ↦ B ⊆ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← hlhs, hswap]
  calc ∑ B ∈ ℬₓ, ((ℱ.filter (fun A ↦ x ∈ A)).filter (fun A ↦ B ⊆ A)).card
    _ ≤ ∑ B ∈ ℬₓ, (ℱ.filter (fun A ↦ B ⊆ A)).card :=
      Finset.sum_le_sum fun B _ ↦ Finset.card_le_card (fun A hA ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1,
          (Finset.mem_filter.mp hA).2⟩)
    _ ≤ ∑ _B ∈ ℬₓ, lam :=
      Finset.sum_le_sum fun B hB ↦ hℱ.card_filter_subset_le (hℬₓ_size B hB)
    _ = ℬₓ.card * lam := by simp
    _ = lam * (Fintype.card α - 1).choose (b - 1) := by rw [hℬₓ_card, mul_comm]

/-- **Unconditional Partial Design Monotone Circuit Size Lower Bound**: let `ℱ` be a partial
$(k, b, \lambda)$ design on a finite type `α` (`1 ≤ k`, `1 ≤ b`, `1 ≤ lam`, `2 ≤ ℱ.card`) in which
each element belongs to at most `N` blocks. Then for every integer `a ≥ 1`, every monotone circuit
`C : Circuit α` computing `dnfEval ℱ` has size at least
\[
  \min\left\{\frac{1}{2}\left(\frac{k}{2 b \ln |\mathcal{F}|}\right)^a,\;
    \frac{|\mathcal{F}| - a N}{\lambda a^b}\right\}.
\] -/
theorem partial_design_monotone_circuit_size_bound [Finite α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k b lam N a : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hlam : 1 ≤ lam) (ha : 1 ≤ a) (hℱ_card : 2 ≤ ℱ.card)
    (hℱ : IsPartialDesign ℱ k b lam)
    (hdeg : ∀ x : α, (ℱ.filter (fun A ↦ x ∈ A)).card ≤ N)
    {C : Circuit α} (hmono : C.IsMonotone) (hcomp : C.Computes (dnfEval ℱ)) :
    min ((1 / 2 : ℝ) * ((k : ℝ) / (2 * (b : ℝ) * Real.log (ℱ.card : ℝ))) ^ a)
        (((ℱ.card : ℝ) - (a : ℝ) * (N : ℝ)) / ((lam : ℝ) * (a : ℝ) ^ b)) ≤ (C.size : ℝ) := by
  have hpos : ∀ A ∈ ℱ, C.eval (indicator A) = true := fun A hA ↦ by
    rw [hcomp (indicator A)]
    exact dnfEval_indicator_eq_true_iff.mpr ⟨A, hA, le_rfl⟩
  have hneg : ∀ E : Finset α, (∀ A ∈ ℱ, (A ∩ E).Nonempty) → C.eval (complIndicator E) = false := by
    intro E hhit
    rw [hcomp (complIndicator E), dnfEval_complIndicator_eq_false_iff]
    intro A hA
    simpa only [Finset.inter_comm] using hhit A hA
  have h := jukna_symmetric_criterion hmono hk hb ha hlam hℱ_card hℱ.1 hdeg hℱ.2 hpos hneg
  simpa only [mul_comm ((a : ℝ) ^ b) (lam : ℝ)] using h

/-- Contrapositive form in terms of `HasMonotoneCircuitSize`: if `s` is strictly smaller than the
partial-design lower bound, then `¬ HasMonotoneCircuitSize (dnfEval ℱ) s`. -/
theorem not_hasMonotoneCircuitSize_of_partial_design [Finite α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k b lam N a s : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hlam : 1 ≤ lam) (ha : 1 ≤ a) (hℱ_card : 2 ≤ ℱ.card)
    (hℱ : IsPartialDesign ℱ k b lam)
    (hdeg : ∀ x : α, (ℱ.filter (fun A ↦ x ∈ A)).card ≤ N)
    (hs : (s : ℝ) <
      min ((1 / 2 : ℝ) * ((k : ℝ) / (2 * (b : ℝ) * Real.log (ℱ.card : ℝ))) ^ a)
          (((ℱ.card : ℝ) - (a : ℝ) * (N : ℝ)) / ((lam : ℝ) * (a : ℝ) ^ b))) :
    ¬ HasMonotoneCircuitSize (dnfEval ℱ) s := by
  rintro ⟨C, hmono, hsz, hcomp⟩
  have hbd := partial_design_monotone_circuit_size_bound hk hb hlam ha hℱ_card hℱ hdeg hmono hcomp
  have hC : (C.size : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hsz
  linarith

/-- Positive and negative non-vacuity witnesses for `IsPartialDesign` on `Fin 3`:
`{{0, 1}, {1, 2}, {0, 2}}` is a partial $(2, 2, 1)$ design (every pair lies in at most $1$ block),
whereas it is *not* a partial $(2, 1, 1)$ design (element `0` lies in $2$ blocks). -/
private
theorem exists_isPartialDesign_and_not :
    (∃ ℱ : Finset (Finset (Fin 3)), ℱ.Nonempty ∧ IsPartialDesign ℱ 2 2 1) ∧
      (∃ ℱ : Finset (Finset (Fin 3)), ℱ.Nonempty ∧ ¬ IsPartialDesign ℱ 2 1 1) := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  refine ⟨⟨ℱ, ⟨{0, 1}, by simp [ℱ]⟩, ⟨by decide, by decide⟩⟩,
    ⟨ℱ, ⟨{0, 1}, by simp [ℱ]⟩, ?_⟩⟩
  rintro ⟨_, h2⟩
  have h0 := h2 {0} (by decide)
  revert h0
  decide

end PartialDesign

end PaperLib.BooleanCircuit
