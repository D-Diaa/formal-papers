module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import TauCeti.Data.Finset.Basic

import Mathlib.Order.Int.LeastGreatest

/-!
# Symmetric-Difference Parity, Threshold Splits, and Multiset Translations

This module provides reusable combinatorial and additive-group infrastructure for iterated
symmetric differences, finite threshold decompositions, no-cancellation cardinality and sum
identities, the multiset symmetric-difference translation operator $\mathcal{D}_T(A)$ over an
abelian group, and greatest-element transfer across symmetric differences.

1. **Truth counts and 3-fold symmetric-difference parity**: `trueCount3` and `trueCount4` count
   how many of three or four decidable propositions hold, characterizing membership in `A ∆ B ∆ C`
   for both sets and finsets via parity together with generalized Boolean algebra cancellation laws
   (`symmDiff_cancel_common_right`, `symmDiff3_cancel_pairs`, `symmDiff_eq_symmDiff_iff`).
2. **Pointwise translates, threshold slices, and no-cancellation identities**: distributivity of
   pointwise translation `u +ᵥ ·` and reflection `-·` over `∆`, finset sum and `min'`/`max'`
   formulas under translation/reflection, order-threshold decompositions
   `s.filter (· ≤ θ)` and `s.filter (θ ≤ ·)`, and no-cancellation intersection, union, cardinality,
   and sum identities from `A ∆ X ∆ B = {a}` (reusing `Finset.card_symmDiff_add_two_mul_card_inter`
   from `TauCeti.Data.Finset.Basic`).
3. **Multiset symmetric-difference translation operator**: for a multiset `T : Multiset G` over an
   additive abelian group `G`, `Multiset.oddSupport T` extracts the elements of odd multiplicity
   and `Set.symmDiffTranslate T A` folds `(t +ᵥ A)` under `∆`. It depends only on `T.oddSupport`,
   commutes with `∆` and `u +ᵥ ·`, preserves finiteness and upper bounds, and satisfies
   `Set.symmDiffTranslate T {n} = n +ᵥ (T.oddSupport : Set G)`.
4. **Greatest-element transfer**: transfer of `IsGreatest` across two- and three-set symmetric
   differences and pointwise translates, together with existence of a greatest element for nonempty
   bounded-above subsets of `ℤ`.

## Main declarations

* `trueCount3`, `trueCount4`, `trueCount3_def`, `trueCount4_def`, `trueCount3_le_three`,
  `trueCount4_le_four`, `trueCount3_eq_three_iff`, `trueCount3_eq_zero_iff`, `odd_trueCount3_iff`,
  `odd_trueCount3_iff_mem`, `even_trueCount3_iff`, `even_trueCount3_iff_mem`,
  `trueCount4_of_first`, `trueCount4_of_second`, `trueCount4_of_third`,
  `odd_trueCount4_iff_even_trueCount3_of_first`, `odd_trueCount4_iff_even_trueCount3_of_second`,
  `odd_trueCount4_iff_even_trueCount3_of_third`: 3- and 4-proposition truth counts and parity
  reductions.
* `Set.mem_symmDiff3_iff_odd_trueCount3`, `Set.mem_symmDiff3_iff`,
  `Finset.mem_symmDiff3_iff_odd_trueCount3`, `Finset.mem_symmDiff3_iff`,
  `symmDiff_cancel_common_right`, `symmDiff3_cancel_pairs`, `symmDiff_eq_symmDiff_iff`,
  `Finset.symmDiff_singleton_eq_erase_of_mem`: 3-fold symmetric-difference membership and
  Boolean-algebra cancellation identities.
* `Set.vadd_symmDiff`, `Finset.vadd_symmDiff`, `Finset.neg_symmDiff`,
  `Finset.sum_vadd_finset_id`, `Finset.sum_neg_finset_id`, `Finset.sum_vadd_neg_finset_id`,
  `Finset.min'_vadd`, `Finset.max'_vadd`: pointwise translation and reflection bridges.
* `Finset.filter_le_union_filter_ge`, `Finset.filter_le_inter_filter_ge_of_mem`,
  `Finset.card_filter_le_add_card_filter_ge_of_mem`,
  `Finset.sum_filter_le_add_sum_filter_ge_of_mem`, `Finset.disjoint_filter_le_filter_ge_of_lt`,
  `Finset.card_filter_le_add_card_filter_ge_le_of_lt`: threshold slice decompositions.
* `Finset.card_add_card_add_one_eq_of_symmDiff3_eq_singleton`,
  `Finset.inter_eq_singleton_of_symmDiff3_eq_singleton`,
  `Finset.union_eq_of_symmDiff3_eq_singleton`, `Finset.card_add_card_eq_of_symmDiff3_eq_singleton`,
  `Finset.sum_add_sum_eq_of_symmDiff3_eq_singleton`: no-cancellation finset identities.
* `Multiset.oddSupport`, `Multiset.oddSupport_def`, `Multiset.mem_oddSupport_iff`,
  `Set.symmDiffTranslate`, `Set.symmDiffTranslate_def`, `Set.symmDiffTranslate_zero`,
  `Set.symmDiffTranslate_cons`, `Set.symmDiffTranslate_singleton_multiset`,
  `Set.symmDiffTranslate_add`, `Set.mem_symmDiffTranslate_iff`, `Set.symmDiffTranslate_replicate`,
  `Set.symmDiffTranslate_eq_oddSupport`, `Set.symmDiffTranslate_symmDiff`,
  `Set.symmDiffTranslate_vadd`, `Set.symmDiffTranslate_singleton_set`,
  `Set.Finite.symmDiffTranslate`, `BddAbove.vadd_set`, `BddAbove.symmDiff`,
  `BddAbove.symmDiffTranslate`, `Set.le_add_of_mem_symmDiffTranslate`: multiset
  symmetric-difference translation operator and order bounds.
* `IsGreatest.symmDiff_of_lt`, `IsGreatest.symmDiff_of_lt_left`, `IsGreatest.symmDiff3_of_lt`,
  `IsGreatest.symmDiff3_of_lt_mid`, `IsGreatest.symmDiff3_of_lt_right`, `IsGreatest.vadd_set`,
  `Int.exists_isGreatest_of_nonempty_bddAbove`: greatest-element transfer across symmetric
  differences and translates.
-/

@[expose] public section

open Finset
open scoped symmDiff Pointwise BigOperators

/-! ### 1. Truth Counts and 3-Fold Symmetric-Difference Parity -/

section TruthCount3

variable (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]

/-- Number of true propositions among three decidable propositions `P`, `Q`, `R`. -/
def trueCount3 : ℕ :=
  (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0)

theorem trueCount3_def :
    trueCount3 P Q R = (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) :=
  rfl

/-- `trueCount3 P Q R` is at most `3`. -/
theorem trueCount3_le_three : trueCount3 P Q R ≤ 3 := by
  unfold trueCount3; split_ifs <;> omega

@[simp, grind =]
theorem trueCount3_eq_three_iff : trueCount3 P Q R = 3 ↔ P ∧ Q ∧ R := by
  unfold trueCount3
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

@[simp, grind =]
theorem trueCount3_eq_zero_iff : trueCount3 P Q R = 0 ↔ ¬ P ∧ ¬ Q ∧ ¬ R := by
  unfold trueCount3
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

/-- `trueCount3 P Q R` is odd if and only if it equals `1` or `3`. -/
theorem odd_trueCount3_iff :
    Odd (trueCount3 P Q R) ↔ trueCount3 P Q R = 1 ∨ trueCount3 P Q R = 3 := by
  have hle := trueCount3_le_three P Q R
  rw [Nat.odd_iff]; omega

/-- `trueCount3 P Q R` is odd if and only if it lies in `{1, 3}`. -/
theorem odd_trueCount3_iff_mem :
    Odd (trueCount3 P Q R) ↔ trueCount3 P Q R ∈ ({1, 3} : Set ℕ) := by
  rw [odd_trueCount3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `trueCount3 P Q R` is even if and only if it equals `0` or `2`. -/
theorem even_trueCount3_iff :
    Even (trueCount3 P Q R) ↔ trueCount3 P Q R = 0 ∨ trueCount3 P Q R = 2 := by
  have hle := trueCount3_le_three P Q R
  rw [Nat.even_iff]; omega

/-- `trueCount3 P Q R` is even if and only if it lies in `{0, 2}`. -/
theorem even_trueCount3_iff_mem :
    Even (trueCount3 P Q R) ↔ trueCount3 P Q R ∈ ({0, 2} : Set ℕ) := by
  rw [even_trueCount3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

end TruthCount3

section TruthCount4

variable (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]

/-- Number of true propositions among four decidable propositions `P`, `Q`, `R`, `S`. -/
def trueCount4 : ℕ :=
  (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0)

theorem trueCount4_def :
    trueCount4 P Q R S =
      (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0) :=
  rfl

/-- `trueCount4 P Q R S` is at most `4`. -/
theorem trueCount4_le_four : trueCount4 P Q R S ≤ 4 := by
  unfold trueCount4; split_ifs <;> omega

variable {P Q R S}

/-- When `P` holds, `trueCount4 P Q R S = 1 + trueCount3 Q R S`. -/
theorem trueCount4_of_first (hP : P) : trueCount4 P Q R S = 1 + trueCount3 Q R S := by
  simp only [trueCount4, trueCount3, hP, ↓reduceIte]; omega

/-- When `Q` holds, `trueCount4 P Q R S = 1 + trueCount3 P R S`. -/
theorem trueCount4_of_second (hQ : Q) : trueCount4 P Q R S = 1 + trueCount3 P R S := by
  simp only [trueCount4, trueCount3, hQ, ↓reduceIte]; omega

/-- When `R` holds, `trueCount4 P Q R S = 1 + trueCount3 P Q S`. -/
theorem trueCount4_of_third (hR : R) : trueCount4 P Q R S = 1 + trueCount3 P Q S := by
  simp only [trueCount4, trueCount3, hR, ↓reduceIte]; omega

/-- When `P` holds, `trueCount4 P Q R S` is odd if and only if `trueCount3 Q R S` is even. -/
theorem odd_trueCount4_iff_even_trueCount3_of_first (hP : P) :
    Odd (trueCount4 P Q R S) ↔ Even (trueCount3 Q R S) := by
  rw [trueCount4_of_first hP, Nat.odd_iff, Nat.even_iff]; omega

/-- When `Q` holds, `trueCount4 P Q R S` is odd if and only if `trueCount3 P R S` is even. -/
theorem odd_trueCount4_iff_even_trueCount3_of_second (hQ : Q) :
    Odd (trueCount4 P Q R S) ↔ Even (trueCount3 P R S) := by
  rw [trueCount4_of_second hQ, Nat.odd_iff, Nat.even_iff]; omega

/-- When `R` holds, `trueCount4 P Q R S` is odd if and only if `trueCount3 P Q S` is even. -/
theorem odd_trueCount4_iff_even_trueCount3_of_third (hR : R) :
    Odd (trueCount4 P Q R S) ↔ Even (trueCount3 P Q S) := by
  rw [trueCount4_of_third hR, Nat.odd_iff, Nat.even_iff]; omega

end TruthCount4

section SymmDiff3AndBooleanAlgebra

/-- Membership in a 3-fold symmetric difference of sets is equivalent to odd truth count. -/
theorem Set.mem_symmDiff3_iff_odd_trueCount3 {α : Type*} (A B C : Set α) (x : α)
    [Decidable (x ∈ A)] [Decidable (x ∈ B)] [Decidable (x ∈ C)] :
    x ∈ A ∆ B ∆ C ↔ Odd (trueCount3 (x ∈ A) (x ∈ B) (x ∈ C)) := by
  simp only [Set.mem_symmDiff, trueCount3, Nat.odd_iff]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [hA, hB, hC]

/-- Explicit disjunctive membership criterion for a 3-fold symmetric difference of sets. -/
theorem Set.mem_symmDiff3_iff {α : Type*} (A B C : Set α) (x : α) :
    x ∈ A ∆ B ∆ C ↔
      (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨
      (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ B ∧ x ∈ C) := by
  simp only [Set.mem_symmDiff]; tauto

/-- Membership in a 3-fold symmetric difference of finsets is equivalent to odd truth count. -/
theorem Finset.mem_symmDiff3_iff_odd_trueCount3 {α : Type*} [DecidableEq α]
    (A B C : Finset α) (x : α) :
    x ∈ A ∆ B ∆ C ↔ Odd (trueCount3 (x ∈ A) (x ∈ B) (x ∈ C)) := by
  simp only [Finset.mem_symmDiff, trueCount3, Nat.odd_iff]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [hA, hB, hC]

/-- Explicit disjunctive membership criterion for a 3-fold symmetric difference of finsets. -/
theorem Finset.mem_symmDiff3_iff {α : Type*} [DecidableEq α] (A B C : Finset α) (x : α) :
    x ∈ A ∆ B ∆ C ↔
      (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨
      (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ B ∧ x ∈ C) := by
  simp only [Finset.mem_symmDiff]; tauto

/-- Right cancellation of a common term across a symmetric difference. -/
theorem symmDiff_cancel_common_right {α : Type*} [GeneralizedBooleanAlgebra α] (a b d : α) :
    (a ∆ d) ∆ (b ∆ d) = a ∆ b := by
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

/-- Pairwise cancellation of three shared terms `c₁, c₂, c₃` appearing twice each in a 3-fold
symmetric difference. -/
theorem symmDiff3_cancel_pairs {α : Type*} [GeneralizedBooleanAlgebra α]
    (x₁ x₂ x₃ c₁ c₂ c₃ : α) :
    ((x₁ ∆ c₁ ∆ c₂) ∆ (x₂ ∆ c₁ ∆ c₃)) ∆ (x₃ ∆ c₂ ∆ c₃) = x₁ ∆ x₂ ∆ x₃ := by
  have h1 : (x₁ ∆ c₁ ∆ c₂) ∆ (x₂ ∆ c₁ ∆ c₃) = (x₁ ∆ x₂) ∆ (c₂ ∆ c₃) := by
    calc (x₁ ∆ c₁ ∆ c₂) ∆ (x₂ ∆ c₁ ∆ c₃)
        = ((x₁ ∆ c₁) ∆ (x₂ ∆ c₁)) ∆ (c₂ ∆ c₃) := symmDiff_symmDiff_symmDiff_comm _ _ _ _
      _ = (x₁ ∆ x₂) ∆ (c₂ ∆ c₃) := by rw [symmDiff_cancel_common_right]
  rw [h1, symmDiff_assoc x₃ c₂ c₃, symmDiff_cancel_common_right]

/-- Transposition equivalence `a ∆ b = c ↔ a = b ∆ c` in a generalized Boolean algebra. -/
theorem symmDiff_eq_symmDiff_iff {α : Type*} [GeneralizedBooleanAlgebra α] {a b c : α} :
    a ∆ b = c ↔ a = b ∆ c := by
  constructor
  · rintro rfl; rw [symmDiff_comm a b, symmDiff_symmDiff_cancel_left]
  · rintro rfl; rw [symmDiff_comm b c, symmDiff_symmDiff_cancel_right]

/-- Taking the symmetric difference of a finset `s` with `{a}` erases `a` whenever `a ∈ s`. -/
theorem Finset.symmDiff_singleton_eq_erase_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {a : α} (ha : a ∈ s) :
    s ∆ {a} = s.erase a := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · simp [hxa]

end SymmDiff3AndBooleanAlgebra

/-! ### 2. Pointwise Translates, Threshold Slices, and No-Cancellation Identities -/

section PointwiseBridges

/-- Pointwise translation distributes over symmetric difference of sets. -/
@[simp]
theorem Set.vadd_symmDiff {G : Type*} [AddGroup G] (u : G) (A B : Set G) :
    u +ᵥ (A ∆ B) = (u +ᵥ A) ∆ (u +ᵥ B) :=
  Set.image_symmDiff (add_right_injective u) A B

/-- Pointwise translation distributes over symmetric difference of finsets. -/
@[simp]
theorem Finset.vadd_symmDiff {G : Type*} [AddGroup G] [DecidableEq G] (u : G) (A B : Finset G) :
    u +ᵥ (A ∆ B) = (u +ᵥ A) ∆ (u +ᵥ B) :=
  Finset.image_symmDiff A B (add_right_injective u)

/-- Pointwise negation distributes over symmetric difference of finsets. -/
@[simp]
theorem Finset.neg_symmDiff {G : Type*} [InvolutiveNeg G] [DecidableEq G] (A B : Finset G) :
    -(A ∆ B) = (-A) ∆ (-B) :=
  Finset.image_symmDiff A B neg_injective

/-- Sum of the elements of a translated finset `u +ᵥ s`. -/
theorem Finset.sum_vadd_finset_id {G : Type*} [AddCommMonoid G] [IsCancelAdd G] [DecidableEq G]
    (u : G) (s : Finset G) :
    ∑ x ∈ u +ᵥ s, x = ∑ x ∈ s, x + s.card • u := by
  rw [Finset.vadd_finset_def]
  simp only [vadd_eq_add]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h), Finset.sum_add_distrib,
    Finset.sum_const, add_comm]

/-- Sum of the elements of a reflected finset `-s`. -/
theorem Finset.sum_neg_finset_id {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G) :
    ∑ x ∈ -s, x = -∑ x ∈ s, x := by
  rw [Finset.sum_neg_index, Finset.sum_neg_distrib]

/-- Sum of the elements of a translated reflection `u +ᵥ (-s)`. -/
theorem Finset.sum_vadd_neg_finset_id {G : Type*} [AddCommGroup G] [DecidableEq G] (u : G)
    (s : Finset G) :
    ∑ x ∈ u +ᵥ (-s), x = s.card • u - ∑ x ∈ s, x := by
  rw [Finset.sum_vadd_finset_id, Finset.sum_neg_finset_id, Finset.card_neg, neg_add_eq_sub]

/-- Minimum element of a translated nonempty finset `u +ᵥ s`. -/
theorem Finset.min'_vadd {G : Type*} [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]
    (u : G) {s : Finset G} (hs : s.Nonempty) :
    (u +ᵥ s).min' hs.vadd_finset = u + s.min' hs := by
  apply le_antisymm
  · exact Finset.min'_le (u +ᵥ s) (u + s.min' hs)
      (Finset.vadd_mem_vadd_finset (Finset.min'_mem s hs))
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
    exact add_le_add le_rfl (Finset.min'_le s x hx)

/-- Maximum element of a translated nonempty finset `u +ᵥ s`. -/
theorem Finset.max'_vadd {G : Type*} [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]
    (u : G) {s : Finset G} (hs : s.Nonempty) :
    (u +ᵥ s).max' hs.vadd_finset = u + s.max' hs := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
    exact add_le_add le_rfl (Finset.le_max' s x hx)
  · exact Finset.le_max' (u +ᵥ s) (u + s.max' hs)
      (Finset.vadd_mem_vadd_finset (Finset.max'_mem s hs))

end PointwiseBridges

section ThresholdSlices

variable {α : Type*} [LinearOrder α]

/-- The lower and upper threshold slices at `θ` cover any finset `s`. -/
theorem Finset.filter_le_union_filter_ge (s : Finset α) (θ : α) :
    s.filter (· ≤ θ) ∪ s.filter (θ ≤ ·) = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (le_total x θ).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩

/-- If `θ ∈ s`, the lower and upper threshold slices at `θ` intersect in `{θ}`. -/
theorem Finset.filter_le_inter_filter_ge_of_mem {s : Finset α} {θ : α} (hθ : θ ∈ s) :
    s.filter (· ≤ θ) ∩ s.filter (θ ≤ ·) = {θ} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ le_antisymm h1 h2,
    fun h ↦ by subst h; exact ⟨⟨hθ, le_rfl⟩, ⟨hθ, le_rfl⟩⟩⟩

/-- Cardinality split of `s` across lower and upper threshold slices at an element `θ ∈ s`. -/
theorem Finset.card_filter_le_add_card_filter_ge_of_mem {s : Finset α} {θ : α} (hθ : θ ∈ s) :
    #(s.filter (· ≤ θ)) + #(s.filter (θ ≤ ·)) = #s + 1 := by
  rw [← Finset.card_union_add_card_inter, Finset.filter_le_union_filter_ge,
    Finset.filter_le_inter_filter_ge_of_mem hθ, Finset.card_singleton]

/-- Sum split of `f` over `s` across lower and upper threshold slices at an element `θ ∈ s`. -/
theorem Finset.sum_filter_le_add_sum_filter_ge_of_mem {M : Type*} [AddCommMonoid M]
    {s : Finset α} {θ : α} (hθ : θ ∈ s) (f : α → M) :
    ∑ x ∈ s.filter (· ≤ θ), f x + ∑ x ∈ s.filter (θ ≤ ·), f x = ∑ x ∈ s, f x + f θ := by
  rw [← Finset.sum_union_inter, Finset.filter_le_union_filter_ge,
    Finset.filter_le_inter_filter_ge_of_mem hθ, Finset.sum_singleton]

/-- Lower slice at `a` and upper slice at `b` are disjoint whenever `a < b`. -/
theorem Finset.disjoint_filter_le_filter_ge_of_lt (s : Finset α) {a b : α} (hab : a < b) :
    Disjoint (s.filter (· ≤ a)) (s.filter (b ≤ ·)) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  exact not_lt_of_ge ((Finset.mem_filter.mp hxb).2.trans (Finset.mem_filter.mp hxa).2) hab

/-- Cardinality bound for strictly separated lower and upper threshold slices. -/
theorem Finset.card_filter_le_add_card_filter_ge_le_of_lt (s : Finset α) {a b : α} (hab : a < b) :
    #(s.filter (· ≤ a)) + #(s.filter (b ≤ ·)) ≤ #s := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_le_filter_ge_of_lt s hab)]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

end ThresholdSlices

section NoCancellation

private lemma eq_singleton_of_mem_of_card_le_one {α : Type*} {s : Finset α} {a : α}
    (ha : a ∈ s) (hcard : #s ≤ 1) : s = {a} := by
  ext x
  simp only [Finset.mem_singleton]
  exact ⟨fun hx ↦ Finset.card_le_one.mp hcard x hx a ha, fun hx ↦ hx ▸ ha⟩

variable {α : Type*} [DecidableEq α]

private lemma symmDiff_eq_erase_of_symmDiff3_eq_singleton {A X B : Finset α} {a : α}
    (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a}) : A ∆ B = X.erase a := by
  have h1 : (A ∆ B) ∆ X = {a} := by rwa [symmDiff_right_comm]
  rw [symmDiff_eq_symmDiff_iff.mp h1, Finset.symmDiff_singleton_eq_erase_of_mem ha]

/-- Cardinality identity for a 3-fold finset symmetric difference `A ∆ X ∆ B = {a}` with `a ∈ X`.
Uses `Finset.card_symmDiff_add_two_mul_card_inter` from `TauCeti.Data.Finset.Basic`. -/
theorem Finset.card_add_card_add_one_eq_of_symmDiff3_eq_singleton {A X B : Finset α} {a : α}
    (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a}) :
    #A + #B + 1 = #X + 2 * #(A ∩ B) := by
  have hcard := Finset.card_symmDiff_add_two_mul_card_inter A B
  rw [symmDiff_eq_erase_of_symmDiff3_eq_singleton ha hEq, Finset.card_erase_of_mem ha] at hcard
  have hpos : 1 ≤ #X := Finset.one_le_card.mpr ⟨a, ha⟩
  omega

/-- No-cancellation intersection characterization: if `a ∈ X`, `A ∆ X ∆ B = {a}`, `a ∈ A`, and
`#A + #B ≤ #X + 1`, then `A ∩ B = {a}`. -/
theorem Finset.inter_eq_singleton_of_symmDiff3_eq_singleton {A X B : Finset α} {a : α}
    (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a}) (haA : a ∈ A) (hcard : #A + #B ≤ #X + 1) :
    A ∩ B = {a} := by
  have haB : a ∈ B := by
    have hmem : a ∈ A ∆ X ∆ B := by rw [hEq]; exact Finset.mem_singleton_self a
    rw [Finset.mem_symmDiff3_iff] at hmem; tauto
  have hid := Finset.card_add_card_add_one_eq_of_symmDiff3_eq_singleton ha hEq
  exact eq_singleton_of_mem_of_card_le_one (Finset.mem_inter.mpr ⟨haA, haB⟩) (by omega)

/-- No-cancellation union identity: if `a ∈ X`, `A ∆ X ∆ B = {a}`, `a ∈ A ∩ B`, and
`#(A ∩ B) ≤ 1`, then `A ∪ B = X`. -/
theorem Finset.union_eq_of_symmDiff3_eq_singleton {A X B : Finset α} {a : α}
    (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a}) (haAB : a ∈ A ∩ B) (hcard : #(A ∩ B) ≤ 1) :
    A ∪ B = X := by
  calc A ∪ B = A ∆ B ∪ A ∩ B := (symmDiff_sup_inf (a := A) (b := B)).symm
    _ = X.erase a ∪ {a} := by
      rw [symmDiff_eq_erase_of_symmDiff3_eq_singleton ha hEq,
        eq_singleton_of_mem_of_card_le_one haAB hcard]
    _ = insert a (X.erase a) := by rw [Finset.union_comm, Finset.singleton_union]
    _ = X := Finset.insert_erase ha

/-- No-cancellation cardinality identity: if `a ∈ X`, `A ∆ X ∆ B = {a}`, `a ∈ A ∩ B`, and
`#(A ∩ B) ≤ 1`, then `#A + #B = #X + 1`. -/
theorem Finset.card_add_card_eq_of_symmDiff3_eq_singleton {A X B : Finset α} {a : α}
    (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a}) (haAB : a ∈ A ∩ B) (hcard : #(A ∩ B) ≤ 1) :
    #A + #B = #X + 1 := by
  have hid := Finset.card_add_card_add_one_eq_of_symmDiff3_eq_singleton ha hEq
  have hge : 1 ≤ #(A ∩ B) := Finset.one_le_card.mpr ⟨a, haAB⟩
  omega

/-- No-cancellation sum identity: if `a ∈ X`, `A ∆ X ∆ B = {a}`, `a ∈ A ∩ B`, and
`#(A ∩ B) ≤ 1`, then `∑ x ∈ A, f x + ∑ x ∈ B, f x = ∑ x ∈ X, f x + f a`. -/
theorem Finset.sum_add_sum_eq_of_symmDiff3_eq_singleton {M : Type*} [AddCommMonoid M]
    {A X B : Finset α} {a : α} (ha : a ∈ X) (hEq : A ∆ X ∆ B = {a})
    (haAB : a ∈ A ∩ B) (hcard : #(A ∩ B) ≤ 1) (f : α → M) :
    ∑ x ∈ A, f x + ∑ x ∈ B, f x = ∑ x ∈ X, f x + f a := by
  rw [← Finset.sum_union_inter, Finset.union_eq_of_symmDiff3_eq_singleton ha hEq haAB hcard,
    eq_singleton_of_mem_of_card_le_one haAB hcard, Finset.sum_singleton]

end NoCancellation

/-! ### 3. Multiset Symmetric-Difference Translation Operator -/

namespace Multiset

/-- The finite set of elements appearing with odd multiplicity in a multiset `T`. -/
def oddSupport {α : Type*} [DecidableEq α] (T : Multiset α) : Finset α :=
  T.toFinset.filter (fun t ↦ Odd (T.count t))

theorem oddSupport_def {α : Type*} [DecidableEq α] (T : Multiset α) :
    T.oddSupport = T.toFinset.filter (fun t ↦ Odd (T.count t)) :=
  rfl

@[simp, grind =]
theorem mem_oddSupport_iff {α : Type*} [DecidableEq α] {T : Multiset α} {t : α} :
    t ∈ T.oddSupport ↔ Odd (T.count t) := by
  simp only [oddSupport, Finset.mem_filter, mem_toFinset]
  refine ⟨And.right, fun h ↦ ⟨count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ ?_), h⟩⟩
  rw [h0] at h
  exact Nat.not_odd_zero h

@[simp]
theorem oddSupport_zero {α : Type*} [DecidableEq α] : (0 : Multiset α).oddSupport = ∅ := by
  ext t; simp

end Multiset

section SymmDiffTranslate

variable {G : Type*} [AddCommGroup G]

/-- The multiset symmetric-difference translation operator
$\mathcal{D}_T(A) = \bigtriangleup_{t \in T} (t + A)$ on subsets of an additive abelian group `G`.
-/
def Set.symmDiffTranslate (T : Multiset G) (A : Set G) : Set G :=
  (T.map (fun t ↦ t +ᵥ A)).fold symmDiff ∅

theorem Set.symmDiffTranslate_def (T : Multiset G) (A : Set G) :
    Set.symmDiffTranslate T A = (T.map (fun t ↦ t +ᵥ A)).fold symmDiff ∅ :=
  rfl

@[simp]
theorem Set.symmDiffTranslate_zero (A : Set G) : Set.symmDiffTranslate (0 : Multiset G) A = ∅ :=
  rfl

@[simp]
theorem Set.symmDiffTranslate_cons (t : G) (T : Multiset G) (A : Set G) :
    Set.symmDiffTranslate (t ::ₘ T) A = (t +ᵥ A) ∆ Set.symmDiffTranslate T A := by
  simp only [Set.symmDiffTranslate, Multiset.map_cons, Multiset.fold_cons_left]

@[simp]
theorem Set.symmDiffTranslate_singleton_multiset (t : G) (A : Set G) :
    Set.symmDiffTranslate ({t} : Multiset G) A = t +ᵥ A := by
  rw [← Multiset.cons_zero, Set.symmDiffTranslate_cons, Set.symmDiffTranslate_zero]
  exact symmDiff_bot (t +ᵥ A)

/-- Additivity of `Set.symmDiffTranslate` in the multiset `T`. -/
theorem Set.symmDiffTranslate_add (T₁ T₂ : Multiset G) (A : Set G) :
    Set.symmDiffTranslate (T₁ + T₂) A =
      Set.symmDiffTranslate T₁ A ∆ Set.symmDiffTranslate T₂ A := by
  induction T₁ using Multiset.induction_on with
  | empty => rw [zero_add, Set.symmDiffTranslate_zero]; exact (bot_symmDiff _).symm
  | cons t T₁ ih =>
    rw [Multiset.cons_add, Set.symmDiffTranslate_cons, Set.symmDiffTranslate_cons, ih,
      symmDiff_assoc]

/-- Membership in `Set.symmDiffTranslate T A` holds iff an odd number of elements `t ∈ T` (with
multiplicity) satisfy `x - t ∈ A`. -/
theorem Set.mem_symmDiffTranslate_iff (T : Multiset G) (A : Set G) (x : G)
    [DecidablePred (fun t ↦ x - t ∈ A)] :
    x ∈ Set.symmDiffTranslate T A ↔ Odd (T.countP (fun t ↦ x - t ∈ A)) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons, Set.mem_symmDiff, ih, Multiset.countP_cons]
    have ht : x ∈ t +ᵥ A ↔ x - t ∈ A := by
      rw [Set.mem_vadd_set]
      exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [vadd_eq_add] at h; rwa [← h, add_sub_cancel_left],
        fun h ↦ ⟨x - t, h, add_sub_cancel t x⟩⟩
    rw [ht]
    by_cases h : x - t ∈ A
    · simp only [h, ↓reduceIte, true_and, not_true_eq_false, and_false, or_false]
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, and_true, false_or, add_zero]

/-- Replicating a single shift `n` times produces `t +ᵥ A` when `n` is odd and `∅` when `n` is
even. -/
theorem Set.symmDiffTranslate_replicate (n : ℕ) (t : G) (A : Set G) :
    Set.symmDiffTranslate (Multiset.replicate n t) A = if Odd n then t +ᵥ A else ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Set.symmDiffTranslate_cons, ih]
    by_cases hn : Odd n
    · have hsucc : ¬ Odd (n + 1) := by rw [Nat.odd_iff] at hn ⊢; omega
      simp only [hn, hsucc, ↓reduceIte]; exact symmDiff_self (t +ᵥ A)
    · have hsucc : Odd (n + 1) := by rw [Nat.odd_iff] at hn ⊢; omega
      simp only [hn, hsucc, ↓reduceIte]; exact symmDiff_bot (t +ᵥ A)

/-- `Set.symmDiffTranslate T A` depends only on the odd-multiplicity support `T.oddSupport`. -/
theorem Set.symmDiffTranslate_eq_oddSupport [DecidableEq G] (T : Multiset G) (A : Set G) :
    Set.symmDiffTranslate T A = Set.symmDiffTranslate T.oddSupport.val A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons, ih]
    by_cases ht : t ∈ T.oddSupport
    · have hodd : Odd (T.count t) := Multiset.mem_oddSupport_iff.mp ht
      have hsupp : (t ::ₘ T).oddSupport = T.oddSupport.erase t := by
        ext s; simp only [Multiset.mem_oddSupport_iff, Finset.mem_erase, Multiset.count_cons]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
          rw [Nat.odd_iff] at hodd ⊢; omega
        · simp [hst]
      have hval : T.oddSupport.val = t ::ₘ (t ::ₘ T).oddSupport.val := by
        rw [hsupp, ← Finset.insert_val_of_notMem (Finset.notMem_erase t T.oddSupport),
          Finset.insert_erase ht]
      rw [hval, Set.symmDiffTranslate_cons, symmDiff_symmDiff_cancel_left]
    · have hnot : ¬ Odd (T.count t) := by rwa [Multiset.mem_oddSupport_iff] at ht
      have hsupp : (t ::ₘ T).oddSupport = insert t T.oddSupport := by
        ext s; simp only [Multiset.mem_oddSupport_iff, Finset.mem_insert, Multiset.count_cons]
        by_cases hst : s = t
        · subst hst; simp only [↓reduceIte, true_or, iff_true]
          rw [Nat.odd_iff] at hnot ⊢; omega
        · simp [hst]
      rw [hsupp, Finset.insert_val_of_notMem ht, Set.symmDiffTranslate_cons]

/-- `Set.symmDiffTranslate T` distributes over symmetric difference in the set argument. -/
theorem Set.symmDiffTranslate_symmDiff (T : Multiset G) (A B : Set G) :
    Set.symmDiffTranslate T (A ∆ B) =
      Set.symmDiffTranslate T A ∆ Set.symmDiffTranslate T B := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons, Set.symmDiffTranslate_cons, Set.symmDiffTranslate_cons,
      Set.vadd_symmDiff, ih, symmDiff_symmDiff_symmDiff_comm]

/-- `Set.symmDiffTranslate T` commutes with pointwise translation. -/
theorem Set.symmDiffTranslate_vadd (T : Multiset G) (u : G) (A : Set G) :
    Set.symmDiffTranslate T (u +ᵥ A) = u +ᵥ Set.symmDiffTranslate T A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    have hcomm : t +ᵥ (u +ᵥ A) = u +ᵥ (t +ᵥ A) := by
      ext x; simp only [Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨t + a, ⟨a, ha, rfl⟩, add_left_comm u t a⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨u + a, ⟨a, ha, rfl⟩, add_left_comm t u a⟩
    rw [Set.symmDiffTranslate_cons, Set.symmDiffTranslate_cons, Set.vadd_symmDiff, ih, hcomm]

/-- Evaluating `Set.symmDiffTranslate T` on a singleton `{n}` yields the translate of
`T.oddSupport` by `n`. -/
theorem Set.symmDiffTranslate_singleton_set [DecidableEq G] (T : Multiset G) (n : G) :
    Set.symmDiffTranslate T {n} = n +ᵥ (T.oddSupport : Set G) := by
  ext x
  rw [Set.mem_symmDiffTranslate_iff, Set.mem_vadd_set]
  have hvadd : (∃ a ∈ (T.oddSupport : Set G), n +ᵥ a = x) ↔ Odd (T.count (x - n)) := by
    simp only [Finset.mem_coe, Multiset.mem_oddSupport_iff, vadd_eq_add]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by rwa [← h, add_sub_cancel_left],
      fun h ↦ ⟨x - n, h, add_sub_cancel n x⟩⟩
  rw [hvadd]
  have hcount : T.countP (fun t ↦ x - t ∈ ({n} : Set G)) = T.count (x - n) := by
    rw [Multiset.count]
    refine Multiset.countP_congr rfl fun t _ ↦ ?_
    simp only [Set.mem_singleton_iff]
    exact propext ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ by rw [← h, sub_sub_cancel]⟩
  rw [hcount]

/-- `Set.symmDiffTranslate T` preserves finiteness. -/
theorem Set.Finite.symmDiffTranslate {A : Set G} (hA : A.Finite) (T : Multiset G) :
    (Set.symmDiffTranslate T A).Finite := by
  induction T using Multiset.induction_on with
  | empty => exact Set.finite_empty
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons]
    exact (hA.vadd_set.union ih).subset Set.symmDiff_subset_union

end SymmDiffTranslate

section OrderBounds

/-- Pointwise translation preserves `BddAbove`. -/
theorem BddAbove.vadd_set {G : Type*} [AddCommMonoid G] [Preorder G] [IsOrderedAddMonoid G]
    {A : Set G} (hA : BddAbove A) (u : G) :
    BddAbove (u +ᵥ A) := by
  rcases hA with ⟨b, hb⟩
  refine ⟨u + b, fun x hx ↦ ?_⟩
  rcases hx with ⟨a, ha, rfl⟩
  exact add_le_add le_rfl (hb ha)

/-- Symmetric difference preserves `BddAbove`. -/
theorem BddAbove.symmDiff {α : Type*} [Preorder α] [IsDirectedOrder α] {A B : Set α}
    (hA : BddAbove A) (hB : BddAbove B) :
    BddAbove (A ∆ B) :=
  (hA.union hB).mono Set.symmDiff_subset_union

/-- `Set.symmDiffTranslate T` preserves `BddAbove`. -/
theorem BddAbove.symmDiffTranslate {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A : Set G} (hA : BddAbove A) (T : Multiset G) :
    BddAbove (Set.symmDiffTranslate T A) := by
  induction T using Multiset.induction_on with
  | empty => exact bddAbove_empty
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons]
    exact (BddAbove.vadd_set hA t).symmDiff ih

/-- Any element of `Set.symmDiffTranslate T A` is bounded above by the sum of upper bounds for `A`
and `T`. -/
theorem Set.le_add_of_mem_symmDiffTranslate {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {T : Multiset G} {A : Set G} {b τ x : G}
    (hA : ∀ a ∈ A, a ≤ b) (hT : ∀ t ∈ T, t ≤ τ) (hx : x ∈ Set.symmDiffTranslate T A) :
    x ≤ b + τ := by
  induction T using Multiset.induction_on with
  | empty => simp at hx
  | cons t T ih =>
    rw [Set.symmDiffTranslate_cons] at hx
    rcases Set.symmDiff_subset_union hx with ⟨a, ha, rfl⟩ | hxT
    · rw [add_comm b τ]
      exact add_le_add (hT t (Multiset.mem_cons_self t T)) (hA a ha)
    · exact ih (fun s hs ↦ hT s (Multiset.mem_cons_of_mem hs)) hxT

end OrderBounds

/-! ### 4. Greatest-Element Transfer Across Symmetric Differences -/

section GreatestElement

variable {α : Type*} [LinearOrder α]

/-- If `m` is the greatest element of `A` and every element of `B` is strictly less than `m`, then
`m` is the greatest element of `A ∆ B`. -/
theorem IsGreatest.symmDiff_of_lt {A B : Set α} {m : α} (hA : IsGreatest A m)
    (hB : ∀ x ∈ B, x < m) :
    IsGreatest (A ∆ B) m := by
  refine ⟨Or.inl ⟨hA.1, fun hmB ↦ (hB m hmB).ne rfl⟩, fun x hx ↦ ?_⟩
  rcases Set.symmDiff_subset_union hx with hxA | hxB
  · exact hA.2 hxA
  · exact (hB x hxB).le

/-- Left-hand variant of `IsGreatest.symmDiff_of_lt`: if `m` is the greatest element of `B` and
every element of `A` is strictly less than `m`, then `m` is the greatest element of `A ∆ B`. -/
theorem IsGreatest.symmDiff_of_lt_left {A B : Set α} {m : α} (hB : IsGreatest B m)
    (hA : ∀ x ∈ A, x < m) :
    IsGreatest (A ∆ B) m := by
  rw [symmDiff_comm]; exact hB.symmDiff_of_lt hA

/-- If `m` is the greatest element of `A` and every element of `B` and `C` is strictly less than
`m`, then `m` is the greatest element of `A ∆ B ∆ C`. -/
theorem IsGreatest.symmDiff3_of_lt {A B C : Set α} {m : α} (hA : IsGreatest A m)
    (hB : ∀ x ∈ B, x < m) (hC : ∀ x ∈ C, x < m) :
    IsGreatest (A ∆ B ∆ C) m :=
  (hA.symmDiff_of_lt hB).symmDiff_of_lt hC

/-- Middle-term variant of `IsGreatest.symmDiff3_of_lt`. -/
theorem IsGreatest.symmDiff3_of_lt_mid {A B C : Set α} {m : α} (hB : IsGreatest B m)
    (hA : ∀ x ∈ A, x < m) (hC : ∀ x ∈ C, x < m) :
    IsGreatest (A ∆ B ∆ C) m :=
  (hB.symmDiff_of_lt_left hA).symmDiff_of_lt hC

/-- Right-term variant of `IsGreatest.symmDiff3_of_lt`. -/
theorem IsGreatest.symmDiff3_of_lt_right {A B C : Set α} {m : α} (hC : IsGreatest C m)
    (hA : ∀ x ∈ A, x < m) (hB : ∀ x ∈ B, x < m) :
    IsGreatest (A ∆ B ∆ C) m := by
  refine hC.symmDiff_of_lt_left fun x hx ↦ ?_
  rcases Set.symmDiff_subset_union hx with hxA | hxB
  · exact hA x hxA
  · exact hB x hxB

/-- Pointwise translation shifts a greatest element `m` of `A` to `u + m` in `u +ᵥ A`. -/
theorem IsGreatest.vadd_set {G : Type*} [AddCommMonoid G] [Preorder G] [IsOrderedAddMonoid G]
    {A : Set G} {m : G} (hA : IsGreatest A m) (u : G) :
    IsGreatest (u +ᵥ A) (u + m) := by
  refine ⟨Set.vadd_mem_vadd_set hA.1, fun x hx ↦ ?_⟩
  rcases hx with ⟨a, ha, rfl⟩
  exact add_le_add le_rfl (hA.2 ha)

/-- Every nonempty bounded-above subset of `ℤ` has a greatest element. -/
theorem Int.exists_isGreatest_of_nonempty_bddAbove {R : Set ℤ} (hne : R.Nonempty)
    (hbdd : BddAbove R) :
    ∃ M : ℤ, IsGreatest R M := by
  rcases hbdd with ⟨b, hb⟩
  exact Int.exists_greatest_of_bdd ⟨b, fun z hz ↦ hb hz⟩ hne

end GreatestElement

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses on `ℤ` -/

section Witnesses

private theorem witness_trueCount3_odd_and_even :
    Odd (trueCount3 ((0 : ℤ) < 1) ((1 : ℤ) < 0) ((2 : ℤ) < 0)) ∧
      ¬ Odd (trueCount3 ((0 : ℤ) < 1) ((0 : ℤ) < 2) ((2 : ℤ) < 0)) := by
  simp [trueCount3]

private theorem witness_oddSupport_int :
    (1 : ℤ) ∈ ({1, 2, 2, 3} : Multiset ℤ).oddSupport ∧
      (2 : ℤ) ∉ ({1, 2, 2, 3} : Multiset ℤ).oddSupport := by
  simp [Multiset.mem_oddSupport_iff]

private theorem witness_symmDiffTranslate_int :
    IsGreatest (Set.symmDiffTranslate ({1, 2, 2} : Multiset ℤ) ({0, 3} : Set ℤ)) 4 ∧
      (0 : ℤ) ∉ Set.symmDiffTranslate ({1, 2, 2} : Multiset ℤ) ({0, 3} : Set ℤ) := by
  have hT : Set.symmDiffTranslate ({1, 2, 2} : Multiset ℤ) ({0, 3} : Set ℤ) =
      (1 : ℤ) +ᵥ ({0, 3} : Set ℤ) := by
    have hcons : ({1, 2, 2} : Multiset ℤ) = (1 : ℤ) ::ₘ ((2 : ℤ) ::ₘ {(2 : ℤ)}) := rfl
    rw [hcons, Set.symmDiffTranslate_cons, Set.symmDiffTranslate_cons,
      Set.symmDiffTranslate_singleton_multiset, symmDiff_self, symmDiff_bot]
  rw [hT]
  constructor
  · have h3 : IsGreatest ({0, 3} : Set ℤ) 3 := by
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl <;> omega
    simpa using IsGreatest.vadd_set h3 (1 : ℤ)
  · rintro ⟨a, ha, h0⟩
    simp only [vadd_eq_add] at h0
    rcases ha with rfl | rfl <;> omega

private theorem witness_no_cancellation_int :
    let A : Finset ℤ := {0, 1}
    let X : Finset ℤ := {0, 1, 2}
    let B : Finset ℤ := {0, 2}
    A ∆ X ∆ B = {0} ∧ A ∩ B = {0} ∧ A ∪ B = X ∧
      ∑ x ∈ A, x + ∑ x ∈ B, x = ∑ x ∈ X, x + 0 := by
  decide

end Witnesses
