/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Restrict

import TauCeti.Logic.Function.Extend

/-!
# Extending Sequences and Subset Functions Along Injections

This module develops evaluation, uniqueness, translation, restriction, and injectivity criteria
for `Function.extend` along the integer cast `ℕ → ℤ` and along subtype inclusions `s → α`,
complementing `TauCeti.Logic.Function.Extend` under standard Lean axioms.

## Main results

* `PaperLib.Function.extend_natCast_nat`, `PaperLib.Function.extend_natCast_of_nonneg`,
  `PaperLib.Function.extend_natCast_eq_if`, `PaperLib.Function.eq_extend_natCast_iff`: evaluation
  on nonnegative and arbitrary integers, piecewise formula, and uniqueness characterization for
  integer extensions of natural sequences.
* `PaperLib.Function.extend_natCast_sub_of_lt`, `PaperLib.Function.extend_natCast_sub_of_le`,
  `PaperLib.Function.extend_natCast_add_sub`, `PaperLib.Function.extend_natCast_sub_natCast_iff`:
  translated integer extensions and the sharp iff for constant-prefix tail invariance.
* `PaperLib.Function.extend_subtypeVal_of_mem`, `PaperLib.Function.extend_subtypeVal_of_notMem`,
  `PaperLib.Function.eqOn_extend_subtypeVal_compl`,
  `PaperLib.Function.domRestrict_extend_subtypeVal`: pointwise and setwise behavior of extensions
  along `Subtype.val`.
* `PaperLib.Function.extend_subtypeVal_comp_inclusion_eq_iff`: sharp global equality criterion
  for extending a restricted map `g ∘ Set.inclusion h` versus `g`.
* `PaperLib.Function.injective_extend_subtypeVal_iff`: sharp injectivity criterion for
  `Function.extend Subtype.val g e`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.

## Tags

function, extend, natCast, subtype, restriction, injectivity
-/

public section

namespace PaperLib.Function

open _root_.Function (extend Injective)

section NatCast

variable {α : Sort*}

/-- Extending `a : ℕ → α` along `ℕ → ℤ` recovers `a k` at every cast natural number `k`. -/
@[scoped simp, scoped grind =]
theorem extend_natCast_nat (a : ℕ → α) (e : ℤ → α) (k : ℕ) :
    extend ((↑) : ℕ → ℤ) a e k = a k :=
  Injective.extend_apply (fun _ _ h ↦ Int.natCast_inj.mp h) a e k

/-- At any nonnegative integer `n`, extending `a : ℕ → α` along `ℕ → ℤ` evaluates to
`a n.natAbs`. -/
theorem extend_natCast_of_nonneg (a : ℕ → α) (e : ℤ → α) {n : ℤ} (hn : 0 ≤ n) :
    extend ((↑) : ℕ → ℤ) a e n = a n.natAbs := by
  have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
  conv_lhs => rw [← hn_eq]
  exact extend_natCast_nat a e n.natAbs

/-- Piecewise characterization of the extension of `a : ℕ → α` along `ℕ → ℤ` with fallback `e`. -/
theorem extend_natCast_eq_if (a : ℕ → α) (e : ℤ → α) (n : ℤ) :
    extend ((↑) : ℕ → ℤ) a e n = if n < 0 then e n else a n.natAbs := by
  by_cases hn : n < 0
  · rw [ite_eq_left hn, _root_.Function.extend_natCast_of_neg a e hn]
  · rw [ite_eq_right hn, extend_natCast_of_nonneg a e (by omega)]

/-- A function `f : ℤ → α` equals `extend ((↑) : ℕ → ℤ) a e` if and only if it agrees with `a` on
natural casts and with `e` on negative integers. -/
theorem eq_extend_natCast_iff {f : ℤ → α} {a : ℕ → α} {e : ℤ → α} :
    f = extend ((↑) : ℕ → ℤ) a e ↔ (∀ k : ℕ, f k = a k) ∧ (∀ n : ℤ, n < 0 → f n = e n) := by
  constructor
  · rintro rfl
    exact ⟨fun k ↦ extend_natCast_nat a e k,
      fun n hn ↦ _root_.Function.extend_natCast_of_neg a e hn⟩
  · rintro ⟨hk, hn⟩
    refine funext fun n ↦ ?_
    by_cases hneg : n < 0
    · rw [hn n hneg, _root_.Function.extend_natCast_of_neg a e hneg]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
      rw [hk k, extend_natCast_nat]

/-- Below an integer anchor `s`, the translated extension `extend (↑) a e (n - s)` evaluates to
the fallback `e (n - s)`. -/
theorem extend_natCast_sub_of_lt (a : ℕ → α) (e : ℤ → α) {s n : ℤ} (h : n < s) :
    extend ((↑) : ℕ → ℤ) a e (n - s) = e (n - s) :=
  _root_.Function.extend_natCast_of_neg a e (by omega)

/-- At or above an integer anchor `s`, the translated extension `extend (↑) a e (n - s)` evaluates
to `a (n - s).natAbs`. -/
theorem extend_natCast_sub_of_le (a : ℕ → α) (e : ℤ → α) {s n : ℤ} (h : s ≤ n) :
    extend ((↑) : ℕ → ℤ) a e (n - s) = a (n - s).natAbs :=
  extend_natCast_of_nonneg a e (by omega)

/-- At natural-number offsets `s + k` from an integer anchor `s`, translating by `s` recovers
`a k`. -/
theorem extend_natCast_add_sub (a : ℕ → α) (e : ℤ → α) (s : ℤ) (k : ℕ) :
    extend ((↑) : ℕ → ℤ) a e (s + (k : ℤ) - s) = a k := by
  have hsub : s + (k : ℤ) - s = (k : ℤ) := by omega
  rw [hsub, extend_natCast_nat]

/-- Extending the shifted tail `k ↦ a (s + k)` with constant fallback `e` and translating by
`s : ℕ` agrees with extending `a` on all of `ℤ` if and only if `a k = e` for all `k < s`. -/
theorem extend_natCast_sub_natCast_iff (a : ℕ → α) (e : α) (s : ℕ) :
    (∀ n : ℤ, extend ((↑) : ℕ → ℤ) (fun k ↦ a (s + k)) (fun _ ↦ e) (n - (s : ℤ)) =
      extend ((↑) : ℕ → ℤ) a (fun _ ↦ e) n) ↔ ∀ k < s, a k = e := by
  refine ⟨fun h k hk ↦ ?_, fun ha ↦ _root_.Function.extend_natCast_sub_natCast a e s ha⟩
  have hk_eq := h k
  rw [extend_natCast_nat, extend_natCast_sub_of_lt _ _ (by omega)] at hk_eq
  exact hk_eq.symm

end NatCast

section SubtypeVal

variable {α β : Type*}

/-- Evaluating `extend Subtype.val g e` at a point `a ∈ s` yields `g ⟨a, ha⟩`. -/
@[scoped grind =]
theorem extend_subtypeVal_of_mem {s : Set α} (g : s → β) (e : α → β) {a : α} (ha : a ∈ s) :
    extend Subtype.val g e a = g ⟨a, ha⟩ :=
  Subtype.val_injective.extend_apply g e ⟨a, ha⟩

/-- Evaluating `extend Subtype.val g e` at a point `a ∉ s` yields the fallback `e a`. -/
@[scoped grind =]
theorem extend_subtypeVal_of_notMem {s : Set α} (g : s → β) (e : α → β) {a : α} (ha : a ∉ s) :
    extend Subtype.val g e a = e a :=
  _root_.Function.extend_apply' g e a fun ⟨x, hx⟩ ↦ ha (hx ▸ x.2)

/-- Extending `g : s → β` along `Subtype.val` with fallback `e` agrees with `e` on `sᶜ`. -/
theorem eqOn_extend_subtypeVal_compl {s : Set α} (g : s → β) (e : α → β) :
    Set.EqOn (extend Subtype.val g e) e sᶜ :=
  fun _ ha ↦ extend_subtypeVal_of_notMem g e ha

/-- Restricting `extend Subtype.val g e` back to `s` via `Set.domRestrict` recovers `g`. -/
@[scoped simp, scoped grind =]
theorem domRestrict_extend_subtypeVal {s : Set α} (g : s → β) (e : α → β) :
    s.domRestrict (extend Subtype.val g e) = g :=
  funext fun x ↦ extend_subtypeVal_of_mem g e x.2

/-- Extending the restricted map `g ∘ Set.inclusion h` from `s ⊆ t` to `α` with fallback `e`
agrees globally with extending `g` from `t` to `α` if and only if `g ⟨a, hat⟩ = e a` for every
`a ∈ t` with `a ∉ s`. -/
theorem extend_subtypeVal_comp_inclusion_eq_iff {s t : Set α} (h : s ⊆ t) (g : t → β)
    (e : α → β) :
    extend Subtype.val (g ∘ Set.inclusion h) e = extend Subtype.val g e ↔
      ∀ a (hat : a ∈ t), a ∉ s → g ⟨a, hat⟩ = e a := by
  constructor
  · intro heq a hat has
    have hpt := congr_fun heq a
    rw [extend_subtypeVal_of_notMem _ e has, extend_subtypeVal_of_mem g e hat] at hpt
    exact hpt.symm
  · intro hdiff
    ext a
    by_cases has : a ∈ s
    · exact _root_.Function.extend_subtypeVal_comp_inclusion h g e fun _ ↦ has
    · by_cases hat : a ∈ t
      · rw [extend_subtypeVal_of_notMem _ e has, extend_subtypeVal_of_mem g e hat,
          hdiff a hat has]
      · exact _root_.Function.extend_subtypeVal_comp_inclusion h g e fun h' ↦ (hat h').elim

/-- `extend Subtype.val g e` is injective if and only if `g` is injective, `e` is injective on
`sᶜ`, and `Set.range g` is disjoint from `e '' sᶜ`. -/
theorem injective_extend_subtypeVal_iff {s : Set α} {g : s → β} {e : α → β} :
    Injective (extend Subtype.val g e) ↔
      Injective g ∧ Set.InjOn e sᶜ ∧ Disjoint (Set.range g) (e '' sᶜ) := by
  refine ⟨fun hinj ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x₁ x₂ hgx
    apply Subtype.ext
    apply hinj
    rw [extend_subtypeVal_of_mem g e x₁.2, extend_subtypeVal_of_mem g e x₂.2, hgx]
  · intro x₁ hx₁ x₂ hx₂ hex
    apply hinj
    rw [extend_subtypeVal_of_notMem g e hx₁, extend_subtypeVal_of_notMem g e hx₂, hex]
  · rw [Set.disjoint_left]
    rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂, hex⟩
    have heq : extend Subtype.val g e x₁ = extend Subtype.val g e x₂ := by
      rw [extend_subtypeVal_of_mem g e x₁.2, extend_subtypeVal_of_notMem g e hx₂, hex]
    rw [← hinj heq] at hx₂
    exact hx₂ x₁.2
  · rintro ⟨hg, he, hdisj⟩ x₁ x₂ hxy
    by_cases hx₁ : x₁ ∈ s <;> by_cases hx₂ : x₂ ∈ s
    · rw [extend_subtypeVal_of_mem g e hx₁, extend_subtypeVal_of_mem g e hx₂] at hxy
      exact congrArg Subtype.val (hg hxy)
    · rw [extend_subtypeVal_of_mem g e hx₁, extend_subtypeVal_of_notMem g e hx₂] at hxy
      exact False.elim (Set.disjoint_left.mp hdisj ⟨⟨x₁, hx₁⟩, rfl⟩ ⟨x₂, hx₂, hxy.symm⟩)
    · rw [extend_subtypeVal_of_notMem g e hx₁, extend_subtypeVal_of_mem g e hx₂] at hxy
      exact False.elim (Set.disjoint_left.mp hdisj ⟨⟨x₂, hx₂⟩, rfl⟩ ⟨x₁, hx₁, hxy⟩)
    · rw [extend_subtypeVal_of_notMem g e hx₁, extend_subtypeVal_of_notMem g e hx₂] at hxy
      exact he hx₁ hx₂ hxy

end SubtypeVal

end PaperLib.Function
