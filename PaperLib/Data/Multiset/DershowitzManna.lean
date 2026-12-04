module

public import Mathlib.Data.Multiset.DershowitzManna

/-!
# Dershowitz–Manna Multiset Order API

This module extends `Mathlib.Data.Multiset.DershowitzManna` with a universe-polymorphic
algebraic and order-theoretic API for the strict Dershowitz–Manna multiset order
`Multiset.IsDershowitzMannaLT` and its reflexive closure `Multiset.IsDershowitzMannaLE`,
proved using only standard Lean axioms.

## Main declarations

- `PaperLib.Data.Multiset.isDershowitzMannaLT_iff`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_zero_left_iff`,
  `PaperLib.Data.Multiset.not_isDershowitzMannaLT_zero_right`: unfolding and zero-element
  characterizations.
- `PaperLib.Data.Multiset.isDershowitzMannaLT_add_right`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_add_left`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_of_lt_singleton`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_singleton_iff`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_of_le_of_ne`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_map`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_irrefl`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_asymm`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_of_add_lt_add`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_cons_cons`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_of_lt_cons`: structural closure, strict order,
  and functoriality laws for `IsDershowitzMannaLT`.
- `PaperLib.Data.Multiset.IsDershowitzMannaLE`, `PaperLib.Data.Multiset.isDershowitzMannaLE_def`,
  `PaperLib.Data.Multiset.isDershowitzMannaLE_iff`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.refl`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.of_lt`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.of_le`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.trans`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.trans_lt`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLT.trans_le`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.antisymm`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.add_right`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.add_left`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.add_of_le_of_le`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLT.add_of_lt_of_le`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLT.add_of_le_of_lt`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.map`,
  `PaperLib.Data.Multiset.isDershowitzMannaLE_of_subset_replace`,
  `PaperLib.Data.Multiset.IsDershowitzMannaLE.of_rel_le`,
  `PaperLib.Data.Multiset.isDershowitzMannaLE_zero_left`,
  `PaperLib.Data.Multiset.isDershowitzMannaLE_zero_right_iff`,
  `PaperLib.Data.Multiset.isDershowitzMannaLE_singleton_iff`: reflexive closure, partial-order
  axioms, monoid compatibility, functoriality, and replacement criteria.
- `PaperLib.Data.Multiset.exists_isDershowitzMannaLT_nat`,
  `PaperLib.Data.Multiset.exists_not_isDershowitzMannaLT_nat`,
  `PaperLib.Data.Multiset.exists_isDershowitzMannaLE_eq_and_ne`: non-vacuity and separation
  witnesses.
-/

public section

open Multiset

namespace PaperLib.Data.Multiset

universe u v

section Preorder

variable {α : Type u} [Preorder α] {M N P M₁ M₂ N₁ N₂ X Y Z : Multiset α} {a b : α}

/-! ### Unfolding and zero-element characterizations -/

/-- Unfolding characterization of the strict Dershowitz–Manna multiset order using `0`
for the empty multiset. -/
theorem isDershowitzMannaLT_iff :
    IsDershowitzMannaLT M N ↔
      ∃ X Y Z, Z ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, y < z := by
  rfl

/-- The empty multiset `0` is strictly smaller than `N` in the Dershowitz–Manna order
if and only if `N` is nonempty. -/
theorem isDershowitzMannaLT_zero_left_iff :
    IsDershowitzMannaLT (0 : Multiset α) N ↔ N ≠ 0 := by
  constructor
  · rintro ⟨X, Y, Z, hZ, h0, hN, -⟩
    have hX : X = 0 := (add_eq_zero.mp h0.symm).1
    rw [hX, zero_add] at hN
    rwa [hN]
  · intro hN
    refine ⟨0, 0, N, hN, (zero_add 0).symm, (zero_add N).symm, ?_⟩
    intro y hy
    exact (notMem_zero y hy).elim

/-- No multiset is strictly smaller than the empty multiset `0` in the Dershowitz–Manna
order. -/
theorem not_isDershowitzMannaLT_zero_right : ¬ IsDershowitzMannaLT M 0 := by
  rintro ⟨X, Y, Z, hZ, -, h0, -⟩
  exact hZ (add_eq_zero.mp h0.symm).2

/-! ### Structural closure, monotonicity, and strict-order laws -/

/-- The strict Dershowitz–Manna order is invariant under adding a multiset on the right. -/
theorem isDershowitzMannaLT_add_right (h : IsDershowitzMannaLT M₁ M₂) :
    IsDershowitzMannaLT (M₁ + M) (M₂ + M) := by
  rcases h with ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  exact ⟨X + M, Y, Z, hZ, add_right_comm X Y M, add_right_comm X Z M, hYZ⟩

/-- The strict Dershowitz–Manna order is invariant under adding a multiset on the left. -/
theorem isDershowitzMannaLT_add_left (h : IsDershowitzMannaLT M₁ M₂) :
    IsDershowitzMannaLT (M + M₁) (M + M₂) := by
  rw [add_comm M M₁, add_comm M M₂]
  exact isDershowitzMannaLT_add_right h

/-- Replacing a single element `a` by a multiset `Y` of elements strictly smaller than `a`
produces a strictly smaller multiset in the Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_of_singleton_replace (h : ∀ y ∈ Y, y < a) :
    IsDershowitzMannaLT (X + Y) (X + {a}) :=
  ⟨X, Y, {a}, singleton_ne_zero a, rfl, rfl, fun y hy ↦ ⟨a, mem_singleton_self a, h y hy⟩⟩

/-- If `a < b`, then `{a}` is strictly smaller than `{b}` in the Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_of_lt_singleton (h : a < b) :
    IsDershowitzMannaLT ({a} : Multiset α) {b} := by
  have hrep := isDershowitzMannaLT_of_singleton_replace (X := (0 : Multiset α)) (Y := {a})
    (a := b) (fun y hy ↦ (mem_singleton.mp hy).symm ▸ h)
  simpa only [zero_add] using hrep

/-- On singleton multisets, the strict Dershowitz–Manna order coincides with the underlying
strict order `<`. -/
theorem isDershowitzMannaLT_singleton_iff :
    IsDershowitzMannaLT ({a} : Multiset α) {b} ↔ a < b := by
  refine ⟨?_, isDershowitzMannaLT_of_lt_singleton⟩
  rintro ⟨X, Y, Z, hZ, ha, hb, hYZ⟩
  have hcard : X.card + Z.card = 1 := by
    have := congrArg Multiset.card hb
    simpa only [card_singleton, card_add] using this.symm
  have hZpos : 0 < Z.card := card_pos.mpr hZ
  have hXzero : X = 0 := card_eq_zero.mp (by omega)
  rw [hXzero, zero_add] at ha hb
  obtain ⟨z, hz, haz⟩ := hYZ a (ha ▸ mem_singleton_self a)
  rw [← hb, mem_singleton] at hz
  exact hz ▸ haz

/-- Any strict submultiset inclusion `M₁ ≤ M₂` with `M₁ ≠ M₂` implies strict inequality in
the Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_of_le_of_ne (hle : M₁ ≤ M₂) (hne : M₁ ≠ M₂) :
    IsDershowitzMannaLT M₁ M₂ := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  have hZ : Z ≠ 0 := fun h0 ↦ hne (by rw [h0, add_zero])
  exact ⟨M₁, 0, Z, hZ, (add_zero M₁).symm, rfl, fun y hy ↦ (notMem_zero y hy).elim⟩

/-- Pushing forward multisets along a strictly monotone map preserves the strict
Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_map {β : Type v} [Preorder β] {f : α → β} (hf : StrictMono f)
    (h : IsDershowitzMannaLT M₁ M₂) :
    IsDershowitzMannaLT (M₁.map f) (M₂.map f) := by
  rcases h with ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  refine ⟨X.map f, Y.map f, Z.map f, mt map_eq_zero.mp hZ, map_add f X Y, map_add f X Z, ?_⟩
  intro y' hy'
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
  obtain ⟨z, hz, hyz⟩ := hYZ y hy
  exact ⟨f z, mem_map_of_mem f hz, hf hyz⟩

/-- Consing the same element preserves the strict Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_cons_cons (h : IsDershowitzMannaLT M₁ M₂) :
    IsDershowitzMannaLT (a ::ₘ M₁) (a ::ₘ M₂) := by
  rw [← singleton_add, ← singleton_add]
  exact isDershowitzMannaLT_add_left h

/-- Replacing the head element of a multiset by a strictly larger element strictly increases
the multiset in the Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_of_lt_cons (h : a < b) :
    IsDershowitzMannaLT (a ::ₘ M) (b ::ₘ M) := by
  rw [← singleton_add, ← singleton_add]
  exact isDershowitzMannaLT_add_right (isDershowitzMannaLT_of_lt_singleton h)

/-- Every nonempty finite multiset in a preorder has a maximal element with respect to `<`. -/
private lemma exists_maximal_mem {Z : Multiset α} (hZ : Z ≠ 0) :
    ∃ m ∈ Z, ∀ z ∈ Z, ¬ m < z := by
  induction Z using Multiset.induction with
  | empty => exact absurd rfl hZ
  | cons a Z ih =>
    by_cases hZ0 : Z = 0
    · subst hZ0
      refine ⟨a, mem_cons_self a 0, fun z hz ↦ ?_⟩
      rcases mem_cons.mp hz with rfl | hz0
      · exact lt_irrefl _
      · exact (notMem_zero z hz0).elim
    · obtain ⟨m, hm, hmax⟩ := ih hZ0
      by_cases hma : m < a
      · refine ⟨a, mem_cons_self a Z, fun z hz ↦ ?_⟩
        rcases mem_cons.mp hz with rfl | hz'
        · exact lt_irrefl _
        · exact fun haz ↦ hmax z hz' (hma.trans haz)
      · refine ⟨m, mem_cons_of_mem hm, fun z hz ↦ ?_⟩
        rcases mem_cons.mp hz with rfl | hz'
        · exact hma
        · exact hmax z hz'

/-- The strict Dershowitz–Manna multiset order is irreflexive over any preorder. -/
theorem isDershowitzMannaLT_irrefl : ¬ IsDershowitzMannaLT M M := by
  rintro ⟨X, Y, Z, hZ, hM1, hM2, hYZ⟩
  have hYeqZ : Y = Z := add_left_cancel (hM1.symm.trans hM2)
  subst hYeqZ
  obtain ⟨m, hm, hmax⟩ := exists_maximal_mem hZ
  obtain ⟨z, hz, hmz⟩ := hYZ m hm
  exact hmax z hz hmz

/-- The strict Dershowitz–Manna multiset order is asymmetric over any preorder. -/
theorem isDershowitzMannaLT_asymm (h : IsDershowitzMannaLT M N) :
    ¬ IsDershowitzMannaLT N M :=
  fun hNM ↦ isDershowitzMannaLT_irrefl (h.trans hNM)

/-- Adding two pairs of multisets that are strictly ordered in the Dershowitz–Manna order
yields a strictly ordered sum. -/
theorem isDershowitzMannaLT_of_add_lt_add (h₁ : IsDershowitzMannaLT M₁ N₁)
    (h₂ : IsDershowitzMannaLT M₂ N₂) :
    IsDershowitzMannaLT (M₁ + M₂) (N₁ + N₂) :=
  (isDershowitzMannaLT_add_right h₁).trans (isDershowitzMannaLT_add_left h₂)

/-! ### Reflexive closure `IsDershowitzMannaLE` -/

/-- The reflexive closure of the Dershowitz–Manna multiset order: `M` is less than or equal
to `N` if `M = N` or `IsDershowitzMannaLT M N`. -/
def IsDershowitzMannaLE (M N : Multiset α) : Prop :=
  M = N ∨ IsDershowitzMannaLT M N

/-- Unapplied definitional equation for `IsDershowitzMannaLE`. -/
theorem isDershowitzMannaLE_def :
    (IsDershowitzMannaLE : Multiset α → Multiset α → Prop) =
      fun M N ↦ M = N ∨ IsDershowitzMannaLT M N := by
  funext M N
  rfl

/-- Characterization of `IsDershowitzMannaLE` as equality or strict Dershowitz–Manna
inequality. -/
theorem isDershowitzMannaLE_iff :
    IsDershowitzMannaLE M N ↔ M = N ∨ IsDershowitzMannaLT M N := by
  rfl

/-- `IsDershowitzMannaLE` is reflexive. -/
@[simp]
theorem IsDershowitzMannaLE.refl (M : Multiset α) : IsDershowitzMannaLE M M :=
  Or.inl rfl

/-- Strict Dershowitz–Manna inequality implies non-strict Dershowitz–Manna inequality. -/
theorem IsDershowitzMannaLE.of_lt (h : IsDershowitzMannaLT M N) :
    IsDershowitzMannaLE M N :=
  Or.inr h

/-- Submultiset inclusion `M ≤ N` implies `IsDershowitzMannaLE M N`. -/
theorem IsDershowitzMannaLE.of_le (h : M ≤ N) : IsDershowitzMannaLE M N := by
  by_cases hEq : M = N
  · exact Or.inl hEq
  · exact Or.inr (isDershowitzMannaLT_of_le_of_ne h hEq)

/-- The empty multiset `0` is the least element under `IsDershowitzMannaLE`. -/
@[simp]
theorem isDershowitzMannaLE_zero_left (N : Multiset α) : IsDershowitzMannaLE 0 N :=
  IsDershowitzMannaLE.of_le (zero_le N)

/-- A multiset is `IsDershowitzMannaLE`-below `0` if and only if it is `0`. -/
@[simp]
theorem isDershowitzMannaLE_zero_right_iff : IsDershowitzMannaLE M 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsDershowitzMannaLE.refl 0⟩
  rcases h with rfl | hlt
  · rfl
  · exact (not_isDershowitzMannaLT_zero_right hlt).elim

/-- `IsDershowitzMannaLE` is transitive. -/
theorem IsDershowitzMannaLE.trans (h₁ : IsDershowitzMannaLE M N)
    (h₂ : IsDershowitzMannaLE N P) : IsDershowitzMannaLE M P := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (h₁.trans h₂)

/-- Transitivity combining `IsDershowitzMannaLE` on the left with `IsDershowitzMannaLT` on
the right. -/
theorem IsDershowitzMannaLE.trans_lt (h₁ : IsDershowitzMannaLE M N)
    (h₂ : IsDershowitzMannaLT N P) : IsDershowitzMannaLT M P := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact h₁.trans h₂

/-- Transitivity combining `IsDershowitzMannaLT` on the left with `IsDershowitzMannaLE` on
the right. -/
theorem IsDershowitzMannaLT.trans_le (h₁ : IsDershowitzMannaLT M N)
    (h₂ : IsDershowitzMannaLE N P) : IsDershowitzMannaLT M P := by
  rcases h₂ with rfl | h₂
  · exact h₁
  · exact h₁.trans h₂

/-- `IsDershowitzMannaLE` is antisymmetric over any preorder. -/
theorem IsDershowitzMannaLE.antisymm (h₁ : IsDershowitzMannaLE M N)
    (h₂ : IsDershowitzMannaLE N M) : M = N := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact (isDershowitzMannaLT_asymm h₁ h₂).elim

/-- `IsDershowitzMannaLE` is invariant under adding a multiset on the right. -/
theorem IsDershowitzMannaLE.add_right (h : IsDershowitzMannaLE M₁ M₂) :
    IsDershowitzMannaLE (M₁ + M) (M₂ + M) := by
  rcases h with rfl | h
  · exact .refl _
  · exact .of_lt (isDershowitzMannaLT_add_right h)

/-- `IsDershowitzMannaLE` is invariant under adding a multiset on the left. -/
theorem IsDershowitzMannaLE.add_left (h : IsDershowitzMannaLE M₁ M₂) :
    IsDershowitzMannaLE (M + M₁) (M + M₂) := by
  rcases h with rfl | h
  · exact .refl _
  · exact .of_lt (isDershowitzMannaLT_add_left h)

/-- Adding two pairs of `IsDershowitzMannaLE`-ordered multisets preserves
`IsDershowitzMannaLE`. -/
theorem IsDershowitzMannaLE.add_of_le_of_le (h₁ : IsDershowitzMannaLE M₁ N₁)
    (h₂ : IsDershowitzMannaLE M₂ N₂) :
    IsDershowitzMannaLE (M₁ + M₂) (N₁ + N₂) :=
  h₁.add_right.trans h₂.add_left

/-- Adding a strictly ordered pair on the left and a non-strictly ordered pair on the right
yields a strictly ordered sum. -/
theorem IsDershowitzMannaLT.add_of_lt_of_le (h₁ : IsDershowitzMannaLT M₁ N₁)
    (h₂ : IsDershowitzMannaLE M₂ N₂) :
    IsDershowitzMannaLT (M₁ + M₂) (N₁ + N₂) :=
  IsDershowitzMannaLT.trans_le (isDershowitzMannaLT_add_right h₁) h₂.add_left

/-- Adding a non-strictly ordered pair on the left and a strictly ordered pair on the right
yields a strictly ordered sum. -/
theorem IsDershowitzMannaLT.add_of_le_of_lt (h₁ : IsDershowitzMannaLE M₁ N₁)
    (h₂ : IsDershowitzMannaLT M₂ N₂) :
    IsDershowitzMannaLT (M₁ + M₂) (N₁ + N₂) :=
  h₁.add_right.trans_lt (isDershowitzMannaLT_add_left h₂)

/-- Pushing forward multisets along a strictly monotone map preserves
`IsDershowitzMannaLE`. -/
theorem IsDershowitzMannaLE.map {β : Type v} [Preorder β] {f : α → β} (hf : StrictMono f)
    (h : IsDershowitzMannaLE M₁ M₂) :
    IsDershowitzMannaLE (M₁.map f) (M₂.map f) := by
  rcases h with rfl | h
  · exact .refl _
  · exact .of_lt (isDershowitzMannaLT_map hf h)

/-- Decomposition criterion for `IsDershowitzMannaLE`: if `M = X + Y` and `N = X + Z` with
every element of `Y` strictly dominated by some element of `Z`, then
`IsDershowitzMannaLE M N` holds without requiring `Z ≠ 0`. -/
theorem isDershowitzMannaLE_of_subset_replace (hM : M = X + Y) (hN : N = X + Z)
    (hYZ : ∀ y ∈ Y, ∃ z ∈ Z, y < z) :
    IsDershowitzMannaLE M N := by
  by_cases hZ : Z = 0
  · subst hZ
    have hY : Y = 0 := eq_zero_of_forall_notMem fun y hy ↦ by
      obtain ⟨z, hz, -⟩ := hYZ y hy
      exact notMem_zero z hz
    subst hY
    exact Or.inl (hM.trans hN.symm)
  · exact Or.inr ⟨X, Y, Z, hZ, hM, hN, hYZ⟩

end Preorder

section PartialOrder

variable {α : Type u} [PartialOrder α] {M N : Multiset α} {a b : α}

/-- On singleton multisets over a partial order, `IsDershowitzMannaLE` coincides with `≤`. -/
@[simp]
theorem isDershowitzMannaLE_singleton_iff :
    IsDershowitzMannaLE ({a} : Multiset α) {b} ↔ a ≤ b := by
  rw [isDershowitzMannaLE_iff, singleton_inj, isDershowitzMannaLT_singleton_iff, le_iff_eq_or_lt]

/-- Pointwise lifting of `≤` via `Multiset.Rel (· ≤ ·)` over a partial order implies
`IsDershowitzMannaLE`. -/
theorem IsDershowitzMannaLE.of_rel_le (h : Multiset.Rel (· ≤ ·) M N) :
    IsDershowitzMannaLE M N := by
  induction h with
  | zero => exact .refl 0
  | @cons a b as bs hab _ ih =>
    rw [← singleton_add, ← singleton_add]
    exact (isDershowitzMannaLE_singleton_iff.mpr hab).add_of_le_of_le ih

end PartialOrder

section Witnesses

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity witness showing that a multiset of larger cardinality (`{0, 0}`) can be
strictly smaller than a singleton (`{1}`) in the Dershowitz–Manna order on `ℕ`. -/
theorem exists_isDershowitzMannaLT_nat :
    ∃ M N : Multiset ℕ, N.card < M.card ∧ IsDershowitzMannaLT M N := by
  refine ⟨{0, 0}, {1}, by decide, ?_⟩
  have hrep := isDershowitzMannaLT_of_singleton_replace (X := (0 : Multiset ℕ))
    (Y := {0, 0}) (a := (1 : ℕ)) (by decide)
  simpa only [zero_add] using hrep

/-- Separation witness showing that `IsDershowitzMannaLT` is nontrivial on distinct multisets
of natural numbers (`¬ IsDershowitzMannaLT {1} {0}`). -/
theorem exists_not_isDershowitzMannaLT_nat :
    ∃ M N : Multiset ℕ, M ≠ N ∧ ¬ IsDershowitzMannaLT M N := by
  refine ⟨{1}, {0}, ?_, ?_⟩
  · decide
  · rw [isDershowitzMannaLT_singleton_iff]
    omega

/-- Non-vacuity witness inhabiting both the reflexive (`M = N`) and strict (`M ≠ N`) cases
of `IsDershowitzMannaLE` on `ℕ`. -/
theorem exists_isDershowitzMannaLE_eq_and_ne :
    (∃ M : Multiset ℕ, M ≠ 0 ∧ IsDershowitzMannaLE M M) ∧
      ∃ M N : Multiset ℕ, M ≠ N ∧ IsDershowitzMannaLE M N := by
  refine ⟨⟨{1}, singleton_ne_zero 1, IsDershowitzMannaLE.refl {1}⟩, ?_⟩
  exact ⟨{0}, {1}, by decide, IsDershowitzMannaLE.of_lt (isDershowitzMannaLT_of_lt_singleton
    (by omega))⟩

end Witnesses

end PaperLib.Data.Multiset
